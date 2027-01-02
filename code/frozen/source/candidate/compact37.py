"""SP37/Cascade2. Synthetic test protocol. No production keys or timing claims.
Base and output correlations stay in the worker of their own physical role.
No local substitution of an ideal OT primitive."""
import os,sys,json
from hashlib import sha256,shake_256
from secrets import token_bytes,randbits
from time import perf_counter
from registered import bits,le,to,check,columns,combine,project,mask,vx
from curve37 import bx
import fast37,paired,vec37
from curve37 import params
from pathlib import Path
CAP=131072
DST=b'SP37/Cascade2/'
def tag(x):return sha256(DST+x).digest()
def pad(sid,i,b,k,n):
    return shake_256(DST+b'row/'+sid+le(i,4)+bytes([b])+k+le(n,4)).digest(n)
def inv(S):return 'B' if S=='A' else 'A'
expand=[sum(((b>>i)&1)<<(128*i) for i in range(8)) for b in range(256)]
def transpose(w,m):
    check(m%8==0 and len(w)==128)
    return b''.join(le(sum(expand[b]<<i for i,b in enumerate(row)),128)
                     for row in zip(*(le(p,m//8) for p in w)))
def toeplitz(seed,m,s):
    lo=(1<<m)-1
    return tuple((seed>>p)&lo for p in range(s))
def response(T,y,m):
    return (y>>m)^sum(((v&y).bit_count()&1)<<j for j,v in enumerate(T))
def audit(io,S,m,s,rows,u=None):
    L=128+s;V=io.role==S;R=inv(S)
    check(len(rows)==L and m%8==0 and s==80)
    size=bits(m+s-1)
    root=io.frame(S,size,token_bytes(size) if V else None)
    v=rows if V else [u]+rows
    if m<=2048:
        syn=[p^(y>>m) for p,y in zip(vec37.transform(root,v,m,s,True),v)]
    else:
        T=toeplitz(to(root),m,s)
        syn=[response(T,y,m) for y in v]
    h=s//8
    ch=None if V else b''.join(le(z,h) for z in syn)
    data=io.frame(R,(L+1)*h,ch)
    if V:
        x=u;g=to(data[:h]);bad=0
        for i,r in enumerate(rows):
            bad|=syn[i]^to(data[(i+1)*h:(i+2)*h])^(g if x>>i&1 else 0)
        check(not bad)
    size=bits(L+127)
    seed=io.frame(S,size,token_bytes(size) if V else None)
    D=columns(to(seed),L,128)
    lo=(1<<m)-1
    return (combine(D,x) if V else u&lo),vec37.project_fast(seed,rows,L,m)
def base(io,sid,S,m,s):
    L=128+s;n=bits(m+s);par=params(S.encode());z=33+n
    check(len(sid)==32 and 0<m<=CAP and m%8==0 and s==80)
    if io.role==S:
        x=randbits(L);keys=[fast37.query(par,(x>>i)&1) for i in range(L)]
        io.frame(S,L*66,b''.join(pk for _,pk in keys))
        ct=io.frame(inv(S),L*z);q=[]
        for i,(r,pk) in enumerate(keys):
            b=(x>>i)&1;t=ct[i*z:(i+1)*z]
            q.append(to(fast37.obtain(sid,i,pk,r,b,t[:33]+bytes(n)+t[33:],n)))
        return audit(io,S,m,s,q,x)
    u=randbits(m+s);pks=io.frame(S,L*66);w=[];res=bytearray()
    for i in range(L):
        y=fast37.reply(par,sid,i,pks[i*66:(i+1)*66],bytes(n),bytes(n))
        w0=to(y[33:33+n]);w1=to(y[33+n:])
        w.append(w0);res+=y[:33]+le(w0^w1^u,n)
    io.frame(inv(S),L*z,bytes(res))
    return audit(io,S,m,s,w,u)
def layout(plan,s,cap):
    check(0<cap<=CAP and cap%8==0 and s==80)
    batches=[]
    for S in 'AB':
        # Base delta-holder is the upper two-message holder, the opposite of S.
        count=sum(128+s for _,h,_ in plan if h==S)
        for k in range(0,count,cap):
            batches.append((inv(S),min(count-k,cap)))
    return batches
class Session:
    def __init__(self,plan,cap=CAP):
        self.plan=plan;self.cap=cap;self.i=0;self.queue={'A':[],'B':[]}
        self.bounds={'A':0,'B':0}
    def prepare(self,io,sid,s):
        graph=tag(b'layout/'+sid+le(self.cap,4)+le(s,4)+json.dumps(self.plan,separators=(',',':')).encode())
        for h in 'AB':
            check(io.frame(h,32,graph if io.role==h else None)==graph)
        for j,(H,n) in enumerate(layout(self.plan,s,self.cap)):
            h,w=base(io,tag(b'base/'+sid+le(self.cap,4)+le(j,4)+H.encode()+le(n,4)),H,n,s)
            buf=vec37.transpose(w,n)
            # One independent row per upper branch. Store the base delta once per batch.
            v=le(h,16) if H==io.role else le(h,n//8)
            self.queue[inv(H)].append([n,0,v,buf])
    def next(self,S,V):
        q=self.queue[S];check(bool(q));m,j,v,buf=q[0]
        a=buf[16*j:16*(j+1)];check(j<m and len(a)==16)
        q[0][1]+=1
        if j+1==m:q.pop(0)
        self.bounds[S]+=1
        if V:return (v[j//8]>>(j%8))&1,a
        return a,bx(v,a)
    def issue(self,io,sid,S,m,s):
        check(self.i<len(self.plan) and self.plan[self.i][1:]==[S,m])
        if self.i==0:self.prepare(io,sid,s)
        L=128+s;n=bits(m+s);V=io.role==S
        c=tag(b'upper/'+sid+le(self.i,4)+le(m,4)+S.encode())
        self.i+=1
        if V:
            data=io.frame(inv(S),L*n);x=0;q=[]
            for i in range(L):
                b,k=self.next(S,V);x|=b<<i
                z=to(pad(c,i,b,k,n))
                if b:z^=to(data[n*i:n*(i+1)])
                q.append(z)
            return audit(io,S,m,s,q,x)
        u=randbits(m+s);w=[];reply=bytearray()
        for i in range(L):
            a,b=self.next(S,V);z=to(pad(c,i,0,a,n))
            w.append(z);reply+=le(z^to(pad(c,i,1,b,n))^u,n)
        io.frame(inv(S),L*n,bytes(reply))
        return audit(io,S,m,s,w,u)
    def finish(self):
        check(self.i==len(self.plan) and not any(self.queue.values()))
        check(self.bounds=={S:sum(208 for _,k,_ in self.plan if k==S) for S in 'AB'})
def charge(plan,s=80,cap=CAP):
    bill={'A':0,'B':0};frames=0;peak=0;L=128+s
    def emit(h,n):
        nonlocal frames,peak
        check(0<n<=4194304)
        frames+=1;peak=max(peak,n);bill[h]+=12+n
    def tests(H,m):
        emit(H,bits(m+s-1));emit(inv(H),(L+1)*(s//8));emit(H,bits(L+127))
    batches=layout(plan,s,cap)
    for H,m in batches:
        emit(H,L*66);emit(inv(H),L*(33+bits(m+s)));tests(H,m)
    first=sum(bill.values())
    for _,S,m in plan:
        emit(inv(S),L*bits(m+s));tests(S,m)
    for h in 'ABABAAB':emit(h,32)
    return dict(bytes=sum(bill.values()),baseBytes=first,bill=bill,frames=frames,
                publicRows=L*len(batches),upperRows=L*len(plan),baseBatches=len(batches),maxFrame=peak,
                statAudit=(len(plan)+len(batches))*4*2**-s)
original_joint=paired.joint2
def confirmed(io,sid):
    joint=original_joint(io,sid)
    digest=io.transcript.digest()
    for h in 'AB':
        check(io.frame(h,32,digest if io.role==h else None)==digest)
    return joint
paired.joint2=confirmed
def checkrun(t,k,cap):
    p=paired.node('plan',t)
    stamp=charge(p,80,cap)
    os.environ['SP37_CASCADE_CAP']=str(cap)
    rec=paired.run(t,k);rec.update(billing=stamp,cap=cap)
    for r,b in stamp['bill'].items():check(rec['sides'][r]['reg']==b)
    check(stamp['frames']==rec['regFrames'] and rec['online']==3871)
    check(rec['verdict']==dict(valid=True,values=8,tags=8))
    return rec
def main():
    if sys.argv[1]=='party':
        role,t,k,sid=sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),bytes.fromhex(sys.argv[5])
        cap=int(os.environ['SP37_CASCADE_CAP'])
        session=Session(paired.node('plan',t),cap)
        paired.raw=session.issue
        paired.party(role,t,k,tag(b'session/'+le(cap,4)+sid))
        session.finish()
    else:
        if '--split' in sys.argv:os.environ['PSI37_TEST_WINDOWS']='1'
        else:os.environ.pop('PSI37_TEST_WINDOWS',None)
        t,k,cap=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
        check(t in (10,11,13) and 0<=k<=8)
        rec=checkrun(t,k,cap)
        print(json.dumps(rec))
        if '--record' in sys.argv:
            with open('compact_%d_%d_%d_%d.json'%(t,k,cap,rec['windows']),'x') as f:json.dump(rec,f,indent=2)
if __name__=='__main__':
    paired.__file__=str(Path(__file__).resolve())
    main()
