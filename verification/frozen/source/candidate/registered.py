"""Independent two-role experiment for registration. Bytes count separate framed sends.
Harness inspects outputs ONLY after the last opening. No network or real inputs."""
from curve37 import params,query,reply,obtain
from hashlib import sha256,shake_256
from secrets import token_bytes,randbits
from time import perf_counter
import struct, json, sys
def check(ok):
    if not ok:raise ValueError('protocol reject')
def bits(v):return (v+7)//8
def le(x,n):return x.to_bytes(n,'little')
def to(b):return int.from_bytes(b,'little')
def columns(seed,n,d):
    # T[p,j] = seed[p+j]. This is Toeplitz with reversed column order.
    return [(seed>>j)&((1<<d)-1) for j in range(n)]
def combine(matrix,vector):
    z=0
    for j,k in enumerate(matrix):
        if (vector>>j)&1:z^=k
    return z
def project(matrix,rows,d=128):
    return [sumxor(w for k,w in zip(matrix,rows) if (k>>p)&1) for p in range(d)]
def sumxor(xs):
    z=0
    for x in xs:z^=x
    return z
def mask(z,u):return [u if z>>p&1 else 0 for p in range(128)]
def vx(*xx):
    check(len(set(map(len,xx)))==1)
    return [sumxor(row) for row in zip(*xx)]
class Link:
    def __init__(self):
        self.tx={'A':0,'B':0};self.frames=0;self.lens=[]
    def send(self,role,payload,n):
        check(role in self.tx and len(payload)==n and n<=4194304)
        frame=struct.pack('>III',self.frames,ord(role),n)+payload
        check(struct.unpack('>III',frame[:12])==(self.frames,ord(role),n))
        self.tx[role]+=len(frame);self.lens.append(len(frame));self.frames+=1
        return frame[12:]
def cot(link,sid,S,m,s=80,fault=False):
    R='A' if S=='B' else 'B'
    L=128+2*s
    check(len(sid)==32 and m>0 and m%8==s%8==0 and L%8==0)
    n=bits(m+s);lo=(1<<m)-1
    par=params(S.encode())
    # R owns the two messages only. S owns the branch secrets only.
    u=randbits(m+s);w=[randbits(m+s) for _ in range(L)]
    x=randbits(L)
    rpk=[query(par,(x>>i)&1) for i in range(L)]
    pks=link.send(S,b''.join(g for _,g in rpk),L*66)
    ct=link.send(R,b''.join(reply(par,sid,i,pks[66*i:66*(i+1)],le(z,n),le(z^u,n))
                    for i,z in enumerate(w)),L*(33+2*n))
    z=33+2*n
    q=[to(obtain(sid,i,pk,r,(x>>i)&1,ct[z*i:z*(i+1)],n)) for i,(r,pk) in enumerate(rpk)]
    # Challenge cannot precede completion of all chosen-message OTs.
    size=bits(m+s-1)
    T=columns(to(link.send(S,token_bytes(size),size)),m,s)
    def G(y):return (y>>m)^combine(T,y&lo)
    ch=b''.join(le(G(y),s//8) for y in [u]+w)
    if fault:ch=ch[:s//8]+bytes([ch[s//8]^1])+ch[s//8+1:]
    data=link.send(R,ch,(L+1)*s//8)
    d=[to(data[j:j+s//8]) for j in range(0,len(data),s//8)]
    bad=0
    for i,v in enumerate(q):bad|=G(v)^d[i+1]^(d[0] if x>>i&1 else 0)
    check(not bad)
    size=bits(L+127)
    D=columns(to(link.send(S,token_bytes(size),size)),L,128)
    return (combine(D,x),project(D,[j&lo for j in q])),(u&lo,project(D,[j&lo for j in w]))
def joint(link,sid):
    x=token_bytes(32)
    def commit(x):return sha256(b'SP37/c/'+sid+x).digest()
    c=link.send('A',commit(x),32)
    y=link.send('B',token_bytes(32),32)
    opened=link.send('A',x,32)
    check(c==commit(opened))
    return sid+opened+y
def shifts(prefix,idx,m):
    n=m//8
    tape=shake_256(b'SP37/post/'+prefix+le(idx,8)+le(m,8)).digest(16+129*n)
    f=to(tape[:16])
    return f,to(tape[16:16+n]),[to(tape[j:j+n]) for j in range(16+n,len(tape),n)]
def sent(raw,f,a,b):
    delta,V=raw
    return delta^f,vx(V,b,mask(delta,a))
def held(raw,f,a,b):
    u,W=raw
    return u^a,vx(W,b,mask(f,u^a))
# Conditional tapes. Neither simulator needs the honest party's state.
def simS(raw,target,a):
    delta,V=raw;k,P=target
    return delta^k,a,vx(V,P,mask(delta,a))
def simR(raw,target,f):
    u,W=raw;c,Q=target
    return f,u^c,vx(W,Q,mask(f,c))
def experiment(plan,s=80):
    session=sha256(b'SP37/test/'+token_bytes(32)+json.dumps([s,plan],separators=(',',':')).encode()).digest()
    link=Link();before=perf_counter();raw=[]
    keys=set()
    for i,(name,S,length) in enumerate(plan):
        check(name not in keys);keys.add(name)
        raw.append(cot(link,sha256(session+le(i,8)).digest(),S,length,s))
    coins=joint(link,session)
    for i,(_,_,m) in enumerate(plan):
        p,q=raw[i];f,a,b=shifts(coins,i,m)
        S=sent(p,f,a,b);R=held(q,f,a,b)
        check(S[1]==vx(R[1],mask(S[0],R[0])))
        check(simS(p,S,a)==simR(q,R,f)==(f,a,b))
    return dict(securityParameter=s,ordinaryOTs=len(plan)*(128+2*s),columns=sum(m for _,_,m in plan),
       plan=plan,frames=link.frames,tx=link.tx,bytes=sum(link.tx.values()),elapsed=perf_counter()-before)
if __name__=='__main__':
    result=experiment([('key/A','A',384),('key/B','B',256),('tree/0','B',248),('tree/1','A',128)])
    link=Link()
    try:cot(link,token_bytes(32),'B',128,fault=True)
    except ValueError as exc:check(str(exc)=='protocol reject' and link.frames==4)
    else:raise AssertionError('fault accepted')
    result['alteredReplyRejectedBeforeD']=True
    result['scope']='single-process, serialized application records; no PSI invocation'
    print(json.dumps(result))
    if '--record' in sys.argv:
        with open('registered.json','x') as fp:json.dump(result,fp,indent=2)
