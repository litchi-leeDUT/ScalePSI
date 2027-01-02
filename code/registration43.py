"""Replays both physical FIFO cursors and actual top corrections/audits.
Bottom material is a deterministic fixture. No elliptic curve benchmark or network."""
import ast,os,hashlib,json,subprocess,types,random,sys
from pathlib import Path
import numpy as np
os.chdir(Path(__file__).resolve().parent)
if not __debug__: raise RuntimeError('assertions required')
def load_defs(stem,names,env):
    path=Path('frozen/source/candidate')/(stem+'.py')
    nodes=[x for x in ast.parse(path.read_text(encoding='utf8')).body if
           isinstance(x,(ast.FunctionDef,ast.ClassDef)) and x.name in names]
    assert {n.name for n in nodes}==set(names)
    exec(compile(ast.Module(body=nodes,type_ignores=[]),str(path),'exec'),env)
rng=random.Random(437)
e={'CAP':131072,'DST':b'SP37/Cascade2/','np':np,'token_bytes':rng.randbytes,
   'randbits':rng.getrandbits,'sha256':hashlib.sha256,'shake_256':hashlib.shake_256}
load_defs('registered','check bits le to columns combine project sumxor'.split(),e)
load_defs('curve37',['bx'],e)
load_defs('vec37',['transpose','transform','project_fast'],e)
e['vec37']=types.SimpleNamespace(**e)
load_defs('compact37','tag pad inv toeplitz response audit layout Session'.split(),e)
graph=json.loads(subprocess.check_output(['node','-e',"""
let p=require('./frozen/plan38.cjs').config();
console.log(JSON.stringify([p.ids,p.logical.slice(0,14285).map(r=>[r.scope,r.tag,r.sender,r.bytes])]))"""]))
ids,wire=graph
plan=[[a['id'],a['h'],a['m']] for a in ids]
base=e['layout'](plan,80,131072)
assert len(base)==6
def peer(x):return 'B' if x=='A' else 'A'
ss={h:e['Session'](plan) for h in 'AB'}
def word(x):return x.to_bytes(16,'little')
def fixtures(H,m,i):
    u=rng.randbytes(m//8)
    key=0 if i==0 else rng.getrandbits(128)
    values=rng.randbytes(m*16)
    x=np.frombuffer(values,dtype='u1').reshape(m,16)
    known=x^(np.unpackbits(np.frombuffer(u,dtype='u1'),bitorder='little')[:,None]*
             np.frombuffer(word(key),dtype='u1'))
    ss[H].queue[peer(H)].append([m,0,word(key),values])
    ss[peer(H)].queue[peer(H)].append([m,0,u,known.tobytes()])
for i,(H,m) in enumerate(base):
    assert wire[2+5*i:7+5*i]==[[f'base/{i}',t,s,b] for t,s,b in [
        ('keys',H,208*66),('correction',peer(H),208*(33+(m+80)//8)),
        ('G',H,(m+80)//8),('proof',peer(H),2090),('D',H,42)]]
    fixtures(H,m,i)
for session in ss.values():
    session.prepare=lambda *args: None  # precisely the initialized FIFO boundary
mark=hashlib.sha256()
class Replay:
    def __init__(self,role,idx,frames):self.role,self.idx,self.frames,self.j=role,idx,frames,0
    def frame(self,h,n,b=None):
        desc=wire[32+4*self.idx+self.j]
        assert desc==['top/'+str(self.idx),['correction','G','proof','D'][self.j],h,n]
        if b is not None:
            assert h==self.role and len(b)==n
            if self.frames[self.j] is None:self.frames[self.j]=b
            else:assert b==self.frames[self.j]
        else:assert h!=self.role
        t=self.frames[self.j]
        assert t is not None and len(t)==n
        self.j+=1
        return t
offset={'A':0,'B':0}
cross=[]
sid=bytes(range(32))
for i,(label,H,m) in enumerate(plan):
    p=offset[H]%131072
    if p+208>131072:cross.append([i,H,131072-p,208-(131072-p)])
    offset[H]+=208
    saved=e['token_bytes']
    seeds=[rng.randbytes((m+80)//8),rng.randbytes(42)]
    frames=[None,seeds[0],None,seeds[1]]
    r,s=Replay(peer(H),i,frames),Replay(H,i,frames)
    u,w=ss[peer(H)].issue(r,sid,H,m,80)
    gen=iter(seeds)
    def request(n):
        out=next(gen)
        assert len(out)==n
        return out
    e['token_bytes']=request
    d,v=ss[H].issue(s,sid,H,m,80)
    e['token_bytes']=saved
    assert s.j==r.j==4 and len(w)==len(v)==128
    assert all(a^b==(u if d>>j&1 else 0) for j,(a,b) in enumerate(zip(v,w)))
    # Reconstruct both post-translation inverse maps from the side's own record.
    f=rng.getrandbits(128);a=rng.getrandbits(m);b=[rng.getrandbits(m) for _ in range(128)]
    dp=d^f;up=u^a
    vp=[z^b[j]^(a if d>>j&1 else 0) for j,z in enumerate(v)]
    wp=[z^b[j]^(up if f>>j&1 else 0) for j,z in enumerate(w)]
    assert dp^d==f and up^u==a
    for j in range(128):
        assert vp[j]^wp[j]==(up if dp>>j&1 else 0)
        assert vp[j]^v[j]^(a if d>>j&1 else 0)==b[j]
        assert wp[j]^w[j]^(up if f>>j&1 else 0)==b[j]
    for z in frames:mark.update(z)
for session in ss.values():session.finish()
assert offset==dict(A=379184,B=361712)
assert cross==[[1177,'A',32,176],[1344,'B',32,176],[2437,'A',64,144],[2604,'B',64,144]]
assert sum(m for _,_,m in plan)==538408
print(json.dumps(dict(rows=offset,batches=base,split=cross,identities=len(plan),
        correlations=538408*128,replay=mark.hexdigest())))
