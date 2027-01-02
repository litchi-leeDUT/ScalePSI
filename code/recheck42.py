"""Recompute the frozen traversal, rational bounds, and an independent GF(4) experiment."""
from pathlib import Path
from fractions import Fraction as Fr
from collections import Counter
from math import comb
from itertools import product
import csv, json, os, subprocess, sys
os.chdir(Path(__file__).resolve().parent)
if not __debug__:raise RuntimeError("enable assertions")
plan=json.loads(subprocess.check_output(["node","check_windows42.cjs"]))
for audit in ["pools42.cjs","seams42.cjs"]:subprocess.run(["node",audit],check=True)
rows=list(csv.DictReader(open('windows42.csv',encoding='utf8')))
assert len(rows)==1971
depth=[10]*11+[9]*2
q=2**128
Q=2**40
def upwards(x):
    return str((x.numerator*10**44+x.denominator-1)//x.denominator)+'e-44'
def budget(C):
    n=Counter((int(r['groups']),r['kind']) for r in rows if r['H']==C)
    terms={}
    for g in [1,2]:
        nf,nb=n[g,'field'],n[g,'bit']
        J=1+g*sum(d*comb(2**d,2) for d in depth)
        terms['geometry'+str(g)]=Fr((31*g*32640)**17*nf,2**512)+Fr(nb*J*J,2**192)+Fr(nf+nb,q**g)
    m=n[2,'field']+n[2,'bit']
    assert m==dict(A=9,B=5)[C]
    terms['smooth']=Fr(m,2**65)
    # Uniform upper envelope, including the opposite orientation in the non-geometric fees.
    N=1971+1048+6+559
    terms['points']=Fr(32*N*(Q+2),q)
    terms['pages']=Fr(32*N*(Q+2)**2,2**256)
    total=sum(terms.values())
    assert total < Fr(245 if C=='A' else 136,10**21)
    return dict(counts={str(g)+k:n[g,k] for g in [1,2] for k in ['field','bit']},
        terms={k:str(v) for k,v in terms.items()},total=str(total),upper=upwards(total),
        extra_one_shift_upper=upwards(total+Fr(1,2**65)))

def mul(a,b): # GF(4), t^2+t+1
    return (a if b&1 else 0)^(((a<<1)^(7 if a&2 else 0)) if b&2 else 0)
D=range(4)
assert all({mul(a,b) for b in D}==set(D) for a in range(1,4))
def distribution(mode):
    # Complete joint atoms: three reused/independent keys, body, all public replies and halt sites.
    # Fixed denominator 4^4 * 4 * 4^3 * 4^4. The last factor pads the pair draw once.
    out=Counter()
    def finish(k,x,h,n):
        if n:out[k,x,h]+=n
    def nextstep(k,x,h,j,n):
        if j==3:
            S={(b,t) for b,t in product(D,repeat=2) if mul(b^h[1],t^h[3])!=h[0]}
            finish(k,x,h+('stop3',),n*(16-len(S))*16)
            if mode=='raw':
                for b,t in S:
                    for u in D:finish(k,x,h+(u,b^k[2]^mul(u,t)),n*4)
            else:
                for u,e in product(D,repeat=2):
                    mass=len(S) if mode=='smooth' else 4*sum((e^k[2]^mul(u,t),t) in S for t in D)
                    finish(k,x,h+(u,e),n*mass)
            return
        index=[0,1,0][j]
        S=[{0,1},set(D)-{h[-1]}, {h[0],h[-1],h[-1]^2}][j]
        finish(k,x,h+('stop'+str(j),),n*(4-len(S))*4**(2-j+4))
        for a in D:
            if mode=='raw':
                if a in S:nextstep(k,x,h+(a^k[index],),j+1,n)
            elif a^k[index] in S:nextstep(k,x,h+(a,),j+1,n)
    for k in product(D,repeat=3):
        for x,a in product(D,repeat=2):
            nextstep(k,x,(a^x^k[1] if mode=='raw' else a,),0,1)
    assert out.total()==4**12
    return out
raw=distribution('raw')
assert raw==distribution('factor')
smooth=distribution('smooth')
tv=Fr(sum((raw-smooth).values()),raw.total())
assert 0<tv<=Fr(1,4)
for (k,x,h),num in raw.items():
    assert raw[k,0,h]==num
for (k,x,h),num in smooth.items():
    assert smooth[(k[0],k[1],0),x,h]==num
mass=Counter()
for (k,x,h),n in raw.items():
    if len(h)>1 and h[1]==0:mass[k[0]]+=n
post=[str(Fr(mass[i],mass.total())) for i in D]
assert post==['1/2','1/2','0','0']
result=dict(descriptor=plan['hash'],budget={C:budget(C) for C in 'AB'},
    GF4=dict(atoms=len(raw),denominator=raw.total(),factorEquality=True,smoothingTV=str(tv),
             firstZeroPosterior=post,protectedBodyUniform=True,smoothedOutputUniform=True))
dst=Path('evidence42.json')
if '--record' in sys.argv:
    with dst.open('x',encoding='utf8') as fh:json.dump(result,fh,indent=2)
else:assert json.loads(dst.read_text(encoding='utf8'))==result
print(result['GF4'])
for C,v in result['budget'].items():print(C,v['counts'],v['upper'],v['extra_one_shift_upper'])
print("PASS traversal, bounds and joint mass")
