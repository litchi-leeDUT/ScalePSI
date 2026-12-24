"""Independent conservative error ledger. No concrete DDH or hash advantage included."""
from fractions import Fraction as F
from math import comb
from decimal import Decimal as D, localcontext, ROUND_CEILING
from json import loads
from pathlib import Path

BASE = Path(__file__).resolve().parent
p = loads((BASE/'plan38.json').read_text())
assert (p['logical'],p['groups'],p['blocks'],p['windows']) == (83909,3562,1971,1048)
q, Q, s = 2**128, 2**40, 80
ell = int('ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551',16)
def load():
    n, K = 65536, 1024
    with localcontext() as ctx:
        ctx.prec=60
        ctx.rounding=ROUND_CEILING
        ctx.Emin=-1000000
        # Each integer power is rounded upward, with positive terms.
        a=D(0)
        for i in range(2,K):
            k=64*i+max(0,i-512)+1
            if k>n: break
            assert k<n
            num=4*(i*i//4)
            x=D(n*num)/(K*K*k)
            y=D(n*(K*K-num))/(K*K*(n-k))
            a+=D(comb(K,i))*(x**k)*(y**(n-k))
        assert a < D('2.577e-113')
    # First 300 exact positive terms and a geometric majorant of the remainder.
    term=comb(n,230)*511**(n-230)
    b=0
    for j in range(230,530):
        b+=term
        term,rem=divmod(term*(n-j),(j+1)*511)
        assert rem==0
    b=K*(b+term/(1-F(n-530,531*511)))/512**n
    assert b < F('3.201e-13')
    return F('2.577e-113')+F('3.201e-13')
load_upper=load()
L=F(3*Q+4,q)+F(4*Q+4,2**256)
depth=[10]*11+[9]*2
E=F(0)
for g,nf,nb in ((1,243,1714),(2,12,2)):
    J=1+g*sum(d*comb(2**d,2) for d in depth)
    tail=F(1,q) if g==1 else F(1,q*q)+F(1,2**65)
    E+=(nf+nb)*(L+tail)+nf*F((31*g*32640)**17,2**512)+nb*F(J*J,2**192)
E+=559*F(Q,q)+6*(F(2,q)+F(Q+1,2**256))+8*(1971+1048)*F((Q+2)**2,2**256)
def upper(x,places):
    return -((-x.numerator*10**places)//x.denominator)
old=load_upper+E+F(3,2**65)+F(1,2**4160)+F(22253563+5*Q,q)+8*F(10542179505409**2,2**256)
assert upper(old,32)==32010046080685162214
reg=6*F(51,100)**1024+F(1,ell-1)+F(2*1248*Q,ell)+F(4*3568,2**s)+F(Q,q)+8*F((Q+2)**2,2**256)
# Redundant room for whole-record first hits, degrees and domain-separated RO events.
slack=2**20*F(Q+2**40,q)+32*F((2**48+Q)**2,2**256)
eps_cut=old+slack
eps_close=16*F((Q+2)**2,2**256)
total=reg+2*eps_cut+eps_close
assert total<F('6.403e-13')
for k,v in [('registration',reg),('generation',E),('load_bound',load_upper),
            ('cut',eps_cut),('final_refresh',eps_close),('sum_without_DDH',total),
            ('sum_without_DDH_or_load',total-2*load_upper)]:
    print(f'{k:26s} <= {upper(v,90)} * 10^-90   (~{float(v):.10g})')
