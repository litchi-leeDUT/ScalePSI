"""Exact rational ledger except for the inherited directed-rounding Hall bound."""
from pathlib import Path
from fractions import Fraction as F
from contextlib import redirect_stdout
from io import StringIO
import os,runpy,json
os.chdir(Path(__file__).resolve().parent)
with redirect_stdout(StringIO()):
    b=runpy.run_path('frozen/bound38.py')
load=b['load_upper']
ell,q,Q=b['ell'],b['q'],b['Q']
def upper(x):
    return str((x.numerator*10**40+x.denominator-1)//x.denominator)+'e-40'
# Use the looser whole-session envelope rather than claiming disjoint events.
reg=(6*F(51,100)**1024+F(1,ell-1)+F(2*1248*Q,ell)+F(4*3568,2**80)
     +F(Q,q)+32*F((Q+2**24)**2,2**256))
w=json.loads(Path('evidence42.json').read_text())['budget']
# Grouping each ordinary field check by slot, including later query attempts.
arith=2**20*F(16*Q+2**42,q)
ro=64*F((Q+2**48)**2,2**256)
close=64*F((Q+4)**2,2**256)
costs={}
for party in 'AB':
    window=F(w[party]['total'])
    projection=F(1,2**65) if party=='A' else F(1,2*q)+F(1,q**65)
    # The epsilon cut uses one fee per conditional replacement on accepted mass.
    eps=load+window+F(2,2**65)+projection+arith+ro
    total=reg+2*eps+close
    assert total<F('6.403e-13')
    costs[party]={k:upper(v) for k,v in dict(registration=reg,load=load,windows=window,
      ordinary=arith,hash=ro,auxiliary=F(2,2**65),main=projection,one_cut=eps,
      final_refresh=close,total_excluding_DDH=total,excluding_DDH_and_load=total-2*load).items()}
print(json.dumps(costs,indent=2))
