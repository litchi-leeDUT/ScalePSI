"""Reproduce the manuscript's aggregate byte counts and error budget.
Requires Python 3.10+ and Node.js. The schedule describes an accepted execution.
It is independent of the historical worker measurements. Run without -O.
"""
from pathlib import Path
from math import comb
from fractions import Fraction as F
from decimal import Decimal as D, localcontext, ROUND_CEILING
import csv, json, re, hashlib, subprocess

if not __debug__:
    raise ValueError("Enable assertions")
root = Path(__file__).resolve().parent
source = root / 'frozen/source/lab'
js = """const q = require('./frozen/plan38.cjs').config();
process.stdout.write(JSON.stringify(q.logical.map(
  r => [r.slot,r.sender,r.tag,r.bytes,r.pieces])));"""
records = json.loads(subprocess.check_output(['node','-e',js],cwd=root))
assert len(records) == 83909
cuts = [14285,31501,83824,83830,83839,83855,83891,83909]

# Read the two measured series. Stages and timings must agree with each
# endpoint's record, including the exact digest of each directional stream.
fields=['series','case','parameter','intersection','role','phase','sent_bytes','received_bytes','elapsed_ns','outcome','checked']
workers = []
for name in ['replay08/compare10.json','slab10.json']:
   d=json.loads((source/name).read_text())
   assert d['node']=='v24.8.0'
   hashes={}
   for run in d['runs']:
       a,b=run['sides']
       assert a['role']=='A' and b['role']=='B' and a['transcript']==b['transcript']
       assert len(a['steps'])==len(b['steps'])
       for p,q in zip(a['steps'],b['steps']):
           assert p['phase']==q['phase'] and p['sent']==q['received'] and p['received']==q['sent']
           assert (p['tx'],p['rx'])==(q['rx'],q['tx'])
       if 'plan' in run:
           pair,variant,hits=map(run['plan'].get,['pair','mode','overlap'])
           h=(a['inputHash'],b['inputHash'])
           assert hashes.setdefault(pair,h)==h
           assert run['verdict']['authenticated'] and run['verdict']['correct']
           assert run['verdict']['values']==8 and run['verdict']['tags']==8
           prefix=['eight',str(pair),variant,hits]
           outcome='pass';checked=8
       else:
           side,c=run['id'].split(':')
           prefix=['window',side,c,'']
           checked=run['checked']
           if c=='stop':assert checked==0 and a['refused']==b['refused']=='joint opening'
           else:assert checked==262145 and not a['refused'] and not b['refused']
           outcome='stop' if c=='stop' else 'pass'
       for party in [a,b]:
           for phase in party['steps']:
               workers.append(dict(zip(fields, prefix + [party['role'], phase['phase'], phase['sent'], phase['received'], phase['elapsedNs'], outcome, checked])))

def rows(name):
    if name == 'schedule':
        for slot,role,tag,n,p in records:
            stage = next(j+1 for j,z in enumerate(cuts) if slot < z)
            yield dict(slot=slot,stage=stage,sender=role,type=tag,body_bytes=n,frames=p)
    elif name == 'workers':
        yield from workers
    else:
        with (root / (name+'.csv')).open(encoding='ascii', newline='') as source_file:
            yield from csv.DictReader(source_file)

parts = [[0, 0, 0] for _ in range(8)]
proof = responses = 0
with (root / 'message_sizes.csv').open(encoding='ascii', newline='') as source:
    for row in csv.DictReader(source):
        i, length, count = map(int, (row['stage'], row['body_bytes'], row['records']))
        frames = (length + 2**22 - 1) // 2**22
        assert 1 <= i <= 8 and row['sender'] in ('A','B') and min(count,frames)>0
        group = parts[i-1]
        group[0] += count
        group[1] += count*frames
        group[2] += count*(length+12*frames)
        if i==6 or (i==8 and row['type'] in ('returnPoint','returnCheck.left',
                                               'returnCheck.right','Return.fold','Return.response')):
            proof += count*length
            if row['type'].endswith('.response'):
                responses += count*length
assert parts == [[14285,14285,48781109],[17216,17216,1604777319],
    [52323,52499,2915659220],[6,6,2097352],[9,9,9159916],[16,16,330880],
    [36,36,3188016],[18,18,91816]]
subtotal = lambda rows: tuple(map(sum,zip(*rows)))
assert (proof,responses) == (397328,1632)
assert subtotal(parts[3:]) == (85,85,14867980)
assert subtotal(parts) == (83909,84085,4584085628)
print('Schedule, records, frames and bytes')
for i, r in enumerate(parts,1):
    print(i,*r)
print('online', *subtotal(parts[3:]), 'total', *subtotal(parts))
print('proof body', proof, 'response body',responses)

n, K, q, Q = 65536, 1024, 2**128, 2**40
ell = int('ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551',16)
# Positive products and sums with outward rounding. Integer powers use
# repeated squaring so that only elementary rounded products are required.
def power(x,k):
    v=D(1)
    while k:
        if k & 1:
            v *= x
        x *= x
        k >>= 1
    return v
with localcontext() as ctx:
    ctx.prec=65
    ctx.Emin=-1000000
    ctx.rounding=ROUND_CEILING
    hall=D(0)
    for i in range(2,K):
        k=64*i+max(0,i-512)+1
        if k>n:break
        a=4*(i*i//4)
        assert k<n and k*K*K>n*a
        x=D(n*a)/(K*K*k)
        y=D(n*(K*K-a))/(K*K*(n-k))
        hall += D(comb(K,i))*power(x,k)*power(y,n-k)
    assert hall<D('2.577e-113')
term = comb(n,230)*511**(n-230)
s=0
for j in range(230,530):
    s+=term
    term,rem=divmod(term*(n-j),511*(j+1))
    assert rem==0
tail=K*(s+term/(1-F(n-530,531*511)))/512**n
assert tail<F('3.201e-13')
load=F('2.577e-113')+F('3.201e-13')
reg=(6*F(51,100)**1024+F(1,ell-1)+F(2496*Q,ell)+F(4*3568,2**80)
    +F(Q,q)+32*F((Q+2**24)**2,2**256))
end=64*F((Q+4)**2,2**256)
for party,counts,limit in [('Alice',[(159,68),(8,1)],'7.986e-19'),
                           ('Bob',[(84,1646),(4,1)],'5.276e-19')]:
    win=F(sum(counts[1]),2**65)+32*3584*(F(Q+2,q)+F((Q+2)**2,2**256))
    for g,(f,b) in enumerate(counts,1):
        J=1+g*sum(d*comb(2**d,2) for d in [10]*11+[9,9])
        win+=F(f*(31*g*32640)**17,2**512)+F(b*J*J,2**192)+F(f+b,q**g)
    proj=F(1,2**65) if party=='Alice' else F(1,2*q)+F(1,q**65)
    cut=(load+win+F(2,2**65)+proj+F(2**20*(16*Q+2**42),q)
        +64*F((Q+2**48)**2,2**256))
    total=reg+2*cut+end
    assert total-2*load < F(limit) and total < F('6.403e-13')
    print(party,'excluding DDH',format(float(total),'.10e'),
          'also excluding both load terms',format(float(total-2*load),'.10e'))


from collections import Counter, defaultdict
from statistics import median
def bucket(r):
    return (int(r['stage']), r['sender'], r['type'], int(r['body_bytes']))

observed = Counter()
sent = {role:[0]*8 for role in 'AB'}
last = None
runs = prev = 0
for idx,r in enumerate(rows('schedule')):
    assert int(r['slot']) == idx
    stage, role, _, length = key = bucket(r)
    assert prev <= stage <= 8 and stage >= 1 and length > 0
    prev = stage
    frames = (length+2**22-1)//2**22
    assert int(r['frames']) == frames
    observed[key] += 1
    sent[role][stage-1] += length+12*frames
    if stage >= 4 and role != last:
        last = role
        runs += 1
expected = Counter()
for r in rows('message_sizes'):
    expected[bucket(r)] += int(r['records'])
assert observed == expected and sum(observed.values()) == 83909
assert sent['A'] == [24308183,690737686,2533126204,1048676,3310748,165824,1594008,83320]
assert sent['B'] == [24472926,914039633,382533016,1048676,5849168,165056,1594008,8496]
assert runs == 70
print('A and B bytes',*[sum(sent[x]) for x in 'AB'],'online runs',runs)

blocks = list(rows('windows42'))
layout = json.loads((root/'layout42.json').read_text('utf8'))
assert len(blocks) == layout['blocks'] == 1971
assert {int(b['window']) for b in blocks} == set(range(1048))
assert layout['windows'] == 1048
assert sum(int(b['innerCount'])+128 for b in blocks) == 538408
print('windows',layout['windows'],'blocks',len(blocks))

units = defaultdict(dict)
for r in rows('workers'):
    run = units[r['series'],r['case'],r['parameter']]
    k = r['role'],r['phase']
    assert k not in run
    run[k] = r
assert len(units) == 20
elapsed = {}
checked = 0
by_mode = {'dense':(10041937,109445,3871,10155529),
           'slab10':(737811,139319,3871,881277),
           'slab13':(755325,139319,3871,898791)}
for (series,case,mode),run in sorted(units.items()):
    small = series == 'eight'
    assert series in ('eight','window')
    phases = ['setup','correlation']+(['preprocess','online'] if small else [])
    assert set(run) == {(role,p) for role in 'AB' for p in phases}
    released = 0 if mode=='stop' else 8 if small else 262145
    for (role,phase),r in run.items():
        other = run['B' if role == 'A' else 'A',phase]
        assert int(r['sent_bytes']) == int(other['received_bytes'])
        assert int(r['elapsed_ns']) >= 0
        assert r['outcome'] == ('stop' if not released else 'pass')
        assert int(r['checked']) == released
        if small:
            assert int(r['intersection']) == [3,0,3,8,3][int(case)-1]
    nbytes = tuple(sum(int(run[x,p]['sent_bytes']) for x in 'AB') for p in phases)
    assert nbytes[0] == 276
    t = max(sum(int(run[x,p]['elapsed_ns']) for p in phases) for x in 'AB')
    elapsed[case,mode] = t
    if small:
        assert nbytes[1:]+(sum(nbytes),) == by_mode[mode]
    else:
        checked += released
        assert sum(nbytes) == {'50000':4155415,'262144':4007007,'stop':74789}[mode]
        if released:
            assert round(t/1e9,3) == {('A','50000'):23.127,('A','262144'):21.738,
                  ('B','50000'):22.288,('B','262144'):21.403}[case,mode]
assert checked == 1048580
for mode,ms,slowdown in [('dense',2034.1,1.0),('slab10',14650.2,7.202),('slab13',5623.6,2.762)]:
    time = median(elapsed[i,mode] for i in '12345')/1e6
    ratio = median(elapsed[i,mode]/elapsed[i,'dense'] for i in '12345')
    assert (round(time,1),round(ratio,3)) == (ms,slowdown)
    print(mode,by_mode[mode][-1],'bytes',round(time,1),'ms',round(ratio,3),'x')
# Compare the published list with the original source hashes and requested
# declarations. A fresh Lean build is a separate command in ../lean.
audit = json.loads((root/'checks/result.json').read_text('utf8'))
lean = root.parent/'lean'
assert len(audit['modules']) == 83 and len(audit['audit']) == 41
for mod,(digest,_) in audit['modules'].items():
    f = lean/(mod+'.lean')
    if not f.is_file():
        f = lean/'base'/f.name
    assert hashlib.sha256(f.read_bytes()).hexdigest() == digest,mod
targets = re.findall(r'(?m)^#print axioms ([\w.]+)',(lean/'Proof43.lean').read_text('utf8'))
assert targets == audit['audit']
print('Lean sources',len(audit['modules']),'modules',len(targets),'audit targets')
print('PASS')
