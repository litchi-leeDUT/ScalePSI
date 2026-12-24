"""Use with Lean 4.19.0 and matching Mathlib. Default is always an empty build."""
import os, re, shutil, hashlib, subprocess, json, secrets, argparse
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
here=Path(__file__).resolve().parent
os.chdir(here)
p=argparse.ArgumentParser()
p.add_argument('--jobs',type=int,default=3)
p.add_argument('--name',default='build_'+secrets.token_hex(4))
p.add_argument('--foundation',action='store_true')
p.add_argument('--continue-from-local',action='store_true')
opt=p.parse_args()
if not re.fullmatch(r'build_[A-Za-z0-9]+',opt.name):raise ValueError(opt.name)
dest=here/opt.name
dest.mkdir(exist_ok=opt.continue_from_local)
deps={}
data={}
def visit(m):
    if m in deps:return
    name=m+'.lean'
    f=here/name
    if not f.is_file():f=here/'base'/name
    source=f.read_text(encoding='utf8')
    if re.search(r'(?m)^\s*(?:axiom|unsafe def)\s|\b(?:sorry|admit)\b',source):raise ValueError(name)
    deps[m]=[w for w in re.findall(r'(?m)^import ([\w.]+)',source) if not w.startswith('Mathlib')]
    data[m]=f
    for a in deps[m]:visit(a)
if opt.foundation:
    for a in ['Session41','Cascade43','Table43','Aux42','Join41','Freeze41','Fresh41']:visit(a)
else:visit('Proof43')
cc=os.environ.get('LEAN41','lean')
env={**os.environ,'LEAN_PATH':str(dest)+os.pathsep+os.environ.get('LEAN_PATH','')}
version=subprocess.check_output([cc,'--version'],env=env).decode().strip()
print(version,flush=True)
if '4.19.0' not in version: raise RuntimeError('expected Lean 4.19.0')
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
done=set()
sig={}
if opt.continue_from_local:
    prior=json.loads((dest/'result.json').read_text(encoding='utf8'))
    if prior['compiler']!=version:raise RuntimeError('different compiler')
    for m,s in prior['modules'].items():
        if m not in data:continue
        if [sha(data[m]),sha(dest/(m+'.olean'))]!=s or sha(dest/(m+'.lean'))!=s[0]:
            raise RuntimeError('changed dependency '+m)
        done.add(m);sig[m]=s
def build(m):
    src=data[m]
    shutil.copyfile(src,dest/(m+'.lean'))
    flags=['-DwarningAsError=true'] if m.endswith('43') else []
    proc=subprocess.run([cc,'-j','2',*flags,'-o',m+'.olean',m+'.lean'],env=env,cwd=dest,
                         stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (dest/(m+'.log')).write_bytes(proc.stdout)
    if proc.returncode or b'sorryAx' in proc.stdout:raise RuntimeError(m+': '+proc.stdout.decode('utf8','replace')[-1500:])
    sig[m]=[sha(src),sha(dest/(m+'.olean'))]
    return m
with ThreadPoolExecutor(opt.jobs) as pool:
    todo={}
    while len(done)<len(deps):
        for m,preds in deps.items():
            if m not in done and m not in todo.values() and all(a in done for a in preds):
                todo[pool.submit(build,m)]=m
        if not todo:raise RuntimeError('cyclic dependency')
        for t in wait(todo,return_when=FIRST_COMPLETED).done:
            m=t.result()
            done.add(m);todo.pop(t)
            print('PASS',len(done),'/',len(deps),m,flush=True)
audited=[]
if not opt.foundation:
    expected=re.findall(r'(?m)^#print axioms ([\w.]+)',data['Proof43'].read_text('utf8'))
    for line in (dest/'Proof43.log').read_text('utf8').splitlines():
        match=re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)",line)
        if not match or (match[2] and set(match[2].split(', '))-{'propext','Classical.choice','Quot.sound'}):
            raise RuntimeError(line)
        audited.append(match[1])
    fresh=[a for k,f in data.items() if k.endswith('43') for a in re.findall(r'(?m)^(?:theorem|lemma) (\w+)',f.read_text('utf8'))]
    if expected!=audited or len(set(expected))!=len(expected) or not fresh or set(fresh)-{s.split('.')[-1] for s in audited}:raise RuntimeError('incomplete audit')
    print('Checked',len(audited),'axiom lists,',len(fresh),'new lemmas')
(dest/'result.json').write_text(json.dumps(dict(compiler=version,modules=sig,audit=audited),sort_keys=True,indent=2),encoding='utf8')
print('PASS',len(done),'units',dest.name)
