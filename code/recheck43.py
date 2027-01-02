import hashlib,sys,subprocess,os,json
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
if not __debug__: raise RuntimeError('assertions required')
sums=Path('SHA256SUMS')
if sums.is_file():
    for item in sums.read_text(encoding='utf8').splitlines():
        h,n=item.split('  ')
        assert hashlib.sha256(Path(n).read_bytes()).hexdigest()==h,n
print('Starting isolated checks',flush=True)
tasks=['recheck42.py','registration43.py','runwire43.cjs','delivery43.cjs','bound43.py']
report={}
for path in tasks:
    cmd=[sys.executable,'-B',path] if path.endswith('py') else ['node',path]
    raw=subprocess.check_output(cmd).decode('utf8').strip()
    print(path,raw,flush=True)
    report[path]=json.loads(raw) if raw.startswith('{') else raw.splitlines()
file=Path('checks/evidence43.json')
if '--record' in sys.argv:
    file.parent.mkdir(exist_ok=True)
    with file.open('x',encoding='utf8') as f:json.dump(report,f,indent=2)
else:assert json.loads(file.read_text(encoding='utf8'))==report
print('PASS all checks',flush=True)
