#!/usr/bin/env python3
"""Offline integrity and evidence checks. No Lean execution in this step."""
import gzip, hashlib, json, os, re, subprocess, sys
from pathlib import Path
os.chdir(Path(__file__).resolve().parents[1])

def need(ok, msg):
    if not ok:
        raise SystemExit(msg)

def data(name):
    return json.loads(Path(name).read_text())

def digest(blob):
    return hashlib.sha256(blob).hexdigest()

paths = set()
for line in Path('SHA256SUMS').read_text().splitlines():
    expected, name = line.split('  ', 1)
    path = Path(name)
    need(not path.is_absolute() and '..' not in path.parts and '\\' not in name, 'Bad path')
    need(path.resolve().is_relative_to(Path.cwd()) and not path.is_symlink(), 'Bad link')
    need(name not in paths and path.is_file(), 'Missing or repeated file '+name)
    paths.add(name)
    need(path.suffix not in {'.olean','.ir','.zip','.tar','.pem','.key','.pdf','.tex'}, 'Unexpected asset')
    need(not {'.lake','.audit','.external','.env'}.intersection(path.parts), 'Local data in manifest')
    blob = path.read_bytes()
    need(digest(blob)==expected,'Digest mismatch '+name)
    if path.suffix == '.gz':
        blob = gzip.decompress(blob)
    text = blob.decode('utf-8')
    need(not re.search(r'(?:sk-(?:proj-)?[A-Za-z0-9_-]{24,}|gh[pousr]_[A-Za-z0-9]{30,}|-----BEGIN [A-Z ]*PRIVATE KEY-----|/home/[A-Za-z0-9._-]+/|/mnt/[a-z]/|[A-Z]:[\\/]Users[\\/])',text), 'Review '+name)
    if path.suffix == '.lean':
        need(len(path.parts)==1 and not name.startswith(('GroundTheory','Development')), 'Unexpected source '+name)
        need(not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_cmd|implemented_by|extern)\b',text),'Proof review '+name)

if '--tracked' in sys.argv:
    tracked=set(subprocess.check_output(['git','ls-files','-z']).decode().split('\0'))-{''}
    need(tracked==paths|{'SHA256SUMS'},'Manifest differs from Git inventory')
results=data('audit/results.json')
targets=data('verification.json')
permitted={'propext','Quot.sound','Classical.choice'}
names=set(sum(targets['modules'].values(),[]))
need(set(results['axioms'])==names and len(names)==69,'Declaration list changed')
need(set(results['replay_seconds'])==set(targets['modules']),'Missing principal replay')
need(all(set(v)<=permitted for v in results['axioms'].values()),'Unapproved axiom')
need(digest(gzip.decompress(Path('audit/elaborated.txt.gz').read_bytes()))==results['signatures'],'Signature mismatch')
modules=data('audit/build.json')['modules']
replay=data('audit/all-replay.json')
need(set(modules)==set(replay) and len(modules)==134,'Missing module evidence')
need({n+'.lean' for n in modules}=={n for n in paths if n.endswith('.lean')},'Source inventory differs')
origins=data('provenance.json')['project']
for n,(s,h,_) in modules.items():
    f=n+'.lean'
    need(s==digest(Path(f).read_bytes())==origins[f]['source_sha256'] and h==replay[n][0],'Module mismatch '+n)
lock=data('ground.lock.json')
external=data('audit/external.json')['modules']
need(len(lock)==822 and set(lock)==set(external),'External inventory differs')
need(all(lock[k][1]==external[k][0] for k in lock),'External evidence differs')
print('Source and evidence inventory OK. This check does not perform kernel replay.')
