#!/usr/bin/env python3
"""Stage just the locked modules, never extract an archive into the working tree."""
import argparse, hashlib, json, os, tarfile, urllib.request
from pathlib import Path
D=Path(__file__).resolve().parents[1]
rev='40e56bab026552e089d7afcfeff08d2defb9c005'
url='https://codeload.github.com/leanprover-community/riemann-hypothesis/tar.gz/'+rev
ap=argparse.ArgumentParser()
ap.add_argument('--source',type=Path,help='root of an existing upstream source snapshot containing src/')
a=ap.parse_args()
wanted={'src/'+n.replace('.','/')+'.lean':v[0] for n,v in json.loads((D/'ground.lock.json').read_text()).items()}
def accept(name,data):
 if hashlib.sha256(data).hexdigest()!=wanted[name]:raise SystemExit('Source mismatch '+name)
 f=D/'.external'/name
 f.parent.mkdir(parents=True,exist_ok=True)
 if f.exists():
  if f.read_bytes()!=data:raise SystemExit('Refusing to overwrite '+name)
 else:
  with f.open('xb') as out:out.write(data)
 del wanted[name]
total=len(wanted)
if a.source:
 for n in list(wanted):accept(n,(a.source/n).read_bytes())
else:
 with urllib.request.urlopen(url,timeout=180) as src,tarfile.open(fileobj=src,mode='r|gz') as t:
  for m in t:
   n=m.name.partition('/')[2]
   if n in wanted and m.isfile():
    accept(n,t.extractfile(m).read())
    if not wanted:break
if wanted:raise SystemExit('Missing upstream files '+str(list(wanted)[:5]))
print('Verified',total,'source hashes at',rev)
