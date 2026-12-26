#!/usr/bin/env python3
"""Optional fingerprint of the exact Mathlib cache used in this run. No downloads."""
from pathlib import Path
import gzip,json,hashlib,sys
D=Path(__file__).resolve().parents[1]
base=D/'.lake/packages'
dest=D/'audit/lake-objects.json.gz'
def checksums():
 files={}
 for dep in json.loads((D/'lake-manifest.json').read_text())['packages']:
  path=base/dep['name']/'.lake/build/lib/lean'
  for f in sorted(path.rglob('*')):
   if f.is_file() and f.name.endswith(('.olean','.olean.private','.olean.server','.ir','.ir.sig')):
    files[f.relative_to(base).as_posix()]=hashlib.sha256(f.read_bytes()).hexdigest()
 return files
def verify():
 locked=json.loads(gzip.decompress(dest.read_bytes()))
 for rel,h in locked.items():
  f=base/rel
  if not f.is_file() or hashlib.sha256(f.read_bytes()).hexdigest()!=h:
   raise SystemExit('Cache differs from review checkout at '+rel)
 print(len(locked),'cache file hashes match')
if __name__=='__main__':verify()
