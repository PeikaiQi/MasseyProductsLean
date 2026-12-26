#!/usr/bin/env python3
"""Compare fresh signatures and axiom inventories with the review copy."""
from pathlib import Path
import hashlib,json,gzip
D=Path(__file__).resolve().parents[1]
ref=D/'audit'
test=D/'.audit'
load=lambda f:json.loads(f.read_text())
def need(x,msg):
 if not x:raise SystemExit(msg)
a=load(ref/'results.json')
b=load(test/'results.json')
need(a['version']==b['version'],'different Lean version')
need(a['policy']==b['policy'] and a['axioms']==b['axioms'],'different trust inventory')
need(set(a['replay_seconds'])<=set(b['replay_seconds']),'missing replay')
data=gzip.decompress((ref/'elaborated.txt.gz').read_bytes())
need(hashlib.sha256(data).hexdigest()==a['signatures']==b['signatures'],'different signature checksum')
need(data==(test/'elaborated.txt').read_bytes(),'different signatures')
for k in ['definitions.txt','statements.txt']:
 need((ref/k).read_bytes()==(test/k).read_bytes(),'review difference in '+k)
print('Matched',len(a['axioms']),'declarations and the frozen definitions.')
