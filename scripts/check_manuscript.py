#!/usr/bin/env python3
"""Optional author check. The manuscript is never acquired by the build."""
from pathlib import Path
import hashlib,json,re,sys
src=Path(sys.argv[1]).read_bytes()
def digest(s):return hashlib.sha256(s).hexdigest()
record=json.loads((Path(__file__).resolve().parents[1]/'manuscript.json').read_text())
if digest(src)!=record['sha256']:raise SystemExit('Manuscript checksum changed')
s=re.sub(r'(?m)(?<!\\)%.*','',src.decode())
statements={}
for m in re.finditer(r'\\begin\{(introremark|definition|introtheorem|lemma|theorem|corollary|proposition|remark|property|[a-z]*thm)\}([\s\S]*?)\\end\{\1\}',s):
 a,b=(s.count('\n',0,j)+1 for j in m.span())
 statements[str(a)]=digest(m.group().encode())
if statements!=record['statements']:raise SystemExit('Statement hashes differ')
print('Verified manuscript and',len(statements),'environment hashes')
