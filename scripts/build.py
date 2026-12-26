#!/usr/bin/env python3
"""Serial, project-relative build. Requires only Python 3.10+ and the pinned Lean tools."""
import argparse, hashlib, json, os, re, subprocess, time, resource
from pathlib import Path
D=Path(__file__).resolve().parents[1]
os.chdir(D)
out=Path('.lake/build/lib/lean')
audit=Path('.audit')
audit.mkdir(exist_ok=True)
def load(f):return json.loads(Path(f).read_text())
def digest(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def save(f,o):Path(f).write_text(json.dumps(o,indent=2)+'\n')
def need(ok,msg):
 if not ok:raise SystemExit(msg)
gt=load('ground.lock.json')
packages=load('lake-manifest.json')['packages']
paths=[out]
for dep in packages:
 path=Path('.lake/packages')/dep['name']
 rev=subprocess.check_output(['git','-C',str(path),'rev-parse','HEAD'],text=True).strip()
 need(rev==dep['rev'],f"Wrong package revision for {path}")
 subprocess.run(['git','-C',str(path),'diff','--quiet','HEAD','--','*.lean'],check=True)
 paths.append(path/'.lake/build/lib/lean')
env={k:os.environ[k] for k in ('HOME','PATH','ELAN_HOME','LANG','LD_LIBRARY_PATH') if k in os.environ}
env.update(LEAN_PATH=os.pathsep.join(map(str,paths)),LEAN_NUM_THREADS='1')
version=subprocess.check_output(['lean','--version'],text=True,env=env).strip()
need('version 4.33.1,' in version,version)
def run(args,log):
 t=time.monotonic()
 f=audit/log
 with f.open('w') as fd:
  result=subprocess.run(args,stdout=fd,stderr=subprocess.STDOUT,env=env)
 if result.returncode:
  print(f.read_text()[-1800:])
  raise SystemExit(f'{log} failed with exit {result.returncode}')
 return round(time.monotonic()-t,3)
def obj(n):return out/(n.replace('.','/')+'.olean')
def source(n):
 if n in gt:return Path('.external/src')/(n.replace('.','/')+'.lean')
 return Path(n+'.lean')
def check_gt(objects=False):
 for n,(h,o) in gt.items():
  need(digest(source(n))==h,'source mismatch '+n)
  if objects:need(digest(obj(n))==o,'external object mismatch '+n)
def order(roots):
 seen=set()
 def dfs(n):
  if n in seen:return
  seen.add(n)
  f=source(n)
  need(f.exists(),'missing module '+n)
  for m in re.findall(r'^(?:public |private )?import\s+([\w.]+)',f.read_text(),re.M):
   if m.split('.')[0] not in ('Mathlib','Lean','Std','Init','Batteries','Aesop','Qq'):
    yield from dfs(m)
  yield n
 for n in roots:yield from dfs(n)
def compile_one(n):
 f=source(n);o=obj(n);o.parent.mkdir(parents=True,exist_ok=True)
 flags=['-j1']
 base='.'
 if n in gt:
  base='.external/src'
  flags+=['--tstack=400000','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-Dpp.unicode.fun=true','-DmaxHeartbeats=8000000','-DsynthInstance.maxHeartbeats=260000']
 elapsed=run(['lean',*flags,'-R',base,'-o',str(o),str(f)],n+'.compile')
 need(o.exists(),n+' produced no object')
 record=[digest(f),digest(o),elapsed]
 print(n,elapsed,flush=True)
 return record
if __name__=='__main__':
 ap=argparse.ArgumentParser()
 ap.add_argument('--cached-external',action='store_true',help='require exact historical external object hashes')
 ap.add_argument('--target',default='Solution')
 ap.add_argument('--resume',action='store_true',help='resume only from matching build records')
 a=ap.parse_args()
 check_gt(a.cached_external)
 meta=audit/'build.json'
 config={'version':version,'manifest':digest('lake-manifest.json'),'external':digest('ground.lock.json'),'cache':a.cached_external,'driver':digest(__file__)}
 info=load(meta) if a.resume and meta.exists() else dict(config=config,modules={})
 need(info['config']==config,'changed build configuration, start without --resume')
 dirty=False
 for name in order([a.target]):
  if a.cached_external and name in gt:continue
  rec=info['modules'].get(name)
  if not dirty and rec and obj(name).exists() and rec[:2]==[digest(source(name)),digest(obj(name))]:continue
  dirty=True
  info['modules'][name]=compile_one(name)
  info['peak_child_rss_kib']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
  save(meta,info)
 print('Built',len(info['modules']),'modules',flush=True)

