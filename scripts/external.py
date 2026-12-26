#!/usr/bin/env python3
"""Recreate the external cache from the locked sources under historical per-file flags."""
from build import *
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from graphlib import TopologicalSorter
ap=argparse.ArgumentParser()
ap.add_argument('--jobs',type=int,default=1)
a=ap.parse_args()
need(a.jobs>=1,'--jobs must be positive')
check_gt()
settings=load('ground.options.json')
need(set(gt)==set(settings),'options do not cover dependency graph')
need(not D.is_relative_to('/tmp'), 'For historical paths keep the checkout outside /tmp')
state=audit/'external.json'
config=[version,digest('ground.options.json'),digest('lake-manifest.json'),digest('ground.lock.json'),digest(__file__),digest('scripts/build.py')]
meta=load(state) if state.exists() else dict(config=config,modules={})
need(meta['config']==config,'use a fresh directory for changed configuration')
done=meta['modules']
for k,v in done.items():
 need(k in gt and obj(k).is_file() and digest(obj(k))==v[0], 'cache changed '+k)
def compile_external(n):
 o=obj(n)
 o.parent.mkdir(parents=True,exist_ok=True)
 t=run(['bwrap','--unshare-net','--ro-bind','/','/','--dev','/dev','--ro-bind',str(D/'.external/src'),'/tmp','--bind',str(D/out),str(D/out),'--','lean',*settings[n].split(),'-R','/tmp','-o',str(o),'/tmp/'+n.replace('.','/')+'.lean'],n+'.external')
 return [digest(o),t]
sort=TopologicalSorter()
for n in gt:
 deps=[d for d in re.findall(r'^(?:public |private )?import\s+([\w.]+)',source(n).read_text(),re.M) if d in gt]
 sort.add(n,*deps)
sort.prepare()
pending={}
ready=[]
with ThreadPoolExecutor(max_workers=a.jobs) as pool:
 while sort.is_active():
  for n in sort.get_ready():
   if n in done:sort.done(n)
   else:ready.append(n)
  while ready and len(pending)<a.jobs:
   n=ready.pop()
   pending[pool.submit(compile_external,n)]=n
  if pending:
   for future in wait(pending,return_when=FIRST_COMPLETED).done:
    n=pending.pop(future)
    done[n]=future.result()
    sort.done(n)
    print(len(done),n,done[n][1],done[n][0]==gt[n][1],flush=True)
    tmp=state.with_suffix('.tmp')
    save(tmp,meta)
    tmp.replace(state)
check_gt(True)
print('All external objects match the historical lock.')
