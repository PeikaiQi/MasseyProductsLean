#!/usr/bin/env python3
"""Supplementary per-module replay of all project modules after a successful build."""
from build import *
ap=argparse.ArgumentParser()
ap.add_argument('--follow',action='store_true',help='wait up to 40 minutes per module if the build is still running')
a=ap.parse_args()
outcome={}
check_gt()
for n in order(['Solution']):
 if n in gt:continue
 until=time.monotonic()+2400
 while True:
  try:rec=load(audit/'build.json')['modules'].get(n)
  except (FileNotFoundError,json.JSONDecodeError):rec=None
  if rec:break
  need(a.follow and time.monotonic()<until,'missing build record '+n)
  time.sleep(4)
 need(digest(obj(n))==rec[1],'unrecorded object '+n)
 log=n+'.all-replay'
 t=run(['leanchecker','-v',n],log)
 need('replaying '+n in (audit/log).read_text().splitlines(),'missing replay '+n)
 outcome[n]=[rec[1],t]
 print(len(outcome),n,t,flush=True)
 save(audit/'all-replay.json',outcome)
for n,(h,t) in outcome.items():need(digest(obj(n))==h,'changed object '+n)
print('Replayed',len(outcome),'from imports.')
