#!/usr/bin/env python3
"""Replay principal modules and compare transitive axiom inventories from two Lean processes."""
from build import *
ap=argparse.ArgumentParser()
ap.add_argument('--all',action='store_true',help='also replay every supporting project module')
args=ap.parse_args()
spec=load('verification.json')
permitted={'propext','Classical.choice','Quot.sound'}
need(set(spec['allowed_axioms'])==permitted,'wrong trust policy')
targets=spec['modules']
ns=[n for names in targets.values() for n in names]
need(len(set(ns))==len(ns),'duplicate names')
info=load(audit/'build.json')
need(info['config']==dict(version=version,manifest=digest('lake-manifest.json'),external=digest('ground.lock.json'),
 cache=info['config']['cache'],driver=digest('scripts/build.py')),'build configuration mismatch')
check_gt(info['config']['cache'])
project=[]
for m in order(['Solution']):
 if m in gt and info['config']['cache']:continue
 need(info['modules'][m][:2]==[digest(source(m)),digest(obj(m))],'stale build '+m)
 if m not in gt:
  project.append(m)
  need(not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|run_cmd|implemented_by|extern)\b',source(m).read_text()),'Review source '+m)
need(set(project)=={f.stem for f in D.glob('*.lean')},'incomplete project graph')
need(set(targets)<=set(project),'unbuilt audit target')
def batch(tag,s):
 f=audit/(tag+'.lean')
 f.write_text(s)
 run(['lean','-j1',str(f)],tag+'.txt')
 return (audit/(tag+'.txt')).read_text()
simple=batch('statements','import Solution\n'+''.join(
 '#check @'+n+'\n#print axioms '+n+'\n' for n in ns))
full=batch('elaborated','import Solution\nset_option pp.all true\nset_option pp.deepTerms true\nset_option pp.proofs true\nset_option pp.maxSteps 10000000\n'+''.join('#check @'+n+'\n' for n in ns))
defs=batch('definitions','import Solution\n'+''.join('#print '+n+'\n' for n in spec['definitions']))
reader=batch('reader','import Lean\nopen Lean Elab Command\nrun_cmd\n'+
 '  let env ← importModules #[{module := "Solution".toName}] {} (loadExts := false)\n'+
 '  for s in '+json.dumps(ns)+' do\n'+
 '    let n := s.toName\n    unless env.contains n do throwError "missing declaration"\n'+
 '    let ax ← withEnv env (collectAxioms n)\n    logInfo (toJson (s, ax.map Name.toString)).compress\n')
records={k:sorted(v) for k,v in map(json.loads,reader.splitlines())}
need(set(records)==set(ns),'missing reader outputs')
for n in ns:
 match=re.search("'"+re.escape(n)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",simple)
 need(match is not None,'missing axiom report '+n)
 ax=sorted((match[1] or '').replace(',',' ').split())
 need(records[n]==ax and set(ax)<=permitted,'axiom mismatch '+n)
 need(re.search('^@?'+re.escape(n)+r'(?:\.|\s)',full,re.M),'missing signature '+n)
need('⋯' not in full and 'sorryAx' not in full,'truncated or invalid signature')
print('Cross-checked',len(ns),'declarations',flush=True)
replay={}
for m in project if args.all else targets:
 seconds=run(['leanchecker','-v',m],m+'.replay')
 need('replaying '+m in (audit/(m+'.replay')).read_text().splitlines(),'missing replay '+m)
 replay[m]=seconds
 print(m,seconds,flush=True)
save(audit/'results.json',dict(version=version,policy=sorted(permitted),modules=len(project),
 signatures=digest(audit/'elaborated.txt'),axioms=records,replay_seconds=replay))
print('Verified',len(replay),'modules from imports.')
