"""Export and independently replay three selected theorem sets. Run with Python 3.11+,
git and the pinned Lean 4.36.0 toolchain. First argument is the workspace containing
taut/ and keel/. Second argument is a fresh output directory. Uses only git snapshots.
"""
import collections, hashlib, json, os, pathlib, re, subprocess, sys, tempfile
P=pathlib.Path
ROOT=P(sys.argv[1]).resolve()
D=P(sys.argv[2]).resolve()
D.mkdir(parents=True,exist_ok=True)
os.environ['ELAN_TOOLCHAIN']='leanprover/lean4:v4.36.0'
prefix=P(subprocess.check_output(['lean','--print-prefix'],text=True).strip())
os.environ['PATH']=str(prefix/'bin')+os.pathsep+os.environ['PATH']
ts='ae0f917e2d82d00a0ab595228649bd8686f62d55'
ks='efdc985a5d906713a8bfc667e9be71f0b53a7011'
commands=[['leanchecker','--from-export'],['leanchecker-paranoid','--from-export'],['lean4lean','--import'],['nanoda_bin'],['con-leche'],['con-ron']]
cases=[('core','taut',ts,'proofs/lean4','CoreTautSoundness',15),('kernel','taut',ts,'packages/taut-kernel/proofs/lean4','TautKernelMetatheory',104),('keel','keel',ks,'proofs/lean4','KeelMetatheory',582)]
def test(work,key,repo,sha,dirname,mod,n):
 def git(*args):return subprocess.check_output(['git','-C',str(ROOT/repo),*args])
 for fname in git('ls-tree','--name-only',sha+':'+dirname).decode().splitlines():
  if fname.endswith(('.lean','.toml','.json')) or fname=='lean-toolchain':
   (work/fname).write_bytes(git('show',sha+':'+dirname+'/'+fname))
 def read(module):return (work/(module+'.lean')).read_text()
 def theorem_names(module,ns='',pattern=''):
  return [ns+x for x in re.findall(r'^theorem\s+('+pattern+r'[^\s:(]+)',read(module),re.M)]
 if key=='core':roots=re.findall(r'^#print axioms (\S+)',read(mod),re.M)
 if key=='kernel':roots=theorem_names(mod,mod+'.')+theorem_names('TautSpecDefs','main.')
 if key=='keel':roots=theorem_names(mod)+theorem_names('TautSpecDefs','boot.','taut_obl_')+theorem_names('TautSpecDefsA64','boot_a64.','taut_obl_')
 assert len(set(roots))==n,(len(roots),n)
 print(key,n,flush=True)
 with (D/(key+'-build.log')).open('w') as f:
  subprocess.run(['lake','build'],cwd=work,stdout=f,stderr=subprocess.STDOUT,timeout=240,check=True)
 bundle=work/'set.ndjson'
 with bundle.open('wb') as f:
  subprocess.run(['leanexport',mod,'--',*roots],cwd=work,env=dict(os.environ,LEAN_PATH=str(work/'.lake/build/lib/lean')),stdout=f,timeout=240,check=True)
 names={0:''};thms=set();axioms=[];counts=collections.Counter();nrec=0; h=hashlib.sha256()
 with bundle.open('rb') as f:
  for line in f:
   nrec+=1;h.update(line);j=json.loads(line);counts.update(j.keys())
   if 'meta' in j:meta=j['meta']
   if 'in' in j:
    t=j.get('str',j.get('num'));names[j['in']]=(names[t['pre']]+'.'+str(t.get('str',t.get('i')))).lstrip('.')
   if 'axiom' in j:axioms.append(names[j['axiom']['name']])
   if 'thm' in j:thms.add(names[j['thm']['name']])
 assert not set(roots)-thms,sorted(set(roots)-thms)[:6]
 print(key,'bytes',bundle.stat().st_size,'axioms',axioms,flush=True)
 cfg={'use_stdin':False,'export_file_path':str(bundle),'permitted_axioms':['propext','Classical.choice','Quot.sound'],'unpermitted_axiom_hard_error':True,'num_threads':4,'nat_extension':True,'string_extension':True}
 (work/'check.json').write_text(json.dumps(cfg))
 results=[]
 data=dict(revision=sha,project=repo+'/'+dirname,meta=meta,roots=roots,roots_found=n,sha256=h.hexdigest(),bytes=bundle.stat().st_size,records=nrec,tags=counts,axioms=axioms,checks=results)
 for cmd in commands:
  try:
   p=subprocess.run(cmd+['check.json' if cmd[0]=='nanoda_bin' else 'set.ndjson'],cwd=work,capture_output=True,text=True,timeout=180)
   log=p.stdout+p.stderr
   results.append(dict(command=cmd,code=p.returncode,log=log if len(log)<2800 else log[:1200]+'...'+log[-1400:]))
  except (OSError,subprocess.TimeoutExpired) as e:results.append(dict(command=cmd,code=None,log=str(e)))
  print(key,cmd[0],results[-1]['code'],results[-1]['log'][:90],flush=True)
  (D/(key+'.json')).write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
 return all(a['code']==0 for a in results)
if __name__=='__main__':
 ok=True
 for case in cases:
  with tempfile.TemporaryDirectory() as t:ok=test(P(t),*case) and ok
 if not ok:sys.exit(1)
