import subprocess,sys,pathlib,re,json,os,tempfile
p=pathlib.Path
binary=p(sys.argv[1]).resolve()
out=p(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
sources=out.parent/'cases'
items=[]
with tempfile.TemporaryDirectory(dir=sys.argv[3]) as t:
 for f in sorted(sources.glob('*.taut')):
  (p(t)/f.name).write_bytes(f.read_bytes())
  args=['check',f.name,'--warn-redundant-checks']
  r=subprocess.run([binary]+args,cwd=t,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=45)
  log=r.stdout.replace(str(t),'$WORK')
  (out/(f.stem+'.log')).write_text(log)
  summary=[l for l in log.splitlines() if re.search('([EVW][0-9]{4}|^FAIL |^PASS )',l)]
  items.append(dict(file=f.name,args=args,code=r.returncode,summary=summary))
  print(f.stem,r.returncode,' '.join(summary[1:2])[:95],flush=True)
(out/'results.json').write_text(json.dumps(items,ensure_ascii=False,indent=2)+'\n')
