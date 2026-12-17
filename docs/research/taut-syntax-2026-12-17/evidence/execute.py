from pathlib import Path
import subprocess,sys,tempfile
cli=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();out.mkdir(exist_ok=True,parents=True)
cases=out.parent/'cases'
inputs=[-1,0,1,15,16,17]
for k in ['08','10','36','61','62','63','64','65']:
 f=next(cases.glob(k+'_*.taut'))
 src=f.read_text()+'\npub fn main() Int {\n'
 for j,i in enumerate(inputs):
  expected=i*2 if 0<=i<16 else -1
  src+=f'    if parse({i}) != {expected} {{ return {11+j} }}\n'
 src+='    0\n}\n'
 for ctrl in ['good','bad_expected']:
  name=ctrl+'_'+f.name
  body=src if ctrl=='good' else src.replace('parse(15) != 30','parse(15) != 29')
  (out/name).write_text(body)
  with tempfile.TemporaryDirectory(dir=sys.argv[3]) as tmp:
   (Path(tmp)/name).write_text(body)
   res=subprocess.run([cli,'run','--backend','mir',name],cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=40,text=True)
   (out/(name+'.log')).write_text(res.stdout.replace(tmp,'$WORK'))
   print(name,res.returncode,res.stdout.splitlines()[-1:][0][:106] if res.stdout else '-',flush=True)
f=cases/'24_implicit.taut'
body=f.read_text().split('pub fn call_inc')[0]+'''pub fn main() Int {
    var c = Counter { n = 0, id = 0 }
    inc(c)
    c.n
}
'''
name='inc_at_zero.taut'
(out/name).write_text(body)
with tempfile.TemporaryDirectory(dir=sys.argv[3]) as tmp:
 (Path(tmp)/name).write_text(body)
 res=subprocess.run([cli,'run','--backend','mir',name],cwd=tmp,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=40,text=True)
 (out/(name+'.log')).write_text(res.stdout.replace(tmp,'$WORK'))
 print(name,res.returncode,res.stdout.splitlines()[-1:][0][:106] if res.stdout else '-',flush=True)
