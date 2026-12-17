"""Export selected verification conditions and run their generated Lean files unchanged."""
from pathlib import Path
import concurrent.futures as pool
import subprocess,sys,tempfile,json,os,re
cli=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]).resolve();out.mkdir(parents=True,exist_ok=True)
os.environ['ELAN_TOOLCHAIN']='leanprover/lean4:v4.36.0'
def probe(f):
 folder=out/f.stem
 folder.mkdir(exist_ok=True)
 with tempfile.TemporaryDirectory(dir=sys.argv[3]) as tmp:
  (Path(tmp)/f.name).write_bytes(f.read_bytes())
  r=subprocess.run([cli,'check',f.name,'--export-lean4',folder],cwd=tmp,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=60)
  (folder/'export.log').write_text(r.stdout.replace(str(folder),'$OUT').replace(tmp,'$TMP'))
  if r.returncode!=0:return [f.name,r.returncode,None,None,None]
  data=json.loads((folder/'lean4_manifest.json').read_text())
  lean=(folder/'TautSpec.lean').read_text()
  l=subprocess.run(['lean','TautSpec.lean'],cwd=folder,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=60)
  (folder/'lean.log').write_text(l.stdout)
  return [f.name,0,len(data['obligations']),len(re.findall(r'^\s*sorry\b',lean,re.M)),l.returncode]
keys='01 02 03 04 17 20 22 25 30 31 37 43 47 48 49 50 51 52 53 54 55 57'.split()
files=sorted(f for f in (out.parent/'cases').glob('*.taut') if f.name[:2] in keys)
with pool.ThreadPoolExecutor(3) as ex:
 data=list(ex.map(probe,files))
rows=['sample\ttaut_rc\tobligations\tsorry_lines\tlean_rc']+['\t'.join(map(str,l)) for l in data]
(out/'summary.tsv').write_text('\n'.join(rows)+'\n')
print('\n'.join(rows))
