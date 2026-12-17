"""Run each change in its own temporary copy. The project is never edited."""
from pathlib import Path
import sys,tempfile,subprocess,shutil,difflib
cli=Path(sys.argv[1]).resolve()
kit=Path(sys.argv[2]).resolve()
out=Path(sys.argv[3]).resolve();out.mkdir(exist_ok=True,parents=True)
old=(kit/'diag/source_map.taut').read_text()
orig='''        if id >= 0 {
            self.files.push(SourceFile.new(id, path, content))
        }'''
add='        self.files.push(SourceFile.new(id, path, content))'
assert old.count(orig)==1
simple=old.replace(orig,add)
def spec(src,post):
 key='    pub fn add_file(inout self, path Text, content Text) Int\n        ensures result >= 0'
 assert src.count(key)==1
 return src.replace(key,key+'\n        ensures '+post)
for name,src in [
 ('base',old),('simple',simple),('no_append',simple.replace(add,'')),
 ('id',spec(simple,'result == old(len(self.files))')),
 ('length',spec(simple,'len(self.files) == old(len(self.files)) + 1')),
 ('length_bad',spec(simple.replace(add,''),'len(self.files) == old(len(self.files)) + 1')),
 ('frame',spec(simple,'result + 1 == len(self.files)')),
 ('frame_bad',spec(simple.replace(add,''),'result + 1 == len(self.files)')),
 ('id_written',spec(simple,'result == len(old(self.files))')),
 ('frame_two',spec(simple.replace(add+'\n        id',add+'\n        let second = len(self.files)\n        self.files.push(SourceFile.new(second, path, content))\n        second'),'result + 1 == len(self.files)')),
 ('length_method',spec(simple,'self.files.len() == old(self.files.len()) + 1')),
 ('bounded_length',spec(simple,'len(self.files) == old(len(self.files)) + 1').replace('content Text) Int\n        ensures result >= 0','content Text) Int\n        requires len(self.files) < 1000000\n        ensures result >= 0')),
 ('id_wrong',spec(simple,'result == old(len(self.files)) + 1'))]:
 with tempfile.TemporaryDirectory() as work:
  d=Path(work)
  shutil.copytree(kit/'diag',d/'diag',ignore=shutil.ignore_patterns('.taut','target'))
  shutil.copy2(kit/'taut.toml',d/'taut.toml')
  (d/'diag/source_map.taut').write_text(src)
  (out/(name+'.diff')).write_text(''.join(difflib.unified_diff(old.splitlines(True),src.splitlines(True),'a/diag/source_map.taut','b/diag/source_map.taut')))
  res=subprocess.run([cli,'check','diag','--warn-redundant-checks'],cwd=d,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=40)
  (out/(name+'.log')).write_text(res.stdout.replace(str(d),'$WORK'))
  print(name,res.returncode,' '.join(l for l in res.stdout.splitlines() if 'error[' in l or 'reason' in l or l.startswith('error:'))[:134],flush=True)
