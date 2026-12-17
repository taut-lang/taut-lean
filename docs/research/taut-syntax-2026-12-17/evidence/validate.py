from pathlib import Path
import json,re,sys
d=Path(sys.argv[1])
ref=Path(__file__).resolve().parent
for k in ('files.txt','summary.csv','ast.tsv','lean/summary.tsv'):
 assert (d/k).read_bytes()==(ref/k).read_bytes(),k
assert not (d/'parse-errors.log').read_text()
tests=(d/'tests.log').read_text()
assert sum(map(int,re.findall(r'test result: ok\. (\d+) passed',tests)))==86
ls=json.loads((d/'logs/results.json').read_text())
assert len(ls)==66 and {int(x['file'][:2]) for x in ls if x['code']}=={5,6,7,9,12,14,18,21,23,24,26,28,29,32,33,38,39,40,46,58,66}
checks=(d/'mir.tsv').read_text().splitlines()
assert len(checks)==17
for line in checks:
 expected=14 if line.startswith('bad_expected') else (1 if line.startswith('inc_at') else 0)
 assert line.endswith('0 main() => '+str(expected)),line
assert [x.split()[:2] for x in (d/'kit.tsv').read_text().splitlines()]==[x.split()[:2] for x in (ref/'kit.tsv').read_text().splitlines()]
for k in [25,49,50,51,57]:
 s=(d/'contrasts'/f'Check{k}.log').read_text()
 assert 'axioms' in s and 'sorryAx' not in s and 'error:' not in s
print('PASS: census, 86 existing tests, 66 CLI probes, 17 MIR runs, 13 diag variants, 22 exports and 5 Lean controls')
