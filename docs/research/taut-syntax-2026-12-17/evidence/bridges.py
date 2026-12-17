"""Derive tiny Lean experiments from selected generated definitions, preserving the original exports."""
from pathlib import Path
import sys,os,subprocess
root=Path(sys.argv[1]);out=root/'contrasts';out.mkdir(exist_ok=True)
os.environ['ELAN_TOOLCHAIN']='leanprover/lean4:v4.36.0'
def check(k,body):
 src=next((root/'lean').glob(k+'_*/TautSpec.lean')).read_text()
 name=next(l.split()[1] for l in src.splitlines() if l.startswith('namespace '))
 if body.startswith('  '):
  assert src.count('  sorry')==1
  src=src.replace('  sorry',body)
  thm=next(l.split()[1] for l in src.splitlines() if l.startswith('theorem taut_obl_'))
  src+='\n#print axioms '+name+'.'+thm+'\n'
 else:
  src=src.split('-- Taut Obligation:')[0]+body+'\nend '+name+'\n'
 assert 'sorry' not in src
 f=out/('Check'+k+'.lean')
 f.write_text('-- Separate diagnostic experiment. The raw export is kept in ../lean/.\n'+src)
 p=subprocess.run(['lean',f.name],cwd=out,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
 f.with_suffix('.log').write_text(p.stdout); print(k,p.returncode,p.stdout[:185]);assert p.returncode==0 and "sorryAx" not in p.stdout
check('51','  simp [in_range] at h_req_0\n  dsimp [twice]\n  omega')
check('49','  simp [is_slot, LIMIT]\n  rfl')
check('50','  cases x <;> rfl')
check('57',"""
-- The exported statement gave no postcondition on f.
theorem no_callback_law :
    ¬ (∀ (x : Int) (f : Int → Int), (x ≥ 0 ∧ x ≤ 1000) → apply_checked x f ≥ 0) := by
  intro h
  have bad := h 0 (fun _ => -1) (by decide)
  exact (by decide : ¬ ((-1 : Int) ≥ 0)) bad

theorem with_callback_law (x : Int) (f : Int → Int)
    (hx : x ≥ 0 ∧ x ≤ 1000)
    (hf : ∀ y, y ≥ 0 ∧ y ≤ 1000 → f y ≥ 0) :
    apply_checked x f ≥ 0 := hf x hx
#print axioms no_callback_law
#print axioms with_callback_law
""")
check('25',"""
-- Corresponds to the open inc goal, with unit output instantiated.
theorem no_transition :
    ¬ (∀ c c_old : Counter, (c.n ≥ 0 ∧ c.n < 100) → c.n = c_old.n + 1) := by
  intro h
  have bad := h ⟨0, 0⟩ ⟨0, 0⟩ (by decide)
  exact (by decide : ¬ ((0 : Int) = 0 + 1)) bad

-- Hand model for comparison only. This does not verify the source-to-model translation.
def step (s : Counter) : Counter × Unit := ({s with n := s.n + 1}, ())
theorem with_transition (s : Counter) (_h : s.n ≥ 0 ∧ s.n < 100) :
    (step s).1.n = s.n + 1 ∧ (step s).1.id = s.id := ⟨rfl,rfl⟩
#print axioms no_transition
#print axioms with_transition
""")
