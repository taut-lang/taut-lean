/-!
# Taut-Lean Kernel, Certified Solver & Proof-Coverage Ratchet Algebra
(`proofs/lean4/KernelAndSolverAlgebra.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, strictly standard axioms)
formal soundness & algebraic invariant theorems deepening `taut-lean`'s TCB proof coverage:

1. **Universe Level Lattice & Normalization Algebra** (`formal_base/level.taut`)
2. **De Bruijn Shift, Instantiate & Abstract Roundtrip Algebra** (`lean_kernel/expr_ops.taut`)
3. **Inductive Strict Positivity, Export 3.2.0 Flags, Iota-Reduction & NatOffset Cancellation**
   (`lean_kernel/{inductive,inductive_rec,whnf_reduce,def_eq_nat}.taut`)
4. **CDCL Watch-Literal, Resolution, RUP/LRAT Chain & `INT64_MIN` Guard Soundness**
   (`formal_core/{sat,proof_cert}.taut`)
5. **EUF Union-Find, Bounded Cycle-Safe Path Compression & Proof-Forest Soundness**
   (`formal_core/{egraph,bv_opt}.taut`)
6. **Farkas LIA Scaling, Strict/Equality Encoding & Integer Cut Soundness**
   (`formal_core/{proof_cert,lia_terms}.taut`)
7. **Bounded Open-Addressing Probe Termination, Epoch Cache & Append-Only Arena Invariants**
   (`formal_base/{name,level}.taut`, `lean_kernel/{expr,kcache,axioms,expr_ops}.taut`)
8. **Fail-Closed Path/Span Hygiene & `A-12` Monotonic Proof-Coverage Ratchet Soundness**
   (`lean_pkg/verifier.taut`, `lean_exec/exec.taut`, `formal_base/ndjson.taut`,
    `tools/check_proof_coverage/main.taut`)
-/

namespace KernelAndSolverAlgebra

-- =========================================================================
-- 1. Universe Level Lattice & Normalization Algebra (`formal_base/level.taut`)
-- =========================================================================

inductive ULvl where
  | zero
  | succ (u : ULvl)
  | max (u v : ULvl)
  | imax (u v : ULvl)
  | param (p : Nat)
  deriving DecidableEq

def ULvl.eval (ρ : Nat → Nat) : ULvl → Nat
  | .zero => 0
  | .succ u => u.eval ρ + 1
  | .max u v => Max.max (u.eval ρ) (v.eval ρ)
  | .imax u v => if v.eval ρ = 0 then 0 else Max.max (u.eval ρ) (v.eval ρ)
  | .param p => ρ p

def ULvl.subst (u : ULvl) (p : Nat) (r : ULvl) : ULvl :=
  match u with
  | .zero => .zero
  | .succ a => .succ (a.subst p r)
  | .max a b => .max (a.subst p r) (b.subst p r)
  | .imax a b => .imax (a.subst p r) (b.subst p r)
  | .param q => if q == p then r else .param q

def ULvl.hasParam (p : Nat) : ULvl → Bool
  | .zero => false
  | .succ u => u.hasParam p
  | .max u v => u.hasParam p || v.hasParam p
  | .imax u v => u.hasParam p || v.hasParam p
  | .param q => q == p

def ULvl.semLe (u v : ULvl) : Prop := ∀ ρ, u.eval ρ ≤ v.eval ρ
def ULvl.semEq (u v : ULvl) : Prop := ∀ ρ, u.eval ρ = v.eval ρ

theorem thm_ulvl_max_comm (u v : ULvl) : ULvl.semEq (.max u v) (.max v u) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_assoc (a b c : ULvl) :
    ULvl.semEq (.max (.max a b) c) (.max a (.max b c)) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_idem (u : ULvl) : ULvl.semEq (.max u u) u := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_zero_left (u : ULvl) : ULvl.semEq (.max .zero u) u := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_zero_right (u : ULvl) : ULvl.semEq (.max u .zero) u := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_succ_max_dist (u v : ULvl) :
    ULvl.semEq (.succ (.max u v)) (.max (.succ u) (.succ v)) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_absorb_right (u v : ULvl) :
    ULvl.semEq (.max u (.max u v)) (.max u v) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_absorb_left (u v : ULvl) :
    ULvl.semEq (.max (.max u v) v) (.max u v) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_succ_self (u : ULvl) :
    ULvl.semEq (.max (.succ u) u) (.succ u) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_self_succ (u : ULvl) :
    ULvl.semEq (.max u (.succ u)) (.succ u) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_imax_zero_right (u : ULvl) : ULvl.semEq (.imax u .zero) .zero := by
  intro ρ; simp [ULvl.eval]

theorem thm_ulvl_imax_zero_left (u : ULvl) : ULvl.semEq (.imax .zero u) u := by
  intro ρ; simp only [ULvl.eval]; split <;> omega

theorem thm_ulvl_imax_one_left (u : ULvl) : ULvl.semEq (.imax (.succ .zero) u) u := by
  intro ρ; simp only [ULvl.eval]; split <;> omega

theorem thm_ulvl_imax_succ_right (u v : ULvl) :
    ULvl.semEq (.imax u (.succ v)) (.max u (.succ v)) := by
  intro ρ; simp [ULvl.eval]

theorem thm_ulvl_imax_idem (u : ULvl) : ULvl.semEq (.imax u u) u := by
  intro ρ; simp only [ULvl.eval]; split <;> omega

theorem thm_ulvl_imax_left_absorb (a b : ULvl) :
    ULvl.semEq (.imax (.imax a b) b) (.imax a b) := by
  intro ρ; simp only [ULvl.eval]; by_cases hb : b.eval ρ = 0 <;> simp [hb] <;> omega

theorem thm_ulvl_imax_le_max (u v : ULvl) : ULvl.semLe (.imax u v) (.max u v) := by
  intro ρ; simp only [ULvl.eval]; split <;> omega

theorem thm_ulvl_imax_eq_zero_iff (u v : ULvl) (ρ : Nat → Nat) :
    (ULvl.imax u v).eval ρ = 0 ↔ v.eval ρ = 0 := by
  simp only [ULvl.eval]
  by_cases hv : v.eval ρ = 0
  · simp [hv]
  · simp [hv]

theorem thm_ulvl_imax_succ_pos (u v : ULvl) (ρ : Nat → Nat) :
    (ULvl.imax u (.succ v)).eval ρ ≥ 1 := by
  simp only [ULvl.eval]
  by_cases h : v.eval ρ + 1 = 0
  · omega
  · simp only [h, ↓reduceIte]; omega

theorem thm_ulvl_le_refl (u : ULvl) : ULvl.semLe u u := by
  intro ρ; exact Nat.le_refl _

theorem thm_ulvl_le_trans (a b c : ULvl) (h1 : ULvl.semLe a b) (h2 : ULvl.semLe b c) :
    ULvl.semLe a c := by
  intro ρ; exact Nat.le_trans (h1 ρ) (h2 ρ)

theorem thm_ulvl_le_antisymm (a b : ULvl) (h1 : ULvl.semLe a b) (h2 : ULvl.semLe b a) :
    ULvl.semEq a b := by
  intro ρ; exact Nat.le_antisymm (h1 ρ) (h2 ρ)

theorem thm_ulvl_zero_le (u : ULvl) : ULvl.semLe .zero u := by
  intro ρ; simp [ULvl.eval]

theorem thm_ulvl_le_succ (u : ULvl) : ULvl.semLe u (.succ u) := by
  intro ρ; simp [ULvl.eval]

theorem thm_ulvl_succ_mono (u v : ULvl) (h : ULvl.semLe u v) :
    ULvl.semLe (.succ u) (.succ v) := by
  intro ρ; have := h ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_le_left (u v : ULvl) : ULvl.semLe u (.max u v) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_le_right (u v : ULvl) : ULvl.semLe v (.max u v) := by
  intro ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_lub (a b c : ULvl) (ha : ULvl.semLe a c) (hb : ULvl.semLe b c) :
    ULvl.semLe (.max a b) c := by
  intro ρ; have h1 := ha ρ; have h2 := hb ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_max_mono (a1 a2 b1 b2 : ULvl)
    (ha : ULvl.semLe a1 a2) (hb : ULvl.semLe b1 b2) :
    ULvl.semLe (.max a1 b1) (.max a2 b2) := by
  intro ρ; have h1 := ha ρ; have h2 := hb ρ; simp only [ULvl.eval]; omega

theorem thm_ulvl_imax_mono_left (a1 a2 b : ULvl) (ha : ULvl.semLe a1 a2) :
    ULvl.semLe (.imax a1 b) (.imax a2 b) := by
  intro ρ; have h1 := ha ρ; simp only [ULvl.eval]; split <;> omega

theorem thm_ulvl_imax_mono_right (a b1 b2 : ULvl) (hb : ULvl.semLe b1 b2) :
    ULvl.semLe (.imax a b1) (.imax a b2) := by
  intro ρ
  have h1 := hb ρ
  simp only [ULvl.eval]
  by_cases h2 : b2.eval ρ = 0
  · have h1z : b1.eval ρ = 0 := by omega
    simp [h1z, h2]
  · by_cases h1z : b1.eval ρ = 0
    · simp [h1z, h2]
    · simp [h1z, h2]; omega

theorem thm_ulvl_subst_id (u : ULvl) (p : Nat) : u.subst p (.param p) = u := by
  induction u with
  | zero => rfl
  | succ a ih => simp [ULvl.subst, ih]
  | max a b iha ihb => simp [ULvl.subst, iha, ihb]
  | imax a b iha ihb => simp [ULvl.subst, iha, ihb]
  | param q =>
    unfold ULvl.subst
    cases h : (q == p)
    · rfl
    · have : q = p := beq_iff_eq.mp h; subst this; rfl

theorem thm_ulvl_subst_unused (u r : ULvl) (p : Nat) (h : u.hasParam p = false) :
    u.subst p r = u := by
  induction u with
  | zero => rfl
  | succ a ih => exact congrArg ULvl.succ (ih h)
  | max a b iha ihb =>
    simp only [ULvl.hasParam, Bool.or_eq_false_iff] at h
    simp [ULvl.subst, iha h.1, ihb h.2]
  | imax a b iha ihb =>
    simp only [ULvl.hasParam, Bool.or_eq_false_iff] at h
    simp [ULvl.subst, iha h.1, ihb h.2]
  | param q =>
    simp only [ULvl.hasParam] at h
    simp [ULvl.subst, h]

theorem thm_ulvl_subst_eval (u r : ULvl) (p : Nat) (ρ : Nat → Nat) :
    (u.subst p r).eval ρ = u.eval (fun q => if q == p then r.eval ρ else ρ q) := by
  induction u with
  | zero => rfl
  | succ a ih => simp [ULvl.subst, ULvl.eval, ih]
  | max a b iha ihb => simp [ULvl.subst, ULvl.eval, iha, ihb]
  | imax a b iha ihb => simp [ULvl.subst, ULvl.eval, iha, ihb]
  | param q =>
    unfold ULvl.subst
    cases h : (q == p) <;> simp [ULvl.eval, h]

theorem thm_ulvl_subst_preserves_le (u v r : ULvl) (p : Nat) (h : ULvl.semLe u v) :
    ULvl.semLe (u.subst p r) (v.subst p r) := by
  intro ρ
  rw [thm_ulvl_subst_eval, thm_ulvl_subst_eval]
  exact h _

/-- Negative control: `imax` is strictly non-commutative (`imax 1 0 = 0 ≠ 1 = imax 0 1`). -/
theorem thm_ulvl_imax_not_comm_control :
    (ULvl.imax (.succ .zero) .zero).eval (fun _ => 0) ≠
    (ULvl.imax .zero (.succ .zero)).eval (fun _ => 0) := by
  decide

/-- Negative control: `imax` strictly differs from `max` when RHS evaluates to `0`. -/
theorem thm_ulvl_imax_ne_max_control :
    (ULvl.imax (.succ .zero) .zero).eval (fun _ => 0) ≠
    (ULvl.max (.succ .zero) .zero).eval (fun _ => 0) := by
  decide

-- =========================================================================
-- 2. De Bruijn Shift, Instantiate & Abstract Roundtrip Algebra
--    (`lean_kernel/expr_ops.taut`, `lean_kernel/expr_ops_iter.taut`)
-- =========================================================================

inductive CoreExpr where
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | sort (u : Nat)
  | const (nm : Nat)
  | app (f a : CoreExpr)
  | lam (ty body : CoreExpr)
  | forallE (ty body : CoreExpr)
  | letE (ty val body : CoreExpr)
  | proj (idx : Nat) (s : CoreExpr)
  | natLit (n : Nat)
  deriving DecidableEq

def CoreExpr.lbr : CoreExpr → Nat
  | .bvar i => i + 1
  | .fvar _ => 0
  | .sort _ => 0
  | .const _ => 0
  | .app f a => max f.lbr a.lbr
  | .lam ty bd => max ty.lbr (bd.lbr - 1)
  | .forallE ty bd => max ty.lbr (bd.lbr - 1)
  | .letE ty val bd => max (max ty.lbr val.lbr) (bd.lbr - 1)
  | .proj _ s => s.lbr
  | .natLit _ => 0

def CoreExpr.hasFVar (fv : Nat) : CoreExpr → Bool
  | .bvar _ => false
  | .fvar id => id == fv
  | .sort _ => false
  | .const _ => false
  | .app f a => f.hasFVar fv || a.hasFVar fv
  | .lam ty bd => ty.hasFVar fv || bd.hasFVar fv
  | .forallE ty bd => ty.hasFVar fv || bd.hasFVar fv
  | .letE ty val bd => ty.hasFVar fv || val.hasFVar fv || bd.hasFVar fv
  | .proj _ s => s.hasFVar fv
  | .natLit _ => false

def CoreExpr.shift (cutoff delta : Nat) : CoreExpr → CoreExpr
  | .bvar i => .bvar (if i ≥ cutoff then i + delta else i)
  | .fvar id => .fvar id
  | .sort u => .sort u
  | .const nm => .const nm
  | .app f a => .app (f.shift cutoff delta) (a.shift cutoff delta)
  | .lam ty bd => .lam (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .forallE ty bd => .forallE (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .letE ty val bd =>
      .letE (ty.shift cutoff delta) (val.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .proj idx s => .proj idx (s.shift cutoff delta)
  | .natLit n => .natLit n

def CoreExpr.inst1 (e : CoreExpr) (off : Nat) (val : CoreExpr) : CoreExpr :=
  match e with
  | .bvar i =>
    if i < off then .bvar i
    else if i = off then val
    else .bvar (i - 1)
  | .fvar id => .fvar id
  | .sort u => .sort u
  | .const nm => .const nm
  | .app f a => .app (f.inst1 off val) (a.inst1 off val)
  | .lam ty bd => .lam (ty.inst1 off val) (bd.inst1 (off + 1) val)
  | .forallE ty bd => .forallE (ty.inst1 off val) (bd.inst1 (off + 1) val)
  | .letE ty v bd => .letE (ty.inst1 off val) (v.inst1 off val) (bd.inst1 (off + 1) val)
  | .proj idx s => .proj idx (s.inst1 off val)
  | .natLit n => .natLit n

def CoreExpr.abstract1 (off : Nat) (fv : Nat) : CoreExpr → CoreExpr
  | .bvar i => .bvar (if i ≥ off then i + 1 else i)
  | .fvar id => if id == fv then .bvar off else .fvar id
  | .sort u => .sort u
  | .const nm => .const nm
  | .app f a => .app (f.abstract1 off fv) (a.abstract1 off fv)
  | .lam ty bd => .lam (ty.abstract1 off fv) (bd.abstract1 (off + 1) fv)
  | .forallE ty bd => .forallE (ty.abstract1 off fv) (bd.abstract1 (off + 1) fv)
  | .letE ty v bd => .letE (ty.abstract1 off fv) (v.abstract1 off fv) (bd.abstract1 (off + 1) fv)
  | .proj idx s => .proj idx (s.abstract1 off fv)
  | .natLit n => .natLit n

theorem thm_db_shift_zero (e : CoreExpr) (c : Nat) : e.shift c 0 = e := by
  induction e generalizing c with
  | bvar i => simp [CoreExpr.shift]
  | fvar _ | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha => simp [CoreExpr.shift, ihf, iha]
  | lam ty bd iht ihb => simp [CoreExpr.shift, iht, ihb]
  | forallE ty bd iht ihb => simp [CoreExpr.shift, iht, ihb]
  | letE ty v bd iht ihv ihb => simp [CoreExpr.shift, iht, ihv, ihb]
  | proj idx s ihs => simp [CoreExpr.shift, ihs]

theorem thm_db_shift_compose (e : CoreExpr) (c d1 d2 : Nat) :
    (e.shift c d1).shift c d2 = e.shift c (d1 + d2) := by
  induction e generalizing c with
  | bvar i =>
    simp only [CoreExpr.shift]
    by_cases h : i ≥ c
    · have h2 : i + d1 ≥ c := by omega
      simp [h, h2, Nat.add_assoc]
    · simp [h]
  | fvar _ | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha => simp [CoreExpr.shift, ihf, iha]
  | lam ty bd iht ihb => simp [CoreExpr.shift, iht, ihb]
  | forallE ty bd iht ihb => simp [CoreExpr.shift, iht, ihb]
  | letE ty v bd iht ihv ihb => simp [CoreExpr.shift, iht, ihv, ihb]
  | proj idx s ihs => simp [CoreExpr.shift, ihs]

theorem thm_db_shift_closed_id (e : CoreExpr) (c d : Nat) (h : e.lbr ≤ c) :
    e.shift c d = e := by
  induction e generalizing c with
  | bvar i =>
    simp only [CoreExpr.lbr] at h
    have hlt : ¬ (i ≥ c) := by omega
    simp [CoreExpr.shift, hlt]
  | fvar _ | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp [CoreExpr.shift, ihf c h.1, iha c h.2]
  | lam ty bd iht ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp [CoreExpr.shift, iht c h.1, ihb (c + 1) (by omega)]
  | forallE ty bd iht ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp [CoreExpr.shift, iht c h.1, ihb (c + 1) (by omega)]
  | letE ty v bd iht ihv ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp [CoreExpr.shift, iht c h.1.1, ihv c h.1.2, ihb (c + 1) (by omega)]
  | proj idx s ihs =>
    simp only [CoreExpr.lbr] at h
    simp [CoreExpr.shift, ihs c h]

theorem thm_db_shift_lbr_bound (e : CoreExpr) (c d : Nat) :
    (e.shift c d).lbr ≤ e.lbr + d := by
  induction e generalizing c with
  | bvar i =>
    simp only [CoreExpr.shift, CoreExpr.lbr]
    split <;> omega
  | fvar _ | sort _ | const _ | natLit _ => simp [CoreExpr.shift, CoreExpr.lbr]
  | app f a ihf iha =>
    simp only [CoreExpr.shift, CoreExpr.lbr]
    have h1 := ihf c; have h2 := iha c; omega
  | lam ty bd iht ihb =>
    simp only [CoreExpr.shift, CoreExpr.lbr]
    have h1 := iht c; have h2 := ihb (c + 1); omega
  | forallE ty bd iht ihb =>
    simp only [CoreExpr.shift, CoreExpr.lbr]
    have h1 := iht c; have h2 := ihb (c + 1); omega
  | letE ty v bd iht ihv ihb =>
    simp only [CoreExpr.shift, CoreExpr.lbr]
    have h1 := iht c; have h2 := ihv c; have h3 := ihb (c + 1); omega
  | proj idx s ihs =>
    simp only [CoreExpr.shift, CoreExpr.lbr]
    exact ihs c

theorem thm_db_shift_preserves_hasFVar (e : CoreExpr) (c d fv : Nat) :
    (e.shift c d).hasFVar fv = e.hasFVar fv := by
  induction e generalizing c with
  | bvar _ | fvar _ | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha => simp [CoreExpr.shift, CoreExpr.hasFVar, ihf, iha]
  | lam ty bd iht ihb => simp [CoreExpr.shift, CoreExpr.hasFVar, iht, ihb]
  | forallE ty bd iht ihb => simp [CoreExpr.shift, CoreExpr.hasFVar, iht, ihb]
  | letE ty v bd iht ihv ihb => simp [CoreExpr.shift, CoreExpr.hasFVar, iht, ihv, ihb]
  | proj idx s ihs => simp [CoreExpr.shift, CoreExpr.hasFVar, ihs]

theorem thm_db_inst1_closed_id (e val : CoreExpr) (off : Nat) (h : e.lbr ≤ off) :
    e.inst1 off val = e := by
  induction e generalizing off with
  | bvar i =>
    simp only [CoreExpr.lbr] at h
    have hlt : i < off := by omega
    simp [CoreExpr.inst1, hlt]
  | fvar _ | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp [CoreExpr.inst1, ihf off h.1, iha off h.2]
  | lam ty bd iht ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp [CoreExpr.inst1, iht off h.1, ihb (off + 1) (by omega)]
  | forallE ty bd iht ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp [CoreExpr.inst1, iht off h.1, ihb (off + 1) (by omega)]
  | letE ty v bd iht ihv ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp [CoreExpr.inst1, iht off h.1.1, ihv off h.1.2, ihb (off + 1) (by omega)]
  | proj idx s ihs =>
    simp only [CoreExpr.lbr] at h
    simp [CoreExpr.inst1, ihs off h]

theorem thm_db_inst1_lbr_bound (e val : CoreExpr) (off : Nat)
    (hvc : val.lbr = 0) (he : e.lbr ≤ off + 1) :
    (e.inst1 off val).lbr ≤ off := by
  induction e generalizing off with
  | bvar i =>
    simp only [CoreExpr.lbr] at he
    unfold CoreExpr.inst1
    by_cases hlt : i < off
    · simp [hlt, CoreExpr.lbr]; omega
    · by_cases heq : i = off
      · simp [heq, hvc]
      · omega
  | fvar _ | sort _ | const _ | natLit _ => simp [CoreExpr.inst1, CoreExpr.lbr]
  | app f a ihf iha =>
    simp only [CoreExpr.lbr, Nat.max_le] at he
    simp only [CoreExpr.inst1, CoreExpr.lbr, Nat.max_le]
    exact ⟨ihf off he.1, iha off he.2⟩
  | lam ty bd iht ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at he
    simp only [CoreExpr.inst1, CoreExpr.lbr, Nat.max_le]
    have hb := ihb (off + 1) (by omega)
    exact ⟨iht off he.1, by omega⟩
  | forallE ty bd iht ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at he
    simp only [CoreExpr.inst1, CoreExpr.lbr, Nat.max_le]
    have hb := ihb (off + 1) (by omega)
    exact ⟨iht off he.1, by omega⟩
  | letE ty v bd iht ihv ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at he
    simp only [CoreExpr.inst1, CoreExpr.lbr, Nat.max_le]
    have hb := ihb (off + 1) (by omega)
    exact ⟨⟨iht off he.1.1, ihv off he.1.2⟩, by omega⟩
  | proj idx s ihs =>
    simp only [CoreExpr.lbr] at he ⊢
    exact ihs off he

theorem thm_db_inst1_closes_single_bvar (e val : CoreExpr)
    (hvc : val.lbr = 0) (he : e.lbr ≤ 1) :
    (e.inst1 0 val).lbr = 0 := by
  have h := thm_db_inst1_lbr_bound e val 0 hvc he
  omega

theorem thm_db_abstract1_absent_shift (e : CoreExpr) (off fv : Nat)
    (habs : e.hasFVar fv = false) :
    e.abstract1 off fv = e.shift off 1 := by
  induction e generalizing off with
  | bvar i => rfl
  | fvar id =>
    simp only [CoreExpr.hasFVar] at habs
    simp [CoreExpr.abstract1, CoreExpr.shift, habs]
  | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at habs
    simp [CoreExpr.abstract1, CoreExpr.shift, ihf off habs.1, iha off habs.2]
  | lam ty bd iht ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at habs
    simp [CoreExpr.abstract1, CoreExpr.shift, iht off habs.1, ihb (off + 1) habs.2]
  | forallE ty bd iht ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at habs
    simp [CoreExpr.abstract1, CoreExpr.shift, iht off habs.1, ihb (off + 1) habs.2]
  | letE ty v bd iht ihv ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at habs
    simp [CoreExpr.abstract1, CoreExpr.shift, iht off habs.1.1, ihv off habs.1.2, ihb (off + 1) habs.2]
  | proj idx s ihs =>
    simp only [CoreExpr.hasFVar] at habs
    simp [CoreExpr.abstract1, CoreExpr.shift, ihs off habs]

theorem thm_db_abstract1_absent_closed_id (e : CoreExpr) (off fv : Nat)
    (habs : e.hasFVar fv = false) (hclosed : e.lbr ≤ off) :
    e.abstract1 off fv = e := by
  rw [thm_db_abstract1_absent_shift e off fv habs, thm_db_shift_closed_id e off 1 hclosed]

theorem thm_db_abstract1_removes_fvar (e : CoreExpr) (off fv : Nat) :
    (e.abstract1 off fv).hasFVar fv = false := by
  induction e generalizing off with
  | bvar _ | sort _ | const _ | natLit _ => rfl
  | fvar id =>
    unfold CoreExpr.abstract1
    cases h : (id == fv) <;> simp [CoreExpr.hasFVar, h]
  | app f a ihf iha => simp [CoreExpr.abstract1, CoreExpr.hasFVar, ihf, iha]
  | lam ty bd iht ihb => simp [CoreExpr.abstract1, CoreExpr.hasFVar, iht, ihb]
  | forallE ty bd iht ihb => simp [CoreExpr.abstract1, CoreExpr.hasFVar, iht, ihb]
  | letE ty v bd iht ihv ihb => simp [CoreExpr.abstract1, CoreExpr.hasFVar, iht, ihv, ihb]
  | proj idx s ihs => simp [CoreExpr.abstract1, CoreExpr.hasFVar, ihs]

/-- Core binder open/close roundtrip: abstracting `fv` at `off` then instantiating `off` back
    with `fvar fv` recovers the exact original expression `e`! -/
theorem thm_db_inst1_abstract1_roundtrip (e : CoreExpr) (off fv : Nat) :
    (e.abstract1 off fv).inst1 off (.fvar fv) = e := by
  induction e generalizing off with
  | bvar i =>
    unfold CoreExpr.abstract1 CoreExpr.inst1
    by_cases hge : i ≥ off
    · have h1 : ¬ (i + 1 < off) := by omega
      have h2 : i + 1 ≠ off := by omega
      simp [hge, h1, h2]
    · have hlt : i < off := by omega
      simp [hge, hlt]
  | fvar id =>
    unfold CoreExpr.abstract1
    cases h : (id == fv)
    · simp [CoreExpr.inst1]
    · have heq : id = fv := beq_iff_eq.mp h
      subst heq
      simp [CoreExpr.inst1]
  | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha => simp [CoreExpr.abstract1, CoreExpr.inst1, ihf, iha]
  | lam ty bd iht ihb => simp [CoreExpr.abstract1, CoreExpr.inst1, iht, ihb]
  | forallE ty bd iht ihb => simp [CoreExpr.abstract1, CoreExpr.inst1, iht, ihb]
  | letE ty v bd iht ihv ihb => simp [CoreExpr.abstract1, CoreExpr.inst1, iht, ihv, ihb]
  | proj idx s ihs => simp [CoreExpr.abstract1, CoreExpr.inst1, ihs]

/-- Dual roundtrip: opening a binder with a fresh `fvar fv` (`hasFVar e fv = false`)
    and immediately abstracting `fv` back recovers the exact original expression `e`! -/
theorem thm_db_abstract1_inst1_roundtrip (e : CoreExpr) (off fv : Nat)
    (hfresh : e.hasFVar fv = false) :
    (e.inst1 off (.fvar fv)).abstract1 off fv = e := by
  induction e generalizing off with
  | bvar i =>
    unfold CoreExpr.inst1
    by_cases hlt : i < off
    · have hnge : ¬ (i ≥ off) := by omega
      simp [hlt, CoreExpr.abstract1, hnge]
    · by_cases heq : i = off
      · subst heq; simp [CoreExpr.abstract1]
      · have hge : i - 1 ≥ off := by omega
        simp [hlt, heq, CoreExpr.abstract1, hge]
        omega
  | fvar id =>
    simp only [CoreExpr.hasFVar] at hfresh
    simp [CoreExpr.inst1, CoreExpr.abstract1, hfresh]
  | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at hfresh
    simp [CoreExpr.inst1, CoreExpr.abstract1, ihf off hfresh.1, iha off hfresh.2]
  | lam ty bd iht ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at hfresh
    simp [CoreExpr.inst1, CoreExpr.abstract1, iht off hfresh.1, ihb (off + 1) hfresh.2]
  | forallE ty bd iht ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at hfresh
    simp [CoreExpr.inst1, CoreExpr.abstract1, iht off hfresh.1, ihb (off + 1) hfresh.2]
  | letE ty v bd iht ihv ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at hfresh
    simp [CoreExpr.inst1, CoreExpr.abstract1, iht off hfresh.1.1, ihv off hfresh.1.2, ihb (off + 1) hfresh.2]
  | proj idx s ihs =>
    simp only [CoreExpr.hasFVar] at hfresh
    simp [CoreExpr.inst1, CoreExpr.abstract1, ihs off hfresh]

theorem thm_db_abstract1_lbr_bound (e : CoreExpr) (off fv : Nat) (h : e.lbr ≤ off) :
    (e.abstract1 off fv).lbr ≤ off + 1 := by
  induction e generalizing off with
  | bvar i =>
    simp only [CoreExpr.lbr] at h
    have hnge : ¬ (i ≥ off) := by omega
    simp [CoreExpr.abstract1, hnge, CoreExpr.lbr]; omega
  | fvar id =>
    unfold CoreExpr.abstract1
    split <;> simp [CoreExpr.lbr]
  | sort _ | const _ | natLit _ => simp [CoreExpr.abstract1, CoreExpr.lbr]
  | app f a ihf iha =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp only [CoreExpr.abstract1, CoreExpr.lbr, Nat.max_le]
    exact ⟨ihf off h.1, iha off h.2⟩
  | lam ty bd iht ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp only [CoreExpr.abstract1, CoreExpr.lbr, Nat.max_le]
    have hb := ihb (off + 1) (by omega)
    exact ⟨iht off h.1, by omega⟩
  | forallE ty bd iht ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp only [CoreExpr.abstract1, CoreExpr.lbr, Nat.max_le]
    have hb := ihb (off + 1) (by omega)
    exact ⟨iht off h.1, by omega⟩
  | letE ty v bd iht ihv ihb =>
    simp only [CoreExpr.lbr, Nat.max_le] at h
    simp only [CoreExpr.abstract1, CoreExpr.lbr, Nat.max_le]
    have hb := ihb (off + 1) (by omega)
    exact ⟨⟨iht off h.1.1, ihv off h.1.2⟩, by omega⟩
  | proj idx s ihs =>
    simp only [CoreExpr.lbr] at h ⊢
    exact ihs off h

theorem thm_db_inst1_preserves_absent_fvar (e val : CoreExpr) (off fv : Nat)
    (he : e.hasFVar fv = false) (hv : val.hasFVar fv = false) :
    (e.inst1 off val).hasFVar fv = false := by
  induction e generalizing off with
  | bvar i =>
    unfold CoreExpr.inst1
    by_cases hlt : i < off
    · simp [hlt, CoreExpr.hasFVar]
    · by_cases heq : i = off
      · simp [heq, hv]
      · simp [hlt, heq, CoreExpr.hasFVar]
  | fvar id => exact he
  | sort _ | const _ | natLit _ => rfl
  | app f a ihf iha =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at he
    simp [CoreExpr.inst1, CoreExpr.hasFVar, ihf off he.1, iha off he.2]
  | lam ty bd iht ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at he
    simp [CoreExpr.inst1, CoreExpr.hasFVar, iht off he.1, ihb (off + 1) he.2]
  | forallE ty bd iht ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at he
    simp [CoreExpr.inst1, CoreExpr.hasFVar, iht off he.1, ihb (off + 1) he.2]
  | letE ty v bd iht ihv ihb =>
    simp only [CoreExpr.hasFVar, Bool.or_eq_false_iff] at he
    simp [CoreExpr.inst1, CoreExpr.hasFVar, iht off he.1.1, ihv off he.1.2, ihb (off + 1) he.2]
  | proj idx s ihs =>
    simp only [CoreExpr.hasFVar] at he
    simp [CoreExpr.inst1, CoreExpr.hasFVar, ihs off he]

/-- Negative control: `abstract1` DOES modify matching `fvar` into `bvar off`. -/
theorem thm_db_abstract1_hits_fvar_control (off fv : Nat) :
    (CoreExpr.fvar fv).abstract1 off fv = CoreExpr.bvar off := by
  simp [CoreExpr.abstract1]

/-- Negative control: `inst1` DOES replace `bvar off` with `val`. -/
theorem thm_db_inst1_hits_bvar_control (off : Nat) (val : CoreExpr) :
    (CoreExpr.bvar off).inst1 off val = val := by
  simp [CoreExpr.inst1]

-- =========================================================================
-- 3. Inductive Positivity, Export 3.2.0 Flags, Iota-Reduction & NatOffset
--    (`lean_kernel/{inductive,inductive_rec,whnf_reduce,def_eq_nat}.taut`)
-- =========================================================================

def CoreExpr.mentionsConst (nm : Nat) : CoreExpr → Bool
  | .const c => c == nm
  | .app f a => f.mentionsConst nm || a.mentionsConst nm
  | .lam ty bd => ty.mentionsConst nm || bd.mentionsConst nm
  | .forallE ty bd => ty.mentionsConst nm || bd.mentionsConst nm
  | .letE ty v bd => ty.mentionsConst nm || v.mentionsConst nm || bd.mentionsConst nm
  | .proj _ s => s.mentionsConst nm
  | _ => false

/-- Strict positivity check for a constructor argument type wrt inductive constant `indNm`
    mirroring `lean_kernel/inductive.taut`. -/
def isStrictlyPositiveArg (indNm : Nat) : CoreExpr → Bool
  | .forallE dom body => !dom.mentionsConst indNm && isStrictlyPositiveArg indNm body
  | e => !e.mentionsConst indNm || (match e with | .const c => c == indNm | .app f a => !a.mentionsConst indNm && (match f with | .const c => c == indNm | _ => false) | _ => false)

theorem thm_positivity_accepts_non_occurring (indNm : Nat) (e : CoreExpr)
    (h : e.mentionsConst indNm = false) :
    match e with
    | .forallE _ _ => True
    | _ => isStrictlyPositiveArg indNm e = true := by
  cases e <;> simp [isStrictlyPositiveArg, h]

theorem thm_positivity_accepts_direct_ind (indNm : Nat) :
    isStrictlyPositiveArg indNm (.const indNm) = true := by
  simp [isStrictlyPositiveArg]

theorem thm_positivity_accepts_positive_arrow (indNm : Nat) (dom : CoreExpr)
    (hdom : dom.mentionsConst indNm = false) :
    isStrictlyPositiveArg indNm (.forallE dom (.const indNm)) = true := by
  simp [isStrictlyPositiveArg, hdom]

/-- Negative control (Russell / Girard paradox guard): contravariant occurrence `(I → Prop)`
    in a constructor field MUST be rejected by strict positivity! -/
theorem thm_positivity_rejects_negative_occurrence_control (indNm : Nat) :
    isStrictlyPositiveArg indNm (.forallE (.const indNm) (.sort 0)) = false := by
  simp [isStrictlyPositiveArg, CoreExpr.mentionsConst]

/-- Negative control: double-negative occurrence `((I → Prop) → Prop)` is ALSO rejected! -/
theorem thm_positivity_rejects_double_negative_control (indNm : Nat) :
    isStrictlyPositiveArg indNm (.forallE (.forallE (.const indNm) (.sort 0)) (.sort 0)) = false := by
  simp [isStrictlyPositiveArg, CoreExpr.mentionsConst]

/-- Export 3.2.0 flag validity predicates mirroring `lean_kernel/inductive.taut`. -/
structure Flags320 where
  isImpred : Bool
  isK : Bool
  hasProj : Bool
  hasEta : Bool
  hasLargeElim : Bool
  deriving DecidableEq

structure Shape320 where
  isProp : Bool
  numCtors : Nat
  numIndices : Nat
  numFields0 : Nat
  allFieldsProp : Bool
  isRec : Bool
  numNested : Nat
  blockSize : Nat
  deriving DecidableEq

def validFlags320 (sh : Shape320) (fl : Flags320) : Bool :=
  let subProp := sh.isProp && (sh.numCtors == 0 || (sh.numCtors == 1 && sh.allFieldsProp))
  let impOk := if fl.isImpred then sh.isProp else true
  let leOk := if fl.hasLargeElim then (!fl.isImpred) || subProp else sh.isProp
  let projOk := if fl.hasProj then sh.numCtors == 1 && sh.numIndices == 0 && (fl.hasLargeElim || !sh.isProp || sh.allFieldsProp) else true
  let etaOk := if fl.hasEta then fl.hasProj && !sh.isRec && sh.numNested == 0 && sh.blockSize == 1 else true
  let kOk := if fl.isK then sh.isProp && sh.numCtors == 1 && sh.numFields0 == 0 && fl.hasLargeElim else true
  impOk && leOk && projOk && etaOk && kOk

theorem thm_flags320_type_always_large_elim (sh : Shape320) (fl : Flags320)
    (hok : validFlags320 sh fl = true) (hnp : sh.isProp = false) :
    fl.hasLargeElim = true ∧ fl.isImpred = false ∧ fl.isK = false := by
  unfold validFlags320 at hok
  cases hle : fl.hasLargeElim <;> cases him : fl.isImpred <;> cases hk : fl.isK <;>
    simp [hnp, hle, him, hk] at hok ⊢

theorem thm_flags320_rejects_prop_or_large_elim_control :
    validFlags320
      { isProp := true, numCtors := 2, numIndices := 0, numFields0 := 1, allFieldsProp := true,
        isRec := false, numNested := 0, blockSize := 1 }
      { isImpred := true, isK := false, hasProj := false, hasEta := false, hasLargeElim := true } = false := by
  decide

theorem thm_flags320_rejects_rec_eta_control :
    validFlags320
      { isProp := false, numCtors := 1, numIndices := 0, numFields0 := 1, allFieldsProp := false,
        isRec := true, numNested := 0, blockSize := 1 }
      { isImpred := false, isK := false, hasProj := true, hasEta := true, hasLargeElim := true } = false := by
  decide

theorem thm_flags320_rejects_indexed_proj_control :
    validFlags320
      { isProp := false, numCtors := 1, numIndices := 1, numFields0 := 0, allFieldsProp := false,
        isRec := false, numNested := 0, blockSize := 1 }
      { isImpred := false, isK := false, hasProj := true, hasEta := false, hasLargeElim := true } = false := by
  decide

theorem thm_flags320_rejects_nonzero_field_k_control :
    validFlags320
      { isProp := true, numCtors := 1, numIndices := 0, numFields0 := 1, allFieldsProp := true,
        isRec := false, numNested := 0, blockSize := 1 }
      { isImpred := true, isK := true, hasProj := true, hasEta := true, hasLargeElim := true } = false := by
  decide

theorem thm_flags320_accepts_eq_k_rule :
    validFlags320
      { isProp := true, numCtors := 1, numIndices := 1, numFields0 := 0, allFieldsProp := true,
        isRec := false, numNested := 0, blockSize := 1 }
      { isImpred := true, isK := true, hasProj := false, hasEta := false, hasLargeElim := true } = true := by
  decide

theorem thm_flags320_accepts_prod_eta :
    validFlags320
      { isProp := false, numCtors := 1, numIndices := 0, numFields0 := 2, allFieldsProp := false,
        isRec := false, numNested := 0, blockSize := 1 }
      { isImpred := false, isK := false, hasProj := true, hasEta := true, hasLargeElim := true } = true := by
  decide

theorem thm_flags320_accepts_false_empty_large_elim :
    validFlags320
      { isProp := true, numCtors := 0, numIndices := 0, numFields0 := 0, allFieldsProp := true,
        isRec := false, numNested := 0, blockSize := 1 }
      { isImpred := true, isK := false, hasProj := false, hasEta := false, hasLargeElim := true } = true := by
  decide

/-- Recursor iota-reduction dispatch model mirroring `lean_kernel/whnf_reduce.taut`. -/
structure RecRuleSpec where
  ctorId : Nat
  nfields : Nat
  rhsId : Nat
  deriving DecidableEq

def findRecRule (ctorId : Nat) : List RecRuleSpec → Option RecRuleSpec
  | [] => none
  | r :: rs => if r.ctorId == ctorId then some r else findRecRule ctorId rs

def iotaDispatch (rules : List RecRuleSpec) (ctorId numParams totalArgs : Nat) : Option Nat :=
  match findRecRule ctorId rules with
  | none => none
  | some r =>
    if totalArgs == numParams + r.nfields then some r.rhsId else none

theorem thm_iota_dispatch_exact_arity (r : RecRuleSpec) (rs : List RecRuleSpec) (np : Nat) :
    iotaDispatch (r :: rs) r.ctorId np (np + r.nfields) = some r.rhsId := by
  simp [iotaDispatch, findRecRule]

theorem thm_iota_dispatch_wrong_arity_fails_closed (r : RecRuleSpec) (np total : Nat)
    (hne : total ≠ np + r.nfields) :
    iotaDispatch [r] r.ctorId np total = none := by
  unfold iotaDispatch findRecRule
  have hbeq : (total == np + r.nfields) = false := beq_false_of_ne hne
  simp [hbeq]

theorem thm_iota_dispatch_unknown_ctor_fails_closed (ctorId np total : Nat) :
    iotaDispatch [] ctorId np total = none := rfl

/-- O(1) `NatOffset` cancellation algebra mirroring `lean_kernel/def_eq_nat.taut::try_peel_nat_offset_pair`. -/
theorem thm_nat_offset_cancel_iff (a b k1 k2 : Nat) :
    let m := min k1 k2
    (a + k1 = b + k2) ↔ (a + (k1 - m) = b + (k2 - m)) := by
  dsimp; omega

theorem thm_nat_offset_one_rem_zero (k1 k2 : Nat) :
    let m := min k1 k2
    (k1 - m = 0) ∨ (k2 - m = 0) := by
  dsimp; omega

theorem thm_nat_offset_rem_le (k1 k2 : Nat) :
    let m := min k1 k2
    k1 - m ≤ k1 ∧ k2 - m ≤ k2 := by
  dsimp; omega

theorem thm_nat_offset_same_base_iff (a k1 k2 : Nat) :
    a + k1 = a + k2 ↔ k1 = k2 := by
  omega

-- =========================================================================
-- 4. CDCL Watch-Literal, Resolution, RUP/LRAT & `INT64_MIN` Guard Soundness
--    (`formal_core/sat.taut`, `formal_core/proof_cert.taut`)
-- =========================================================================

def INT64_MIN_SPEC : Int := -(2 ^ 63)
def INT64_MAX_SPEC : Int := (2 ^ 63) - 1

/-- Valid signed 64-bit DIMACS literal predicate mirroring our bug fix in `formal_core/proof_cert.taut`
    and `formal_core/sat.taut` (`lit != 0 && lit > INT64_MIN`). -/
def isValidDimacsLit64 (lit : Int) : Prop :=
  lit ≠ 0 ∧ INT64_MIN_SPEC < lit ∧ lit ≤ INT64_MAX_SPEC

theorem thm_dimacs_valid_neg_in_range (lit : Int) (h : isValidDimacsLit64 lit) :
    isValidDimacsLit64 (-lit) := by
  rcases h with ⟨hne, hlo, hhi⟩
  unfold isValidDimacsLit64 INT64_MIN_SPEC INT64_MAX_SPEC at *
  refine ⟨by omega, by omega, by omega⟩

theorem thm_dimacs_valid_neg_ne_self (lit : Int) (h : isValidDimacsLit64 lit) :
    -lit ≠ lit := by
  rcases h with ⟨hne, _, _⟩
  omega

theorem thm_dimacs_valid_abs_pos (lit : Int) (h : isValidDimacsLit64 lit) :
    lit.natAbs > 0 ∧ (-lit).natAbs = lit.natAbs := by
  rcases h with ⟨hne, _, _⟩
  exact ⟨Int.natAbs_pos.mpr hne, Int.natAbs_neg lit⟩

/-- Negative control: `INT64_MIN` overflows signed 64-bit negation (`-INT64_MIN > INT64_MAX`)! -/
theorem thm_dimacs_int64_min_neg_overflow_control :
    -INT64_MIN_SPEC > INT64_MAX_SPEC := by
  decide

/-- Negative control: `0` is NOT a valid DIMACS literal. -/
theorem thm_dimacs_zero_invalid_control : ¬ isValidDimacsLit64 0 := by
  intro h; exact h.1 rfl

structure DLit where
  varId : Nat
  pos : Bool
  deriving DecidableEq

def DLit.neg (l : DLit) : DLit := { varId := l.varId, pos := !l.pos }

def DLit.eval (ρ : Nat → Bool) (l : DLit) : Bool :=
  if l.pos then ρ l.varId else !(ρ l.varId)

abbrev DClause := List DLit
abbrev DFormula := List DClause

def DClause.eval (ρ : Nat → Bool) : DClause → Bool
  | [] => false
  | l :: ls => l.eval ρ || DClause.eval ρ ls

def DFormula.eval (ρ : Nat → Bool) : DFormula → Bool
  | [] => true
  | c :: cs => c.eval ρ && DFormula.eval ρ cs

theorem thm_dlit_neg_neg (l : DLit) : l.neg.neg = l := by
  cases l with | mk v p => cases p <;> rfl

theorem thm_dlit_eval_neg (ρ : Nat → Bool) (l : DLit) :
    l.neg.eval ρ = !(l.eval ρ) := by
  cases l with | mk v p => cases p <;> simp [DLit.neg, DLit.eval]

theorem thm_dclause_eval_singleton (ρ : Nat → Bool) (l : DLit) :
    DClause.eval ρ [l] = l.eval ρ := by
  simp [DClause.eval]

theorem thm_dclause_eval_mem_true (ρ : Nat → Bool) (c : DClause) (l : DLit)
    (hm : l ∈ c) (ht : l.eval ρ = true) :
    DClause.eval ρ c = true := by
  induction c with
  | nil => cases hm
  | cons hd tl ih =>
    cases hm with
    | head => simp [DClause.eval, ht]
    | tail _ htl => simp [DClause.eval, ih htl]

theorem thm_dclause_eval_false_forall (ρ : Nat → Bool) (c : DClause)
    (hf : DClause.eval ρ c = false) :
    ∀ l ∈ c, l.eval ρ = false := by
  induction c with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    simp only [DClause.eval, Bool.or_eq_false_iff] at hf
    intro l hm
    cases hm with
    | head => exact hf.1
    | tail _ htl => exact ih hf.2 l htl

theorem thm_dclause_tautology_always_true (ρ : Nat → Bool) (c : DClause) (l : DLit)
    (h1 : l ∈ c) (h2 : l.neg ∈ c) :
    DClause.eval ρ c = true := by
  cases hl : l.eval ρ with
  | true => exact thm_dclause_eval_mem_true ρ c l h1 hl
  | false =>
    have hneg : l.neg.eval ρ = true := by rw [thm_dlit_eval_neg, hl]; rfl
    exact thm_dclause_eval_mem_true ρ c l.neg h2 hneg

theorem thm_dclause_subsumed_sound (ρ : Nat → Bool) (c1 c2 : DClause)
    (hsub : ∀ l ∈ c1, l ∈ c2) (h1 : DClause.eval ρ c1 = true) :
    DClause.eval ρ c2 = true := by
  induction c1 with
  | nil => simp [DClause.eval] at h1
  | cons hd tl ih =>
    simp only [DClause.eval, Bool.or_eq_true] at h1
    cases h1 with
    | inl hhd => exact thm_dclause_eval_mem_true ρ c2 hd (hsub hd (List.mem_cons_self ..)) hhd
    | inr htl => exact ih (fun l hm => hsub l (List.mem_cons_of_mem _ hm)) htl

theorem thm_dformula_append_eval (ρ : Nat → Bool) (f1 f2 : DFormula) :
    DFormula.eval ρ (f1 ++ f2) = (DFormula.eval ρ f1 && DFormula.eval ρ f2) := by
  induction f1 with
  | nil => simp [DFormula.eval]
  | cons c cs ih => simp [DFormula.eval, ih, Bool.and_assoc]

theorem thm_dformula_subset_monotone (ρ : Nat → Bool) (f1 f2 : DFormula)
    (hsub : ∀ c ∈ f1, c ∈ f2) (h2 : DFormula.eval ρ f2 = true) :
    DFormula.eval ρ f1 = true := by
  have hmem : ∀ (cs : DFormula), DFormula.eval ρ cs = true → ∀ c ∈ cs, DClause.eval ρ c = true := by
    intro cs hcs
    induction cs with
    | nil => intro _ hm; cases hm
    | cons hd tl ih =>
      simp only [DFormula.eval, Bool.and_eq_true] at hcs
      intro c hm
      cases hm with
      | head => exact hcs.1
      | tail _ htl => exact ih hcs.2 c htl
  have h2m := hmem f2 h2
  induction f1 with
  | nil => rfl
  | cons hd tl ih =>
    simp only [DFormula.eval, Bool.and_eq_true]
    exact ⟨h2m hd (hsub hd (List.mem_cons_self ..)),
           ih (fun c hm => hsub c (List.mem_cons_of_mem _ hm))⟩

/-- Partial assignment for CDCL two-watched-literal (2WL) soundness. -/
abbrev PartialAssign := Nat → Option Bool

def DLit.evalPartial (α : PartialAssign) (l : DLit) : Option Bool :=
  match α l.varId with
  | none => none
  | some b => some (if l.pos then b else !b)

def extendsAssign (α : PartialAssign) (ρ : Nat → Bool) : Prop :=
  ∀ v b, α v = some b → ρ v = b

theorem thm_partial_eval_agrees_with_total (α : PartialAssign) (ρ : Nat → Bool)
    (hext : extendsAssign α ρ) (l : DLit) (b : Bool)
    (hp : l.evalPartial α = some b) :
    l.eval ρ = b := by
  unfold DLit.evalPartial at hp
  cases hv : α l.varId with
  | none => simp [hv] at hp
  | some vb =>
    simp [hv] at hp
    have hρ := hext l.varId vb hv
    unfold DLit.eval
    rw [hρ, hp]

/-- 2WL invariant theorem: if watched literal `w0` is not falsified (i.e. `evalPartial ≠ some false`)
    and `w1` is a distinct watched literal, and `α` is extended to `ρ` with `w0` assigned `true`,
    the clause is satisfied regardless of all other literals. -/
theorem thm_2wl_true_watch_satisfies_clause (α : PartialAssign) (ρ : Nat → Bool)
    (hext : extendsAssign α ρ) (c : DClause) (w : DLit)
    (hmem : w ∈ c) (ht : w.evalPartial α = some true) :
    DClause.eval ρ c = true := by
  exact thm_dclause_eval_mem_true ρ c w hmem (thm_partial_eval_agrees_with_total α ρ hext w true ht)

/-- 2WL unit-forcing theorem: if every literal in `c` other than `w` is falsified under `α`,
    then any total model `ρ` extending `α` that satisfies `c` MUST satisfy `w`! -/
theorem thm_2wl_unit_forcing_sound (α : PartialAssign) (ρ : Nat → Bool)
    (hext : extendsAssign α ρ) (c : DClause) (w : DLit)
    (hsat : DClause.eval ρ c = true)
    (hother : ∀ l ∈ c, l ≠ w → l.evalPartial α = some false) :
    w.eval ρ = true := by
  induction c with
  | nil => simp [DClause.eval] at hsat
  | cons hd tl ih =>
    simp only [DClause.eval, Bool.or_eq_true] at hsat
    cases hsat with
    | inl hhd =>
      by_cases heq : hd = w
      · subst heq; exact hhd
      · have hf := hother hd (List.mem_cons_self ..) heq
        have hrf := thm_partial_eval_agrees_with_total α ρ hext hd false hf
        rw [hhd] at hrf; cases hrf
    | inr htl =>
      exact ih htl (fun l hm hne => hother l (List.mem_cons_of_mem _ hm) hne)

/-- 2WL conflict theorem: if every literal in `c` is falsified under `α`, NO total model
    extending `α` can satisfy `c`! -/
theorem thm_2wl_all_false_conflict_sound (α : PartialAssign) (ρ : Nat → Bool)
    (hext : extendsAssign α ρ) (c : DClause)
    (hall : ∀ l ∈ c, l.evalPartial α = some false) :
    DClause.eval ρ c = false := by
  induction c with
  | nil => rfl
  | cons hd tl ih =>
    have hhd := thm_partial_eval_agrees_with_total α ρ hext hd false (hall hd (List.mem_cons_self ..))
    have htl := ih (fun l hm => hall l (List.mem_cons_of_mem _ hm))
    simp [DClause.eval, hhd, htl]

/-- Inductive RUP proof chain: every appended clause is logically entailed by the current formula. -/
inductive RupChain : DFormula → DFormula → Prop where
  | refl (f : DFormula) : RupChain f f
  | addRup (f1 f2 : DFormula) (c : DClause)
      (hprev : RupChain f1 f2)
      (hrup : ∀ ρ, DFormula.eval ρ f2 = true → DClause.eval ρ c = false → False) :
      RupChain f1 (c :: f2)
  | delClause (f1 : DFormula) (c : DClause) (rest : DFormula)
      (hprev : RupChain f1 (c :: rest)) :
      RupChain f1 rest

theorem thm_rup_chain_preserves_models (f1 f2 : DFormula) (hc : RupChain f1 f2) :
    ∀ ρ, DFormula.eval ρ f1 = true → DFormula.eval ρ f2 = true := by
  induction hc with
  | refl => intro _ h; exact h
  | addRup f2 c _ hrup ih =>
    intro ρ h1
    have h2 := ih ρ h1
    simp only [DFormula.eval, h2, Bool.and_true]
    cases hce : DClause.eval ρ c with
    | true => rfl
    | false => exact False.elim (hrup ρ h2 hce)
  | delClause c rest _ ih =>
    intro ρ h1
    have h2 := ih ρ h1
    simp only [DFormula.eval, Bool.and_eq_true] at h2
    exact h2.2

/-- End-to-end LRAT/RUP refutation soundness: deriving the empty clause `[]` via any sequence
    of RUP additions and clause deletions proves the original formula `f0` is UNSAT! -/
theorem thm_lrat_rup_empty_clause_proves_unsat (f0 fEnd : DFormula)
    (hchain : RupChain f0 fEnd) (hempty : [] ∈ fEnd) :
    ∀ ρ, DFormula.eval ρ f0 = false := by
  intro ρ
  cases hf : DFormula.eval ρ f0 with
  | false => rfl
  | true =>
    have h2 := thm_rup_chain_preserves_models f0 fEnd hchain ρ hf
    have hfalse : ∀ cs : DFormula, [] ∈ cs → DFormula.eval ρ cs = false := by
      intro cs hm
      induction cs with
      | nil => cases hm
      | cons hd tl ih =>
        cases hm with
        | head => simp [DFormula.eval, DClause.eval]
        | tail _ htl => simp [DFormula.eval, ih htl]
    rw [hfalse fEnd hempty] at h2
    cases h2

-- =========================================================================
-- 5. EUF Union-Find, Bounded Path Compression & Proof-Forest Soundness
--    (`formal_core/egraph.taut`, `formal_core/bv_opt.taut`)
-- =========================================================================

/-- Bounded fuel-guarded union-find `find` mirroring our cycle-safe bug fix in
    `formal_core/egraph.taut` and `formal_core/bv_opt.taut`. -/
def ufFindFuel (parent : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x =>
    let p := parent x
    if p == x then x else ufFindFuel parent fuel p

/-- Semantic validity invariant: every node has the same semantic value as its parent. -/
def ufParentSound {α : Type} (val : Nat → α) (parent : Nat → Nat) : Prop :=
  ∀ x, val (parent x) = val x

theorem thm_uf_findFuel_zero (parent : Nat → Nat) (x : Nat) :
    ufFindFuel parent 0 x = x := rfl

theorem thm_uf_findFuel_root_fixed (parent : Nat → Nat) (fuel r : Nat)
    (hroot : parent r = r) :
    ufFindFuel parent fuel r = r := by
  cases fuel with
  | zero => rfl
  | succ f => simp [ufFindFuel, hroot]

theorem thm_uf_findFuel_preserves_val {α : Type} (val : Nat → α) (parent : Nat → Nat)
    (hsound : ufParentSound val parent) (fuel x : Nat) :
    val (ufFindFuel parent fuel x) = val x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ f ih =>
    unfold ufFindFuel
    cases h : (parent x == x)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [ih (parent x), hsound x]
    · simp [h]

theorem thm_uf_findFuel_idem_at_root (parent : Nat → Nat) (fuel1 fuel2 x : Nat)
    (hroot : parent (ufFindFuel parent fuel1 x) = ufFindFuel parent fuel1 x) :
    ufFindFuel parent fuel2 (ufFindFuel parent fuel1 x) = ufFindFuel parent fuel1 x :=
  thm_uf_findFuel_root_fixed parent fuel2 _ hroot

/-- Path compression update `parent[x] := root` preserves semantic validity whenever
    `val root = val x`! -/
def ufSetParent (parent : Nat → Nat) (x target : Nat) : Nat → Nat :=
  fun k => if k == x then target else parent k

theorem thm_uf_path_compress_preserves_sound {α : Type} (val : Nat → α) (parent : Nat → Nat)
    (hsound : ufParentSound val parent) (fuel x : Nat) :
    ufParentSound val (ufSetParent parent x (ufFindFuel parent fuel x)) := by
  intro k
  unfold ufSetParent
  cases h : (k == x)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hsound k
  · have hkx : k = x := beq_iff_eq.mp h
    subst hkx
    simp only [↓reduceIte]
    exact thm_uf_findFuel_preserves_val val parent hsound fuel k

theorem thm_uf_union_preserves_sound {α : Type} (val : Nat → α) (parent : Nat → Nat)
    (hsound : ufParentSound val parent) (a b : Nat) (heq : val a = val b) :
    ufParentSound val (ufSetParent parent a b) := by
  intro k
  unfold ufSetParent
  cases h : (k == a)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hsound k
  · have hka : k = a := beq_iff_eq.mp h
    subst hka
    simp only [↓reduceIte]
    exact heq.symm

theorem thm_uf_same_rep_implies_val_eq {α : Type} (val : Nat → α) (parent : Nat → Nat)
    (hsound : ufParentSound val parent) (f1 f2 a b : Nat)
    (hrep : ufFindFuel parent f1 a = ufFindFuel parent f2 b) :
    val a = val b := by
  have ha := thm_uf_findFuel_preserves_val val parent hsound f1 a
  have hb := thm_uf_findFuel_preserves_val val parent hsound f2 b
  rw [← ha, hrep, hb]

theorem thm_uf_diseq_contradiction_sound {α : Type} (val : Nat → α) (parent : Nat → Nat)
    (hsound : ufParentSound val parent) (f1 f2 a b : Nat)
    (hrep : ufFindFuel parent f1 a = ufFindFuel parent f2 b)
    (hne : val a ≠ val b) : False :=
  hne (thm_uf_same_rep_implies_val_eq val parent hsound f1 f2 a b hrep)

/-- Cycle-safety theorem (matching our real bug fix in `egraph.taut` & `bv_opt.taut`):
    even on a 2-cycle `parent(0) = 1, parent(1) = 0`, `ufFindFuel` is total and terminates! -/
theorem thm_uf_cycle_safe_termination_control (fuel : Nat) :
    let cyc : Nat → Nat := fun x => if x == 0 then 1 else 0
    ufFindFuel cyc fuel 0 = 0 ∨ ufFindFuel cyc fuel 0 = 1 := by
  induction fuel with
  | zero => left; rfl
  | succ f ih =>
    dsimp only at ih ⊢
    have hboth : ∀ n, (ufFindFuel (fun x => if x == 0 then 1 else 0) n 0 = 0 ∨
                       ufFindFuel (fun x => if x == 0 then 1 else 0) n 0 = 1) ∧
                      (ufFindFuel (fun x => if x == 0 then 1 else 0) n 1 = 0 ∨
                       ufFindFuel (fun x => if x == 0 then 1 else 0) n 1 = 1) := by
      intro n
      induction n with
      | zero => exact ⟨Or.inl rfl, Or.inr rfl⟩
      | succ k ihk =>
        constructor
        · unfold ufFindFuel; simp only [beq_self_eq_true, ↓reduceIte]; exact ihk.2
        · unfold ufFindFuel; simp only [show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact ihk.1
    exact (hboth (f + 1)).1

/-- Proof-forest edge reversal soundness (`EGraph.link_proof_forest`): reversing a chain of
    undirected equalities `(a = b)` into `(b = a)` preserves semantic validity in every model! -/
def edgeChainValid {α : Type} (val : Nat → α) : List (Nat × Nat) → Prop
  | [] => True
  | (u, v) :: rest => val u = val v ∧ edgeChainValid val rest

def reverseEdges : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (u, v) :: rest => reverseEdges rest ++ [(v, u)]

theorem thm_edgeChainValid_append {α : Type} (val : Nat → α) (e1 e2 : List (Nat × Nat)) :
    edgeChainValid val (e1 ++ e2) ↔ edgeChainValid val e1 ∧ edgeChainValid val e2 := by
  induction e1 with
  | nil => simp [edgeChainValid]
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    simp only [List.cons_append, edgeChainValid, ih, and_assoc]

theorem thm_proof_forest_reroot_preserves_valid {α : Type} (val : Nat → α)
    (edges : List (Nat × Nat)) (hv : edgeChainValid val edges) :
    edgeChainValid val (reverseEdges edges) := by
  induction edges with
  | nil => trivial
  | cons hd tl ih =>
    rcases hd with ⟨u, v⟩
    rcases hv with ⟨huv, htl⟩
    simp only [reverseEdges]
    rw [thm_edgeChainValid_append]
    exact ⟨ih htl, huv.symm, trivial⟩

-- =========================================================================
-- 6. Farkas LIA Scaling, Strict/Equality Encoding & Integer Cut Soundness
--    (`formal_core/proof_cert.taut`, `formal_core/lia_terms.taut`)
-- =========================================================================

theorem thm_lia_strict_lt_iff_le_add_one (a b : Int) :
    a < b ↔ a + 1 - b ≤ 0 := by
  omega

theorem thm_lia_eq_iff_le_and_ge (a b : Int) :
    a = b ↔ (a - b ≤ 0 ∧ b - a ≤ 0) := by
  omega

theorem thm_lia_nonneg_scale_le_zero (c v : Int) (hc : 0 ≤ c) (hv : v ≤ 0) :
    c * v ≤ 0 := by
  have hneg : 0 ≤ -v := by omega
  have hmul : 0 ≤ c * (-v) := Int.mul_nonneg hc hneg
  rw [Int.mul_neg] at hmul
  omega

theorem thm_lia_sum_le_zero (v1 v2 : Int) (h1 : v1 ≤ 0) (h2 : v2 ≤ 0) :
    v1 + v2 ≤ 0 := by
  omega

theorem thm_lia_contradiction_of_pos_le_zero (d : Int) (hd : 0 < d) (hle : d ≤ 0) :
    False := by
  omega

/-- Integer tightening cut (`Omega` / Gomory cut): if `c > 0` divides `v` (`v = c * k`) and
    `v ≤ b`, then `k ≤ b / c` (using Euclidean floor division `Int.ediv`). -/
theorem thm_lia_gcd_div_cut_sound (c k b : Int) (hc : 0 < c) (hle : c * k ≤ b) :
    k ≤ b / c := by
  have h1 : (c * k) / c ≤ b / c := Int.ediv_le_ediv hc hle
  have hcne : c ≠ 0 := by omega
  rw [Int.mul_ediv_cancel_left k hcne] at h1
  exact h1

/-- Integer branch completeness (`Omega` case split): for any integer expression `v` and bound `k`,
    either `v ≤ k` or `v ≥ k + 1` (no real gap between `k` and `k + 1`!). -/
theorem thm_lia_int_branch_complete (v k : Int) :
    v ≤ k ∨ k + 1 ≤ v := by
  omega

/-- Negative control: Farkas constant `d = 0` is NOT a refutation (satisfied by `x = 0` for `0 ≤ 0`). -/
theorem thm_lia_zero_rhs_not_refutation_control :
    (0 : Int) ≤ 0 ∧ ¬ ((0 : Int) > 0) := by
  omega

-- =========================================================================
-- 7. Bounded Open-Addressing Probes, Epoch Caches & Append-Only Arenas
--    (`formal_base/{name,level}.taut`, `lean_kernel/{expr,kcache,axioms,expr_ops}.taut`)
-- =========================================================================

/-- Bounded open-addressing slot step `(slot + 1) % cap` is strictly `< cap` for any `cap > 0`. -/
theorem thm_open_addr_next_slot_in_bounds (slot cap : Nat) (hcap : cap > 0) :
    (slot + 1) % cap < cap :=
  Nat.mod_lt (slot + 1) hcap

theorem thm_open_addr_hash_slot_in_bounds (h cap : Nat) (hcap : cap > 0) :
    h % cap < cap :=
  Nat.mod_lt h hcap

/-- Power-of-two bitmask indexing: for `cap = 2^k` (`k ≥ 1`), `h &&& (cap - 1) < cap`. -/
theorem thm_pow2_mask_in_bounds (h k : Nat) :
    (h &&& (2 ^ k - 1)) < 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt h (Nat.two_pow_pos k)

/-- Bounded open-addressing probe search model mirroring our real DoS bug fixes in
    `NameArena`, `LevelArena`, `LocalExprMemo`, and `ExprArena.memo_get`. -/
def probeLoop (cap : Nat) (keys : Nat → Option Nat) (target : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | rem + 1, slot =>
    match keys slot with
    | none => none
    | some k =>
      if k == target then some slot
      else probeLoop cap keys target rem ((slot + 1) % cap)

theorem thm_probeLoop_terminates_on_full_table (cap : Nat) (target slot : Nat) :
    probeLoop cap (fun _ => some (target + 1)) target cap slot = none := by
  have haux : ∀ rem s, probeLoop cap (fun _ => some (target + 1)) target rem s = none := by
    intro rem
    induction rem with
    | zero => intro _; rfl
    | succ r ih =>
      intro s
      unfold probeLoop
      have hne : (target + 1 == target) = false := beq_false_of_ne (by omega)
      simp [hne, ih]
  exact haux cap slot

theorem thm_probeLoop_finds_at_slot0 (cap : Nat) (keys : Nat → Option Nat)
    (target slot : Nat) (hcap : cap > 0) (hhit : keys slot = some target) :
    probeLoop cap keys target cap slot = some slot := by
  cases cap with
  | zero => omega
  | succ c => simp [probeLoop, hhit]

theorem thm_probeLoop_returns_matching_key (cap : Nat) (keys : Nat → Option Nat)
    (target rem slot res : Nat) (h : probeLoop cap keys target rem slot = some res) :
    keys res = some target := by
  induction rem generalizing slot with
  | zero => simp [probeLoop] at h
  | succ r ih =>
    unfold probeLoop at h
    cases hk : keys slot with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      cases heq : (k == target) with
      | true =>
        simp only [heq, ↓reduceIte, Option.some.injEq] at h
        subst h
        have hkt : k = target := beq_iff_eq.mp heq
        subst hkt
        exact hk
      | false =>
        simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        exact ih _ h

/-- Epoch-stamped cache O(1) invalidation model mirroring `IntCache` / `FastIntCache` / `FastPairCache`. -/
structure EpochSlot where
  epoch : Nat
  key : Nat
  val : Nat
  deriving DecidableEq

def epochGet (curEpoch : Nat) (slot : EpochSlot) (k : Nat) : Option Nat :=
  if slot.epoch == curEpoch && slot.key == k then some slot.val else none

theorem thm_epoch_bump_invalidates_stale (curEpoch : Nat) (slot : EpochSlot) (k : Nat)
    (hstale : slot.epoch < curEpoch + 1) :
    epochGet (curEpoch + 1) slot k = none := by
  unfold epochGet
  have hne : (slot.epoch == curEpoch + 1) = false := beq_false_of_ne (by omega)
  simp [hne]

theorem thm_epoch_write_then_read_exact (curEpoch k v : Nat) :
    epochGet curEpoch { epoch := curEpoch, key := k, val := v } k = some v := by
  simp [epochGet]

theorem thm_epoch_wrong_key_misses (curEpoch k1 k2 v : Nat) (hne : k1 ≠ k2) :
    epochGet curEpoch { epoch := curEpoch, key := k1, val := v } k2 = none := by
  unfold epochGet
  have hbeq : (k1 == k2) = false := beq_false_of_ne hne
  simp [hbeq]

/-- Append-only arena prefix preservation: pushing new nodes NEVER mutates any existing ID `< xs.length`. -/
theorem thm_arena_append_preserves_existing {α : Type} (xs ys : List α) (i : Nat)
    (hi : i < xs.length) :
    (xs ++ ys)[i]? = some (xs[i]'hi) := by
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi]

theorem thm_arena_append_len_monotone {α : Type} (xs ys : List α) :
    xs.length ≤ (xs ++ ys).length := by
  simp [List.length_append]

-- =========================================================================
-- 8. Fail-Closed Hygiene & `A-12` Per-Package Proof-Coverage Ratchet Soundness
--    (`formal_base/ndjson.taut`, `lean_pkg/verifier.taut`,
--     `lean_exec/exec.taut`, `tools/check_proof_coverage/main.taut`)
-- =========================================================================

/-- `JsonCursor.span_eq` strict bounds gate mirroring our real bug fix in `formal_base/ndjson.taut`. -/
def spanInBounds (startIdx endIdx bufLen : Nat) : Bool :=
  startIdx ≤ endIdx && endIdx ≤ bufLen

theorem thm_span_oob_rejected (s e n : Nat) (hoob : e > n) :
    spanInBounds s e n = false := by
  unfold spanInBounds
  have h : ¬ (e ≤ n) := by omega
  simp [h]

theorem thm_span_inverted_rejected (s e n : Nat) (hinv : s > e) :
    spanInBounds s e n = false := by
  unfold spanInBounds
  have h : ¬ (s ≤ e) := by omega
  simp [h]

/-- Symlink / empty-path guard mirroring our real bug fix in `lean_pkg/verifier.taut::reject_if_symlink`
    and `lean_exec/exec.taut::exec_reject_symlink`. -/
def isSafePathInput (path : String) (isSymlink : Bool) : Bool :=
  !path.isEmpty && !isSymlink

theorem thm_symlink_guard_rejects_empty :
    isSafePathInput "" false = false := by
  decide

theorem thm_symlink_guard_rejects_symlink (p : String) :
    isSafePathInput p true = false := by
  simp [isSafePathInput]

/-- `A-12` Per-Package 100% Proof-Coverage Lock & Shrink-Only Allowlist Ratchet specification
    mirroring `tools/check_proof_coverage/main.taut` and `verify/proof_coverage_allowlist.txt`. -/
structure LockedPkg where
  pkg : String
  ffiMax : Nat
  deriving DecidableEq

structure AllowEntry where
  pkg : String
  fnName : String
  deriving DecidableEq

structure CoveragePolicy where
  locked100 : List LockedPkg
  allowlist : List AllowEntry
  deriving DecidableEq

structure PkgMeasurement where
  pkg : String
  uncoveredSafe : List String
  ffiCount : Nat
  deriving DecidableEq

def lookupLocked (pol : CoveragePolicy) (pkg : String) : Option Nat :=
  match pol.locked100.find? (fun lp => lp.pkg == pkg) with
  | some lp => some lp.ffiMax
  | none => none

/-- Checks whether a measured package satisfies `pol` (fail-closed):
    - If `pkg` is `LOCKED_100 (ffi_max=M)`: `uncoveredSafe` MUST be `[]` AND `ffiCount ≤ M`.
    - Otherwise: EVERY uncovered function MUST be explicitly named in `pol.allowlist`
      (and any new `< 100%` package with unallowlisted functions FAILS CLOSED). -/
def checkMeasurementAgainstPolicy (pol : CoveragePolicy) (m : PkgMeasurement) : Bool :=
  match lookupLocked pol m.pkg with
  | some ffiMax => m.uncoveredSafe.isEmpty && (m.ffiCount ≤ ffiMax)
  | none =>
    m.uncoveredSafe.all (fun fn => pol.allowlist.contains { pkg := m.pkg, fnName := fn })

/-- Checks that `newPol` is a strictly monotonic improvement over `oldPol` (`A-12` ratchet):
    1. Every `LOCKED_100` package in `oldPol` MUST remain `LOCKED_100` in `newPol` with `ffiMax' ≤ ffiMax`.
    2. Every `ALLOWLIST` entry in `newPol` MUST already exist in `oldPol` (allowlist may ONLY shrink!). -/
def checkRatchetMonotone (oldPol newPol : CoveragePolicy) : Bool :=
  oldPol.locked100.all (fun lp =>
    match lookupLocked newPol lp.pkg with
    | some newMax => newMax ≤ lp.ffiMax
    | none => false) &&
  newPol.allowlist.all (fun ae => oldPol.allowlist.contains ae)

theorem thm_ratchet_locked100_rejects_any_uncovered_fn
    (pol : CoveragePolicy) (m : PkgMeasurement) (ffiMax : Nat) (fn : String) (rest : List String)
    (hl : lookupLocked pol m.pkg = some ffiMax)
    (hu : m.uncoveredSafe = fn :: rest) :
    checkMeasurementAgainstPolicy pol m = false := by
  simp [checkMeasurementAgainstPolicy, hl, hu]

theorem thm_ratchet_locked100_rejects_excess_ffi
    (pol : CoveragePolicy) (m : PkgMeasurement) (ffiMax : Nat)
    (hl : lookupLocked pol m.pkg = some ffiMax)
    (hgt : m.ffiCount > ffiMax) :
    checkMeasurementAgainstPolicy pol m = false := by
  unfold checkMeasurementAgainstPolicy
  rw [hl]
  have hnotle : ¬ (m.ffiCount ≤ ffiMax) := by omega
  simp [hnotle]

theorem thm_ratchet_locked100_accepts_full_safe_coverage
    (pol : CoveragePolicy) (m : PkgMeasurement) (ffiMax : Nat)
    (hl : lookupLocked pol m.pkg = some ffiMax)
    (h0 : m.uncoveredSafe = []) (hffi : m.ffiCount ≤ ffiMax) :
    checkMeasurementAgainstPolicy pol m = true := by
  simp [checkMeasurementAgainstPolicy, hl, h0, hffi]

theorem thm_ratchet_rejects_unallowlisted_fn_or_new_partial_pkg
    (pol : CoveragePolicy) (m : PkgMeasurement) (fn : String)
    (hnl : lookupLocked pol m.pkg = none)
    (hmem : fn ∈ m.uncoveredSafe)
    (hnot : pol.allowlist.contains { pkg := m.pkg, fnName := fn } = false) :
    checkMeasurementAgainstPolicy pol m = false := by
  unfold checkMeasurementAgainstPolicy
  rw [hnl]
  cases ha : m.uncoveredSafe.all (fun f => pol.allowlist.contains { pkg := m.pkg, fnName := f }) with
  | false => rfl
  | true =>
    have ht := List.all_eq_true.mp ha fn hmem
    rw [hnot] at ht
    cases ht

theorem thm_ratchet_rejects_allowlist_growth
    (oldPol newPol : CoveragePolicy) (ae : AllowEntry)
    (hmem : ae ∈ newPol.allowlist)
    (hnew : oldPol.allowlist.contains ae = false) :
    checkRatchetMonotone oldPol newPol = false := by
  unfold checkRatchetMonotone
  have hall : newPol.allowlist.all (fun e => oldPol.allowlist.contains e) = false := by
    cases ha : newPol.allowlist.all (fun e => oldPol.allowlist.contains e) with
    | false => rfl
    | true =>
      have ht := List.all_eq_true.mp ha ae hmem
      rw [hnew] at ht
      cases ht
  rw [hall]
  simp

theorem thm_ratchet_rejects_locked100_downgrade
    (oldPol newPol : CoveragePolicy) (lp : LockedPkg)
    (hmem : lp ∈ oldPol.locked100)
    (hdowngraded : lookupLocked newPol lp.pkg = none) :
    checkRatchetMonotone oldPol newPol = false := by
  unfold checkRatchetMonotone
  have hall : oldPol.locked100.all (fun x =>
      match lookupLocked newPol x.pkg with | some m => m ≤ x.ffiMax | none => false) = false := by
    cases ha : oldPol.locked100.all (fun x =>
        match lookupLocked newPol x.pkg with | some m => m ≤ x.ffiMax | none => false) with
    | false => rfl
    | true =>
      have ht := List.all_eq_true.mp ha lp hmem
      rw [hdowngraded] at ht
      cases ht
  rw [hall]
  simp

theorem thm_ratchet_rejects_raised_ffi_max
    (oldPol newPol : CoveragePolicy) (lp : LockedPkg) (newMax : Nat)
    (hmem : lp ∈ oldPol.locked100)
    (hl : lookupLocked newPol lp.pkg = some newMax)
    (hraised : newMax > lp.ffiMax) :
    checkRatchetMonotone oldPol newPol = false := by
  unfold checkRatchetMonotone
  have hall : oldPol.locked100.all (fun x =>
      match lookupLocked newPol x.pkg with | some m => m ≤ x.ffiMax | none => false) = false := by
    cases ha : oldPol.locked100.all (fun x =>
        match lookupLocked newPol x.pkg with | some m => m ≤ x.ffiMax | none => false) with
    | false => rfl
    | true =>
      have ht := List.all_eq_true.mp ha lp hmem
      rw [hl] at ht
      simp only [decide_eq_true_eq] at ht
      omega
  rw [hall]
  simp

theorem thm_ratchet_shrink_allowlist_passes (lp : LockedPkg) (a1 a2 : AllowEntry) :
    checkRatchetMonotone
      { locked100 := [lp], allowlist := [a1, a2] }
      { locked100 := [lp], allowlist := [a2] } = true := by
  simp [checkRatchetMonotone, lookupLocked]

theorem thm_ratchet_promote_to_locked100_passes (lp1 lp2 : LockedPkg) (a1 : AllowEntry) :
    checkRatchetMonotone
      { locked100 := [lp1], allowlist := [a1] }
      { locked100 := [lp1, lp2], allowlist := [] } = true := by
  simp [checkRatchetMonotone, lookupLocked]

theorem thm_ratchet_lower_ffi_max_passes (pkg : String) (m1 m2 : Nat) (hle : m2 ≤ m1) :
    checkRatchetMonotone
      { locked100 := [{ pkg := pkg, ffiMax := m1 }], allowlist := [] }
      { locked100 := [{ pkg := pkg, ffiMax := m2 }], allowlist := [] } = true := by
  simp [checkRatchetMonotone, lookupLocked, hle]

end KernelAndSolverAlgebra

-- =========================================================================
-- Exhaustive Axiom Audit (strictly standard Lean axioms only, 0 sorry)
-- =========================================================================
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_comm
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_assoc
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_idem
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_zero_left
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_zero_right
#print axioms KernelAndSolverAlgebra.thm_ulvl_succ_max_dist
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_absorb_right
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_absorb_left
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_succ_self
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_self_succ
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_zero_right
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_zero_left
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_one_left
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_succ_right
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_idem
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_left_absorb
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_le_max
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_eq_zero_iff
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_succ_pos
#print axioms KernelAndSolverAlgebra.thm_ulvl_le_refl
#print axioms KernelAndSolverAlgebra.thm_ulvl_le_trans
#print axioms KernelAndSolverAlgebra.thm_ulvl_le_antisymm
#print axioms KernelAndSolverAlgebra.thm_ulvl_zero_le
#print axioms KernelAndSolverAlgebra.thm_ulvl_le_succ
#print axioms KernelAndSolverAlgebra.thm_ulvl_succ_mono
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_le_left
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_le_right
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_lub
#print axioms KernelAndSolverAlgebra.thm_ulvl_max_mono
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_mono_left
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_mono_right
#print axioms KernelAndSolverAlgebra.thm_ulvl_subst_id
#print axioms KernelAndSolverAlgebra.thm_ulvl_subst_unused
#print axioms KernelAndSolverAlgebra.thm_ulvl_subst_eval
#print axioms KernelAndSolverAlgebra.thm_ulvl_subst_preserves_le
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_not_comm_control
#print axioms KernelAndSolverAlgebra.thm_ulvl_imax_ne_max_control
#print axioms KernelAndSolverAlgebra.thm_db_shift_zero
#print axioms KernelAndSolverAlgebra.thm_db_shift_compose
#print axioms KernelAndSolverAlgebra.thm_db_shift_closed_id
#print axioms KernelAndSolverAlgebra.thm_db_shift_lbr_bound
#print axioms KernelAndSolverAlgebra.thm_db_shift_preserves_hasFVar
#print axioms KernelAndSolverAlgebra.thm_db_inst1_closed_id
#print axioms KernelAndSolverAlgebra.thm_db_inst1_lbr_bound
#print axioms KernelAndSolverAlgebra.thm_db_inst1_closes_single_bvar
#print axioms KernelAndSolverAlgebra.thm_db_abstract1_absent_shift
#print axioms KernelAndSolverAlgebra.thm_db_abstract1_absent_closed_id
#print axioms KernelAndSolverAlgebra.thm_db_abstract1_removes_fvar
#print axioms KernelAndSolverAlgebra.thm_db_inst1_abstract1_roundtrip
#print axioms KernelAndSolverAlgebra.thm_db_abstract1_inst1_roundtrip
#print axioms KernelAndSolverAlgebra.thm_db_abstract1_lbr_bound
#print axioms KernelAndSolverAlgebra.thm_db_inst1_preserves_absent_fvar
#print axioms KernelAndSolverAlgebra.thm_db_abstract1_hits_fvar_control
#print axioms KernelAndSolverAlgebra.thm_db_inst1_hits_bvar_control
#print axioms KernelAndSolverAlgebra.thm_positivity_accepts_non_occurring
#print axioms KernelAndSolverAlgebra.thm_positivity_accepts_direct_ind
#print axioms KernelAndSolverAlgebra.thm_positivity_accepts_positive_arrow
#print axioms KernelAndSolverAlgebra.thm_positivity_rejects_negative_occurrence_control
#print axioms KernelAndSolverAlgebra.thm_positivity_rejects_double_negative_control
#print axioms KernelAndSolverAlgebra.thm_flags320_type_always_large_elim
#print axioms KernelAndSolverAlgebra.thm_flags320_rejects_prop_or_large_elim_control
#print axioms KernelAndSolverAlgebra.thm_flags320_rejects_rec_eta_control
#print axioms KernelAndSolverAlgebra.thm_flags320_rejects_indexed_proj_control
#print axioms KernelAndSolverAlgebra.thm_flags320_rejects_nonzero_field_k_control
#print axioms KernelAndSolverAlgebra.thm_flags320_accepts_eq_k_rule
#print axioms KernelAndSolverAlgebra.thm_flags320_accepts_prod_eta
#print axioms KernelAndSolverAlgebra.thm_flags320_accepts_false_empty_large_elim
#print axioms KernelAndSolverAlgebra.thm_iota_dispatch_exact_arity
#print axioms KernelAndSolverAlgebra.thm_iota_dispatch_wrong_arity_fails_closed
#print axioms KernelAndSolverAlgebra.thm_iota_dispatch_unknown_ctor_fails_closed
#print axioms KernelAndSolverAlgebra.thm_nat_offset_cancel_iff
#print axioms KernelAndSolverAlgebra.thm_nat_offset_one_rem_zero
#print axioms KernelAndSolverAlgebra.thm_nat_offset_rem_le
#print axioms KernelAndSolverAlgebra.thm_nat_offset_same_base_iff
#print axioms KernelAndSolverAlgebra.thm_dimacs_valid_neg_in_range
#print axioms KernelAndSolverAlgebra.thm_dimacs_valid_neg_ne_self
#print axioms KernelAndSolverAlgebra.thm_dimacs_valid_abs_pos
#print axioms KernelAndSolverAlgebra.thm_dimacs_int64_min_neg_overflow_control
#print axioms KernelAndSolverAlgebra.thm_dimacs_zero_invalid_control
#print axioms KernelAndSolverAlgebra.thm_dlit_neg_neg
#print axioms KernelAndSolverAlgebra.thm_dlit_eval_neg
#print axioms KernelAndSolverAlgebra.thm_dclause_eval_singleton
#print axioms KernelAndSolverAlgebra.thm_dclause_eval_mem_true
#print axioms KernelAndSolverAlgebra.thm_dclause_eval_false_forall
#print axioms KernelAndSolverAlgebra.thm_dclause_tautology_always_true
#print axioms KernelAndSolverAlgebra.thm_dclause_subsumed_sound
#print axioms KernelAndSolverAlgebra.thm_dformula_append_eval
#print axioms KernelAndSolverAlgebra.thm_dformula_subset_monotone
#print axioms KernelAndSolverAlgebra.thm_partial_eval_agrees_with_total
#print axioms KernelAndSolverAlgebra.thm_2wl_true_watch_satisfies_clause
#print axioms KernelAndSolverAlgebra.thm_2wl_unit_forcing_sound
#print axioms KernelAndSolverAlgebra.thm_2wl_all_false_conflict_sound
#print axioms KernelAndSolverAlgebra.thm_rup_chain_preserves_models
#print axioms KernelAndSolverAlgebra.thm_lrat_rup_empty_clause_proves_unsat
#print axioms KernelAndSolverAlgebra.thm_uf_findFuel_zero
#print axioms KernelAndSolverAlgebra.thm_uf_findFuel_root_fixed
#print axioms KernelAndSolverAlgebra.thm_uf_findFuel_preserves_val
#print axioms KernelAndSolverAlgebra.thm_uf_findFuel_idem_at_root
#print axioms KernelAndSolverAlgebra.thm_uf_path_compress_preserves_sound
#print axioms KernelAndSolverAlgebra.thm_uf_union_preserves_sound
#print axioms KernelAndSolverAlgebra.thm_uf_same_rep_implies_val_eq
#print axioms KernelAndSolverAlgebra.thm_uf_diseq_contradiction_sound
#print axioms KernelAndSolverAlgebra.thm_uf_cycle_safe_termination_control
#print axioms KernelAndSolverAlgebra.thm_edgeChainValid_append
#print axioms KernelAndSolverAlgebra.thm_proof_forest_reroot_preserves_valid
#print axioms KernelAndSolverAlgebra.thm_lia_strict_lt_iff_le_add_one
#print axioms KernelAndSolverAlgebra.thm_lia_eq_iff_le_and_ge
#print axioms KernelAndSolverAlgebra.thm_lia_nonneg_scale_le_zero
#print axioms KernelAndSolverAlgebra.thm_lia_sum_le_zero
#print axioms KernelAndSolverAlgebra.thm_lia_contradiction_of_pos_le_zero
#print axioms KernelAndSolverAlgebra.thm_lia_gcd_div_cut_sound
#print axioms KernelAndSolverAlgebra.thm_lia_int_branch_complete
#print axioms KernelAndSolverAlgebra.thm_lia_zero_rhs_not_refutation_control
#print axioms KernelAndSolverAlgebra.thm_open_addr_next_slot_in_bounds
#print axioms KernelAndSolverAlgebra.thm_open_addr_hash_slot_in_bounds
#print axioms KernelAndSolverAlgebra.thm_pow2_mask_in_bounds
#print axioms KernelAndSolverAlgebra.thm_probeLoop_terminates_on_full_table
#print axioms KernelAndSolverAlgebra.thm_probeLoop_finds_at_slot0
#print axioms KernelAndSolverAlgebra.thm_probeLoop_returns_matching_key
#print axioms KernelAndSolverAlgebra.thm_epoch_bump_invalidates_stale
#print axioms KernelAndSolverAlgebra.thm_epoch_write_then_read_exact
#print axioms KernelAndSolverAlgebra.thm_epoch_wrong_key_misses
#print axioms KernelAndSolverAlgebra.thm_arena_append_preserves_existing
#print axioms KernelAndSolverAlgebra.thm_arena_append_len_monotone
#print axioms KernelAndSolverAlgebra.thm_span_oob_rejected
#print axioms KernelAndSolverAlgebra.thm_span_inverted_rejected
#print axioms KernelAndSolverAlgebra.thm_symlink_guard_rejects_empty
#print axioms KernelAndSolverAlgebra.thm_symlink_guard_rejects_symlink
#print axioms KernelAndSolverAlgebra.thm_ratchet_locked100_rejects_any_uncovered_fn
#print axioms KernelAndSolverAlgebra.thm_ratchet_locked100_rejects_excess_ffi
#print axioms KernelAndSolverAlgebra.thm_ratchet_locked100_accepts_full_safe_coverage
#print axioms KernelAndSolverAlgebra.thm_ratchet_rejects_unallowlisted_fn_or_new_partial_pkg
#print axioms KernelAndSolverAlgebra.thm_ratchet_rejects_allowlist_growth
#print axioms KernelAndSolverAlgebra.thm_ratchet_rejects_locked100_downgrade
#print axioms KernelAndSolverAlgebra.thm_ratchet_rejects_raised_ffi_max
#print axioms KernelAndSolverAlgebra.thm_ratchet_shrink_allowlist_passes
#print axioms KernelAndSolverAlgebra.thm_ratchet_promote_to_locked100_passes
#print axioms KernelAndSolverAlgebra.thm_ratchet_lower_ffi_max_passes
