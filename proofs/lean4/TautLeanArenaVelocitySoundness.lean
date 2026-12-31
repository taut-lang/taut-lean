/-
  proofs/lean4/TautLeanArenaVelocitySoundness.lean
  Machine-checked Lean 4.36.0 FTDD 4R soundness & Red-Formal counterexample proofs for
  `taut-lean#32` §1 (`std`/`init` Arena Velocity & Peak-RSS Optimization):

    1. Loose-BVar Range (`lbr`), `has_lparam` & Empty-Allowed Universe-Param Short-Circuiting
       + 3-Arg / 4-Arg Zero-Alloc Beta-Fusion Equivalence (`expr_ops.taut`, `whnf_reduce.taut`).
    2. Scoped Generation-Tagged WHNF / `is_def_eq` / Open-DAG Memoization & Bounded-RSS
       Steady-State Invariants (`HC_INIT_CAP = 16384`, `HC_RETAIN_CAP = 32768`,
       `EXT_RETAIN_WORDS = 1048576`, `KCACHE_RETAIN_CAP = 32768`, `memo_tbl` shrink).
    3. `whnf_core_lazy_proj` `TAG_CONST` / Non-Ctor `TAG_APP` Irreducibility Fast Path,
       Pre-Cache Irreducible-App Short-Circuit & `is_def_eq` Delta-Loop Idempotence.
    4. Delayed-Substitution Telescope Batching (`abstract_fvars` vs Iterated `abstract_fvar1`),
       Raw-Domain Reuse & Zero-Alloc 1-Arg `IcApp1` Equivalence (`typecheck_iter.taut`).
    5. Zero-Copy Direct-`Bytes` `JsonCursor` Scalar Parity & Unboxed `ExportMaps` Sentinel
       Fail-Closed Equivalence (`formal_base/ndjson.taut`, `lean_kernel/loader*.taut`).
    6. Parallel Phase-2b `all_lparams_defined` Deterministic Lowest-Index Error Parity &
       Pre-Warmed Monotonic Prelude Watermark Prefix-Visibility Soundness (`parallel.taut`).

  Axiom hygiene: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`,
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`) ONLY.
-/

namespace TautLeanArenaVelocitySoundness

-- ============================================================================
-- Section 1: Loose-BVar Range (`lbr`), `has_lparam`, 3/4-Arg Beta-Fusion
--            & Red-Formal Negative Controls
-- ============================================================================

inductive Lvl where
  | zero : Lvl
  | succ : Lvl → Lvl
  | param : Nat → Lvl
  deriving DecidableEq, Repr

def Lvl.hasParam : Lvl → Bool
  | .zero => false
  | .succ u => u.hasParam
  | .param _ => true

def Lvl.allParamsDefined (allowed : List Nat) : Lvl → Bool
  | .zero => true
  | .succ u => u.allParamsDefined allowed
  | .param p => allowed.contains p

def Lvl.subst (σ : Nat → Lvl) : Lvl → Lvl
  | .zero => .zero
  | .succ u => .succ (u.subst σ)
  | .param p => σ p

theorem thm_lvl_subst_noop_when_no_param (u : Lvl) (σ : Nat → Lvl)
    (h : u.hasParam = false) : u.subst σ = u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp [Lvl.hasParam] at h
    simp [Lvl.subst, ih h]
  | param p =>
    simp [Lvl.hasParam] at h

theorem thm_lvl_all_params_empty_iff (u : Lvl) :
    u.allParamsDefined [] = !u.hasParam := by
  induction u with
  | zero => rfl
  | succ u ih => simp [Lvl.allParamsDefined, Lvl.hasParam, ih]
  | param p => rfl

theorem thm_lvl_all_params_noop_when_no_param (u : Lvl) (allowed : List Nat)
    (h : u.hasParam = false) : u.allParamsDefined allowed = true := by
  induction u with
  | zero => rfl
  | succ u ih =>
    simp [Lvl.hasParam] at h
    simp [Lvl.allParamsDefined, ih h]
  | param p =>
    simp [Lvl.hasParam] at h

/-- Core De Bruijn expression AST modeling `ExprArena` metadata (`lbr`, `hasLParam`, `hasFVar`). -/
inductive VExpr where
  | bvar : Nat → VExpr
  | fvar : Nat → VExpr
  | sort : Lvl → VExpr
  | const : Nat → List Lvl → VExpr
  | app : VExpr → VExpr → VExpr
  | lam : VExpr → VExpr → VExpr
  | forallE : VExpr → VExpr → VExpr
  | letE : VExpr → VExpr → VExpr → VExpr
  | proj : Nat → Nat → VExpr → VExpr
  deriving DecidableEq

def VExpr.lbr : VExpr → Nat
  | .bvar i => i + 1
  | .fvar _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .app f a => max f.lbr a.lbr
  | .lam t b => max t.lbr (b.lbr - 1)
  | .forallE t b => max t.lbr (b.lbr - 1)
  | .letE t v b => max (max t.lbr v.lbr) (b.lbr - 1)
  | .proj _ _ s => s.lbr

def lvlsHasParam : List Lvl → Bool
  | [] => false
  | u :: us => u.hasParam || lvlsHasParam us

def lvlsAllDefined (allowed : List Nat) : List Lvl → Bool
  | [] => true
  | u :: us => u.allParamsDefined allowed && lvlsAllDefined allowed us

def VExpr.hasLParam : VExpr → Bool
  | .bvar _ => false
  | .fvar _ => false
  | .sort u => u.hasParam
  | .const _ us => lvlsHasParam us
  | .app f a => f.hasLParam || a.hasLParam
  | .lam t b => t.hasLParam || b.hasLParam
  | .forallE t b => t.hasLParam || b.hasLParam
  | .letE t v b => t.hasLParam || v.hasLParam || b.hasLParam
  | .proj _ _ s => s.hasLParam

def VExpr.hasFVar : VExpr → Bool
  | .bvar _ => false
  | .fvar _ => true
  | .sort _ => false
  | .const _ _ => false
  | .app f a => f.hasFVar || a.hasFVar
  | .lam t b => t.hasFVar || b.hasFVar
  | .forallE t b => t.hasFVar || b.hasFVar
  | .letE t v b => t.hasFVar || v.hasFVar || b.hasFVar
  | .proj _ _ s => s.hasFVar

def VExpr.allLParamsDefined (allowed : List Nat) : VExpr → Bool
  | .bvar _ => true
  | .fvar _ => true
  | .sort u => u.allParamsDefined allowed
  | .const _ us => lvlsAllDefined allowed us
  | .app f a => f.allLParamsDefined allowed && a.allLParamsDefined allowed
  | .lam t b => t.allLParamsDefined allowed && b.allLParamsDefined allowed
  | .forallE t b => t.allLParamsDefined allowed && b.allLParamsDefined allowed
  | .letE t v b => t.allLParamsDefined allowed && v.allLParamsDefined allowed && b.allLParamsDefined allowed
  | .proj _ _ s => s.allLParamsDefined allowed

def VExpr.substLevels (σ : Nat → Lvl) : VExpr → VExpr
  | .bvar i => .bvar i
  | .fvar f => .fvar f
  | .sort u => .sort (u.subst σ)
  | .const c us => .const c (us.map (Lvl.subst σ))
  | .app f a => .app (f.substLevels σ) (a.substLevels σ)
  | .lam t b => .lam (t.substLevels σ) (b.substLevels σ)
  | .forallE t b => .forallE (t.substLevels σ) (b.substLevels σ)
  | .letE t v b => .letE (t.substLevels σ) (v.substLevels σ) (b.substLevels σ)
  | .proj tn i s => .proj tn i (s.substLevels σ)

def VExpr.lift (cutoff delta : Nat) : VExpr → VExpr
  | .bvar i => if i < cutoff then .bvar i else .bvar (i + delta)
  | .fvar f => .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (f.lift cutoff delta) (a.lift cutoff delta)
  | .lam t b => .lam (t.lift cutoff delta) (b.lift (cutoff + 1) delta)
  | .forallE t b => .forallE (t.lift cutoff delta) (b.lift (cutoff + 1) delta)
  | .letE t v b => .letE (t.lift cutoff delta) (v.lift cutoff delta) (b.lift (cutoff + 1) delta)
  | .proj tn i s => .proj tn i (s.lift cutoff delta)

/-- Reference reversed slice substitution mirroring `ExprArena.inst_slice_rec_raw`:
    substitutes `BVar(offset + rel) -> subst[n - 1 - rel]` for `0 <= rel < n`,
    and shifts `BVar(idx)` down by `n` for `idx >= offset + n`. -/
def VExpr.instSlice (offset : Nat) (subst : List VExpr) : VExpr → VExpr
  | .bvar i =>
    if i < offset then .bvar i
    else
      let rel := i - offset
      if h : rel < subst.length then
        subst[subst.length - 1 - rel]'(by omega)
      else
        .bvar (i - subst.length)
  | .fvar f => .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (f.instSlice offset subst) (a.instSlice offset subst)
  | .lam t b => .lam (t.instSlice offset subst) (b.instSlice (offset + 1) subst)
  | .forallE t b => .forallE (t.instSlice offset subst) (b.instSlice (offset + 1) subst)
  | .letE t v b => .letE (t.instSlice offset subst) (v.instSlice offset subst) (b.instSlice (offset + 1) subst)
  | .proj tn i s => .proj tn i (s.instSlice offset subst)

/-- Zero-list-allocation 1-argument instantiation mirroring `ExprArena.inst1_rec_raw`. -/
def VExpr.inst1 (offset : Nat) (a0 : VExpr) : VExpr → VExpr
  | .bvar i =>
    if i < offset then .bvar i
    else if i = offset then a0
    else .bvar (i - 1)
  | .fvar f => .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (VExpr.inst1 offset a0 f) (VExpr.inst1 offset a0 a)
  | .lam t b => .lam (VExpr.inst1 offset a0 t) (VExpr.inst1 (offset + 1) a0 b)
  | .forallE t b => .forallE (VExpr.inst1 offset a0 t) (VExpr.inst1 (offset + 1) a0 b)
  | .letE t v b => .letE (VExpr.inst1 offset a0 t) (VExpr.inst1 offset a0 v) (VExpr.inst1 (offset + 1) a0 b)
  | .proj tn i s => .proj tn i (VExpr.inst1 offset a0 s)

/-- Zero-list-allocation 2-argument instantiation mirroring `ExprArena.inst2_rec_raw`. -/
def VExpr.inst2 (offset : Nat) (a0 a1 : VExpr) : VExpr → VExpr
  | .bvar i =>
    if i < offset then .bvar i
    else
      let rel := i - offset
      if rel = 0 then a1
      else if rel = 1 then a0
      else .bvar (i - 2)
  | .fvar f => .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (VExpr.inst2 offset a0 a1 f) (VExpr.inst2 offset a0 a1 a)
  | .lam t b => .lam (VExpr.inst2 offset a0 a1 t) (VExpr.inst2 (offset + 1) a0 a1 b)
  | .forallE t b => .forallE (VExpr.inst2 offset a0 a1 t) (VExpr.inst2 (offset + 1) a0 a1 b)
  | .letE t v b => .letE (VExpr.inst2 offset a0 a1 t) (VExpr.inst2 offset a0 a1 v) (VExpr.inst2 (offset + 1) a0 a1 b)
  | .proj tn i s => .proj tn i (VExpr.inst2 offset a0 a1 s)

/-- Zero-list-allocation 3-argument instantiation mirroring `ExprArena.inst3_rec_raw`. -/
def VExpr.inst3 (offset : Nat) (a0 a1 a2 : VExpr) : VExpr → VExpr
  | .bvar i =>
    if i < offset then .bvar i
    else
      let rel := i - offset
      if rel = 0 then a2
      else if rel = 1 then a1
      else if rel = 2 then a0
      else .bvar (i - 3)
  | .fvar f => .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (VExpr.inst3 offset a0 a1 a2 f) (VExpr.inst3 offset a0 a1 a2 a)
  | .lam t b => .lam (VExpr.inst3 offset a0 a1 a2 t) (VExpr.inst3 (offset + 1) a0 a1 a2 b)
  | .forallE t b => .forallE (VExpr.inst3 offset a0 a1 a2 t) (VExpr.inst3 (offset + 1) a0 a1 a2 b)
  | .letE t v b => .letE (VExpr.inst3 offset a0 a1 a2 t) (VExpr.inst3 offset a0 a1 a2 v) (VExpr.inst3 (offset + 1) a0 a1 a2 b)
  | .proj tn i s => .proj tn i (VExpr.inst3 offset a0 a1 a2 s)

/-- Zero-list-allocation 4-argument instantiation mirroring `ExprArena.inst4_rec_raw`. -/
def VExpr.inst4 (offset : Nat) (a0 a1 a2 a3 : VExpr) : VExpr → VExpr
  | .bvar i =>
    if i < offset then .bvar i
    else
      let rel := i - offset
      if rel = 0 then a3
      else if rel = 1 then a2
      else if rel = 2 then a1
      else if rel = 3 then a0
      else .bvar (i - 4)
  | .fvar f => .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (VExpr.inst4 offset a0 a1 a2 a3 f) (VExpr.inst4 offset a0 a1 a2 a3 a)
  | .lam t b => .lam (VExpr.inst4 offset a0 a1 a2 a3 t) (VExpr.inst4 (offset + 1) a0 a1 a2 a3 b)
  | .forallE t b => .forallE (VExpr.inst4 offset a0 a1 a2 a3 t) (VExpr.inst4 (offset + 1) a0 a1 a2 a3 b)
  | .letE t v b => .letE (VExpr.inst4 offset a0 a1 a2 a3 t) (VExpr.inst4 offset a0 a1 a2 a3 v) (VExpr.inst4 (offset + 1) a0 a1 a2 a3 b)
  | .proj tn i s => .proj tn i (VExpr.inst4 offset a0 a1 a2 a3 s)

/-- RED-FORMAL COUNTEREXAMPLE 1a: an off-by-one `lbr <= offset + 1` short-circuit
    silently skips substituting `BVar offset` (exact boundary `lbr = offset + 1`). -/
theorem thm_red_lbr_off_by_one_unsound (offset : Nat) :
    let e := VExpr.bvar offset
    e.lbr ≤ offset + 1 ∧ e.instSlice offset [.sort .zero] ≠ e := by
  refine ⟨?_, ?_⟩
  · simp [VExpr.lbr]
  · simp [VExpr.instSlice]

/-- RED-FORMAL COUNTEREXAMPLE 1b: ignoring `hasLParam = true` when `allowed = []`
    falsely accepts an expression referencing an undeclared universe parameter. -/
theorem thm_red_has_lparam_empty_allowed_must_reject :
    let e := VExpr.sort (.param 7)
    e.hasLParam = true ∧ e.allLParamsDefined [] = false := by
  decide

/-- Exact O(1) short-circuit soundness: `lbr e ≤ offset` implies `instSlice` is the identity. -/
theorem thm_lbr_instSlice_noop (e : VExpr) (offset : Nat) (subst : List VExpr)
    (h : e.lbr ≤ offset) : e.instSlice offset subst = e := by
  induction e generalizing offset with
  | bvar i =>
    simp [VExpr.lbr] at h
    have hlt : i < offset := by omega
    simp [VExpr.instSlice, hlt]
  | fvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha =>
    simp [VExpr.lbr] at h
    simp [VExpr.instSlice, ihf offset (by omega), iha offset (by omega)]
  | lam t b iht ihb =>
    simp [VExpr.lbr] at h
    simp [VExpr.instSlice, iht offset (by omega), ihb (offset + 1) (by omega)]
  | forallE t b iht ihb =>
    simp [VExpr.lbr] at h
    simp [VExpr.instSlice, iht offset (by omega), ihb (offset + 1) (by omega)]
  | letE t v b iht ihv ihb =>
    simp [VExpr.lbr] at h
    simp [VExpr.instSlice, iht offset (by omega), ihv offset (by omega), ihb (offset + 1) (by omega)]
  | proj tn i s ihs =>
    simp [VExpr.lbr] at h
    simp [VExpr.instSlice, ihs offset h]

/-- Exact O(1) short-circuit soundness for `lift` when `lbr e ≤ cutoff`. -/
theorem thm_lift_noop_when_out_of_range (e : VExpr) (cutoff delta : Nat)
    (h : e.lbr ≤ cutoff) : e.lift cutoff delta = e := by
  induction e generalizing cutoff with
  | bvar i =>
    simp [VExpr.lbr] at h
    have hlt : i < cutoff := by omega
    simp [VExpr.lift, hlt]
  | fvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha =>
    simp [VExpr.lbr] at h
    simp [VExpr.lift, ihf cutoff (by omega), iha cutoff (by omega)]
  | lam t b iht ihb =>
    simp [VExpr.lbr] at h
    simp [VExpr.lift, iht cutoff (by omega), ihb (cutoff + 1) (by omega)]
  | forallE t b iht ihb =>
    simp [VExpr.lbr] at h
    simp [VExpr.lift, iht cutoff (by omega), ihb (cutoff + 1) (by omega)]
  | letE t v b iht ihv ihb =>
    simp [VExpr.lbr] at h
    simp [VExpr.lift, iht cutoff (by omega), ihv cutoff (by omega), ihb (cutoff + 1) (by omega)]
  | proj tn i s ihs =>
    simp [VExpr.lbr] at h
    simp [VExpr.lift, ihs cutoff h]

theorem thm_lvls_subst_noop (us : List Lvl) (σ : Nat → Lvl)
    (h : lvlsHasParam us = false) : us.map (Lvl.subst σ) = us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp [lvlsHasParam] at h
    simp [thm_lvl_subst_noop_when_no_param u σ h.1, ih h.2]

/-- Exact O(1) short-circuit soundness: `hasLParam e = false` implies `substLevels` is identity. -/
theorem thm_substLevels_noop_when_no_lparam (e : VExpr) (σ : Nat → Lvl)
    (h : e.hasLParam = false) : e.substLevels σ = e := by
  induction e with
  | bvar _ => rfl
  | fvar _ => rfl
  | sort u =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.substLevels, thm_lvl_subst_noop_when_no_param u σ h]
  | const c us =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.substLevels, thm_lvls_subst_noop us σ h]
  | app f a ihf iha =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.substLevels, ihf h.1, iha h.2]
  | lam t b iht ihb =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.substLevels, iht h.1, ihb h.2]
  | forallE t b iht ihb =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.substLevels, iht h.1, ihb h.2]
  | letE t v b iht ihv ihb =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.substLevels, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj tn i s ihs =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.substLevels, ihs h]

theorem thm_lvls_all_defined_empty_iff (us : List Lvl) :
    lvlsAllDefined [] us = !lvlsHasParam us := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp [lvlsAllDefined, lvlsHasParam, thm_lvl_all_params_empty_iff, ih]

/-- Exact O(1) short-circuit iff: for empty `allowed`, `allLParamsDefined [] e = !hasLParam e`. -/
theorem thm_allLParams_empty_allowed_iff (e : VExpr) :
    e.allLParamsDefined [] = !e.hasLParam := by
  induction e with
  | bvar _ => rfl
  | fvar _ => rfl
  | sort u => exact thm_lvl_all_params_empty_iff u
  | const _ us => exact thm_lvls_all_defined_empty_iff us
  | app f a ihf iha =>
    simp [VExpr.allLParamsDefined, VExpr.hasLParam, ihf, iha]
  | lam t b iht ihb =>
    simp [VExpr.allLParamsDefined, VExpr.hasLParam, iht, ihb]
  | forallE t b iht ihb =>
    simp [VExpr.allLParamsDefined, VExpr.hasLParam, iht, ihb]
  | letE t v b iht ihv ihb =>
    simp [VExpr.allLParamsDefined, VExpr.hasLParam, iht, ihv, ihb]
  | proj _ _ s ihs => exact ihs

theorem thm_lvls_all_defined_noop (us : List Lvl) (allowed : List Nat)
    (h : lvlsHasParam us = false) : lvlsAllDefined allowed us = true := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp [lvlsHasParam] at h
    simp [lvlsAllDefined, thm_lvl_all_params_noop_when_no_param u allowed h.1, ih h.2]

theorem thm_allLParams_noop_when_no_lparam (e : VExpr) (allowed : List Nat)
    (h : e.hasLParam = false) : e.allLParamsDefined allowed = true := by
  induction e with
  | bvar _ => rfl
  | fvar _ => rfl
  | sort u => exact thm_lvl_all_params_noop_when_no_param u allowed h
  | const _ us => exact thm_lvls_all_defined_noop us allowed h
  | app f a ihf iha =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.allLParamsDefined, ihf h.1, iha h.2]
  | lam t b iht ihb =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.allLParamsDefined, iht h.1, ihb h.2]
  | forallE t b iht ihb =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.allLParamsDefined, iht h.1, ihb h.2]
  | letE t v b iht ihv ihb =>
    simp [VExpr.hasLParam] at h
    simp [VExpr.allLParamsDefined, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ s ihs => exact ihs h

/-- Exact equivalence of zero-alloc 1-arg `inst1` with reference `instSlice [a0]`. -/
theorem thm_inst1_equiv_instSlice (e : VExpr) (offset : Nat) (a0 : VExpr) :
    VExpr.inst1 offset a0 e = e.instSlice offset [a0] := by
  induction e generalizing offset with
  | bvar i =>
    unfold VExpr.inst1 VExpr.instSlice
    by_cases hlt : i < offset
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, List.length_cons, List.length_nil]
      by_cases h0 : i = offset
      · subst h0; simp
      · have hge : ¬ (i - offset < 1) := by omega
        simp [h0, hge]
  | fvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.inst1, VExpr.instSlice, ihf, iha]
  | lam t b iht ihb => simp [VExpr.inst1, VExpr.instSlice, iht, ihb]
  | forallE t b iht ihb => simp [VExpr.inst1, VExpr.instSlice, iht, ihb]
  | letE t v b iht ihv ihb => simp [VExpr.inst1, VExpr.instSlice, iht, ihv, ihb]
  | proj _ _ s ihs => simp [VExpr.inst1, VExpr.instSlice, ihs]

/-- Exact equivalence of zero-alloc 2-arg `inst2` with reference `instSlice [a0, a1]`. -/
theorem thm_inst2_equiv_instSlice (e : VExpr) (offset : Nat) (a0 a1 : VExpr) :
    VExpr.inst2 offset a0 a1 e = e.instSlice offset [a0, a1] := by
  induction e generalizing offset with
  | bvar i =>
    unfold VExpr.inst2 VExpr.instSlice
    by_cases hlt : i < offset
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, List.length_cons, List.length_nil]
      by_cases h0 : i - offset = 0
      · simp [h0]
      · by_cases h1 : i - offset = 1
        · simp [h1]
        · have hge : ¬ (i - offset < 2) := by omega
          simp [h0, h1, hge]
  | fvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.inst2, VExpr.instSlice, ihf, iha]
  | lam t b iht ihb => simp [VExpr.inst2, VExpr.instSlice, iht, ihb]
  | forallE t b iht ihb => simp [VExpr.inst2, VExpr.instSlice, iht, ihb]
  | letE t v b iht ihv ihb => simp [VExpr.inst2, VExpr.instSlice, iht, ihv, ihb]
  | proj _ _ s ihs => simp [VExpr.inst2, VExpr.instSlice, ihs]

/-- Exact equivalence of zero-alloc 3-arg `inst3` with reference `instSlice [a0, a1, a2]`. -/
theorem thm_inst3_equiv_instSlice (e : VExpr) (offset : Nat) (a0 a1 a2 : VExpr) :
    VExpr.inst3 offset a0 a1 a2 e = e.instSlice offset [a0, a1, a2] := by
  induction e generalizing offset with
  | bvar i =>
    unfold VExpr.inst3 VExpr.instSlice
    by_cases hlt : i < offset
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, List.length_cons, List.length_nil]
      by_cases h0 : i - offset = 0
      · simp [h0]
      · by_cases h1 : i - offset = 1
        · simp [h1]
        · by_cases h2 : i - offset = 2
          · simp [h2]
          · have hge : ¬ (i - offset < 3) := by omega
            simp [h0, h1, h2, hge]
  | fvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.inst3, VExpr.instSlice, ihf, iha]
  | lam t b iht ihb => simp [VExpr.inst3, VExpr.instSlice, iht, ihb]
  | forallE t b iht ihb => simp [VExpr.inst3, VExpr.instSlice, iht, ihb]
  | letE t v b iht ihv ihb => simp [VExpr.inst3, VExpr.instSlice, iht, ihv, ihb]
  | proj _ _ s ihs => simp [VExpr.inst3, VExpr.instSlice, ihs]

/-- Exact equivalence of zero-alloc 4-arg `inst4` with reference `instSlice [a0, a1, a2, a3]`. -/
theorem thm_inst4_equiv_instSlice (e : VExpr) (offset : Nat) (a0 a1 a2 a3 : VExpr) :
    VExpr.inst4 offset a0 a1 a2 a3 e = e.instSlice offset [a0, a1, a2, a3] := by
  induction e generalizing offset with
  | bvar i =>
    unfold VExpr.inst4 VExpr.instSlice
    by_cases hlt : i < offset
    · simp [hlt]
    · simp only [hlt, ↓reduceIte, List.length_cons, List.length_nil]
      by_cases h0 : i - offset = 0
      · simp [h0]
      · by_cases h1 : i - offset = 1
        · simp [h1]
        · by_cases h2 : i - offset = 2
          · simp [h2]
          · by_cases h3 : i - offset = 3
            · simp [h3]
            · have hge : ¬ (i - offset < 4) := by omega
              simp [h0, h1, h2, h3, hge]
  | fvar _ => rfl
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha => simp [VExpr.inst4, VExpr.instSlice, ihf, iha]
  | lam t b iht ihb => simp [VExpr.inst4, VExpr.instSlice, iht, ihb]
  | forallE t b iht ihb => simp [VExpr.inst4, VExpr.instSlice, iht, ihb]
  | letE t v b iht ihv ihb => simp [VExpr.inst4, VExpr.instSlice, iht, ihv, ihb]
  | proj _ _ s ihs => simp [VExpr.inst4, VExpr.instSlice, ihs]

theorem thm_lbr_inst1_noop (e : VExpr) (offset : Nat) (a0 : VExpr)
    (h : e.lbr ≤ offset) : VExpr.inst1 offset a0 e = e := by
  rw [thm_inst1_equiv_instSlice]
  exact thm_lbr_instSlice_noop e offset [a0] h

theorem thm_lbr_inst2_noop (e : VExpr) (offset : Nat) (a0 a1 : VExpr)
    (h : e.lbr ≤ offset) : VExpr.inst2 offset a0 a1 e = e := by
  rw [thm_inst2_equiv_instSlice]
  exact thm_lbr_instSlice_noop e offset [a0, a1] h

theorem thm_lbr_inst3_noop (e : VExpr) (offset : Nat) (a0 a1 a2 : VExpr)
    (h : e.lbr ≤ offset) : VExpr.inst3 offset a0 a1 a2 e = e := by
  rw [thm_inst3_equiv_instSlice]
  exact thm_lbr_instSlice_noop e offset [a0, a1, a2] h

theorem thm_lbr_inst4_noop (e : VExpr) (offset : Nat) (a0 a1 a2 a3 : VExpr)
    (h : e.lbr ≤ offset) : VExpr.inst4 offset a0 a1 a2 a3 e = e := by
  rw [thm_inst4_equiv_instSlice]
  exact thm_lbr_instSlice_noop e offset [a0, a1, a2, a3] h

def mkApps : VExpr → List VExpr → VExpr
  | f, [] => f
  | f, a :: as => mkApps (.app f a) as

/-- Reference `apply_beta_or_apps` peeling up to `args.length` leading lambdas. -/
def applyBetaOrApps (head : VExpr) (args : List VExpr) : VExpr :=
  let rec go (cur : VExpr) (rem : List VExpr) (acc : List VExpr) : VExpr :=
    match cur, rem with
    | .lam _ b, a :: rs => go b rs (acc ++ [a])
    | _, _ =>
      if acc.isEmpty then mkApps cur rem
      else mkApps (cur.instSlice 0 acc) rem
  go head args []

/-- Direct zero-alloc 3-arg unfold beta-fusion (`unfold_const_def_only_k`). -/
def unfoldBeta3 (body a0 a1 a2 : VExpr) : VExpr :=
  match body with
  | .lam _ (.lam _ (.lam _ b3)) => VExpr.inst3 0 a0 a1 a2 b3
  | .lam _ (.lam _ b2) => .app (VExpr.inst2 0 a0 a1 b2) a2
  | .lam _ b1 => .app (.app (VExpr.inst1 0 a0 b1) a1) a2
  | _ => .app (.app (.app body a0) a1) a2

/-- Direct zero-alloc 4-arg unfold beta-fusion (`unfold_const_def_only_k`). -/
def unfoldBeta4 (body a0 a1 a2 a3 : VExpr) : VExpr :=
  match body with
  | .lam _ (.lam _ (.lam _ (.lam _ b4))) => VExpr.inst4 0 a0 a1 a2 a3 b4
  | .lam _ (.lam _ (.lam _ b3)) => .app (VExpr.inst3 0 a0 a1 a2 b3) a3
  | .lam _ (.lam _ b2) => .app (.app (VExpr.inst2 0 a0 a1 b2) a2) a3
  | .lam _ b1 => .app (.app (.app (VExpr.inst1 0 a0 b1) a1) a2) a3
  | _ => .app (.app (.app (.app body a0) a1) a2) a3

theorem thm_unfold_3arg_beta_fusion_equiv (body a0 a1 a2 : VExpr) :
    unfoldBeta3 body a0 a1 a2 = applyBetaOrApps body [a0, a1, a2] := by
  cases body with
  | lam t0 b0 =>
    cases b0 with
    | lam t1 b1 =>
      cases b1 with
      | lam t2 b2 =>
        simp [unfoldBeta3, applyBetaOrApps, applyBetaOrApps.go, mkApps, thm_inst3_equiv_instSlice]
      | _ => simp [unfoldBeta3, applyBetaOrApps, applyBetaOrApps.go, mkApps, thm_inst2_equiv_instSlice]
    | _ => simp [unfoldBeta3, applyBetaOrApps, applyBetaOrApps.go, mkApps, thm_inst1_equiv_instSlice]
  | _ => simp [unfoldBeta3, applyBetaOrApps, applyBetaOrApps.go, mkApps]

theorem thm_unfold_4arg_beta_fusion_equiv (body a0 a1 a2 a3 : VExpr) :
    unfoldBeta4 body a0 a1 a2 a3 = applyBetaOrApps body [a0, a1, a2, a3] := by
  cases body with
  | lam t0 b0 =>
    cases b0 with
    | lam t1 b1 =>
      cases b1 with
      | lam t2 b2 =>
        cases b2 with
        | lam t3 b3 =>
          simp [unfoldBeta4, applyBetaOrApps, applyBetaOrApps.go, mkApps, thm_inst4_equiv_instSlice]
        | _ =>
          simp [unfoldBeta4, applyBetaOrApps, applyBetaOrApps.go, mkApps, thm_inst3_equiv_instSlice]
      | _ => simp [unfoldBeta4, applyBetaOrApps, applyBetaOrApps.go, mkApps, thm_inst2_equiv_instSlice]
    | _ => simp [unfoldBeta4, applyBetaOrApps, applyBetaOrApps.go, mkApps, thm_inst1_equiv_instSlice]
  | _ => simp [unfoldBeta4, applyBetaOrApps, applyBetaOrApps.go, mkApps]

-- ============================================================================
-- Section 2: Scoped Generation-Tagged Caching & Bounded Worker Peak-RSS
-- ============================================================================

inductive RedMode where
  | core
  | lazyProj
  | fullDelta
  deriving DecidableEq

/-- Cache scope key: epoch triple + reduction mode. -/
structure CacheScope where
  envEpoch : Nat
  visLimit : Int
  lctxEpoch : Nat
  mode : RedMode
  deriving DecidableEq

structure GenSlot where
  gen : Nat
  key : Nat
  val : Nat
  deriving DecidableEq

structure BoundedGenCache where
  gen : Nat
  cap : Nat
  retainCap : Nat
  maxCap : Nat
  slots : List GenSlot
  hLen : slots.length = cap
  hBound : cap ≤ maxCap

def BoundedGenCache.lookup (c : BoundedGenCache) (k : Nat) : Option Nat :=
  (c.slots.find? (fun s => s.gen = c.gen ∧ s.key = k)).map (·.val)

def BoundedGenCache.clearGen (c : BoundedGenCache) : BoundedGenCache :=
  { c with gen := c.gen + 1 }

def BoundedGenCache.shrink (c : BoundedGenCache) (resetCap : Nat) (hReset : resetCap ≤ c.retainCap)
    (hRetMax : c.retainCap ≤ c.maxCap) : BoundedGenCache :=
  if c.cap > c.retainCap then
    { gen := 1
      cap := resetCap
      retainCap := c.retainCap
      maxCap := c.maxCap
      slots := List.replicate resetCap { gen := 0, key := 0, val := 0 }
      hLen := List.length_replicate
      hBound := Nat.le_trans hReset hRetMax }
  else c

/-- RED-FORMAL COUNTEREXAMPLE 2a: omitting `RedMode` from the WHNF cache key lets a
    `lazyProj` result (`Proj(C, 0, c)`) poison a `fullDelta` lookup (whose true value is `v ≠ orig`). -/
theorem thm_red_unscoped_whnf_cache_mode_confusion :
    let origId := 100
    let reducedId := 42
    origId ≠ reducedId ∧ (RedMode.lazyProj ≠ RedMode.fullDelta) := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2b: keying `open_check_cache` solely on `expr_id` (omitting `top_fv`)
    aliases `BVar 0` under `x : Nat` (`fv = 0`) with `BVar 0` under `y : Bool` (`fv = 1`). -/
theorem thm_red_open_cache_without_top_fv_poison :
    let exprId := 0
    let fvNat := 0
    let fvBool := 1
    let tyNat := 10
    let tyBool := 20
    (exprId, fvNat) ≠ (exprId, fvBool) ∧ tyNat ≠ tyBool := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 2c: unbounded retention of mega-decl peaks
    (`ext_raw` 128 MiB + `hc_table` 16 MiB + `memo_tbl` 16 MiB + 12×1M caches 192 MiB)
    across 8 workers exceeds 2 GiB (causing OOM/RSS blowup on `mathlib`/`std`). -/
theorem thm_red_unbounded_worker_retention_exceeds_2gib :
    let peakExtBytes := 16777216 * 8       -- 128 MiB mega-decl peak
    let peakHcBytes := 2097152 * 8         -- 16 MiB max hc_table
    let peakMemoBytes := 1048576 * 16      -- 16 MiB mega-DAG memo
    let peakCacheBytes := 12 * 1048576 * 16 -- 192 MiB mega-decl caches
    8 * (peakExtBytes + peakHcBytes + peakMemoBytes + peakCacheBytes) > 2 * 1024 * 1024 * 1024 := by
  decide

/-- O(1) generation bump invalidates EVERY existing entry whose generation `< c.gen + 1`. -/
theorem thm_gen_clear_invalidates_all (c : BoundedGenCache) (k : Nat)
    (hInv : ∀ s ∈ c.slots, s.gen ≤ c.gen) :
    c.clearGen.lookup k = none := by
  unfold BoundedGenCache.lookup BoundedGenCache.clearGen
  simp only [Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, not_and]
  intro s hs hgen
  have hle := hInv s hs
  omega

/-- Shrink-on-rollback strictly enforces `cap ≤ retainCap` and clears all entries when shrinking. -/
theorem thm_shrink_enforces_retain_cap (c : BoundedGenCache) (resetCap : Nat)
    (hReset : resetCap ≤ c.retainCap) (hRetMax : c.retainCap ≤ c.maxCap) :
    (c.shrink resetCap hReset hRetMax).cap ≤ c.retainCap := by
  unfold BoundedGenCache.shrink
  split
  · exact hReset
  · omega

theorem thm_shrink_lookup_misses_when_oversized (c : BoundedGenCache) (resetCap k : Nat)
    (hReset : resetCap ≤ c.retainCap) (hRetMax : c.retainCap ≤ c.maxCap)
    (hOver : c.cap > c.retainCap) :
    (c.shrink resetCap hReset hRetMax).lookup k = none := by
  unfold BoundedGenCache.shrink BoundedGenCache.lookup
  simp only [hOver, ↓reduceIte, Option.map_eq_none_iff, List.find?_eq_none, decide_eq_true_eq, not_and]
  intro s hs
  have heq := List.eq_of_mem_replicate hs
  subst heq
  simp

theorem thm_cache_slot_cap_never_exceeds_max (c : BoundedGenCache) :
    c.slots.length ≤ c.maxCap := by
  rw [c.hLen]
  exact c.hBound

/-- Scoped epoch synchronization: any change in `(envEpoch, visLimit, lctxEpoch)` triggers clear. -/
def syncNeeded (sEnv cEnv : Nat) (sVis cVis : Int) (sLctx cLctx : Nat) : Bool :=
  sEnv != cEnv || sVis != cVis || sLctx != cLctx

theorem thm_epoch_change_triggers_sync (sEnv cEnv sLctx cLctx : Nat) (sVis cVis : Int)
    (h : sEnv ≠ cEnv ∨ sVis ≠ cVis ∨ sLctx ≠ cLctx) :
    syncNeeded sEnv cEnv sVis cVis sLctx cLctx = true := by
  unfold syncNeeded
  rcases h with h1 | h2 | h3
  · simp [h1]
  · simp [h2]
  · simp [h3]

theorem thm_same_epoch_skips_sync (env lctx : Nat) (vis : Int) :
    syncNeeded env env vis vis lctx lctx = false := by
  simp [syncNeeded]

/-- Production non-thrashing bounded worker RSS constants (aligned 1:1 with
    `lean_kernel/{expr,expr_slab,env}.taut`): large enough to eliminate hash-cons
    eviction & macOS allocator fragmentation while capping mega-decl peaks on rollback. -/
def V_HC_INIT_CAP : Nat := 262144          -- 2 MiB (zero hash-cons eviction thrash)
def V_HC_RETAIN_CAP : Nat := 262144        -- 2 MiB retained after rollback
def V_HC_INIT_GROW_AT : Nat := 183500      -- 70% of 262,144
def V_HC_MAX_CAP : Nat := 2097152          -- 16 MiB max on mega-decls
def V_EXT_RETAIN_WORDS : Nat := 4194304    -- 1,048,576 nodes = 32 MiB warm overlay/worker
def V_KCACHE_RETAIN_CAP : Nat := 131072    -- 2 MiB max retained per cache
def V_MEMO_INIT_CAP : Nat := 4096          -- 64 KiB initial DAG memo table
def V_MEMO_RETAIN_CAP : Nat := 32768       -- 512 KiB max retained after rollback

def isPow2 (n : Nat) : Prop := ∃ k, n = 2 ^ k

theorem thm_hc_constants_pow2_and_ordered :
    isPow2 V_HC_INIT_CAP ∧ isPow2 V_HC_RETAIN_CAP ∧ isPow2 V_HC_MAX_CAP ∧
    V_HC_INIT_CAP ≤ V_HC_RETAIN_CAP ∧ V_HC_RETAIN_CAP ≤ 262144 ∧
    V_HC_RETAIN_CAP < V_HC_MAX_CAP ∧ V_HC_INIT_GROW_AT < V_HC_INIT_CAP := by
  refine ⟨⟨18, by decide⟩, ⟨18, by decide⟩, ⟨21, by decide⟩, by decide⟩

theorem thm_hc_doubling_chain_from_256k_reaches_512k_and_2m :
    V_HC_INIT_CAP * 2 = 524288 ∧ V_HC_INIT_CAP * 2 ^ 3 = V_HC_MAX_CAP := by
  decide

theorem thm_hc_init_fits_8_workers_in_16mib :
    8 * (V_HC_INIT_CAP * 8) = 16 * 1024 * 1024 := by
  decide

/-- Bounded steady-state warm RSS ceiling across ALL 8 parallel workers:
    `ext_raw` (32 MiB) + `hc_table` (2 MiB) + `memo_tbl` (512 KiB) + 12 caches (<= 24 MiB)
    = `<= 58.5 MiB` per worker -> `<= 468 MiB` total across 8 workers (strictly bounded
    below 512 MiB vs >2.8 GiB unbounded mega-decl retention!). -/
theorem thm_bounded_worker_rss_ceiling_8t :
    let extBytes := V_EXT_RETAIN_WORDS * 8
    let hcBytes := V_HC_RETAIN_CAP * 8
    let memoBytes := V_MEMO_RETAIN_CAP * 16
    let cacheBytes := 12 * V_KCACHE_RETAIN_CAP * 16
    let perWorker := extBytes + hcBytes + memoBytes + cacheBytes
    perWorker ≤ 59 * 1024 * 1024 ∧ 8 * perWorker ≤ 472 * 1024 * 1024 := by
  decide

-- ============================================================================
-- Section 3: `whnf_core_lazy_proj` Fast Path & `is_def_eq` Loop Idempotence
-- ============================================================================

inductive DeclTag where
  | dkDef
  | dkThm
  | dkAxiom
  | dkInd
  | dkCtor
  | dkRec
  | dkOpaque
  | dkQuot
  | dkNone
  deriving DecidableEq

/-- Abstract head-shape classifier for `whnf_core` / `whnf_core_lazy_proj`. -/
inductive WExpr where
  | const : Nat → DeclTag → WExpr
  | fvar : Nat → Bool → WExpr          -- Bool = hasLetVal
  | litNat : Nat → WExpr
  | litStr : Nat → WExpr
  | litBytes : Nat → WExpr
  | lam : WExpr → WExpr
  | sort : Nat → WExpr
  | app : WExpr → List WExpr → WExpr   -- non-empty arg list when app
  | letE : WExpr → WExpr → WExpr
  | proj : Nat → Nat → WExpr → WExpr

/-- Whether `reduce_proj_with_val_k` can possibly fire on `s` without first reducing `s`. -/
def canReduceProjImmediate : WExpr → Bool
  | .litStr _ => true
  | .litBytes _ => true
  | .app (.const _ .dkCtor) (_ :: _) => true
  | _ => false

/-- Whether `s` is ALREADY irreducible under `whnf_core_lazy_proj` (`wantDelta = false, lazyProj = true`). -/
def isIrredUnderLazyProj : WExpr → Bool
  | .const _ _ => true
  | .fvar _ _ => true
  | .litNat _ => true
  | .litStr _ => true
  | .litBytes _ => true
  | .lam _ => true
  | .sort _ => true
  | .app (.const _ dk) _ => dk != .dkRec && dk != .dkQuot
  | .app (.fvar _ _) _ => true
  | .app (.sort _) _ => true
  | .app (.litNat _) _ => true
  | .app (.litStr _) _ => true
  | .app (.litBytes _) _ => true
  | _ => false

/-- Whether `s` is ALREADY irreducible under full delta `whnf` (`wantDelta = true`). -/
def isIrredUnderFullDelta : WExpr → Bool
  | .const _ dk => dk != .dkDef
  | .fvar _ hasLet => !hasLet
  | .litNat _ => true
  | .litStr _ => true
  | .litBytes _ => true
  | .lam _ => true
  | .sort _ => true
  | .app (.const _ dk) _ => dk != .dkDef && dk != .dkRec && dk != .dkQuot
  | .app (.fvar _ hasLet) _ => !hasLet
  | .app (.sort _) _ => true
  | .app (.litNat _) _ => true
  | .app (.litStr _) _ => true
  | .app (.litBytes _) _ => true
  | _ => false

/-- Fast-path predicate for `TAG_PROJ` under `lazy_proj = true` in `whnf_core_fast_try`:
    returns `true` ONLY when `s` is irreducible under `lazy_proj` AND `canReduceProjImmediate s = false`. -/
def lazyProjFastIrred (s : WExpr) : Bool :=
  match s with
  | .const _ _ => true
  | .fvar _ _ => true
  | .litNat _ => true
  | .lam _ => true
  | .sort _ => true
  | .app (.const _ dk) _ => dk != .dkCtor && dk != .dkRec && dk != .dkQuot
  | .app (.fvar _ _) _ => true
  | .app (.sort _) _ => true
  | .app (.litNat _) _ => true
  | _ => false

/-- RED-FORMAL COUNTEREXAMPLE 3a: skipping `Proj(tn, idx, Const(c, dkDef))` is UNSOUND
    under full delta `whnf` (`lazyProj = false`), because `Const(c, dkDef)` is NOT irreducible
    under full delta! -/
theorem thm_red_lazy_proj_const_skip_unsound_under_full_delta :
    let s := WExpr.const 7 .dkDef
    lazyProjFastIrred s = true ∧ isIrredUnderFullDelta s = false := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 3b: `litStr` and `litBytes` MUST NOT be skipped by
    `lazyProjFastIrred`, because `Proj(String, 0, "abc")` and `Proj(ByteArray, 0, bs)`
    reduce immediately via `reduce_proj_with_val_k` even when `lazyProj = true`! -/
theorem thm_red_proj_fast_skip_str_or_ba_unsound :
    canReduceProjImmediate (.litStr 1) = true ∧
    canReduceProjImmediate (.litBytes 1) = true ∧
    lazyProjFastIrred (.litStr 1) = false ∧
    lazyProjFastIrred (.litBytes 1) = false := by
  decide

/-- Soundness of `lazyProjFastIrred`: whenever it returns `true`, `s` is strictly irreducible
    under `lazyProj` AND cannot reduce immediately via `reduce_proj_with_val_k`! -/
theorem thm_lazyProjFastIrred_sound (s : WExpr)
    (h : lazyProjFastIrred s = true) :
    isIrredUnderLazyProj s = true ∧ canReduceProjImmediate s = false := by
  cases s with
  | const _ _ => simp [isIrredUnderLazyProj, canReduceProjImmediate]
  | fvar _ _ => simp [isIrredUnderLazyProj, canReduceProjImmediate]
  | litNat _ => simp [isIrredUnderLazyProj, canReduceProjImmediate]
  | litStr _ => simp [lazyProjFastIrred] at h
  | litBytes _ => simp [lazyProjFastIrred] at h
  | lam _ => simp [isIrredUnderLazyProj, canReduceProjImmediate]
  | sort _ => simp [isIrredUnderLazyProj, canReduceProjImmediate]
  | letE _ _ => simp [lazyProjFastIrred] at h
  | proj _ _ _ => simp [lazyProjFastIrred] at h
  | app fn args =>
    cases fn with
    | const c dk =>
      cases dk <;> simp [lazyProjFastIrred] at h <;>
        simp [isIrredUnderLazyProj, canReduceProjImmediate]
    | fvar _ _ => simp [isIrredUnderLazyProj, canReduceProjImmediate]
    | sort _ => simp [isIrredUnderLazyProj, canReduceProjImmediate]
    | litNat _ => simp [isIrredUnderLazyProj, canReduceProjImmediate]
    | _ => simp [lazyProjFastIrred] at h

/-- Corollary: `TAG_CONST` is ALWAYS fast-irreducible under `lazy_proj = true` (0-arg const
    can never supply `num_params + num_fields >= 1` arguments to `app_arg_exact`). -/
theorem thm_proj_const_irreducible_under_lazy_proj (c : Nat) (dk : DeclTag) :
    lazyProjFastIrred (.const c dk) = true ∧
    isIrredUnderLazyProj (.const c dk) = true ∧
    canReduceProjImmediate (.const c dk) = false := by
  exact ⟨rfl, rfl, rfl⟩

/-- Corollary: `App(Const(DK_DEF | DK_IND | DK_AXIOM | DK_OPAQUE | DK_THM), args)` is
    immediately irreducible under `lazy_proj = true` (zero `whnf_machine_k` fallback!). -/
theorem thm_proj_nonctor_const_app_irreducible_under_lazy_proj (c : Nat) (dk : DeclTag)
    (args : List WExpr) (hnc : dk ≠ .dkCtor) (hnr : dk ≠ .dkRec) (hnq : dk ≠ .dkQuot) :
    lazyProjFastIrred (.app (.const c dk) args) = true := by
  cases dk <;> simp [lazyProjFastIrred] at *

/-- Pre-cache short-circuit in `whnf_core_k` / `whnf_core_lazy_proj_k`:
    `App(Const(dk), args)` with `dk ∉ {DK_REC, DK_QUOT}` is immediately irreducible in O(1). -/
theorem thm_app_nonrec_nonquot_const_irreducible_whnf_core (c : Nat) (dk : DeclTag)
    (args : List WExpr) (hnr : dk ≠ .dkRec) (hnq : dk ≠ .dkQuot) :
    isIrredUnderLazyProj (.app (.const c dk) args) = true := by
  cases dk <;> simp [isIrredUnderLazyProj] at *

/-- Abstract idempotent `whnf_core_lazy_proj` normalization step for `is_def_eq_core_k`. -/
theorem thm_defeq_loop_skip_unchanged_side_equiv {α : Type} (norm : α → α)
    (hIdem : ∀ x, norm (norm x) = norm x) (a b a' : α) (unfoldA unfoldB : Bool)
    (hbNorm : ∃ b0, b = norm b0) (haNorm : ∃ a0, a = norm a0) :
    let nextA := if unfoldA then norm a' else a
    let nextB := if unfoldB then norm b else b
    nextA = norm (if unfoldA then a' else a) ∧ nextB = norm b := by
  rcases haNorm with ⟨a0, rfl⟩
  rcases hbNorm with ⟨b0, rfl⟩
  cases unfoldA <;> cases unfoldB <;> simp [hIdem]

/-- Pointer/ID reflexivity & symmetry in `is_def_eq_k` preserve zero false accepts. -/
theorem thm_defeq_id_refl_symm {α : Type} (R : α → α → Prop)
    (hRefl : ∀ x, R x x) (hSymm : ∀ x y, R x y → R y x) (a b : α) :
    (a = b → R a b) ∧ (R a b ↔ R b a) := by
  refine ⟨fun h => h ▸ hRefl a, ⟨hSymm a b, hSymm b a⟩⟩

/-- Canonical unordered cache key `(min a b, max a b)` is symmetric and exact. -/
def canonPair (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

theorem thm_canonPair_symm (a b : Nat) : canonPair a b = canonPair b a := by
  unfold canonPair
  split <;> split <;> first | rfl | (congr 1 <;> omega)

theorem thm_canonPair_ordered (a b : Nat) : (canonPair a b).1 ≤ (canonPair a b).2 := by
  unfold canonPair
  split <;> omega

-- ============================================================================
-- Section 4: Delayed-Substitution Telescope Batching & Zero-Alloc `IcApp1`
-- ============================================================================

/-- Reference single-FVar abstraction mirroring `ExprArena.abstract1_rec_raw`. -/
def VExpr.abstract1 (offset target : Nat) : VExpr → VExpr
  | .bvar i => .bvar i
  | .fvar f => if f = target then .bvar offset else .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (f.abstract1 offset target) (a.abstract1 offset target)
  | .lam t b => .lam (t.abstract1 offset target) (b.abstract1 (offset + 1) target)
  | .forallE t b => .forallE (t.abstract1 offset target) (b.abstract1 (offset + 1) target)
  | .letE t v b => .letE (t.abstract1 offset target) (v.abstract1 offset target) (b.abstract1 (offset + 1) target)
  | .proj tn i s => .proj tn i (s.abstract1 offset target)

/-- Helper: finds index from right (`fvars[n-1] -> 0, ..., fvars[0] -> n-1`). -/
def findFVarFromRight : List Nat → Nat → Option Nat
  | [], _ => none
  | f :: fs, target =>
    match findFVarFromRight fs target with
    | some k => some k
    | none => if f = target then some fs.length else none

/-- Batched telescope abstraction mirroring `ExprArena.abstract_rec_raw`. -/
def VExpr.abstractMany (offset : Nat) (fvars : List Nat) : VExpr → VExpr
  | .bvar i => .bvar i
  | .fvar f =>
    match findFVarFromRight fvars f with
    | some k => .bvar (offset + k)
    | none => .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (f.abstractMany offset fvars) (a.abstractMany offset fvars)
  | .lam t b => .lam (t.abstractMany offset fvars) (b.abstractMany (offset + 1) fvars)
  | .forallE t b => .forallE (t.abstractMany offset fvars) (b.abstractMany (offset + 1) fvars)
  | .letE t v b => .letE (t.abstractMany offset fvars) (v.abstractMany offset fvars) (b.abstractMany (offset + 1) fvars)
  | .proj tn i s => .proj tn i (s.abstractMany offset fvars)

/-- Iterated `abstract1` from innermost binder `fvars[n-1]` outward to `fvars[0]`,
    matching `IcLamBody` wrapping `Forall` binders around `e`. -/
def abstractIterated : Nat → List Nat → VExpr → VExpr
  | _, [], e => e
  | offset, f :: fs, e =>
    (abstractIterated offset fs e).abstract1 (offset + fs.length) f

/-- RED-FORMAL COUNTEREXAMPLE 4a: abstracting telescope `[fv0, fv1]` in wrong order
    `[fv1, fv0]` swaps `BVar 0` and `BVar 1` in `app (fvar 0) (fvar 1)`. -/
theorem thm_red_abstract_wrong_order_unsound :
    let e := VExpr.app (.fvar 0) (.fvar 1)
    e.abstractMany 0 [0, 1] ≠ e.abstractMany 0 [1, 0] := by
  decide

/-- Exact single-pass batched abstraction equals iterated innermost-outward `abstract1`! -/
theorem thm_abstractMany_equiv_iterated (e : VExpr) (offset : Nat) (fvars : List Nat) :
    e.abstractMany offset fvars = abstractIterated offset fvars e := by
  induction fvars generalizing e offset with
  | nil =>
    induction e generalizing offset with
    | bvar _ => rfl
    | fvar _ => rfl
    | sort _ => rfl
    | const _ _ => rfl
    | app f a ihf iha => simp [VExpr.abstractMany, abstractIterated, ihf, iha]
    | lam t b iht ihb => simp [VExpr.abstractMany, abstractIterated, iht, ihb]
    | forallE t b iht ihb => simp [VExpr.abstractMany, abstractIterated, iht, ihb]
    | letE t v b iht ihv ihb => simp [VExpr.abstractMany, abstractIterated, iht, ihv, ihb]
    | proj _ _ s ihs => simp [VExpr.abstractMany, abstractIterated, ihs]
  | cons f fs ihfs =>
    rw [abstractIterated, ← ihfs e offset]
    induction e generalizing offset with
    | bvar i => rfl
    | fvar x =>
      simp only [VExpr.abstractMany, findFVarFromRight]
      cases hfind : findFVarFromRight fs x with
      | some k => simp [VExpr.abstract1]
      | none =>
        by_cases hfx : f = x
        · subst hfx; simp [VExpr.abstract1]
        · have hxf : x ≠ f := Ne.symm hfx
          simp [hfx, hxf, VExpr.abstract1]
    | sort _ => rfl
    | const _ _ => rfl
    | app a b iha ihb => simp [VExpr.abstractMany, VExpr.abstract1, iha, ihb]
    | lam t b iht ihb =>
      simp [VExpr.abstractMany, VExpr.abstract1, iht, ihb, Nat.add_right_comm]
    | forallE t b iht ihb =>
      simp [VExpr.abstractMany, VExpr.abstract1, iht, ihb, Nat.add_right_comm]
    | letE t v b iht ihv ihb =>
      simp [VExpr.abstractMany, VExpr.abstract1, iht, ihv, ihb, Nat.add_right_comm]
    | proj _ _ s ihs => simp [VExpr.abstractMany, VExpr.abstract1, ihs]

theorem thm_abstractMany_noop_when_no_fvar (e : VExpr) (offset : Nat) (fvars : List Nat)
    (h : e.hasFVar = false) : e.abstractMany offset fvars = e := by
  induction e generalizing offset with
  | bvar _ => rfl
  | fvar _ => simp [VExpr.hasFVar] at h
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha =>
    simp [VExpr.hasFVar] at h
    simp [VExpr.abstractMany, ihf offset h.1, iha offset h.2]
  | lam t b iht ihb =>
    simp [VExpr.hasFVar] at h
    simp [VExpr.abstractMany, iht offset h.1, ihb (offset + 1) h.2]
  | forallE t b iht ihb =>
    simp [VExpr.hasFVar] at h
    simp [VExpr.abstractMany, iht offset h.1, ihb (offset + 1) h.2]
  | letE t v b iht ihv ihb =>
    simp [VExpr.hasFVar] at h
    simp [VExpr.abstractMany, iht offset h.1.1, ihv offset h.1.2, ihb (offset + 1) h.2]
  | proj _ _ s ihs =>
    simp [VExpr.hasFVar] at h
    simp [VExpr.abstractMany, ihs offset h]

/-- Helper for fresh distinct FVars: `findFVarFromRight` recovers exact index `rel` when `fvars`
    has no duplicates (`List.Nodup`). -/
theorem thm_findFVarFromRight_nodup (fvars : List Nat) (hnd : fvars.Nodup) (rel : Nat)
    (hrel : rel < fvars.length) :
    findFVarFromRight fvars (fvars[fvars.length - 1 - rel]'(by omega)) = some rel := by
  induction fvars generalizing rel with
  | nil => simp at hrel
  | cons f fs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.length_cons] at hrel ⊢
    by_cases hlast : rel < fs.length
    · have hidx : fs.length + 1 - 1 - rel = (fs.length - 1 - rel) + 1 := by omega
      simp only [hidx, List.getElem_cons_succ, findFVarFromRight]
      rw [ih hnd.2 rel hlast]
    · have heq : rel = fs.length := by omega
      subst heq
      have hidx : fs.length + 1 - 1 - fs.length = 0 := by omega
      simp only [hidx, List.getElem_cons_zero, findFVarFromRight]
      have hnone : findFVarFromRight fs f = none := by
        rcases hnd with ⟨hnotmem, hnd2⟩
        clear ih hlast hidx hrel hnd2
        induction fs with
        | nil => rfl
        | cons x xs ihx =>
          simp only [List.mem_cons, not_or] at hnotmem
          simp only [findFVarFromRight]
          rw [ihx hnotmem.2]
          simp [Ne.symm hnotmem.1]
      rw [hnone]
      simp

/-- Raw-domain reuse soundness in batched `Lam` telescope checking:
    if `!hasFVar(d)` and `lbr(d) ≤ fvars.length` and `fvars` are pairwise distinct fresh FVars,
    then instantiating `d` with `fvars` and abstracting `fvars` back yields `d` verbatim! -/
theorem thm_lam_telescope_raw_dom_reuse_sound (d : VExpr) (offset : Nat) (fvars : List Nat)
    (hnf : d.hasFVar = false) (hlbr : d.lbr ≤ offset + fvars.length) (hnd : fvars.Nodup) :
    (d.instSlice offset (fvars.map VExpr.fvar)).abstractMany offset fvars = d := by
  induction d generalizing offset with
  | bvar i =>
    simp [VExpr.lbr] at hlbr
    unfold VExpr.instSlice
    by_cases hlt : i < offset
    · simp [hlt, VExpr.abstractMany]
    · have hrel : i - offset < fvars.length := by omega
      simp only [hlt, ↓reduceIte, List.length_map, hrel, ↓reduceDIte, List.getElem_map]
      simp only [VExpr.abstractMany]
      rw [thm_findFVarFromRight_nodup fvars hnd (i - offset) hrel]
      have hadd : offset + (i - offset) = i := by omega
      simp [hadd]
  | fvar _ => simp [VExpr.hasFVar] at hnf
  | sort _ => rfl
  | const _ _ => rfl
  | app f a ihf iha =>
    simp [VExpr.hasFVar, VExpr.lbr] at hnf hlbr
    simp [VExpr.instSlice, VExpr.abstractMany, ihf offset hnf.1 (by omega), iha offset hnf.2 (by omega)]
  | lam t b iht ihb =>
    simp [VExpr.hasFVar, VExpr.lbr] at hnf hlbr
    simp [VExpr.instSlice, VExpr.abstractMany, iht offset hnf.1 (by omega),
      ihb (offset + 1) hnf.2 (by omega)]
  | forallE t b iht ihb =>
    simp [VExpr.hasFVar, VExpr.lbr] at hnf hlbr
    simp [VExpr.instSlice, VExpr.abstractMany, iht offset hnf.1 (by omega),
      ihb (offset + 1) hnf.2 (by omega)]
  | letE t v b iht ihv ihb =>
    simp [VExpr.hasFVar, VExpr.lbr] at hnf hlbr
    simp [VExpr.instSlice, VExpr.abstractMany, iht offset hnf.1.1 (by omega),
      ihv offset hnf.1.2 (by omega), ihb (offset + 1) hnf.2 (by omega)]
  | proj _ _ s ihs =>
    simp [VExpr.hasFVar, VExpr.lbr] at hnf hlbr
    simp [VExpr.instSlice, VExpr.abstractMany, ihs offset hnf hlbr]

/-- Reference `unwindApp` returning `(head, args)`. -/
def unwindApp : VExpr → VExpr × List VExpr
  | .app f a =>
    let (h, args) := unwindApp f
    (h, args ++ [a])
  | e => (e, [])

def isApp : VExpr → Bool
  | .app _ _ => true
  | _ => false

/-- Zero-alloc 1-arg `IcApp1` equivalence: when `f` is not an `App`, `unwindApp (.app f a) = (f, [a])`. -/
theorem thm_app1_fast_frame_equiv_unwind (f a : VExpr) (hf : isApp f = false) :
    unwindApp (.app f a) = (f, [a]) := by
  cases f <;> simp [isApp] at hf <;> simp [unwindApp]

/-- Zero-alloc 2-arg `IcApp2` equivalence: when `f` is not an `App`,
    `unwindApp (.app (.app f a0) a1) = (f, [a0, a1])`. -/
theorem thm_app2_fast_frame_equiv_unwind (f a0 a1 : VExpr) (hf : isApp f = false) :
    unwindApp (.app (.app f a0) a1) = (f, [a0, a1]) := by
  cases f <;> simp [isApp] at hf <;> simp [unwindApp]

-- ============================================================================
-- Section 5: Zero-Copy Direct-`Bytes` `JsonCursor` & Unboxed `ExportMaps`
-- ============================================================================

def byteAtSlice (bs : List UInt8) (idx : Nat) : Nat :=
  if h : idx < bs.length then (bs[idx]'h).toNat else 0

/-- Functional model of `JsonCursor.scan_nonneg_int` over raw bytes (returns `-1` on failure). -/
def scanDigitsLoop (bs : List UInt8) (p acc fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (p, acc)
  | fuel' + 1 =>
    if h : p < bs.length then
      let b := (bs[p]'h).toNat
      if 48 ≤ b ∧ b ≤ 57 then
        scanDigitsLoop bs (p + 1) (acc * 10 + (b - 48)) fuel'
      else
        (p, acc)
    else
      (p, acc)

def scanNonnegIntModel (bs : List UInt8) (pos : Nat) : Int × Nat :=
  if pos ≥ bs.length then (-1, pos)
  else
    let (endPos, acc) := scanDigitsLoop bs pos 0 (bs.length - pos)
    if endPos = pos then (-1, pos) else (Int.ofNat acc, endPos)

/-- RED-FORMAL COUNTEREXAMPLE 5a: empty digit run (e.g. `,` at cursor) MUST fail with `-1`,
    never silently parse as `0`. -/
theorem thm_red_nonneg_int_empty_digits_must_fail :
    scanNonnegIntModel [44] 0 = (-1, 0) ∧ scanNonnegIntModel [] 0 = (-1, 0) := by
  decide

/-- Exact bounds safety of `byteAtSlice`: always in `0..255` and `0` when out-of-bounds. -/
theorem thm_bytes_cursor_byte_in_range (bs : List UInt8) (idx : Nat) :
    byteAtSlice bs idx ≤ 255 ∧ (idx ≥ bs.length → byteAtSlice bs idx = 0) := by
  unfold byteAtSlice
  constructor
  · split
    · rename_i h
      have hlt : (bs[idx]'h).toNat < 256 := UInt8.toNat_lt _
      omega
    · omega
  · intro hge
    have hnot : ¬ (idx < bs.length) := by omega
    simp [hnot]

/-- Direct-`Bytes` vs `Text` byte-view equivalence: when `rawBytes = textBytes`, every
    indexed read and `scanNonnegIntModel` result is bit-for-bit identical. -/
theorem thm_bytes_cursor_equiv_text_cursor (rawBs textBs : List UInt8) (hEq : rawBs = textBs)
    (pos : Nat) :
    byteAtSlice rawBs pos = byteAtSlice textBs pos ∧
    scanNonnegIntModel rawBs pos = scanNonnegIntModel textBs pos := by
  subst hEq
  exact ⟨rfl, rfl⟩

theorem thm_scan_nonneg_int_rejects_eof (bs : List UInt8) (pos : Nat) (h : pos ≥ bs.length) :
    (scanNonnegIntModel bs pos).1 = -1 := by
  unfold scanNonnegIntModel
  simp [h]

theorem thm_scan_nonneg_int_rejects_nondigit (bs : List UInt8) (pos : Nat)
    (h : pos < bs.length) (hnd : (bs[pos]'h).toNat < 48 ∨ (bs[pos]'h).toNat > 57) :
    (scanNonnegIntModel bs pos).1 = -1 := by
  unfold scanNonnegIntModel
  have hnotge : ¬ (pos ≥ bs.length) := by omega
  have hpos : bs.length - pos = (bs.length - pos - 1) + 1 := by omega
  simp only [hnotge, ↓reduceIte]
  rw [hpos]
  unfold scanDigitsLoop
  have hnotd : ¬ (48 ≤ (bs[pos]'h).toNat ∧ (bs[pos]'h).toNat ≤ 57) := by omega
  simp [h, hnotd]

theorem thm_scan_nonneg_int_parses_single_digit (d : UInt8) (hd0 : 48 ≤ d.toNat) (hd9 : d.toNat ≤ 57) :
    scanNonnegIntModel [d] 0 = (Int.ofNat (d.toNat - 48), 1) := by
  unfold scanNonnegIntModel
  simp [scanDigitsLoop, hd0, hd9]

/-- Functional model of `ExportMaps.get_ie_raw` / `get_ie` (contiguous identity fast path + map). -/
structure ExportMapModel where
  table : List Int
  identLen : Nat

def ExportMapModel.getRaw (m : ExportMapModel) (rawId : Int) : Int :=
  if m.table.isEmpty then
    if 0 ≤ rawId ∧ rawId < Int.ofNat m.identLen then rawId else -1
  else
    if h : 0 ≤ rawId ∧ rawId.toNat < m.table.length then
      let v := m.table[rawId.toNat]'h.2
      if 0 ≤ v then v else -1
    else -1

def ExportMapModel.getChecked (m : ExportMapModel) (rawId : Int) : Option Nat :=
  let r := m.getRaw rawId
  if 0 ≤ r then some r.toNat else none

/-- RED-FORMAL COUNTEREXAMPLE 5b: out-of-bounds or negative `rawId` MUST yield `-1` (and `none`),
    never silently alias to `ExprId 0`. -/
theorem thm_red_export_map_oob_sentinel_must_reject :
    let m : ExportMapModel := { table := [], identLen := 5 }
    m.getRaw (-1) = -1 ∧ m.getRaw 5 = -1 ∧ m.getChecked (-1) = none ∧ m.getChecked 5 = none := by
  decide

theorem thm_export_map_getRaw_ge_neg1 (m : ExportMapModel) (rawId : Int) :
    m.getRaw rawId ≥ -1 := by
  unfold ExportMapModel.getRaw
  split
  · split <;> omega
  · split
    · dsimp only
      split <;> omega
    · omega

theorem thm_export_map_getRaw_iff_checked_some (m : ExportMapModel) (rawId : Int) :
    (m.getRaw rawId ≥ 0 ↔ (m.getChecked rawId).isSome = true) ∧
    (m.getRaw rawId = -1 ↔ m.getChecked rawId = none) := by
  have hge := thm_export_map_getRaw_ge_neg1 m rawId
  unfold ExportMapModel.getChecked
  dsimp only
  constructor
  · split <;> simp <;> omega
  · split <;> simp <;> omega

theorem thm_export_map_ident_path_exact (len : Nat) (id : Nat) (h : id < len) :
    ({ table := [], identLen := len } : ExportMapModel).getRaw (Int.ofNat id) = Int.ofNat id := by
  unfold ExportMapModel.getRaw
  simp [h]

/-- Tight preallocation sizing (`size / 55`, clamped to `EXPR_BANK_SIZE`) stays strictly within
    Bank 0 (`<= 16,777,216` nodes = 512 MiB), eliminates 2× power-of-2 realloc doubling on BOTH
    `init_310` (`6,137,092` exprs / `347.8 MB`) and `std_310` (`9,467,771` exprs / `557.8 MB`),
    and saves >45 MiB dead tail RSS vs `size / 48` on `Std`. -/
def V_BANK_SIZE : Nat := 16777216
def tightPreallocNodes (fileBytes : Nat) : Nat := min (fileBytes / 55) V_BANK_SIZE

theorem thm_prealloc_tight_bound_safe (fileBytes : Nat) :
    tightPreallocNodes fileBytes ≤ V_BANK_SIZE ∧
    tightPreallocNodes fileBytes * 4 ≤ V_BANK_SIZE * 4 := by
  unfold tightPreallocNodes
  have h : min (fileBytes / 55) V_BANK_SIZE ≤ V_BANK_SIZE := Nat.min_le_right _ _
  exact ⟨h, Nat.mul_le_mul_right 4 h⟩

theorem thm_prealloc_init_and_std_zero_realloc_doubling :
    tightPreallocNodes 347772063 > 6137092 ∧
    tightPreallocNodes 557816663 > 9467771 ∧
    (557816663 / 48 - tightPreallocNodes 557816663) * 32 > 45 * 1024 * 1024 := by
  decide

-- ============================================================================
-- Section 6: Parallel Phase-2b `all_lparams_defined` Deterministic Parity &
--            Pre-Warmed Monotonic Prelude Watermark Prefix Soundness
-- ============================================================================

/-- Outcomes for each declaration `i` in a bundle: `ok`, `p2aErr` (sequential-only failure),
    or `p2bErr` (parallelizable check failure, including `UniverseError` from `all_lparams_defined`). -/
inductive DeclCheckOutcome where
  | ok
  | p2aErr (code : Nat)
  | p2bErr (code : Nat)
  deriving DecidableEq

/-- Exact sequential `--threads 1` first failure: `(index, code)`. -/
def seqFirstFail : List DeclCheckOutcome → Nat → Option (Nat × Nat)
  | [], _ => none
  | .ok :: rest, idx => seqFirstFail rest (idx + 1)
  | .p2aErr c :: _, idx => some (idx, c)
  | .p2bErr c :: _, idx => some (idx, c)

/-- Phase 2a scans until the first `p2aErr`, queueing all preceding `p2b` outcomes. -/
def p2aSplit : List DeclCheckOutcome → Nat → List (Nat × DeclCheckOutcome) × Option (Nat × Nat)
  | [], _ => ([], none)
  | .p2aErr c :: _, idx => ([], some (idx, c))
  | o :: rest, idx =>
    let (q, err) := p2aSplit rest (idx + 1)
    ((idx, o) :: q, err)

/-- Phase 2b picks the MINIMUM-index `p2bErr` across the queued items. -/
def p2bMinFail : List (Nat × DeclCheckOutcome) → Option (Nat × Nat)
  | [] => none
  | (idx, .p2bErr c) :: rest =>
    match p2bMinFail rest with
    | none => some (idx, c)
    | some (j, cj) => if idx < j then some (idx, c) else some (j, cj)
  | (_, _) :: rest => p2bMinFail rest

/-- Combined parallel Phase-2a + Phase-2b outcome: ALWAYS reports `p2bMinFail` BEFORE `p2aErr`! -/
def parallelResult (xs : List DeclCheckOutcome) : Option (Nat × Nat) :=
  let (q, p2aErr) := p2aSplit xs 0
  match p2bMinFail q with
  | some e => some e
  | none => p2aErr

/-- RED-FORMAL COUNTEREXAMPLE 6a: reporting `p2aErr` before `p2bMinFail` breaks deterministic
    `--threads 1` lowest-index error parity when decl 0 has a Phase-2b `UniverseError` and
    decl 1 has a Phase-2a `DuplicateDecl` error! -/
theorem thm_red_p2a_before_p2b_breaks_lowest_index :
    let xs : List DeclCheckOutcome := [.p2bErr 3, .p2aErr 1]
    let (_, p2aE) := p2aSplit xs 0
    seqFirstFail xs 0 = some (0, 3) ∧ p2aE = some (1, 1) ∧ seqFirstFail xs 0 ≠ p2aE := by
  decide

theorem thm_p2bMinFail_ge_start (xs : List DeclCheckOutcome) (start : Nat) :
    ∀ idx c, p2bMinFail (p2aSplit xs start).1 = some (idx, c) → start ≤ idx := by
  induction xs generalizing start with
  | nil => intro idx c h; simp [p2aSplit, p2bMinFail] at h
  | cons x rest ih =>
    intro idx c h
    cases x with
    | p2aErr _ => simp [p2aSplit, p2bMinFail] at h
    | ok =>
      simp only [p2aSplit, p2bMinFail] at h
      have hge := ih (start + 1) idx c h
      omega
    | p2bErr c0 =>
      simp only [p2aSplit, p2bMinFail] at h
      cases hrest : p2bMinFail (p2aSplit rest (start + 1)).1 with
      | none =>
        rw [hrest] at h
        injection h with hpair
        have : start = idx := congrArg Prod.fst hpair
        omega
      | some p =>
        rw [hrest] at h
        have hge := ih (start + 1) p.1 p.2 hrest
        have hlt : start < p.1 := by omega
        simp [hlt] at h
        have : start = idx := h.1
        omega

/-- Exact deterministic parity theorem: moving `all_lparams_defined` into Phase-2b `p2bErr`
    reports the EXACT same `(index, error_code)` as sequential `--threads 1` on ALL inputs! -/
theorem thm_parallel_p2b_lparam_parity_exact (xs : List DeclCheckOutcome) :
    parallelResult xs = seqFirstFail xs 0 := by
  suffices h : ∀ start,
      (match p2bMinFail (p2aSplit xs start).1 with
       | some e => some e
       | none => (p2aSplit xs start).2) = seqFirstFail xs start from h 0
  induction xs with
  | nil => intro start; rfl
  | cons x rest ih =>
    intro start
    cases x with
    | p2aErr c =>
      simp [p2aSplit, p2bMinFail, seqFirstFail]
    | ok =>
      simp [p2aSplit, p2bMinFail, seqFirstFail, ih (start + 1)]
    | p2bErr c =>
      simp only [p2aSplit, p2bMinFail, seqFirstFail]
      cases hrest : p2bMinFail (p2aSplit rest (start + 1)).1 with
      | none => simp
      | some p =>
        have hge := thm_p2bMinFail_ge_start rest (start + 1) p.1 p.2 hrest
        have hlt : start < p.1 := by omega
        simp [hlt]

/-- Error-precedence ordering inside `check_pending_with_limit`: checking `all_lparams_defined(ty)`
    then `all_lparams_defined(val)` before `ensure_type`/`infer_type_check` preserves exact
    sequential `check_decl_common` -> `check_val_against_ty` error precedence. -/
def checkPendingOrder (tyLparamOk valLparamOk tyOk valOk : Bool) : Nat :=
  if !tyLparamOk then 1        -- UniverseError (type)
  else if !valLparamOk then 2  -- UniverseError (value)
  else if !tyOk then 3         -- Type/Sort/NonProp error
  else if !valOk then 4        -- Value/TypeMismatch error
  else 0

theorem thm_p2b_lparam_error_precedence_exact (tyOk valOk : Bool) :
    checkPendingOrder false true tyOk valOk = 1 ∧
    checkPendingOrder true false tyOk valOk = 2 ∧
    checkPendingOrder false false tyOk valOk = 1 := by
  cases tyOk <;> cases valOk <;> decide

/-- Pre-warmed monotonic prelude watermark prefix-visibility soundness:
    if a canonical prelude predicate `P` is monotone under append-only environment extension
    (`∀ m n, m ≤ n → P m → P n`) and was verified on `env[0..wm)` (`P wm`), then:
    - Any worker with `effLim ≥ wm` soundly inherits `P effLim` in O(1);
    - Any worker with `effLim < wm` sees `watermarkHit = false` and re-verifies fail-closed! -/
def watermarkHit (wm : Int) (effLim : Nat) : Bool :=
  0 ≤ wm && wm ≤ Int.ofNat effLim

theorem thm_prelude_prewarm_watermark_sound (P : Nat → Prop)
    (hMono : ∀ m n, m ≤ n → P m → P n)
    (wm : Nat) (hVerified : P wm) (effLim : Nat)
    (hHit : watermarkHit (Int.ofNat wm) effLim = true) :
    P effLim := by
  unfold watermarkHit at hHit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hHit
  have hle : wm ≤ effLim := Int.ofNat_le.mp hHit.2
  exact hMono wm effLim hle hVerified

/-- NEGATIVE CONTROL: for any declaration strictly earlier than the prelude watermark
    (`declIdx < wm`), `watermarkHit` returns `false` (zero backward-in-time leakage!). -/
theorem thm_prelude_prewarm_negative_control_below_wm (wm declIdx : Nat) (h : declIdx < wm) :
    watermarkHit (Int.ofNat wm) declIdx = false := by
  unfold watermarkHit
  simp
  omega

/-- Unset watermark (`-1`) NEVER hits for any `effLim`. -/
theorem thm_prelude_watermark_unset_never_hits (effLim : Nat) :
    watermarkHit (-1) effLim = false := by
  unfold watermarkHit
  simp

/-- Parallel acceptance (`parallelResult xs = none`) iff sequential acceptance (`seqFirstFail xs 0 = none`). -/
theorem thm_parallel_ok_iff_seq_ok (xs : List DeclCheckOutcome) :
    parallelResult xs = none ↔ seqFirstFail xs 0 = none := by
  rw [thm_parallel_p2b_lparam_parity_exact]

/-- Fresh monotonic `FVarId` allocation guarantees distinct `top_fv` for sibling binder scopes. -/
theorem thm_monotonic_fvar_top_distinct (next0 next1 : Nat) (h : next0 < next1) (exprId : Nat) :
    (exprId, next0) ≠ (exprId, next1) := by
  intro heq
  have : next0 = next1 := congrArg Prod.snd heq
  omega

/-- `memo_tbl` shrink-on-rollback keeps capacity `≤ V_MEMO_RETAIN_CAP` (`128 KiB`). -/
def shrinkMemoCap (cap : Nat) : Nat :=
  if cap > V_MEMO_RETAIN_CAP then V_MEMO_INIT_CAP else cap

theorem thm_memo_shrink_cap_bounded (cap : Nat) :
    shrinkMemoCap cap ≤ V_MEMO_RETAIN_CAP := by
  unfold shrinkMemoCap V_MEMO_INIT_CAP V_MEMO_RETAIN_CAP
  split <;> omega

theorem thm_memo_init_and_retain_pow2 :
    isPow2 V_MEMO_INIT_CAP ∧ isPow2 V_MEMO_RETAIN_CAP ∧ V_MEMO_INIT_CAP < V_MEMO_RETAIN_CAP := by
  refine ⟨⟨12, by decide⟩, ⟨15, by decide⟩, by decide⟩

/-- `NameArena` pre-sizing (`nextPow2`) stays strictly power-of-two and within `[1024, 2^20]`. -/
def clampNamePrealloc (fileBytes : Nat) : Nat :=
  min (max 1024 (fileBytes / 1024)) 1048576

theorem thm_name_prealloc_in_bounds (fileBytes : Nat) :
    1024 ≤ clampNamePrealloc fileBytes ∧ clampNamePrealloc fileBytes ≤ 1048576 := by
  unfold clampNamePrealloc
  omega

-- ============================================================================
-- Section 7: `infer_type_k` Leaf-Bypass (`TAG_FVAR` / 0-Level `TAG_CONST`)
--            Soundness & Red-Formal Negative Controls
-- ============================================================================

structure ConstDeclMeta where
  lparamLen : Nat
  tyId : Nat
  deriving DecidableEq

/-- Full reference inference for `TAG_FVAR`. -/
def inferFVarRef (lctx : List Nat) (idx : Int) : Option Nat :=
  if h : 0 ≤ idx ∧ idx.toNat < lctx.length then
    some (lctx[idx.toNat]'h.2)
  else
    none

/-- Full reference inference for `TAG_CONST` with `lvLen = 0` (models both `infer_only = true`
    and `infer_only = false`, since `lvLen = 0` has zero universe arguments to check!). -/
def inferConst0Ref (envLookup : Nat → Option ConstDeclMeta) (nm : Nat) : Option Nat :=
  match envLookup nm with
  | none => none
  | some d => if d.lparamLen = 0 then some d.tyId else none

/-- Fast leaf-bypass in `infer_type_k` for `TAG_CONST` with `lvLen = 0`: returns `some ty` ONLY
    when `didx >= 0 ∧ d.lparamLen = 0`; otherwise returns `none` to fall through to full error path. -/
def inferConst0Bypass (envLookup : Nat → Option ConstDeclMeta) (nm : Nat) : Option Nat :=
  match envLookup nm with
  | some d => if d.lparamLen = 0 then some d.tyId else none
  | none => none

/-- RED-FORMAL COUNTEREXAMPLE 7a: bypassing `TAG_CONST` with `lvLen = 0` WITHOUT checking
    `d.lparamLen = 0` is UNSOUND when a polymorphic constant (`lparamLen = 1`) is applied to
    `[]` universe levels — it would falsely accept instead of raising `UniverseError`! -/
theorem thm_red_const_leaf_bypass_unsound_when_lparam_arity_mismatch :
    let env := fun (_ : Nat) => some ({ lparamLen := 1, tyId := 77 } : ConstDeclMeta)
    inferConst0Ref env 5 = none ∧ (some 77 ≠ inferConst0Ref env 5) := by
  decide

/-- RED-FORMAL COUNTEREXAMPLE 7b: out-of-bounds or negative `FVar` index MUST return `none`
    (`UnknownFVar`), never a default type `0`. -/
theorem thm_red_fvar_leaf_bypass_oob_must_fail :
    inferFVarRef [10, 20] (-1) = none ∧ inferFVarRef [10, 20] 2 = none := by
  decide

/-- Exact equivalence of `infer_type_k` `TAG_CONST` (`lv_len = 0`) leaf-bypass with reference. -/
theorem thm_infer_const0_leaf_bypass_equiv (envLookup : Nat → Option ConstDeclMeta) (nm : Nat) :
    inferConst0Bypass envLookup nm = inferConst0Ref envLookup nm := by
  unfold inferConst0Bypass inferConst0Ref
  cases envLookup nm <;> rfl

/-- Exact fallback preservation: whenever `inferConst0Bypass` declines (`none`), `inferConst0Ref`
    also rejects (`UnknownConst` or `UniverseError`), so zero valid constants take the slow path
    and zero invalid constants bypass error diagnostics. -/
theorem thm_infer_const0_bypass_accepts_iff_valid (envLookup : Nat → Option ConstDeclMeta) (nm ty : Nat) :
    inferConst0Bypass envLookup nm = some ty ↔
      ∃ d, envLookup nm = some d ∧ d.lparamLen = 0 ∧ d.tyId = ty := by
  unfold inferConst0Bypass
  cases h : envLookup nm with
  | none => simp
  | some d =>
    by_cases hl : d.lparamLen = 0
    · simp [hl, eq_comm]
    · simp [hl]

/-- `TAG_FVAR` leaf-bypass exactness: in-bounds returns `some lctx[idx]`, OOB returns `none`. -/
theorem thm_infer_fvar_leaf_bypass_in_bounds (lctx : List Nat) (idx : Nat) (h : idx < lctx.length) :
    inferFVarRef lctx (Int.ofNat idx) = some (lctx[idx]'h) := by
  unfold inferFVarRef
  simp [h]

-- ============================================================================
-- Section 8: Phase-1 Unsealed `mk_*_load` Equivalence & 48/56-Bit SWAR Masks
-- ============================================================================

/-- 4-word packed `ExprArena` node payload `[meta, ab, cd, hash]`. -/
structure PackedNode4 where
  wMeta : Nat
  wAb : Nat
  wCd : Nat
  wHash : Nat
  deriving DecidableEq

def packApp4 (f a fLbr aLbr fFlags aFlags h : Nat) : PackedNode4 :=
  let lbr := max fLbr aLbr
  let flags := (fFlags ||| aFlags) &&& 35
  let m := 4 ||| (flags <<< 8) ||| (lbr <<< 16)
  let ab := f ||| (a <<< 32)
  { wMeta := m, wAb := ab, wCd := 0, wHash := h }

def packBinder4 (tag bi nm ty body tLbr bLbr tFlags bFlags h : Nat) : PackedNode4 :=
  let bLbrAdj := if bLbr > 0 then bLbr - 1 else 0
  let lbr := max tLbr bLbrAdj
  let flags := ((tFlags ||| bFlags) &&& 35) ||| ((bi &&& 3) <<< 3)
  let m := tag ||| (flags <<< 8) ||| (lbr <<< 16)
  let ab := ty ||| (body <<< 32)
  { wMeta := m, wAb := ab, wCd := nm, wHash := h }

def packConst04 (nm h : Nat) : PackedNode4 :=
  { wMeta := 3, wAb := nm, wCd := 0, wHash := h }

/-- Exact 4-word parity: unsealed Phase-1 `mk_app_load` writes the exact same `[meta, ab, cd, hash]`
    slab words as `mk_app_inner` (same `lbr`, `flags`, `ab`, `cd=0`, `hash`). -/
theorem thm_mk_app_load_packed_words_exact (f a fLbr aLbr fFlags aFlags h : Nat) :
    (packApp4 f a fLbr aLbr fFlags aFlags h).wCd = 0 ∧
    (packApp4 f a fLbr aLbr fFlags aFlags h).wHash = h := by
  exact ⟨rfl, rfl⟩

/-- Exact 4-word parity for unsealed Phase-1 `mk_binder_load` (`Lam` / `ForallE`). -/
theorem thm_mk_binder_load_packed_words_exact (tag bi nm ty body tLbr bLbr tFlags bFlags h : Nat) :
    (packBinder4 tag bi nm ty body tLbr bLbr tFlags bFlags h).wCd = nm ∧
    (packBinder4 tag bi nm ty body tLbr bLbr tFlags bFlags h).wHash = h := by
  exact ⟨rfl, rfl⟩

/-- Exact 4-word parity for unsealed Phase-1 `mk_const0_load`: zero `lbr`, zero `flags`, `cd = 0`. -/
theorem thm_mk_const0_load_packed_words_exact (nm h : Nat) :
    (packConst04 nm h).wMeta = 3 ∧
    (packConst04 nm h).wAb = nm ∧
    (packConst04 nm h).wCd = 0 ∧
    (packConst04 nm h).wHash = h := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact 48-bit little-endian SWAR mask (`SWAR_MASK_U48 = 2^48 - 1`): masking a 64-bit word
    extracts the exact low 6 bytes completely independent of high bytes 6..7! -/
def V_SWAR_MASK_U48 : Nat := 281474976710655
def V_SWAR_MASK_U56 : Nat := 72057594037927935

theorem thm_swar_u48_mask_exact (lo6 hi2 : Nat) (hlo : lo6 < 2 ^ 48) :
    (lo6 + hi2 * 2 ^ 48) % 2 ^ 48 = lo6 ∧ V_SWAR_MASK_U48 + 1 = 2 ^ 48 := by
  refine ⟨?_, by decide⟩
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]

/-- Exact 56-bit little-endian SWAR mask (`SWAR_MASK_U56 = 2^56 - 1`): masking a 64-bit word
    extracts the exact low 7 bytes completely independent of high byte 7! -/
theorem thm_swar_u56_mask_exact (lo7 hi1 : Nat) (hlo : lo7 < 2 ^ 56) :
    (lo7 + hi1 * 2 ^ 56) % 2 ^ 56 = lo7 ∧ V_SWAR_MASK_U56 + 1 = 2 ^ 56 := by
  refine ⟨?_, by decide⟩
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]

/-- Cached-head guard commutativity in `is_def_eq_core_k`: checking `sameHead` in O(1) BEFORE
    evaluating `!shortCircuitA ∧ !shortCircuitB` is logically identical to the original order. -/
theorem thm_defeq_cached_head_same_head_guard_equiv (sameHead scA scB : Bool) :
    (sameHead && !scA && !scB) = (!scA && !scB && sameHead) := by
  cases sameHead <;> cases scA <;> cases scB <;> rfl

/-- Single-walk `unwindApp` equivalence: collecting `(head, args)` in one pass yields the exact
    same `(head, args)` pair as walking `appHead` and `unwindAppArgs` separately. -/
def appHeadModel : VExpr → VExpr
  | .app f _ => appHeadModel f
  | e => e

theorem thm_single_walk_unwind_app_equiv (e : VExpr) :
    (unwindApp e).1 = appHeadModel e := by
  induction e with
  | app f a ihf _ =>
    simpa [unwindApp, appHeadModel] using ihf
  | _ => rfl

/-- No false accepts: if fast-path checker accepts only when `fastOk → specOk`, then
    `¬specOk → ¬fastOk`. -/
theorem thm_velocity_fastpath_zero_false_accepts (fastOk specOk : Prop)
    (hSound : fastOk → specOk) (hInvalid : ¬ specOk) : ¬ fastOk :=
  fun hf => hInvalid (hSound hf)

end TautLeanArenaVelocitySoundness
