/-!
# Declarative Specification & Cache-Aware Soundness for a Fixed `def_eq` Fragment
(`proofs/lean4/DefEqFragmentSpec.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, standard axioms only)
declarative specification and cache-aware soundness proof for the fixed structural +
symmetric/transitive + delta/beta-head fragment of `lean_kernel/def_eq.taut`:

1. **Declarative relation `DefEqSpec Γ a b`** (auditable 8-rule specification).
2. **Explicit four-outcome checker result** (`eqTrue | eqFalse | fuelExhausted | unsupported`)
   mapping to `lean_kernel/def_eq.taut` raw status codes (`1`, `0`, `-1`, `-2`).
3. **Cache-aware soundness (`thm_cached_def_eq_sound`)**:
   - Assuming every cached `eqTrue` entry satisfies `DefEqSpec`, `isDefEqRaw` returning
     `eqTrue` (`1`) implies `DefEqSpec Γ (arena a) (arena b)` AND preserves the cache
     invariant after canonical symmetric insertion `(min(a, b), max(a, b)) ↦ eqTrue`.
4. **Recursion depth guard (`thm_rec_depth_exceeded_fuel_exhausted`)**:
   - On `recDepth > 4096`, `isDefEqRaw` returns `fuelExhausted` (`-1`), NEVER `eqFalse` (`0`)
     or `eqTrue` (`1`), and leaves the cache untouched.
5. **Out-of-fragment isolation (`thm_unsupported_outcome`)**:
   - Distinct out-of-fragment constructs return `unsupported`, NEVER `eqTrue` or `eqFalse`,
     and are never cached as `eqTrue`.
-/

namespace DefEqFragmentSpec

/-- Fixed fragment AST mirroring `lean_kernel/expr.taut` tags (`Sort`, `BVar`, `FVar`,
    `Const`, `App`, `Lam`, `ForallE`) plus an explicit `other` tag for constructs outside
    this fragment (projections, recursors, literals, quotient rules, eta). -/
inductive FExpr where
  | sort (u : Nat)
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | const (name : String)
  | app (f a : FExpr)
  | lam (ty body : FExpr)
  | forallE (ty body : FExpr)
  | other (tag : Nat)
  deriving DecidableEq

/-- Capture-avoiding De Bruijn shift on `FExpr`. -/
def FExpr.shift (t : FExpr) (cutoff delta : Nat) : FExpr :=
  match t with
  | .sort u => .sort u
  | .bvar i => .bvar (if i ≥ cutoff then i + delta else i)
  | .fvar id => .fvar id
  | .const n => .const n
  | .app f a => .app (f.shift cutoff delta) (a.shift cutoff delta)
  | .lam ty bd => .lam (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .forallE ty bd => .forallE (ty.shift cutoff delta) (bd.shift (cutoff + 1) delta)
  | .other tag => .other tag

/-- Capture-avoiding De Bruijn substitution on `FExpr`. -/
def FExpr.subst (t : FExpr) (target : Nat) (repl : FExpr) : FExpr :=
  match t with
  | .sort u => .sort u
  | .bvar i =>
    if i = target then repl.shift 0 target
    else if i > target then .bvar (i - 1)
    else .bvar i
  | .fvar id => .fvar id
  | .const n => .const n
  | .app f a => .app (f.subst target repl) (a.subst target repl)
  | .lam ty bd => .lam (ty.subst target repl) (bd.subst (target + 1) repl)
  | .forallE ty bd => .forallE (ty.subst target repl) (bd.subst (target + 1) repl)
  | .other tag => .other tag

/-- Instantiate bound variable `#0` with `arg` (beta-contraction body). -/
def FExpr.inst0 (body arg : FExpr) : FExpr :=
  body.subst 0 arg

/-- Global definition environment mapping defined constant names (`DK_DEF`) to their bodies. -/
abbrev FEnv := String → Option FExpr

/-- Declarative definitional equality specification for the fixed structural +
    symmetric/transitive + delta/beta-head fragment. -/
inductive DefEqSpec (Γ : FEnv) : FExpr → FExpr → Prop where
  | refl (a : FExpr) : DefEqSpec Γ a a
  | symm {a b : FExpr} : DefEqSpec Γ a b → DefEqSpec Γ b a
  | trans {a b c : FExpr} : DefEqSpec Γ a b → DefEqSpec Γ b c → DefEqSpec Γ a c
  | delta {c : String} {body : FExpr} : Γ c = some body → DefEqSpec Γ (.const c) body
  | beta (ty body arg : FExpr) : DefEqSpec Γ (.app (.lam ty body) arg) (body.inst0 arg)
  | app {f1 f2 a1 a2 : FExpr} :
      DefEqSpec Γ f1 f2 → DefEqSpec Γ a1 a2 → DefEqSpec Γ (.app f1 a1) (.app f2 a2)
  | lam {t1 t2 b1 b2 : FExpr} :
      DefEqSpec Γ t1 t2 → DefEqSpec Γ b1 b2 → DefEqSpec Γ (.lam t1 b1) (.lam t2 b2)
  | forallE {t1 t2 b1 b2 : FExpr} :
      DefEqSpec Γ t1 t2 → DefEqSpec Γ b1 b2 → DefEqSpec Γ (.forallE t1 b1) (.forallE t2 b2)

/-- Explicit checker outcome separating positive proof, negative answer, fuel/depth
    exhaustion (`FuelExhausted`), and out-of-fragment terms (`Unsupported`). -/
inductive DefEqOutcome where
  | eqTrue
  | eqFalse
  | fuelExhausted
  | unsupported
  deriving DecidableEq

/-- Maps `DefEqOutcome` to `lean_kernel/def_eq.taut` unboxed raw return codes. -/
def DefEqOutcome.toRawCode : DefEqOutcome → Int
  | .eqTrue        => 1
  | .eqFalse       => 0
  | .fuelExhausted => -1
  | .unsupported   => -2

/-- Recursion depth budget matching `if self.rec_depth > 4096` in `lean_kernel/def_eq.taut`. -/
def MAX_REC_DEPTH : Nat := 4096

/-- Predicate identifying terms outside the modeled fragment. -/
def isUnsupported : FExpr → Bool
  | .other _ => true
  | _        => false

/-- Single-step weak-head delta/beta reduction. -/
def whnfStep (Γ : FEnv) : FExpr → Option FExpr
  | .const c => Γ c
  | .app (.lam _ body) arg => some (body.inst0 arg)
  | .app f a =>
    match whnfStep Γ f with
    | some f' => some (.app f' a)
    | none    => none
  | _ => none

theorem thm_whnfStep_sound (Γ : FEnv) (e e' : FExpr)
    (h : whnfStep Γ e = some e') :
    DefEqSpec Γ e e' := by
  induction e generalizing e' with
  | const c =>
    unfold whnfStep at h
    exact DefEqSpec.delta h
  | app f a ihf _ =>
    cases f with
    | lam ty body =>
      unfold whnfStep at h
      injection h with heq
      subst heq
      exact DefEqSpec.beta ty body a
    | sort u =>
      unfold whnfStep at h
      cases h
    | bvar i =>
      unfold whnfStep at h
      cases h
    | fvar id =>
      unfold whnfStep at h
      cases h
    | const c =>
      unfold whnfStep at h
      cases hstep : Γ c with
      | none => simp [whnfStep, hstep] at h
      | some body =>
        simp [whnfStep, hstep] at h
        subst h
        exact DefEqSpec.app (DefEqSpec.delta hstep) (DefEqSpec.refl a)
    | app f1 a1 =>
      unfold whnfStep at h
      cases hstep : whnfStep Γ (.app f1 a1) with
      | none => simp [hstep] at h
      | some f' =>
        simp [hstep] at h
        subst h
        exact DefEqSpec.app (ihf f' hstep) (DefEqSpec.refl a)
    | forallE t b =>
      unfold whnfStep at h
      cases h
    | other tag =>
      unfold whnfStep at h
      cases h
  | sort _ => unfold whnfStep at h; cases h
  | bvar _ => unfold whnfStep at h; cases h
  | fvar _ => unfold whnfStep at h; cases h
  | lam _ _ => unfold whnfStep at h; cases h
  | forallE _ _ => unfold whnfStep at h; cases h
  | other _ => unfold whnfStep at h; cases h

/-- Bounded structural equality mirroring `is_struct_eq_rec` (`depth <= 256`). -/
def structEqBounded : Nat → FExpr → FExpr → Bool
  | 0, _, _ => false
  | _ + 1, .sort u1, .sort u2 => decide (u1 = u2)
  | _ + 1, .bvar i1, .bvar i2 => decide (i1 = i2)
  | _ + 1, .fvar x1, .fvar x2 => decide (x1 = x2)
  | _ + 1, .const c1, .const c2 => decide (c1 = c2)
  | d + 1, .app f1 a1, .app f2 a2 =>
    structEqBounded d f1 f2 && structEqBounded d a1 a2
  | d + 1, .lam t1 b1, .lam t2 b2 =>
    structEqBounded d t1 t2 && structEqBounded d b1 b2
  | d + 1, .forallE t1 b1, .forallE t2 b2 =>
    structEqBounded d t1 t2 && structEqBounded d b1 b2
  | _, _, _ => false

theorem thm_structEqBounded_sound (depth : Nat) (a b : FExpr)
    (h : structEqBounded depth a b = true) :
    a = b := by
  induction depth generalizing a b with
  | zero => cases h
  | succ d ih =>
    cases a <;> cases b <;> unfold structEqBounded at h
    all_goals first
      | cases h
      | (have heq := of_decide_eq_true h; subst heq; rfl)
      | (simp only [Bool.and_eq_true] at h
         have h1 := ih _ _ h.1
         have h2 := ih _ _ h.2
         subst h1; subst h2; rfl)

/-- Fuel-bounded core definitional equality checker for the fixed fragment
    (structural + symmetric/transitive + delta/beta-head). -/
def isDefEqCore (Γ : FEnv) : Nat → FExpr → FExpr → DefEqOutcome
  | 0, _, _ => .fuelExhausted
  | fuel + 1, a, b =>
    if a == b then
      .eqTrue
    else if isUnsupported a || isUnsupported b then
      .unsupported
    else
      match whnfStep Γ a with
      | some a' => isDefEqCore Γ fuel a' b
      | none =>
        match whnfStep Γ b with
        | some b' => isDefEqCore Γ fuel a b'
        | none =>
          match a, b with
          | .app f1 a1, .app f2 a2 =>
            match isDefEqCore Γ fuel f1 f2 with
            | .eqTrue => isDefEqCore Γ fuel a1 a2
            | other   => other
          | .lam t1 b1, .lam t2 b2 =>
            match isDefEqCore Γ fuel t1 t2 with
            | .eqTrue => isDefEqCore Γ fuel b1 b2
            | other   => other
          | .forallE t1 b1, .forallE t2 b2 =>
            match isDefEqCore Γ fuel t1 t2 with
            | .eqTrue => isDefEqCore Γ fuel b1 b2
            | other   => other
          | _, _ => .eqFalse

/-- Soundness of the uncached fragment core checker: every `.eqTrue` result witnesses
    a derivation in `DefEqSpec Γ a b`. -/
theorem thm_isDefEqCore_sound (Γ : FEnv) (fuel : Nat) (a b : FExpr)
    (h : isDefEqCore Γ fuel a b = .eqTrue) :
    DefEqSpec Γ a b := by
  induction fuel generalizing a b with
  | zero =>
    unfold isDefEqCore at h
    cases h
  | succ f ih =>
    unfold isDefEqCore at h
    split at h
    · rename_i heq
      have hab : a = b := beq_iff_eq.mp heq
      subst hab
      exact DefEqSpec.refl a
    · split at h
      · cases h
      · cases ha : whnfStep Γ a with
        | some a' =>
          simp only [ha] at h
          exact DefEqSpec.trans (thm_whnfStep_sound Γ a a' ha) (ih a' b h)
        | none =>
          simp only [ha] at h
          cases hb : whnfStep Γ b with
          | some b' =>
            simp only [hb] at h
            exact DefEqSpec.trans (ih a b' h) (DefEqSpec.symm (thm_whnfStep_sound Γ b b' hb))
          | none =>
            simp only [hb] at h
            cases a with
            | app f1 a1 =>
              cases b with
              | app f2 a2 =>
                simp only at h
                cases h1 : isDefEqCore Γ f f1 f2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.app (ih f1 f2 h1) (ih a1 a2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | lam t1 b1 =>
              cases b with
              | lam t2 b2 =>
                simp only at h
                cases h1 : isDefEqCore Γ f t1 t2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.lam (ih t1 t2 h1) (ih b1 b2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | forallE t1 b1 =>
              cases b with
              | forallE t2 b2 =>
                simp only at h
                cases h1 : isDefEqCore Γ f t1 t2 with
                | eqTrue =>
                  rw [h1] at h
                  exact DefEqSpec.forallE (ih t1 t2 h1) (ih b1 b2 h)
                | eqFalse => rw [h1] at h; cases h
                | fuelExhausted => rw [h1] at h; cases h
                | unsupported => rw [h1] at h; cases h
              | _ => cases h
            | _ => cases h

/-- Canonical symmetric cache key `(min(a, b), max(a, b))` matching
    `lean_kernel/def_eq.taut:156-157`. -/
def canonKey (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

/-- Associative pair cache mirroring `IntPairCache` (`def_eq_cache`). -/
abbrev DefEqCache := List ((Nat × Nat) × DefEqOutcome)

def cacheGet (cache : DefEqCache) (k : Nat × Nat) : Option DefEqOutcome :=
  match cache with
  | [] => none
  | (k0, v) :: rest => if k0 == k then some v else cacheGet rest k

def cacheSet (cache : DefEqCache) (k : Nat × Nat) (v : DefEqOutcome) : DefEqCache :=
  (k, v) :: cache

/-- Cache Soundness Invariant: every `eqTrue` (`1`) entry in `cache` corresponds to a
    valid `DefEqSpec` derivation between `arena k1` and `arena k2`. -/
def CacheSound (Γ : FEnv) (arena : Nat → FExpr) (cache : DefEqCache) : Prop :=
  ∀ k1 k2, cacheGet cache (k1, k2) = some .eqTrue →
    DefEqSpec Γ (arena k1) (arena k2)

theorem thm_cacheGet_canonKey_sound (Γ : FEnv) (arena : Nat → FExpr)
    (cache : DefEqCache) (a b : Nat)
    (hinv : CacheSound Γ arena cache)
    (hhit : cacheGet cache (canonKey a b) = some .eqTrue) :
    DefEqSpec Γ (arena a) (arena b) := by
  unfold canonKey at hhit
  split at hhit
  · exact hinv a b hhit
  · exact DefEqSpec.symm (hinv b a hhit)

theorem thm_cacheSet_preserves_sound (Γ : FEnv) (arena : Nat → FExpr)
    (cache : DefEqCache) (a b : Nat) (out : DefEqOutcome)
    (hinv : CacheSound Γ arena cache)
    (hval : out = .eqTrue → DefEqSpec Γ (arena a) (arena b)) :
    CacheSound Γ arena (cacheSet cache (canonKey a b) out) := by
  intro k1 k2 hget
  unfold cacheSet cacheGet at hget
  split at hget
  · rename_i hkeq
    injection hget with hout
    have hspec : DefEqSpec Γ (arena a) (arena b) := hval hout
    have hpair : canonKey a b = (k1, k2) := beq_iff_eq.mp hkeq
    unfold canonKey at hpair
    split at hpair
    · injection hpair with h1 h2
      subst h1; subst h2
      exact hspec
    · injection hpair with h1 h2
      subst h1; subst h2
      exact DefEqSpec.symm hspec
  · exact hinv k1 k2 hget

/-- Cached definitional equality checker directly mirroring `lean_kernel/def_eq.taut:152-184`:
    1. `a == b` fast-path -> `eqTrue` (`1`);
    2. Symmetric cache lookup `(min(a,b), max(a,b))` -> cached outcome;
    3. Bounded structural equality (`depth <= 256`) -> cache `eqTrue` and return `eqTrue`;
    4. Depth guard `recDepth > 4096` -> return `fuelExhausted` (`-1`), never caching;
    5. Core fragment check -> cache ONLY definitive outcomes (`eqTrue`/`eqFalse`), never
       caching `fuelExhausted` or `unsupported`. -/
def isDefEqRaw (Γ : FEnv) (arena : Nat → FExpr) (fuel recDepth : Nat)
    (cache : DefEqCache) (a b : Nat) : DefEqOutcome × DefEqCache :=
  if a == b then
    (.eqTrue, cache)
  else
    let k := canonKey a b
    match cacheGet cache k with
    | some out => (out, cache)
    | none =>
      if structEqBounded 256 (arena a) (arena b) then
        (.eqTrue, cacheSet cache k .eqTrue)
      else if recDepth > MAX_REC_DEPTH then
        (.fuelExhausted, cache)
      else
        let res := isDefEqCore Γ fuel (arena a) (arena b)
        match res with
        | .eqTrue => (.eqTrue, cacheSet cache k .eqTrue)
        | .eqFalse => (.eqFalse, cacheSet cache k .eqFalse)
        | .fuelExhausted => (.fuelExhausted, cache)
        | .unsupported => (.unsupported, cache)

/-- Main Cache-Aware Soundness Theorem (`thm_cached_def_eq_sound`):
    starting from any sound cache (`CacheSound`), `isDefEqRaw`:
    1. ALWAYS preserves `CacheSound` on the updated cache, AND
    2. whenever it returns `.eqTrue` (`1`), `DefEqSpec Γ (arena a) (arena b)` holds! -/
theorem thm_cached_def_eq_sound
    (Γ : FEnv) (arena : Nat → FExpr) (fuel recDepth : Nat)
    (cache : DefEqCache) (a b : Nat)
    (hinv : CacheSound Γ arena cache) :
    let res := isDefEqRaw Γ arena fuel recDepth cache a b
    CacheSound Γ arena res.2 ∧
    (res.1 = .eqTrue → DefEqSpec Γ (arena a) (arena b)) := by
  dsimp only
  unfold isDefEqRaw
  by_cases hab : (a == b) = true
  · simp only [hab, ↓reduceIte]
    have heq : a = b := beq_iff_eq.mp hab
    subst heq
    exact ⟨hinv, fun _ => DefEqSpec.refl (arena a)⟩
  · have habf : (a == b) = false := Bool.eq_false_iff.mpr hab
    simp only [habf, Bool.false_eq_true, ↓reduceIte]
    cases hget : cacheGet cache (canonKey a b) with
    | some out =>
      simp only
      refine ⟨hinv, ?_⟩
      intro hout
      subst hout
      exact thm_cacheGet_canonKey_sound Γ arena cache a b hinv hget
    | none =>
      simp only
      by_cases hstruct : structEqBounded 256 (arena a) (arena b) = true
      · simp only [hstruct, ↓reduceIte]
        have hspec : DefEqSpec Γ (arena a) (arena b) := by
          rw [thm_structEqBounded_sound 256 (arena a) (arena b) hstruct]
          exact DefEqSpec.refl (arena b)
        exact ⟨thm_cacheSet_preserves_sound Γ arena cache a b .eqTrue hinv (fun _ => hspec),
               fun _ => hspec⟩
      · have hstructf : structEqBounded 256 (arena a) (arena b) = false := Bool.eq_false_iff.mpr hstruct
        simp only [hstructf, Bool.false_eq_true, ↓reduceIte]
        by_cases hdepth : recDepth > MAX_REC_DEPTH
        · simp only [hdepth, ↓reduceIte]
          exact ⟨hinv, fun h => by cases h⟩
        · simp only [hdepth, ↓reduceIte]
          cases hcore : isDefEqCore Γ fuel (arena a) (arena b) with
          | eqTrue =>
            have hspec : DefEqSpec Γ (arena a) (arena b) :=
              thm_isDefEqCore_sound Γ fuel (arena a) (arena b) hcore
            exact ⟨thm_cacheSet_preserves_sound Γ arena cache a b .eqTrue hinv (fun _ => hspec),
                   fun _ => hspec⟩
          | eqFalse =>
            exact ⟨thm_cacheSet_preserves_sound Γ arena cache a b .eqFalse hinv (fun h => by cases h),
                   fun h => by cases h⟩
          | fuelExhausted =>
            exact ⟨hinv, fun h => by cases h⟩
          | unsupported =>
            exact ⟨hinv, fun h => by cases h⟩

/-- Recursion Depth Guard Theorem:
    whenever `recDepth > 4096` (on cache miss and non-struct-eq non-identical ids),
    `isDefEqRaw` returns `.fuelExhausted` (`-1`), NEVER `.eqFalse` (`0`) or `.eqTrue` (`1`),
    and leaves the cache unmodified. -/
theorem thm_rec_depth_exceeded_fuel_exhausted
    (Γ : FEnv) (arena : Nat → FExpr) (fuel recDepth : Nat)
    (cache : DefEqCache) (a b : Nat)
    (hne : a ≠ b)
    (hmiss : cacheGet cache (canonKey a b) = none)
    (hnstruct : structEqBounded 256 (arena a) (arena b) = false)
    (hdepth : recDepth > MAX_REC_DEPTH) :
    let res := isDefEqRaw Γ arena fuel recDepth cache a b
    res.1 = .fuelExhausted ∧
    res.1 ≠ .eqTrue ∧
    res.1 ≠ .eqFalse ∧
    res.1.toRawCode = -1 ∧
    res.2 = cache := by
  have hbeq : (a == b) = false := beq_eq_false_iff_ne.mpr hne
  have hres : isDefEqRaw Γ arena fuel recDepth cache a b = (.fuelExhausted, cache) := by
    unfold isDefEqRaw
    simp [hbeq, hmiss, hnstruct, hdepth]
  dsimp only
  rw [hres]
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · intro h; cases h
  · intro h; cases h

/-- Out-of-Fragment Isolation Theorem:
    distinct out-of-fragment terms (`arena a = .other t1`, `arena b = .other t2`, `t1 ≠ t2`)
    with sufficient depth & fuel yield `.unsupported` (NEVER `.eqTrue` or `.eqFalse`) and do
    not pollute the cache. -/
theorem thm_unsupported_outcome
    (Γ : FEnv) (arena : Nat → FExpr) (fuel recDepth : Nat)
    (cache : DefEqCache) (a b t1 t2 : Nat)
    (hne : a ≠ b)
    (hmiss : cacheGet cache (canonKey a b) = none)
    (hdepth : ¬ (recDepth > MAX_REC_DEPTH))
    (ha : arena a = .other t1)
    (hb : arena b = .other t2)
    (ht : t1 ≠ t2) :
    let res := isDefEqRaw Γ arena (fuel + 1) recDepth cache a b
    res.1 = .unsupported ∧
    res.1 ≠ .eqTrue ∧
    res.1 ≠ .eqFalse ∧
    res.2 = cache := by
  have hbeq : (a == b) = false := beq_eq_false_iff_ne.mpr hne
  have hstruct : structEqBounded 256 (arena a) (arena b) = false := by
    rw [ha, hb]; rfl
  have hne_expr : (FExpr.other t1 == FExpr.other t2) = false := by
    rw [beq_eq_false_iff_ne]
    intro heq
    injection heq with hteq
    exact ht hteq
  have hcore : isDefEqCore Γ (fuel + 1) (arena a) (arena b) = .unsupported := by
    rw [ha, hb]
    unfold isDefEqCore
    simp [hne_expr, isUnsupported]
  have hres : isDefEqRaw Γ arena (fuel + 1) recDepth cache a b = (.unsupported, cache) := by
    unfold isDefEqRaw
    simp [hbeq, hmiss, hstruct, hdepth, hcore]
  dsimp only
  rw [hres]
  refine ⟨rfl, ?_, ?_, rfl⟩
  · intro h; cases h
  · intro h; cases h

-- Concrete Executable Witnesses (Delta + Beta + Depth Guard)

private def demoEnv : FEnv
  | "idNat" => some (.lam (.const "Nat") (.bvar 0))
  | _       => none

private def demoArena : Nat → FExpr
  | 0 => .app (.const "idNat") (.fvar 7)
  | 1 => .fvar 7
  | 2 => .fvar 8
  | _ => .other 99

theorem thm_demo_delta_beta_eq_true :
    (isDefEqRaw demoEnv demoArena 8 0 [] 0 1).1 = .eqTrue := by
  decide

theorem thm_demo_distinct_fvar_eq_false :
    (isDefEqRaw demoEnv demoArena 8 0 [] 1 2).1 = .eqFalse := by
  decide

theorem thm_demo_depth_4097_fuel_exhausted :
    (isDefEqRaw demoEnv demoArena 8 4097 [] 0 1).1 = .fuelExhausted := by
  decide

end DefEqFragmentSpec
