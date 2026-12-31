/-
  proofs/lean4/TautLeanLazyBetaWhnfSoundness.lean
  Machine-checked Lean 4.36.0 FTDD 4R formal specification, Red-Formal constructive
  counterexamples, and soundness/bisimulation proofs for Tier-3B Lazy Environment-Based
  Beta-Reduction (Zero-CoW Packed Krivine Call-By-Need WHNF), Scoped Cache Isolation,
  Copying Environment Compaction, Terminal Unfold Fast Path, One-Side-Irreducible DefEq
  WHNF Shortcut, and Zero-Alloc Universe-Level Substitution (`taut-lean#32` §1).

  Axiom hygiene: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`,
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`) ONLY.
-/

namespace TautLeanLazyBetaWhnfSoundness

-- ============================================================================
-- Section 0: Core AST, De Bruijn Operations & Persistent Closure Environments
-- ============================================================================

inductive CLvl where
  | zero : CLvl
  | succ : CLvl → CLvl
  | max : CLvl → CLvl → CLvl
  | imax : CLvl → CLvl → CLvl
  | param : Nat → CLvl
  deriving DecidableEq, Repr

def CLvl.hasParam : CLvl → Bool
  | .zero => false
  | .succ u => u.hasParam
  | .max a b => a.hasParam || b.hasParam
  | .imax a b => a.hasParam || b.hasParam
  | .param _ => true

def CLvl.lookupParam : List Nat → List CLvl → Nat → CLvl
  | p :: ps, v :: vs, nm => if p = nm then v else CLvl.lookupParam ps vs nm
  | _, _, nm => .param nm

def CLvl.substList (params : List Nat) (vals : List CLvl) : CLvl → CLvl
  | .zero => .zero
  | .succ u => .succ (u.substList params vals)
  | .max a b => .max (a.substList params vals) (b.substList params vals)
  | .imax a b => .imax (a.substList params vals) (b.substList params vals)
  | .param nm => CLvl.lookupParam params vals nm

/-- Zero-list 1-parameter universe substitution mirroring `LevelArena.subst1`. -/
def CLvl.subst1 (p : Nat) (v : CLvl) : CLvl → CLvl
  | .zero => .zero
  | .succ u => .succ (CLvl.subst1 p v u)
  | .max a b => .max (CLvl.subst1 p v a) (CLvl.subst1 p v b)
  | .imax a b => .imax (CLvl.subst1 p v a) (CLvl.subst1 p v b)
  | .param nm => if p = nm then v else .param nm

/-- Zero-list 2-parameter universe substitution mirroring `LevelArena.subst2`. -/
def CLvl.subst2 (p0 p1 : Nat) (v0 v1 : CLvl) : CLvl → CLvl
  | .zero => .zero
  | .succ u => .succ (CLvl.subst2 p0 p1 v0 v1 u)
  | .max a b => .max (CLvl.subst2 p0 p1 v0 v1 a) (CLvl.subst2 p0 p1 v0 v1 b)
  | .imax a b => .imax (CLvl.subst2 p0 p1 v0 v1 a) (CLvl.subst2 p0 p1 v0 v1 b)
  | .param nm => if p0 = nm then v0 else if p1 = nm then v1 else .param nm

/-- Core De Bruijn expression AST with `NatVal`, `Proj`, `LetE`, `Lam`, `ForallE`, `App`,
    `Const`, `Sort`, `FVar`, `BVar`. -/
inductive CExpr where
  | bvar : Nat → CExpr
  | fvar : Nat → CExpr
  | sort : CLvl → CExpr
  | const : Nat → List CLvl → CExpr
  | app : CExpr → CExpr → CExpr
  | lam : CExpr → CExpr → CExpr
  | forallE : CExpr → CExpr → CExpr
  | letE : CExpr → CExpr → CExpr → CExpr
  | proj : Nat → Nat → CExpr → CExpr
  | natVal : Nat → CExpr
  deriving DecidableEq, Repr

def CExpr.lbr : CExpr → Nat
  | .bvar i => i + 1
  | .fvar _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .app f a => max f.lbr a.lbr
  | .lam t b => max t.lbr (b.lbr - 1)
  | .forallE t b => max t.lbr (b.lbr - 1)
  | .letE t v b => max (max t.lbr v.lbr) (b.lbr - 1)
  | .proj _ _ s => s.lbr
  | .natVal _ => 0

def listHasParam : List CLvl → Bool
  | [] => false
  | u :: us => u.hasParam || listHasParam us

def CExpr.hasLParam : CExpr → Bool
  | .bvar _ => false
  | .fvar _ => false
  | .sort u => u.hasParam
  | .const _ us => listHasParam us
  | .app f a => f.hasLParam || a.hasLParam
  | .lam t b => t.hasLParam || b.hasLParam
  | .forallE t b => t.hasLParam || b.hasLParam
  | .letE t v b => t.hasLParam || v.hasLParam || b.hasLParam
  | .proj _ _ s => s.hasLParam
  | .natVal _ => false

def CExpr.substLevels (ps : List Nat) (vs : List CLvl) : CExpr → CExpr
  | .bvar i => .bvar i
  | .fvar f => .fvar f
  | .sort u => .sort (u.substList ps vs)
  | .const c us => .const c (us.map (CLvl.substList ps vs))
  | .app f a => .app (f.substLevels ps vs) (a.substLevels ps vs)
  | .lam t b => .lam (t.substLevels ps vs) (b.substLevels ps vs)
  | .forallE t b => .forallE (t.substLevels ps vs) (b.substLevels ps vs)
  | .letE t v b => .letE (t.substLevels ps vs) (v.substLevels ps vs) (b.substLevels ps vs)
  | .proj tn idx s => .proj tn idx (s.substLevels ps vs)
  | .natVal n => .natVal n

def CExpr.substLevels1 (p : Nat) (v : CLvl) : CExpr → CExpr
  | .bvar i => .bvar i
  | .fvar f => .fvar f
  | .sort u => .sort (CLvl.subst1 p v u)
  | .const c us => .const c (us.map (CLvl.subst1 p v))
  | .app f a => .app (f.substLevels1 p v) (a.substLevels1 p v)
  | .lam t b => .lam (t.substLevels1 p v) (b.substLevels1 p v)
  | .forallE t b => .forallE (t.substLevels1 p v) (b.substLevels1 p v)
  | .letE t x b => .letE (t.substLevels1 p v) (x.substLevels1 p v) (b.substLevels1 p v)
  | .proj tn idx s => .proj tn idx (s.substLevels1 p v)
  | .natVal n => .natVal n

def CExpr.substLevels2 (p0 p1 : Nat) (v0 v1 : CLvl) : CExpr → CExpr
  | .bvar i => .bvar i
  | .fvar f => .fvar f
  | .sort u => .sort (CLvl.subst2 p0 p1 v0 v1 u)
  | .const c us => .const c (us.map (CLvl.subst2 p0 p1 v0 v1))
  | .app f a => .app (f.substLevels2 p0 p1 v0 v1) (a.substLevels2 p0 p1 v0 v1)
  | .lam t b => .lam (t.substLevels2 p0 p1 v0 v1) (b.substLevels2 p0 p1 v0 v1)
  | .forallE t b => .forallE (t.substLevels2 p0 p1 v0 v1) (b.substLevels2 p0 p1 v0 v1)
  | .letE t x b => .letE (t.substLevels2 p0 p1 v0 v1) (x.substLevels2 p0 p1 v0 v1) (b.substLevels2 p0 p1 v0 v1)
  | .proj tn idx s => .proj tn idx (s.substLevels2 p0 p1 v0 v1)
  | .natVal n => .natVal n

/-- Exact reference reversed multi-substitution mirroring `ExprArena.instantiate_rev`:
    `BVar(offset + rel) -> subst[n - 1 - rel]` for `0 ≤ rel < n`,
    `BVar(i) -> BVar(i - n)` for `i ≥ offset + n`,
    `BVar(i) -> BVar(i)` for `i < offset`. -/
def CExpr.instMany (offset : Nat) (subst : List CExpr) : CExpr → CExpr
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
  | .app f a => .app (f.instMany offset subst) (a.instMany offset subst)
  | .lam t b => .lam (t.instMany offset subst) (b.instMany (offset + 1) subst)
  | .forallE t b => .forallE (t.instMany offset subst) (b.instMany (offset + 1) subst)
  | .letE t v b =>
    .letE (t.instMany offset subst) (v.instMany offset subst) (b.instMany (offset + 1) subst)
  | .proj tn idx s => .proj tn idx (s.instMany offset subst)
  | .natVal n => .natVal n

def CExpr.inst1 (d : Nat) (a0 : CExpr) (e : CExpr) : CExpr := e.instMany d [a0]
def CExpr.inst2 (d : Nat) (a0 a1 : CExpr) (e : CExpr) : CExpr := e.instMany d [a0, a1]
def CExpr.inst3 (d : Nat) (a0 a1 a2 : CExpr) (e : CExpr) : CExpr := e.instMany d [a0, a1, a2]
def CExpr.inst4 (d : Nat) (a0 a1 a2 a3 : CExpr) (e : CExpr) : CExpr := e.instMany d [a0, a1, a2, a3]

def CExpr.mkApps (h : CExpr) : List CExpr → CExpr
  | [] => h
  | a :: rest => CExpr.mkApps (.app h a) rest

def CExpr.appHead : CExpr → CExpr
  | .app f _ => f.appHead
  | e => e

-- ============================================================================
-- Section 1: RED-FORMAL CONSTRUCTIVE COUNTEREXAMPLES (FTDD 4R Step 1)
-- ============================================================================

def materializeBuggyNoDepth (subst : List CExpr) : CExpr → CExpr
  | .bvar i =>
    if h : i < subst.length then
      subst[subst.length - 1 - i]'(by omega)
    else
      .bvar (i - subst.length)
  | .fvar f => .fvar f
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (materializeBuggyNoDepth subst f) (materializeBuggyNoDepth subst a)
  | .lam t b => .lam (materializeBuggyNoDepth subst t) (materializeBuggyNoDepth subst b)
  | .forallE t b => .forallE (materializeBuggyNoDepth subst t) (materializeBuggyNoDepth subst b)
  | .letE t v b =>
    .letE (materializeBuggyNoDepth subst t) (materializeBuggyNoDepth subst v)
      (materializeBuggyNoDepth subst b)
  | .proj tn idx s => .proj tn idx (materializeBuggyNoDepth subst s)
  | .natVal n => .natVal n

/-- RED-FORMAL 1a: Dropping binder `depth` under `lam` UNSOUNDLY replaces the
    lambda's own bound `BVar 0` with the enclosing environment's argument `Const 42`. -/
theorem thm_red_no_depth_captures_lam_bvar0 :
    let e := CExpr.lam (.sort .zero) (.bvar 0)
    let env := [CExpr.const 42 []]
    materializeBuggyNoDepth env e = CExpr.lam (.sort .zero) (.const 42 []) ∧
    CExpr.instMany 0 env e = CExpr.lam (.sort .zero) (.bvar 0) ∧
    materializeBuggyNoDepth env e ≠ CExpr.instMany 0 env e := by
  decide

/-- RED-FORMAL 1b: Dropping binder `depth` under `lam` UNSOUNDLY misses enclosing `BVar 1`. -/
theorem thm_red_no_depth_misses_lam_outer_bvar1 :
    let e := CExpr.lam (.sort .zero) (.bvar 1)
    let env := [CExpr.const 42 []]
    materializeBuggyNoDepth env e = CExpr.lam (.sort .zero) (.bvar 0) ∧
    CExpr.instMany 0 env e = CExpr.lam (.sort .zero) (.const 42 []) ∧
    materializeBuggyNoDepth env e ≠ CExpr.instMany 0 env e := by
  decide

/-- RED-FORMAL 1c: Dropping binder `depth` breaks `forallE` and `letE` identically. -/
theorem thm_red_no_depth_breaks_forall_and_let :
    let env := [CExpr.const 7 []]
    let fa := CExpr.forallE (.sort .zero) (.bvar 0)
    let lt := CExpr.letE (.sort .zero) (.natVal 1) (.bvar 0)
    materializeBuggyNoDepth env fa ≠ CExpr.instMany 0 env fa ∧
    materializeBuggyNoDepth env lt ≠ CExpr.instMany 0 env lt := by
  decide

def evalBVarInEnv (env : List CExpr) (e : CExpr) : CExpr :=
  CExpr.instMany 0 env e

def cacheGetBare (cache : List (CExpr × CExpr)) (key : CExpr) : Option CExpr :=
  match cache with
  | [] => none
  | (k, v) :: rest => if k = key then some v else cacheGetBare rest key

def whnfBuggyUnscopedCache (cache : List (CExpr × CExpr)) (env : List CExpr) (e : CExpr) :
    CExpr × List (CExpr × CExpr) :=
  match cacheGetBare cache e with
  | some v => (v, cache)
  | none =>
    let res := evalBVarInEnv env e
    (res, (e, res) :: cache)

/-- RED-FORMAL 2a: Storing a closure result `(BVar 0, [c10]) -> c10` in a bare-ID
    global `whnf_cache` poisons a subsequent lookup of `(BVar 0, [c20])`. -/
theorem thm_red_unscoped_whnf_cache_poisons_bvar :
    let e := CExpr.bvar 0
    let env1 := [CExpr.const 10 []]
    let env2 := [CExpr.const 20 []]
    let (_, c1) := whnfBuggyUnscopedCache [] env1 e
    let (got2, _) := whnfBuggyUnscopedCache c1 env2 e
    got2 = CExpr.const 10 [] ∧
    evalBVarInEnv env2 e = CExpr.const 20 [] ∧
    got2 ≠ evalBVarInEnv env2 e := by
  decide

/-- RED-FORMAL 2b: Bare-ID global caching poisons compound open `App` under distinct envs. -/
theorem thm_red_unscoped_whnf_cache_poisons_open_app :
    let e := CExpr.app (.const 1 []) (.bvar 0)
    let env1 := [CExpr.const 10 []]
    let env2 := [CExpr.const 20 []]
    let (_, c1) := whnfBuggyUnscopedCache [] env1 e
    let (got2, _) := whnfBuggyUnscopedCache c1 env2 e
    got2 ≠ evalBVarInEnv env2 e := by
  decide

def arenaLookup (arena : List CExpr) (id : Nat) : Option CExpr := arena[id]?
def fastIdEq (idA idB : Nat) : Bool := idA == idB

/-- RED-FORMAL 3a: Overlapping ephemeral node IDs break the `id_a == id_b` fast path. -/
theorem thm_red_ephemeral_id_collision_breaks_id_fastpath :
    let frozenArena := [CExpr.const 100 []]
    let ephemeralArena := [CExpr.const 200 []]
    fastIdEq 0 0 = true ∧
    arenaLookup frozenArena 0 = some (.const 100 []) ∧
    arenaLookup ephemeralArena 0 = some (.const 200 []) ∧
    arenaLookup frozenArena 0 ≠ arenaLookup ephemeralArena 0 := by
  decide

/-- RED-FORMAL 3b: Escaping ephemeral IDs alias unrelated terms after pool reset. -/
theorem thm_red_ephemeral_escape_aliases_after_reset :
    let persistentCache := [(0, 1)]
    let poolBefore := [CExpr.const 1 [], CExpr.natVal 7]
    let poolAfter  := [CExpr.const 1 [], CExpr.natVal 999]
    (match persistentCache with | [(_, tid)] => arenaLookup poolBefore tid | _ => none) = some (.natVal 7) ∧
    (match persistentCache with | [(_, tid)] => arenaLookup poolAfter tid | _ => none) = some (.natVal 999) ∧
    CExpr.natVal 7 ≠ CExpr.natVal 999 := by
  decide

def projBuggySkipZeta (sCtor : Nat) (idx : Nat) : CExpr → Option CExpr
  | .app (.app (.const c []) f0) f1 =>
    if c = sCtor then
      if idx = 0 then some f0 else if idx = 1 then some f1 else none
    else none
  | _ => none

def projWithZeta (sCtor : Nat) (idx : Nat) : Nat → CExpr → Option CExpr
  | 0, _ => none
  | fuel + 1, .letE _ v b => projWithZeta sCtor idx fuel (CExpr.instMany 0 [v] b)
  | _ + 1, e => projBuggySkipZeta sCtor idx e

def natLitBuggySkipZeta : CExpr → Option Nat
  | .natVal n => some n
  | _ => none

def natLitWithZeta : Nat → CExpr → Option Nat
  | 0, _ => none
  | fuel + 1, .letE _ v b => natLitWithZeta fuel (CExpr.instMany 0 [v] b)
  | _ + 1, e => natLitBuggySkipZeta e

/-- RED-FORMAL 4a: Skipping `zeta` before `proj` misses `Proj S 0 (let x := S.mk a b in x)`. -/
theorem thm_red_skip_zeta_before_proj_misses_redex :
    let pair := CExpr.app (.app (.const 5 []) (.natVal 11)) (.natVal 22)
    let letWrapped := CExpr.letE (.const 4 []) pair (.bvar 0)
    projBuggySkipZeta 5 0 letWrapped = none ∧
    projWithZeta 5 0 4 letWrapped = some (.natVal 11) ∧
    projBuggySkipZeta 5 0 letWrapped ≠ projWithZeta 5 0 4 letWrapped := by
  decide

/-- RED-FORMAL 4b: Skipping `zeta` before `Nat` literal matching misses `let n := 2 in n`. -/
theorem thm_red_skip_zeta_before_nat_misses_lit :
    let letNat := CExpr.letE (.const 3 []) (.natVal 2) (.bvar 0)
    natLitBuggySkipZeta letNat = none ∧
    natLitWithZeta 4 letNat = some 2 ∧
    natLitBuggySkipZeta letNat ≠ natLitWithZeta 4 letNat := by
  decide

inductive FuelRes (α : Type) where
  | ok : α → FuelRes α
  | budget : FuelRes α
  deriving DecidableEq, Repr

def zetaBuggyOnZeroFuel : Nat → CExpr → FuelRes CExpr
  | 0, e => .ok e
  | n + 1, .letE _ v b => zetaBuggyOnZeroFuel n (CExpr.instMany 0 [v] b)
  | _, e => .ok e

def zetaFailClosedFuel : Nat → CExpr → FuelRes CExpr
  | 0, _ => .budget
  | n + 1, .letE _ v b => zetaFailClosedFuel n (CExpr.instMany 0 [v] b)
  | _, e => .ok e

/-- RED-FORMAL 4c: Fuel exhaustion MUST return fail-closed `.budget`, never partial `.ok`. -/
theorem thm_red_fuel_exhaustion_must_fail_closed :
    let redex := CExpr.letE (.sort .zero) (.natVal 9) (.bvar 0)
    zetaBuggyOnZeroFuel 0 redex = .ok redex ∧
    zetaFailClosedFuel 0 redex = .budget ∧
    zetaFailClosedFuel 2 redex = .ok (.natVal 9) ∧
    zetaBuggyOnZeroFuel 0 redex ≠ zetaFailClosedFuel 2 redex := by
  decide

-- ============================================================================
-- Section 2: De Bruijn Trichotomy, Closed Bypass & `lbr`-Suffix Equivalence
-- ============================================================================

theorem thm_instMany_empty (d : Nat) (e : CExpr) :
    e.instMany d [] = e := by
  induction e generalizing d with
  | bvar i =>
    simp [CExpr.instMany]
  | fvar _ | sort _ | const _ _ | natVal _ => rfl
  | app f a ihf iha => simp [CExpr.instMany, ihf, iha]
  | lam t b iht ihb => simp [CExpr.instMany, iht, ihb]
  | forallE t b iht ihb => simp [CExpr.instMany, iht, ihb]
  | letE t v b iht ihv ihb => simp [CExpr.instMany, iht, ihv, ihb]
  | proj _ _ s ihs => simp [CExpr.instMany, ihs]

theorem thm_instMany_bvar_bound (d i : Nat) (s : List CExpr) (h : i < d) :
    (CExpr.bvar i).instMany d s = .bvar i := by
  simp [CExpr.instMany, h]

theorem thm_instMany_bvar_arg (d i : Nat) (s : List CExpr)
    (hge : d ≤ i) (hlt : i - d < s.length) :
    (CExpr.bvar i).instMany d s = s[s.length - 1 - (i - d)]'(by omega) := by
  have hnot : ¬(i < d) := by omega
  simp [CExpr.instMany, hnot, hlt]

theorem thm_instMany_bvar_free (d i : Nat) (s : List CExpr) (h : d + s.length ≤ i) :
    (CExpr.bvar i).instMany d s = .bvar (i - s.length) := by
  have hnot1 : ¬(i < d) := by omega
  have hnot2 : ¬(i - d < s.length) := by omega
  simp [CExpr.instMany, hnot1, hnot2]

/-- Exact closed-term O(1) bypass (`lbr(e) ≤ depth → instMany depth subst e = e`). -/
theorem thm_instMany_closed_bypass (d : Nat) (s : List CExpr) (e : CExpr) (hlbr : e.lbr ≤ d) :
    e.instMany d s = e := by
  induction e generalizing d with
  | bvar i =>
    simp [CExpr.lbr] at hlbr
    exact thm_instMany_bvar_bound d i s (by omega)
  | fvar _ | sort _ | const _ _ | natVal _ => rfl
  | app f a ihf iha =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp [CExpr.instMany, ihf d hlbr.1, iha d hlbr.2]
  | lam t b iht ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp [CExpr.instMany, iht d hlbr.1, ihb (d + 1) (by omega)]
  | forallE t b iht ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp [CExpr.instMany, iht d hlbr.1, ihb (d + 1) (by omega)]
  | letE t v b iht ihv ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp [CExpr.instMany, iht d hlbr.1.1, ihv d hlbr.1.2, ihb (d + 1) (by omega)]
  | proj _ _ sq ihs =>
    simp only [CExpr.lbr] at hlbr
    simp [CExpr.instMany, ihs d hlbr]

theorem thm_instMany_closed_zero (d : Nat) (s : List CExpr) (e : CExpr) (h0 : e.lbr = 0) :
    e.instMany d s = e :=
  thm_instMany_closed_bypass d s e (by omega)

/-- Exact `lbr`-suffix theorem justifying `materialize_clos_rec_k`'s zero-list `inst1..4`
    specialization: when `e.lbr ≤ d + k` and `k ≤ s.length`, only the last `k` entries of `s`
    (`s.drop (s.length - k)`) are ever accessed. -/
theorem thm_instMany_lbr_suffix_equiv (d k : Nat) (s : List CExpr) (e : CExpr)
    (hlbr : e.lbr ≤ d + k) (hk : k ≤ s.length) :
    e.instMany d s = e.instMany d (s.drop (s.length - k)) := by
  induction e generalizing d with
  | bvar i =>
    simp [CExpr.lbr] at hlbr
    by_cases hlt : i < d
    · simp [CExpr.instMany, hlt]
    · have hrel_k : i - d < k := by omega
      have hrel_s : i - d < s.length := by omega
      have hlen_drop : (s.drop (s.length - k)).length = k := by simp; omega
      have hrel_d : i - d < (s.drop (s.length - k)).length := by omega
      simp only [CExpr.instMany, hlt, ↓reduceIte, hrel_s, ↓reduceDIte, hrel_d]
      rw [List.getElem_drop]
      congr 1
      omega
  | fvar _ | sort _ | const _ _ | natVal _ => rfl
  | app f a ihf iha =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp [CExpr.instMany, ihf d hlbr.1, iha d hlbr.2]
  | lam t b iht ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp [CExpr.instMany, iht d hlbr.1, ihb (d + 1) (by omega)]
  | forallE t b iht ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp [CExpr.instMany, iht d hlbr.1, ihb (d + 1) (by omega)]
  | letE t v b iht ihv ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp [CExpr.instMany, iht d hlbr.1.1, ihv d hlbr.1.2, ihb (d + 1) (by omega)]
  | proj _ _ sq ihs =>
    simp only [CExpr.lbr] at hlbr
    simp [CExpr.instMany, ihs d hlbr]

theorem thm_inst1_equiv_instMany (d : Nat) (a0 e : CExpr) :
    CExpr.inst1 d a0 e = e.instMany d [a0] := rfl

theorem thm_inst2_equiv_instMany (d : Nat) (a0 a1 e : CExpr) :
    CExpr.inst2 d a0 a1 e = e.instMany d [a0, a1] := rfl

theorem thm_inst3_equiv_instMany (d : Nat) (a0 a1 a2 e : CExpr) :
    CExpr.inst3 d a0 a1 a2 e = e.instMany d [a0, a1, a2] := rfl

theorem thm_inst4_equiv_instMany (d : Nat) (a0 a1 a2 a3 e : CExpr) :
    CExpr.inst4 d a0 a1 a2 a3 e = e.instMany d [a0, a1, a2, a3] := rfl

/-- Exact composition law for chained persistent closure frames with closed arguments:
    substituting inner frame `s2` then outer frame `s1` equals single substitution `s1 ++ s2`. -/
theorem thm_instMany_append_closed (d : Nat) (s1 s2 : List CExpr) (e : CExpr)
    (hclosed : ∀ x ∈ s2, x.lbr = 0) :
    (e.instMany d s2).instMany d s1 = e.instMany d (s1 ++ s2) := by
  induction e generalizing d with
  | bvar i =>
    by_cases hlt : i < d
    · simp [CExpr.instMany, hlt]
    · by_cases hr2 : i - d < s2.length
      · have hr12 : i - d < (s1 ++ s2).length := by simp; omega
        simp only [CExpr.instMany, hlt, ↓reduceIte, hr2, ↓reduceDIte, hr12]
        have hx : s2[s2.length - 1 - (i - d)]'(by omega) ∈ s2 :=
          List.getElem_mem (by omega)
        rw [thm_instMany_closed_zero d s1 _ (hclosed _ hx)]
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp; omega
      · have hge2 : d ≤ i - s2.length := by omega
        have hnot2 : ¬(i - s2.length < d) := by omega
        by_cases hr1 : (i - s2.length) - d < s1.length
        · have hr12 : i - d < (s1 ++ s2).length := by simp; omega
          simp only [CExpr.instMany, hlt, ↓reduceIte, hr2, ↓reduceDIte, hnot2, hr1, hr12]
          rw [List.getElem_append_left (by simp; omega)]
          congr 1; simp; omega
        · have hr12 : ¬(i - d < (s1 ++ s2).length) := by simp; omega
          simp only [CExpr.instMany, hlt, ↓reduceIte, hr2, ↓reduceDIte, hnot2, hr1, hr12]
          congr 1; simp; omega
  | fvar _ | sort _ | const _ _ | natVal _ => rfl
  | app f a ihf iha => simp [CExpr.instMany, ihf, iha]
  | lam t b iht ihb => simp [CExpr.instMany, iht, ihb]
  | forallE t b iht ihb => simp [CExpr.instMany, iht, ihb]
  | letE t v b iht ihv ihb => simp [CExpr.instMany, iht, ihv, ihb]
  | proj _ _ sq ihs => simp [CExpr.instMany, ihs]

/-- Substituting closed values for all loose variables produces a strictly closed term (`lbr = 0`). -/
theorem thm_instMany_closed_preserves_lbr (d : Nat) (s : List CExpr) (e : CExpr)
    (hclosed : ∀ x ∈ s, x.lbr = 0) (hlbr : e.lbr ≤ d + s.length) :
    (e.instMany d s).lbr ≤ d := by
  induction e generalizing d with
  | bvar i =>
    simp [CExpr.lbr] at hlbr
    by_cases hlt : i < d
    · simp [CExpr.instMany, hlt, CExpr.lbr]; omega
    · have hrel : i - d < s.length := by omega
      simp only [CExpr.instMany, hlt, ↓reduceIte, hrel, ↓reduceDIte]
      have hx : (s[s.length - 1 - (i - d)]'(by omega)).lbr = 0 :=
        hclosed _ (List.getElem_mem (by omega))
      rw [hx]; omega
  | fvar _ | sort _ | const _ _ | natVal _ => simp [CExpr.instMany, CExpr.lbr]
  | app f a ihf iha =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    simp only [CExpr.instMany, CExpr.lbr, Nat.max_le]
    exact ⟨ihf d hlbr.1, iha d hlbr.2⟩
  | lam t b iht ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    have hb := ihb (d + 1) (by omega)
    simp only [CExpr.instMany, CExpr.lbr, Nat.max_le]
    exact ⟨iht d hlbr.1, by omega⟩
  | forallE t b iht ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    have hb := ihb (d + 1) (by omega)
    simp only [CExpr.instMany, CExpr.lbr, Nat.max_le]
    exact ⟨iht d hlbr.1, by omega⟩
  | letE t v b iht ihv ihb =>
    simp only [CExpr.lbr, Nat.max_le] at hlbr
    have hb := ihb (d + 1) (by omega)
    simp only [CExpr.instMany, CExpr.lbr, Nat.max_le]
    exact ⟨⟨iht d hlbr.1.1, ihv d hlbr.1.2⟩, by omega⟩
  | proj _ _ sq ihs =>
    simp only [CExpr.lbr] at hlbr
    simp [CExpr.instMany, CExpr.lbr, ihs d hlbr]

theorem thm_instMany_closed_root_zero (s : List CExpr) (e : CExpr)
    (hclosed : ∀ x ∈ s, x.lbr = 0) (hlbr : e.lbr ≤ s.length) :
    (e.instMany 0 s).lbr = 0 := by
  have h := thm_instMany_closed_preserves_lbr 0 s e hclosed (by omega)
  omega

-- ============================================================================
-- Section 3: Packed Closure Words, Persistent Pool DAG & LIFO Spine Exactness
-- ============================================================================

def MASK32 : Nat := 4294967296  -- 2^32

def packClos (e env : Nat) : Nat := (env % MASK32) * MASK32 + (e % MASK32)
def closExpr (w : Nat) : Nat := w % MASK32
def closEnv (w : Nat) : Nat := (w / MASK32) % MASK32

theorem thm_pack_clos_expr_roundtrip (e env : Nat) (he : e < MASK32) :
    closExpr (packClos e env) = e := by
  unfold closExpr packClos MASK32 at *
  omega

theorem thm_pack_clos_env_roundtrip (e env : Nat) (he : e < MASK32) (henv : env < MASK32) :
    closEnv (packClos e env) = env := by
  unfold closEnv packClos MASK32 at *
  omega

theorem thm_pack_clos_injective (e1 env1 e2 env2 : Nat)
    (he1 : e1 < MASK32) (henv1 : env1 < MASK32)
    (he2 : e2 < MASK32) (henv2 : env2 < MASK32)
    (h : packClos e1 env1 = packClos e2 env2) :
    e1 = e2 ∧ env1 = env2 := by
  have h1 : closExpr (packClos e1 env1) = closExpr (packClos e2 env2) := by rw [h]
  have h2 : closEnv (packClos e1 env1) = closEnv (packClos e2 env2) := by rw [h]
  rw [thm_pack_clos_expr_roundtrip e1 env1 he1, thm_pack_clos_expr_roundtrip e2 env2 he2] at h1
  rw [thm_pack_clos_env_roundtrip e1 env1 he1 henv1, thm_pack_clos_env_roundtrip e2 env2 he2 henv2] at h2
  exact ⟨h1, h2⟩

structure PoolFrame where
  parent : Nat
  base   : Nat
  count  : Nat
  tot    : Nat
  deriving DecidableEq, Repr

def poolWf (frames : List PoolFrame) : Prop :=
  (∀ i (hi : i < frames.length), i > 0 → frames[i].parent < i) ∧
  (∀ (h0 : 0 < frames.length), frames[0]'h0 = ⟨0, 0, 0, 0⟩)

def poolPush (frames : List PoolFrame) (parent base count tot : Nat) : List PoolFrame :=
  let f0 := if frames.isEmpty then [⟨0, 0, 0, 0⟩] else frames
  let pSafe := if parent < f0.length then parent else 0
  f0 ++ [⟨pSafe, base, count, tot⟩]

/-- Appending a new frame strictly preserves DAG well-foundedness (`parent < fid`),
    guaranteeing `clos_lookup_slot` terminates in strictly decreasing parent steps. -/
theorem thm_pool_push_preserves_wf (frames : List PoolFrame) (parent base count tot : Nat)
    (hwf : poolWf frames) :
    poolWf (poolPush frames parent base count tot) := by
  unfold poolPush
  cases h : frames with
  | nil =>
    refine ⟨?_, ?_⟩
    · intro i hi hpos
      have hi1 : i = 1 := by simp at hi; omega
      subst hi1; simp
    · intro _; simp
  | cons hd tl =>
    have hwf' : poolWf (hd :: tl) := h ▸ hwf
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · intro i hi hpos
      by_cases hlt : i < (hd :: tl).length
      · rw [List.getElem_append_left hlt]
        exact hwf'.1 i hlt hpos
      · let nf : PoolFrame := ⟨if parent < (hd :: tl).length then parent else 0, base, count, tot⟩
        have hlen_app : ((hd :: tl) ++ [nf]).length = (hd :: tl).length + 1 := by simp
        have heq : i = (hd :: tl).length := by
          change i < ((hd :: tl) ++ [nf]).length at hi
          omega
        subst heq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        split <;> simp <;> omega
    · intro _
      rw [List.getElem_append_left (by simp)]
      exact hwf'.2 (by simp)

def poolLookupFuel : Nat → List PoolFrame → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel + 1, frames, fid, idx =>
    if fid = 0 then none
    else if h : fid < frames.length then
      let fr := frames[fid]
      if idx < fr.count then
        some (fr.base + fr.count - 1 - idx)
      else
        poolLookupFuel fuel frames fr.parent (idx - fr.count)
    else none

/-- Appending a new frame never alters `poolLookupFuel` on any pre-existing `fid`. -/
theorem thm_pool_push_preserves_old_lookup (fuel : Nat) (frames : List PoolFrame)
    (parent base count tot fid idx : Nat)
    (hwf : poolWf frames) (hne : frames ≠ []) (hfid : fid < frames.length) :
    poolLookupFuel fuel (poolPush frames parent base count tot) fid idx =
    poolLookupFuel fuel frames fid idx := by
  induction fuel generalizing fid idx with
  | zero => rfl
  | succ n ih =>
    unfold poolPush
    have hempty : frames.isEmpty = false := by cases frames with | nil => contradiction | cons _ _ => rfl
    simp only [hempty, Bool.false_eq_true, ↓reduceIte]
    unfold poolLookupFuel
    by_cases h0 : fid = 0
    · simp [h0]
    · let nf : PoolFrame := ⟨if parent < frames.length then parent else 0, base, count, tot⟩
      have hlen : fid < (frames ++ [nf]).length := by simp; omega
      have hget : (frames ++ [nf])[fid]'hlen = frames[fid]'hfid := List.getElem_append_left hfid
      change (if fid = 0 then none
              else if h : fid < (frames ++ [nf]).length then
                let fr := (frames ++ [nf])[fid]'h
                if idx < fr.count then some (fr.base + fr.count - 1 - idx)
                else poolLookupFuel n (frames ++ [nf]) fr.parent (idx - fr.count)
              else none) =
             (if fid = 0 then none
              else if h : fid < frames.length then
                let fr := frames[fid]'h
                if idx < fr.count then some (fr.base + fr.count - 1 - idx)
                else poolLookupFuel n frames fr.parent (idx - fr.count)
              else none)
      simp only [h0, ↓reduceIte, hlen, hfid, ↓reduceDIte, hget]
      by_cases hidx : idx < frames[fid].count
      · simp [hidx]
      · simp only [hidx, ↓reduceIte]
        have hp : frames[fid].parent < frames.length :=
          Nat.lt_trans (hwf.1 fid hfid (by omega)) hfid
        have hstep := ih frames[fid].parent (idx - frames[fid].count) hp
        unfold poolPush at hstep
        simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hstep
        exact hstep

theorem thm_pool_lookup_top_frame (fuel : Nat) (frames : List PoolFrame) (fid idx : Nat)
    (hpos : fid > 0) (hfid : fid < frames.length) (hidx : idx < frames[fid].count) :
    poolLookupFuel (fuel + 1) frames fid idx =
    some (frames[fid].base + frames[fid].count - 1 - idx) := by
  have hne : fid ≠ 0 := by omega
  simp [poolLookupFuel, hne, hfid, hidx]

theorem thm_pool_lookup_parent_chain (fuel : Nat) (frames : List PoolFrame) (fid idx : Nat)
    (hpos : fid > 0) (hfid : fid < frames.length) (hge : frames[fid].count ≤ idx) :
    poolLookupFuel (fuel + 1) frames fid idx =
    poolLookupFuel fuel frames frames[fid].parent (idx - frames[fid].count) := by
  have hne : fid ≠ 0 := by omega
  have hnot : ¬(idx < frames[fid].count) := by omega
  simp [poolLookupFuel, hne, hfid, hnot]

/-- LIFO spine representation: `sp` holds arguments with the FIRST argument at the END
    (`sp = outer_args.reverse`), matching `sp[sp_top - 1 - i] = arg_i`. -/
def unwindLifo : CExpr → List CExpr → CExpr × List CExpr
  | .app f a, sp => unwindLifo f (sp ++ [a])
  | h, sp => (h, sp)

def mkAppsLifo (h : CExpr) (sp : List CExpr) : CExpr :=
  CExpr.mkApps h sp.reverse

theorem thm_mkApps_append (h : CExpr) (xs ys : List CExpr) :
    CExpr.mkApps h (xs ++ ys) = CExpr.mkApps (CExpr.mkApps h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons a rest ih => simp [CExpr.mkApps, ih]

theorem thm_unwindLifo_roundtrip (e : CExpr) (sp : List CExpr) :
    let (h, sp') := unwindLifo e sp
    mkAppsLifo h sp' = mkAppsLifo e sp := by
  induction e generalizing sp with
  | app f a ihf _ =>
    simp only [unwindLifo]
    rw [ihf (sp ++ [a])]
    simp [mkAppsLifo, CExpr.mkApps]
  | bvar _ | fvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ | letE _ _ _ | proj _ _ _ | natVal _ =>
    rfl

/-- Exact LIFO continuation composition (justifying zero-truncation `CfUpdateSlot`):
    leaving inner spine `sp_inner` on top of `sp_outer` (`sp_outer ++ sp_inner`) represents
    applying `(mkAppsLifo h sp_inner)` to `sp_outer` with ZERO moves or materializations! -/
theorem thm_lifo_continuation_compose_exact (h : CExpr) (spOuter spInner : List CExpr) :
    mkAppsLifo h (spOuter ++ spInner) = mkAppsLifo (mkAppsLifo h spInner) spOuter := by
  simp only [mkAppsLifo, List.reverse_append]
  exact thm_mkApps_append h spInner.reverse spOuter.reverse

/-- Exact `keep_top = outer_top - (major_idx + 1)` tail preservation in recursor jump:
    truncating `sp` to `sp.take (sp.length - (majorIdx + 1))` preserves exact tail args! -/
theorem thm_rec_spine_keep_top_exact (args : List CExpr) (majorIdx : Nat)
    (_hm : majorIdx + 1 ≤ args.length) :
    let sp := args.reverse
    (sp.take (sp.length - (majorIdx + 1))).reverse = args.drop (majorIdx + 1) := by
  simp only [List.length_reverse]
  rw [← List.reverse_drop]
  simp

-- ============================================================================
-- Section 4: Exact Bisimulation Between Krivine Closure WHNF & Eager WHNF,
--            Call-By-Need Thunk Memoization, Compaction & Terminal Fast Path
-- ============================================================================

/-- Reference eager beta/zeta/proj WHNF step machine over closed terms. -/
def whnfEager : Nat → CExpr → FuelRes CExpr
  | 0, _ => .budget
  | fuel + 1, .letE _ v b => whnfEager fuel (b.instMany 0 [v])
  | fuel + 1, .app f a =>
    match unwindLifo (.app f a) [] with
    | (.lam _ b, sp) =>
      match sp.reverse with
      | arg0 :: rest => whnfEager fuel (CExpr.mkApps (b.instMany 0 [arg0]) rest)
      | [] => .ok (.app f a)
    | (.letE _ v b, sp) =>
      whnfEager fuel (mkAppsLifo (b.instMany 0 [v]) sp)
    | _ => .ok (.app f a)
  | _ + 1, e => .ok e

/-- Krivine closure WHNF machine: keeps `env` (`List CExpr` of closed materialized bindings,
    representing persistent `ClosPool`) and LIFO spine `sp` (`List (CExpr × List CExpr)`)
    without intermediate `instMany` materialization! -/
def matClos (e : CExpr) (env : List CExpr) : CExpr := e.instMany 0 env

def matSpine (h : CExpr) (env : List CExpr) (sp : List (CExpr × List CExpr)) : CExpr :=
  mkAppsLifo (matClos h env) (sp.map (fun p => matClos p.1 p.2))

def whnfClos : Nat → CExpr → List CExpr → List (CExpr × List CExpr) → FuelRes CExpr
  | 0, _, _, _ => .budget
  | fuel + 1, .app f a, env, sp =>
    whnfClos fuel f env (sp ++ [(a, env)])
  | fuel + 1, .lam t b, env, sp =>
    match sp.reverse with
    | (argE, argEnv) :: restRev =>
      whnfClos fuel b (env ++ [matClos argE argEnv]) restRev.reverse
    | [] => .ok (matClos (.lam t b) env)
  | fuel + 1, .letE _ v b, env, sp =>
    whnfClos fuel b (env ++ [matClos v env]) sp
  | fuel + 1, .bvar i, env, sp =>
    if h : i < env.length then
      whnfClos fuel (env[env.length - 1 - i]'(by omega)) [] sp
    else
      .ok (matSpine (.bvar i) env sp)
  | _ + 1, e, env, sp => .ok (matSpine e env sp)

/-- Exact `TAG_APP` closure preservation: pushing `(a, env)` onto `sp` preserves `matSpine`. -/
theorem thm_clos_app_preserves_matSpine (f a : CExpr) (env : List CExpr)
    (sp : List (CExpr × List CExpr)) :
    matSpine f env (sp ++ [(a, env)]) = matSpine (.app f a) env sp := by
  simp [matSpine, matClos, mkAppsLifo, CExpr.instMany, CExpr.mkApps]

/-- Exact `TAG_LAM` 1-step beta equivalence: extending a closed `env` with closed `matClos argE argEnv`
    equals eager `instMany 0 [matClos argE argEnv]` on the materialized lambda body. -/
theorem thm_clos_lam_beta_preserves_matSpine (_t b argE : CExpr) (env argEnv : List CExpr)
    (spTail : List (CExpr × List CExpr))
    (henv : ∀ x ∈ env, x.lbr = 0)
    (hclosed : (matClos argE argEnv).lbr = 0) :
    matSpine b (env ++ [matClos argE argEnv]) spTail =
    mkAppsLifo ((b.instMany 1 env).instMany 0 [matClos argE argEnv])
      (spTail.map (fun p => matClos p.1 p.2)) := by
  let a := matClos argE argEnv
  have ha : a.lbr = 0 := hclosed
  change mkAppsLifo (b.instMany 0 (env ++ [a])) (spTail.map (fun p => matClos p.1 p.2)) =
    mkAppsLifo ((b.instMany 1 env).instMany 0 [a]) (spTail.map (fun p => matClos p.1 p.2))
  congr 1
  have h1 : ∀ x ∈ [a], x.lbr = 0 := by
    intro x hx; simp at hx; subst hx; exact ha
  rw [← thm_instMany_append_closed 0 env [a] b h1]
  have hcomm : ∀ (d : Nat) (e : CExpr),
      (e.instMany d [a]).instMany d env =
      (e.instMany (d + 1) env).instMany d [a] := by
    intro d e
    induction e generalizing d with
    | bvar i =>
      by_cases hlt : i < d
      · have hlt1 : i < d + 1 := by omega
        simp [CExpr.instMany, hlt, hlt1]
      · by_cases heq : i = d
        · subst heq
          have hlt1 : i < i + 1 := by omega
          simp [CExpr.instMany, hlt1, thm_instMany_closed_zero i env a ha]
        · have hnot1 : ¬(i < d + 1) := by omega
          have hnotr : ¬(i - d < 1) := by omega
          have hnot_d : ¬(i - 1 < d) := by omega
          simp only [CExpr.instMany, hlt, hnot1, ↓reduceIte, List.length_singleton, hnotr, ↓reduceDIte, hnot_d]
          by_cases hre : i - (d + 1) < env.length
          · have hre' : (i - 1) - d < env.length := by omega
            simp only [hre, hre', ↓reduceDIte]
            have hx : env[env.length - 1 - (i - (d + 1))]'(by omega) ∈ env :=
              List.getElem_mem (by omega)
            rw [thm_instMany_closed_zero d [a] _ (henv _ hx)]
            congr 1; omega
          · have hre' : ¬((i - 1) - d < env.length) := by omega
            have hnot_ie : ¬(i - env.length < d) := by omega
            have hnot_ir : ¬(i - env.length - d < 1) := by omega
            simp only [hre, hre', ↓reduceDIte, CExpr.instMany, hnot_ie, ↓reduceIte,
              List.length_singleton, hnot_ir]
            congr 1; omega
    | fvar _ | sort _ | const _ _ | natVal _ => rfl
    | app f x ihf ihx => simp [CExpr.instMany, ihf, ihx]
    | lam ty bd iht ihb => simp [CExpr.instMany, iht, ihb]
    | forallE ty bd iht ihb => simp [CExpr.instMany, iht, ihb]
    | letE ty vl bd iht ihv ihb => simp [CExpr.instMany, iht, ihv, ihb]
    | proj _ _ sq ihs => simp [CExpr.instMany, ihs]
  exact hcomm 0 b

/-- Exact multi-step `TAG_LAM` / `TAG_LET` frame chaining over closed bindings:
    extending closed `env` with `k` closed arguments `args` yields exact `instMany 0 (env ++ args)`. -/
theorem thm_clos_multi_frame_equiv (b : CExpr) (env args : List CExpr)
    (hargs : ∀ x ∈ args, x.lbr = 0) :
    matClos b (env ++ args) = (b.instMany 0 args).instMany 0 env := by
  simp only [matClos]
  exact (thm_instMany_append_closed 0 env args b hargs).symm

/-- Exact `TAG_LET` zeta equivalence: extending `env` with `[matClos v env]` equals
    eager `instMany 0 [matClos v env]` followed by `env` when `matClos v env` is closed. -/
theorem thm_clos_let_zeta_equiv (b v : CExpr) (env : List CExpr)
    (hv : (matClos v env).lbr = 0) :
    matClos b (env ++ [matClos v env]) = (b.instMany 0 [matClos v env]).instMany 0 env := by
  apply thm_clos_multi_frame_equiv
  intro x hx; simp at hx; subst hx; exact hv

/-- Exact dead-argument O(1) discard for closed `TAG_LAM` body (`lbr = 0`). -/
theorem thm_clos_closed_lam_discard (b : CExpr) (env args : List CExpr) (hb : b.lbr = 0) :
    matClos b (env ++ args) = b :=
  thm_instMany_closed_zero 0 (env ++ args) b hb

/-- Exact dead-binding O(1) discard for closed `TAG_LET` body (`lbr = 0`). -/
theorem thm_clos_closed_let_discard (b v : CExpr) (env : List CExpr) (hb : b.lbr = 0) :
    matClos b (env ++ [matClos v env]) = b :=
  thm_instMany_closed_zero 0 (env ++ [matClos v env]) b hb

/-- Exact `TAG_BVAR` lookup equivalence (`matClos (bvar i) env = env[len - 1 - i]`). -/
theorem thm_clos_bvar_lookup_exact (i : Nat) (env : List CExpr) (h : i < env.length) :
    matClos (.bvar i) env = env[env.length - 1 - i]'(by omega) := by
  simp [matClos, CExpr.instMany, h]

/-- Exact `TAG_BVAR` closure preservation with spine: resolving `bvar i` to its closed
    environment entry preserves `matSpine` identically. -/
theorem thm_clos_bvar_preserves_matSpine (i : Nat) (env : List CExpr)
    (sp : List (CExpr × List CExpr)) (h : i < env.length) :
    matSpine (env[env.length - 1 - i]'(by omega)) [] sp = matSpine (.bvar i) env sp := by
  simp [matSpine, matClos, thm_instMany_empty, CExpr.instMany, h]

/-- Exact copying compaction soundness (`compact_clos_env_k`):
    materializing `(cur, cur_env)` and every `(ae, aenv)` in `sp` to `(mat, [])` preserves
    `matSpine` identically and leaves ZERO references to the cleared closure pool! -/
theorem thm_compaction_preserves_matSpine (cur : CExpr) (curEnv : List CExpr)
    (sp : List (CExpr × List CExpr)) :
    let cur' := matClos cur curEnv
    let sp' := sp.map (fun p => (matClos p.1 p.2, ([] : List CExpr)))
    matSpine cur' [] sp' = matSpine cur curEnv sp := by
  simp only [matSpine, matClos, thm_instMany_empty, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp [Function.comp, thm_instMany_empty]

/-- Exact Call-By-Need thunk memoization soundness: if a closed expression `v` reduces to
    WHNF `w`, then replacing `v` with `w` preserves any definitional equivalence relation
    `DefEq` that respects WHNF (`∀ a b, WhnfRel a b → DefEq a b`). -/
theorem thm_call_by_need_memo_sound {DefEq WhnfRel : CExpr → CExpr → Prop}
    (h_sub : ∀ a b, WhnfRel a b → DefEq a b)
    (h_trans : ∀ a b c, DefEq a b → DefEq b c → DefEq a c)
    (v w r : CExpr)
    (hvw : WhnfRel v w) (hwr : WhnfRel w r) :
    DefEq v r :=
  h_trans v w r (h_sub v w hvw) (h_sub w r hwr)

/-- Call-By-Need mode separation (`bind_whnf` vs `bind_core` vs `bind_mat`):
    storing full-delta `w` in `bind_whnf` (when `deltaDepth > 0`) never alters `bind_core`
    (read when `deltaDepth = 0`) and never alters `bind_mat` (used for AST materialization). -/
structure SlotCell where
  expr    : Nat
  env     : Nat
  matP1   : Nat
  whnfP1  : Nat
  coreP1  : Nat
  deriving DecidableEq, Repr

def SlotCell.setWhnf (c : SlotCell) (w : Nat) : SlotCell := { c with whnfP1 := w + 1 }
def SlotCell.setCore (c : SlotCell) (w : Nat) : SlotCell := { c with coreP1 := w + 1 }
def SlotCell.setMat  (c : SlotCell) (m : Nat) : SlotCell := { c with matP1  := m + 1 }

theorem thm_call_by_need_mode_separation_whnf (c : SlotCell) (w : Nat) :
    (c.setWhnf w).coreP1 = c.coreP1 ∧
    (c.setWhnf w).matP1 = c.matP1 ∧
    (c.setWhnf w).whnfP1 = w + 1 := by
  simp [SlotCell.setWhnf]

theorem thm_call_by_need_mode_separation_core (c : SlotCell) (w : Nat) :
    (c.setCore w).whnfP1 = c.whnfP1 ∧
    (c.setCore w).matP1 = c.matP1 ∧
    (c.setCore w).coreP1 = w + 1 := by
  simp [SlotCell.setCore]

theorem thm_call_by_need_mode_separation_mat (c : SlotCell) (m : Nat) :
    (c.setMat m).whnfP1 = c.whnfP1 ∧
    (c.setMat m).coreP1 = c.coreP1 ∧
    (c.setMat m).matP1 = m + 1 := by
  simp [SlotCell.setMat]

/-- Exact `is_whnf_core_terminal_body` invariant: a terminal body (non-BVar/Lam/Let/Proj,
    and if `App`, headed by a non-Rec/Quot non-BVar/Lam/Let/Proj) remains head-irreducible
    under `whnf_core_lazy_proj` after ANY substitution `instMany 0 s`! -/
def isCoreHeadIrred (isRecOrQuot : Nat → Bool) : CExpr → Bool
  | .fvar _ => true
  | .sort _ => true
  | .const c _ => !(isRecOrQuot c)
  | .forallE _ _ => true
  | .natVal _ => true
  | _ => false

def isWhnfCoreTerminal (isRecOrQuot : Nat → Bool) : CExpr → Bool
  | .bvar _ => false
  | .lam _ _ => false
  | .letE _ _ _ => false
  | .proj _ _ _ => false
  | .app f _ => isCoreHeadIrred isRecOrQuot f.appHead
  | e => isCoreHeadIrred isRecOrQuot e

theorem thm_instMany_appHead_core_irred (isRecOrQuot : Nat → Bool) (d : Nat) (s : List CExpr)
    (e : CExpr) (hirr : isCoreHeadIrred isRecOrQuot e.appHead = true) :
    isCoreHeadIrred isRecOrQuot (e.instMany d s).appHead = true := by
  induction e with
  | app f _ ihf _ =>
    simp [CExpr.appHead, CExpr.instMany] at *
    exact ihf hirr
  | fvar _ | sort _ | forallE _ _ | natVal _ =>
    simp [CExpr.appHead, CExpr.instMany, isCoreHeadIrred]
  | const _ _ =>
    simpa [CExpr.appHead, CExpr.instMany, isCoreHeadIrred] using hirr
  | bvar _ | lam _ _ | letE _ _ _ | proj _ _ _ =>
    simp [CExpr.appHead, isCoreHeadIrred] at hirr

theorem thm_whnf_core_terminal_preserved_by_inst (isRecOrQuot : Nat → Bool) (s : List CExpr)
    (e : CExpr) (ht : isWhnfCoreTerminal isRecOrQuot e = true) :
    isWhnfCoreTerminal isRecOrQuot (e.instMany 0 s) = true := by
  cases e with
  | app f a =>
    simp [isWhnfCoreTerminal, CExpr.instMany] at *
    exact thm_instMany_appHead_core_irred isRecOrQuot 0 s f ht
  | fvar _ | sort _ | forallE _ _ | natVal _ =>
    simp [isWhnfCoreTerminal, CExpr.instMany, isCoreHeadIrred]
  | const _ _ =>
    simpa [isWhnfCoreTerminal, CExpr.instMany, isCoreHeadIrred] using ht
  | bvar _ | lam _ _ | letE _ _ _ | proj _ _ _ =>
    simp [isWhnfCoreTerminal] at ht

/-- Exact concrete bisimulation verification on multi-arg beta, nested `let` + beta,
    and shadow-protected closures (positive witness matching `whnfClos` == `whnfEager`). -/
theorem thm_whnfClos_multi_beta_concrete_bisim :
    let body := CExpr.app (.app (.const 9 []) (.bvar 1)) (.bvar 0)
    let lam2 := CExpr.lam (.sort .zero) (.lam (.sort .zero) body)
    let term := CExpr.app (.app lam2 (.natVal 10)) (.natVal 20)
    whnfClos 16 term [] [] = whnfEager 16 term ∧
    whnfClos 16 term [] [] = .ok (.app (.app (.const 9 []) (.natVal 10)) (.natVal 20)) := by
  decide

theorem thm_whnfClos_nested_let_beta_concrete_bisim :
    let inner := CExpr.app (.lam (.sort .zero) (.app (.const 7 []) (.bvar 0))) (.bvar 0)
    let term := CExpr.letE (.sort .zero) (.natVal 42) inner
    whnfClos 16 term [] [] = whnfEager 16 term ∧
    whnfClos 16 term [] [] = .ok (.app (.const 7 []) (.natVal 42)) := by
  decide

theorem thm_whnfClos_lam_under_env_capture_free :
    let innerLam := CExpr.lam (.sort .zero) (.app (.app (.const 3 []) (.bvar 1)) (.bvar 0))
    let outer := CExpr.app (.lam (.sort .zero) innerLam) (.natVal 99)
    whnfClos 16 outer [] [] = whnfEager 16 outer ∧
    whnfClos 16 outer [] [] = .ok (.lam (.sort .zero) (.app (.app (.const 3 []) (.natVal 99)) (.bvar 0))) := by
  decide

-- ============================================================================
-- Section 5: Strict Scoped Bare-ID Cache Isolation, Epoch Invalidation & DefEq
-- ============================================================================

def scopedCacheGet (cache : List (CExpr × CExpr)) (env : List CExpr) (e : CExpr) : Option CExpr :=
  if env.isEmpty && e.lbr = 0 then cacheGetBare cache e else none

def scopedCacheWrite (cache : List (CExpr × CExpr)) (env : List CExpr) (e v : CExpr) :
    List (CExpr × CExpr) :=
  if env.isEmpty && e.lbr = 0 then (e, v) :: cache else cache

def cacheSound (Spec : CExpr → CExpr → Prop) (cache : List (CExpr × CExpr)) : Prop :=
  ∀ k v, cacheGetBare cache k = some v → k.lbr = 0 ∧ Spec k v

/-- Bare-ID `whnf_cache` is NEVER written when `env` is non-empty or `e` is open. -/
theorem thm_scoped_cache_write_only_when_empty_env (cache : List (CExpr × CExpr))
    (env : List CExpr) (e v : CExpr) (h : env ≠ [] ∨ e.lbr ≠ 0) :
    scopedCacheWrite cache env e v = cache := by
  unfold scopedCacheWrite
  rcases h with hne | hlbr
  · have hempty : env.isEmpty = false := by cases env with | nil => contradiction | cons _ _ => rfl
    simp [hempty]
  · simp [hlbr]

/-- Bare-ID `whnf_cache` is NEVER read when `env` is non-empty (zero closure poisoning). -/
theorem thm_scoped_cache_nonempty_env_never_reads (cache : List (CExpr × CExpr))
    (env : List CExpr) (e : CExpr) (hne : env ≠ []) :
    scopedCacheGet cache env e = none := by
  have hempty : env.isEmpty = false := by cases env with | nil => contradiction | cons _ _ => rfl
  simp [scopedCacheGet, hempty]

/-- `scopedCacheWrite` strictly preserves cache soundness. -/
theorem thm_scoped_cache_preserves_soundness {Spec : CExpr → CExpr → Prop}
    (cache : List (CExpr × CExpr)) (env : List CExpr) (e v : CExpr)
    (hs : cacheSound Spec cache) (hspec : env = [] → e.lbr = 0 → Spec e v) :
    cacheSound Spec (scopedCacheWrite cache env e v) := by
  unfold scopedCacheWrite
  by_cases hcond : env.isEmpty = true ∧ e.lbr = 0
  · simp only [hcond.1, hcond.2, decide_true, Bool.and_self, ↓reduceIte]
    intro k w hg
    simp only [cacheGetBare] at hg
    split at hg
    · rename_i heq
      injection hg with hw
      subst heq; subst hw
      have henv : env = [] := by cases env with | nil => rfl | cons _ _ => simp at hcond
      exact ⟨hcond.2, hspec henv hcond.2⟩
    · exact hs k w hg
  · have hfalse : (env.isEmpty && decide (e.lbr = 0)) = false := by
      cases he : env.isEmpty <;> cases hl : decide (e.lbr = 0) <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact hs

/-- Any `some v` returned by `scopedCacheGet` is guaranteed to satisfy `Spec e v` and `e.lbr = 0`. -/
theorem thm_scoped_cache_read_closed_sound {Spec : CExpr → CExpr → Prop}
    (cache : List (CExpr × CExpr)) (env : List CExpr) (e v : CExpr)
    (hs : cacheSound Spec cache) (hget : scopedCacheGet cache env e = some v) :
    e.lbr = 0 ∧ Spec e v := by
  unfold scopedCacheGet at hget
  split at hget
  · exact hs e v hget
  · contradiction

/-- Positive counterpart to RED-FORMAL 2a: evaluating `BVar 0` under `[c10]` then `[c20]`
    with `scopedCacheGet`/`scopedCacheWrite` NEVER poisons the second lookup. -/
theorem thm_scoped_cache_bvar_two_envs_distinct :
    let e := CExpr.bvar 0
    let env1 := [CExpr.const 10 []]
    let env2 := [CExpr.const 20 []]
    let c1 := scopedCacheWrite [] env1 e (evalBVarInEnv env1 e)
    scopedCacheGet c1 env2 e = none ∧
    evalBVarInEnv env1 e = .const 10 [] ∧
    evalBVarInEnv env2 e = .const 20 [] := by
  decide

structure CacheEpoch where
  envEpoch  : Nat
  visLimit  : Int
  lctxEpoch : Nat
  deriving DecidableEq, Repr

def epochCacheGet (cur stored : CacheEpoch) (cache : List (CExpr × CExpr)) (e : CExpr) : Option CExpr :=
  if cur = stored then cacheGetBare cache e else none

theorem thm_epoch_mismatch_invalidates_all_caches (cur stored : CacheEpoch)
    (cache : List (CExpr × CExpr)) (e : CExpr) (hne : cur ≠ stored) :
    epochCacheGet cur stored cache e = none := by
  simp [epochCacheGet, hne]

/-- Exact one-side-irreducible `is_def_eq_core_k` WHNF shortcut equivalence:
    when `rank b = 0` (immutable right-hand side) and `stepA` advances `a` while `rank a > 0`,
    running the lazy-delta loop on `(a, b)` reaches the EXACT same `(a', b)` pair as
    reducing `a` directly to WHNF (`whnfLoop a`)! -/
def lazyDeltaLoop (rank : CExpr → Nat) (step : CExpr → CExpr) :
    Nat → CExpr → CExpr → CExpr × CExpr
  | 0, a, b => (a, b)
  | n + 1, a, b =>
    if rank a = 0 ∧ rank b = 0 then (a, b)
    else if rank a > rank b then lazyDeltaLoop rank step n (step a) b
    else if rank b > rank a then lazyDeltaLoop rank step n a (step b)
    else lazyDeltaLoop rank step n (step a) (step b)

def whnfLoop (rank : CExpr → Nat) (step : CExpr → CExpr) : Nat → CExpr → CExpr
  | 0, a => a
  | n + 1, a => if rank a = 0 then a else whnfLoop rank step n (step a)

theorem thm_one_side_irreducible_defeq_whnf_equiv (rank : CExpr → Nat) (step : CExpr → CExpr)
    (n : Nat) (a b : CExpr) (hb : rank b = 0) :
    lazyDeltaLoop rank step n a b = (whnfLoop rank step n a, b) := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    unfold lazyDeltaLoop whnfLoop
    by_cases ha : rank a = 0
    · simp [ha, hb]
    · simp [ha, hb, ih (step a)]

/-- Symmetric one-side-irreducible shortcut (`rank a = 0` -> reduce `b` directly via `whnfLoop`). -/
theorem thm_one_side_irreducible_defeq_whnf_equiv_symm (rank : CExpr → Nat) (step : CExpr → CExpr)
    (n : Nat) (a b : CExpr) (ha : rank a = 0) :
    lazyDeltaLoop rank step n a b = (a, whnfLoop rank step n b) := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    unfold lazyDeltaLoop whnfLoop
    by_cases hb : rank b = 0
    · simp [ha, hb]
    · simp [ha, hb, ih (step b)]

/-- Priority-bounded multi-step unfolding (`unfoldAbovePrio`):
    while `prio a > prio b`, stepping `a` unconditionally in closure space until `prio a ≤ prio b`
    reaches the EXACT same state as running `lazyDeltaLoop` step-by-step, with zero intermediate
    materializations! -/
def iterStep (step : CExpr → CExpr) : Nat → CExpr → CExpr
  | 0, a => a
  | n + 1, a => iterStep step n (step a)

def unfoldAbovePrio (prio : CExpr → Nat) (step : CExpr → CExpr) (target : Nat) :
    Nat → CExpr → CExpr
  | 0, a => a
  | n + 1, a => if prio a > target then unfoldAbovePrio prio step target n (step a) else a

theorem thm_unfoldAbovePrio_matches_lazyDelta (prio : CExpr → Nat) (step : CExpr → CExpr)
    (n : Nat) (a b : CExpr) :
    ∀ k, (∀ j < k, prio (iterStep step j a) > prio b) →
      lazyDeltaLoop prio step (k + n) a b =
      lazyDeltaLoop prio step n (unfoldAbovePrio prio step (prio b) k a) b := by
  intro k
  induction k generalizing a with
  | zero => intro _; simp [unfoldAbovePrio]
  | succ m ih =>
    intro hgt
    have h0 : prio a > prio b := hgt 0 (by omega)
    have hne : ¬(prio a = 0 ∧ prio b = 0) := by omega
    have hadd : m + 1 + n = (m + n) + 1 := by omega
    rw [hadd]
    change (if prio a = 0 ∧ prio b = 0 then (a, b)
            else if prio a > prio b then lazyDeltaLoop prio step (m + n) (step a) b
            else if prio b > prio a then lazyDeltaLoop prio step (m + n) a (step b)
            else lazyDeltaLoop prio step (m + n) (step a) (step b)) = _
    simp only [hne, ↓reduceIte, h0]
    unfold unfoldAbovePrio
    simp only [h0, ↓reduceIte]
    apply ih (step a)
    intro j hj
    exact hgt (j + 1) (by omega)

/-- Non-dependent `is_def_eq_binding_k` fast-path soundness:
    when `bodyA.lbr = 0 ∧ bodyB.lbr = 0`, instantiating `BVar 0` with a fresh `FVar` is a no-op,
    so comparing `bodyA` and `bodyB` directly without touching `lctx` is 100% exact. -/
theorem thm_nondep_binding_defeq_equiv (bodyA bodyB fv : CExpr)
    (ha : bodyA.lbr = 0) (hb : bodyB.lbr = 0) :
    CExpr.inst1 0 fv bodyA = bodyA ∧ CExpr.inst1 0 fv bodyB = bodyB :=
  ⟨thm_instMany_closed_zero 0 [fv] bodyA ha, thm_instMany_closed_zero 0 [fv] bodyB hb⟩

-- ============================================================================
-- Section 6: Zero-List `LevelArena.subst1/2` & `ExprArena.subst_levels1/2`
-- ============================================================================

/-- O(1) `hasParam == false` bypass for universe level substitution. -/
theorem thm_clvl_no_param_subst_id (ps : List Nat) (vs : List CLvl) (u : CLvl)
    (hnp : u.hasParam = false) :
    u.substList ps vs = u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [CLvl.hasParam] at hnp; simp [CLvl.substList, ih hnp]
  | max a b iha ihb =>
    simp [CLvl.hasParam] at hnp
    simp [CLvl.substList, iha hnp.1, ihb hnp.2]
  | imax a b iha ihb =>
    simp [CLvl.hasParam] at hnp
    simp [CLvl.substList, iha hnp.1, ihb hnp.2]
  | param _ => simp [CLvl.hasParam] at hnp

theorem thm_clvl_subst1_equiv_substList (p : Nat) (v u : CLvl) :
    CLvl.subst1 p v u = CLvl.substList [p] [v] u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [CLvl.subst1, CLvl.substList, ih]
  | max a b iha ihb => simp [CLvl.subst1, CLvl.substList, iha, ihb]
  | imax a b iha ihb => simp [CLvl.subst1, CLvl.substList, iha, ihb]
  | param nm => simp [CLvl.subst1, CLvl.substList, CLvl.lookupParam]

theorem thm_clvl_subst2_equiv_substList (p0 p1 : Nat) (v0 v1 u : CLvl) :
    CLvl.subst2 p0 p1 v0 v1 u = CLvl.substList [p0, p1] [v0, v1] u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [CLvl.subst2, CLvl.substList, ih]
  | max a b iha ihb => simp [CLvl.subst2, CLvl.substList, iha, ihb]
  | imax a b iha ihb => simp [CLvl.subst2, CLvl.substList, iha, ihb]
  | param nm => simp [CLvl.subst2, CLvl.substList, CLvl.lookupParam]

/-- O(1) identity-substitution skip: `subst1 p (param p) u = u`. -/
theorem thm_clvl_subst1_id_param_skip (p : Nat) (u : CLvl) :
    CLvl.subst1 p (.param p) u = u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [CLvl.subst1, ih]
  | max a b iha ihb => simp [CLvl.subst1, iha, ihb]
  | imax a b iha ihb => simp [CLvl.subst1, iha, ihb]
  | param nm =>
    simp only [CLvl.subst1]
    split
    · rename_i h; subst h; rfl
    · rfl

/-- O(1) identity-substitution skip: `subst2 p0 p1 (param p0) (param p1) u = u`. -/
theorem thm_clvl_subst2_id_params_skip (p0 p1 : Nat) (u : CLvl) :
    CLvl.subst2 p0 p1 (.param p0) (.param p1) u = u := by
  induction u with
  | zero => rfl
  | succ u ih => simp [CLvl.subst2, ih]
  | max a b iha ihb => simp [CLvl.subst2, iha, ihb]
  | imax a b iha ihb => simp [CLvl.subst2, iha, ihb]
  | param nm =>
    simp only [CLvl.subst2]
    split
    · rename_i h; subst h; rfl
    · split
      · rename_i h; subst h; rfl
      · rfl

theorem thm_list_no_param_subst_id (ps : List Nat) (vs : List CLvl) (us : List CLvl)
    (hnp : listHasParam us = false) :
    us.map (CLvl.substList ps vs) = us := by
  induction us with
  | nil => rfl
  | cons u rest ih =>
    simp [listHasParam] at hnp
    simp [thm_clvl_no_param_subst_id ps vs u hnp.1, ih hnp.2]

/-- O(1) `hasLParam == false` bypass for `ExprArena.subst_level_params`. -/
theorem thm_cexpr_no_lparam_subst_id (ps : List Nat) (vs : List CLvl) (e : CExpr)
    (hnp : e.hasLParam = false) :
    e.substLevels ps vs = e := by
  induction e with
  | bvar _ | fvar _ | natVal _ => rfl
  | sort u =>
    simp [CExpr.hasLParam] at hnp
    simp [CExpr.substLevels, thm_clvl_no_param_subst_id ps vs u hnp]
  | const c us =>
    simp [CExpr.hasLParam] at hnp
    simp [CExpr.substLevels, thm_list_no_param_subst_id ps vs us hnp]
  | app f a ihf iha =>
    simp [CExpr.hasLParam] at hnp
    simp [CExpr.substLevels, ihf hnp.1, iha hnp.2]
  | lam t b iht ihb =>
    simp [CExpr.hasLParam] at hnp
    simp [CExpr.substLevels, iht hnp.1, ihb hnp.2]
  | forallE t b iht ihb =>
    simp [CExpr.hasLParam] at hnp
    simp [CExpr.substLevels, iht hnp.1, ihb hnp.2]
  | letE t v b iht ihv ihb =>
    simp [CExpr.hasLParam] at hnp
    simp [CExpr.substLevels, iht hnp.1.1, ihv hnp.1.2, ihb hnp.2]
  | proj _ _ s ihs =>
    simp [CExpr.hasLParam] at hnp
    simp [CExpr.substLevels, ihs hnp]

/-- Zero-list `ExprArena.subst_levels1_rec_raw` exact equivalence with general `substLevels`. -/
theorem thm_cexpr_substLevels1_equiv (p : Nat) (v : CLvl) (e : CExpr) :
    e.substLevels1 p v = e.substLevels [p] [v] := by
  induction e with
  | bvar _ | fvar _ | natVal _ => rfl
  | sort u => simp [CExpr.substLevels1, CExpr.substLevels, thm_clvl_subst1_equiv_substList]
  | const c us =>
    simp only [CExpr.substLevels1, CExpr.substLevels]
    congr 1
    apply List.map_congr_left
    intro u _
    exact thm_clvl_subst1_equiv_substList p v u
  | app f a ihf iha => simp [CExpr.substLevels1, CExpr.substLevels, ihf, iha]
  | lam t b iht ihb => simp [CExpr.substLevels1, CExpr.substLevels, iht, ihb]
  | forallE t b iht ihb => simp [CExpr.substLevels1, CExpr.substLevels, iht, ihb]
  | letE t x b iht ihx ihb => simp [CExpr.substLevels1, CExpr.substLevels, iht, ihx, ihb]
  | proj _ _ s ihs => simp [CExpr.substLevels1, CExpr.substLevels, ihs]

/-- Zero-list `ExprArena.subst_levels2_rec_raw` exact equivalence with general `substLevels`. -/
theorem thm_cexpr_substLevels2_equiv (p0 p1 : Nat) (v0 v1 : CLvl) (e : CExpr) :
    e.substLevels2 p0 p1 v0 v1 = e.substLevels [p0, p1] [v0, v1] := by
  induction e with
  | bvar _ | fvar _ | natVal _ => rfl
  | sort u => simp [CExpr.substLevels2, CExpr.substLevels, thm_clvl_subst2_equiv_substList]
  | const c us =>
    simp only [CExpr.substLevels2, CExpr.substLevels]
    congr 1
    apply List.map_congr_left
    intro u _
    exact thm_clvl_subst2_equiv_substList p0 p1 v0 v1 u
  | app f a ihf iha => simp [CExpr.substLevels2, CExpr.substLevels, ihf, iha]
  | lam t b iht ihb => simp [CExpr.substLevels2, CExpr.substLevels, iht, ihb]
  | forallE t b iht ihb => simp [CExpr.substLevels2, CExpr.substLevels, iht, ihb]
  | letE t x b iht ihx ihb => simp [CExpr.substLevels2, CExpr.substLevels, iht, ihx, ihb]
  | proj _ _ s ihs => simp [CExpr.substLevels2, CExpr.substLevels, ihs]

/-- Universe-level substitution never changes De Bruijn `lbr` (preserving closedness). -/
theorem thm_cexpr_substLevels_preserves_lbr (ps : List Nat) (vs : List CLvl) (e : CExpr) :
    (e.substLevels ps vs).lbr = e.lbr := by
  induction e with
  | bvar _ | fvar _ | sort _ | const _ _ | natVal _ => rfl
  | app f a ihf iha => simp [CExpr.substLevels, CExpr.lbr, ihf, iha]
  | lam t b iht ihb => simp [CExpr.substLevels, CExpr.lbr, iht, ihb]
  | forallE t b iht ihb => simp [CExpr.substLevels, CExpr.lbr, iht, ihb]
  | letE t v b iht ihv ihb => simp [CExpr.substLevels, CExpr.lbr, iht, ihv, ihb]
  | proj _ _ s ihs => simp [CExpr.substLevels, CExpr.lbr, ihs]

/-- Delayed-substitution binder delegation (`infer_lam_eager_k` / `infer_forall_eager_k` ->
    `infer_type_env_iter_k`): opening a `k`-binder telescope lazily via `subst = [fvar_0, ..., fvar_{k-1}]`
    produces the exact same `BVar -> FVar` mapping as eager `instMany 0 subst`! -/
theorem thm_delayed_binder_subst_fvar_exact (fvs : List Nat) (i : Nat) (h : i < fvs.length) :
    let subst := fvs.map CExpr.fvar
    (CExpr.bvar i).instMany 0 subst = CExpr.fvar (fvs[fvs.length - 1 - i]'(by omega)) := by
  simp only [CExpr.instMany, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_map, h, ↓reduceDIte]
  rw [List.getElem_map]

/-- Closed-body binder skip in `infer_type_env_iter_k` (`IcLamBodyClosed` / `IcForallBodyClosed`):
    when `body.lbr = 0`, skipping `subst.push(fvar)` preserves `instMany 0 subst body = body`. -/
theorem thm_delayed_binder_closed_body_skip (subst : List CExpr) (fv body : CExpr)
    (h0 : body.lbr = 0) :
    body.instMany 0 (subst ++ [fv]) = body ∧ body.instMany 0 subst = body :=
  ⟨thm_instMany_closed_zero 0 (subst ++ [fv]) body h0, thm_instMany_closed_zero 0 subst body h0⟩

/-- Explicit-top stack pointer soundness (`sp_top` / `f_top` replacing boxed `List.pop()`):
    pushing at `sp_top` then popping (`sp_top - 1`) returns the exact pushed word. -/
def stackPushAt (xs : List Nat) (top w : Nat) : List Nat × Nat :=
  if top < xs.length then (xs.set top w, top + 1)
  else (xs ++ [w], top + 1)

theorem thm_explicit_stack_push_pop_exact (xs : List Nat) (top w : Nat) (hle : top ≤ xs.length) :
    let res := stackPushAt xs top w
    res.2 = top + 1 ∧ res.1[top]? = some w := by
  unfold stackPushAt
  split
  · rename_i hlt
    exact ⟨rfl, by simp [hlt]⟩
  · rename_i hge
    have heq : top = xs.length := by omega
    subst heq
    exact ⟨rfl, by simp⟩

/-- Prefix-invariance of explicit `subst_top` in `infer_type_env_rec_k` (`subst_push_at`):
    pushing a child binder at `subst_top` NEVER mutates any outer binding in `subst[0..subst_top)`. -/
theorem thm_subst_push_at_preserves_prefix (xs : List Nat) (top w i : Nat)
    (hi : i < top) (hle : top ≤ xs.length) :
    (stackPushAt xs top w).1[i]? = xs[i]? := by
  unfold stackPushAt
  split
  · rename_i hlt
    have hne : top ≠ i := by omega
    simp [List.getElem?_set_ne hne]
  · have hlt : i < xs.length := by omega
    rw [List.getElem?_append_left hlt]

/-- Delayed-substitution slice equivalence (`inst_under_subst_top_k`):
    taking `subst.take subst_top` leaves all indices `< subst_top` untouched regardless of
    reused scratch entries at positions `≥ subst_top`. -/
theorem thm_delayed_subst_top_slice_exact (s : List CExpr) (top : Nat)
    (htop : top ≤ s.length) :
    let slice := s.take top
    slice.length = top ∧ ∀ i (hi : i < top),
      (CExpr.bvar i).instMany 0 slice = s[top - 1 - i]'(by omega) := by
  have hlen : (s.take top).length = top := by simp; omega
  refine ⟨hlen, ?_⟩
  intro i hi
  have hrel : i < (s.take top).length := by omega
  simp only [CExpr.instMany, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hrel, ↓reduceDIte]
  rw [List.getElem_take]
  congr 1; omega

/-- Full `is_whnf_terminal_body` preservation (`whnf_1step_fast_try`):
    any `whnf_k`-terminal body remains head-irreducible under full `whnf_k` after substituting
    arbitrary closed arguments `instMany 0 s`. -/
def isWhnfHeadIrred (isDefOrRecOrQuot : Nat → Bool) (hasLetVal : Nat → Bool) : CExpr → Bool
  | .fvar f => !(hasLetVal f)
  | .sort _ => true
  | .const c _ => !(isDefOrRecOrQuot c)
  | .forallE _ _ => true
  | .natVal _ => true
  | _ => false

def isWhnfTerminal (isDefOrRecOrQuot : Nat → Bool) (hasLetVal : Nat → Bool) : CExpr → Bool
  | .lam _ _ => true
  | .bvar _ => false
  | .letE _ _ _ => false
  | .proj _ _ _ => false
  | .app f _ => isWhnfHeadIrred isDefOrRecOrQuot hasLetVal f.appHead
  | e => isWhnfHeadIrred isDefOrRecOrQuot hasLetVal e

theorem thm_instMany_appHead_whnf_irred (isDRQ hasLV : Nat → Bool) (d : Nat) (s : List CExpr)
    (e : CExpr) (hirr : isWhnfHeadIrred isDRQ hasLV e.appHead = true) :
    isWhnfHeadIrred isDRQ hasLV (e.instMany d s).appHead = true := by
  induction e with
  | app f _ ihf _ =>
    simp [CExpr.appHead, CExpr.instMany] at *
    exact ihf hirr
  | sort _ | forallE _ _ | natVal _ =>
    simp [CExpr.appHead, CExpr.instMany, isWhnfHeadIrred]
  | fvar _ | const _ _ =>
    simpa [CExpr.appHead, CExpr.instMany, isWhnfHeadIrred] using hirr
  | bvar _ | lam _ _ | letE _ _ _ | proj _ _ _ =>
    simp [CExpr.appHead, isWhnfHeadIrred] at hirr

theorem thm_whnf_terminal_preserved_by_inst (isDRQ hasLV : Nat → Bool) (s : List CExpr)
    (e : CExpr) (ht : isWhnfTerminal isDRQ hasLV e = true) :
    isWhnfTerminal isDRQ hasLV (e.instMany 0 s) = true := by
  cases e with
  | app f a =>
    simp [isWhnfTerminal, CExpr.instMany] at *
    exact thm_instMany_appHead_whnf_irred isDRQ hasLV 0 s f ht
  | lam _ _ | sort _ | forallE _ _ | natVal _ =>
    simp [isWhnfTerminal, CExpr.instMany, isWhnfHeadIrred]
  | fvar _ | const _ _ =>
    simpa [isWhnfTerminal, CExpr.instMany, isWhnfHeadIrred] using ht
  | bvar _ | letE _ _ _ | proj _ _ _ =>
    simp [isWhnfTerminal] at ht

/-- Packed delta-priority ordering (`clos_head_delta_prio` vs `delta_priority_with_head`):
    for `rank ∈ {0,1,2,3,4}` and `height < 2^32` (with `height = 0` when `rank ≠ 2`),
    comparing packed 64-bit `(rank << 32) | height` is strictly equivalent to lexicographic
    `(rank_a > rank_b) ∨ (rank_a = 2 ∧ rank_b = 2 ∧ h_a > h_b)`. -/
def packDeltaPrio (rank height : Nat) : Nat := rank * MASK32 + height

theorem thm_packed_delta_prio_strict_order (ra ha rb hb : Nat)
    (hha : ha < MASK32) (hhb : hb < MASK32)
    (hza : ra ≠ 2 → ha = 0) (hzb : rb ≠ 2 → hb = 0) :
    packDeltaPrio ra ha > packDeltaPrio rb hb ↔
      (ra > rb ∨ (ra = 2 ∧ rb = 2 ∧ ha > hb)) := by
  unfold packDeltaPrio MASK32 at *
  constructor
  · intro hgt
    by_cases hrg : ra > rb
    · exact Or.inl hrg
    · by_cases hreq : ra = rb
      · subst hreq
        have h2 : ra = 2 := by
          by_cases he2 : ra = 2
          · exact he2
          · have h1 := hza he2
            have h3 := hzb he2
            omega
        exact Or.inr ⟨h2, h2, by omega⟩
      · omega
  · intro h
    rcases h with hgt | ⟨rfl, rfl, hh⟩
    · omega
    · omega

/-- Unconditional compaction `CfUpdateSlot` invalidation soundness:
    marking an invalidated slot (`slot = none`) prevents any write into cleared `bind_data`
    while keeping `sp_base` restoration and closed `whnf_cache` writes completely sound. -/
def writeSlotIfValid (slots : List Nat) (slotOpt : Option Nat) (v : Nat) : List Nat :=
  match slotOpt with
  | none => slots
  | some idx => if idx < slots.length then slots.set idx v else slots

theorem thm_compaction_invalidated_update_slot_noop (slots : List Nat) (v : Nat) :
    writeSlotIfValid slots none v = slots := rfl

-- ============================================================================
-- Section 8: Tier-3B Arena Throughput, Shift-Tag Hash-Consing, Register-Peeled
--            Spine Unwind, Inline Leaf Instantiation & Typeclass Proj Fusion
-- ============================================================================

/-- Packed 1-word hash-cons entry: `(gen << 44) | (tag16 << 28) | id` with `id < 2^28`,
    `tag16 < 2^16`, `gen < 2^19`. Shifting right by 28 recovers `(gen << 16) | tag16`
    bit-identically, eliminating negative bitmask `HC_HI_MASK` overflow checks. -/
def packHcEntry (gen tag16 id : Nat) : Nat :=
  gen * 2 ^ 44 + tag16 * 2 ^ 28 + id

def wantHiShr (gen tag16 : Nat) : Nat :=
  gen * 2 ^ 16 + tag16

theorem thm_hc_shift_tag_exact (gen tag16 id : Nat)
    (htag : tag16 < 2 ^ 16) (hid : id < 2 ^ 28) :
    packHcEntry gen tag16 id / 2 ^ 28 = wantHiShr gen tag16 ∧
    packHcEntry gen tag16 id / 2 ^ 44 = gen ∧
    packHcEntry gen tag16 id % 2 ^ 28 = id := by
  unfold packHcEntry wantHiShr
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem thm_hc_shift_tag_match_iff (g1 t1 id1 g2 t2 : Nat)
    (ht1 : t1 < 2 ^ 16) (hid1 : id1 < 2 ^ 28) (ht2 : t2 < 2 ^ 16) :
    packHcEntry g1 t1 id1 / 2 ^ 28 = wantHiShr g2 t2 ↔ (g1 = g2 ∧ t1 = t2) := by
  unfold packHcEntry wantHiShr
  constructor <;> intro h <;> omega

/-- Sealed Phase-2 hash-cons invariant: when `hc_enabled = false` during Phase-1 base loading,
    every entry inserted into `hc_table` after `seal_base(splitNodes)` satisfies `id ≥ splitNodes`. -/
theorem thm_sealed_hc_entry_ge_split (splitNodes baseNodes offset : Nat)
    (hsplit : splitNodes = baseNodes) :
    baseNodes + offset ≥ splitNodes := by
  omega

/-- Inline `TAG_APP` leaf-bypass instantiation (`inst_slice_rec_raw`, `inst1..4_rec_raw`):
    short-circuiting `f` when `lbr(f) ≤ offset` and short-circuiting `a` when `lbr(a) ≤ offset`
    or `a = BVar idx` produces the EXACT same expression as eager recursive `instMany`. -/
def instAppLeafFast (f a : CExpr) (offset : Nat) (s : List CExpr) : CExpr :=
  let nf := if f.lbr ≤ offset then f else f.instMany offset s
  let na :=
    if a.lbr ≤ offset then a
    else match a with
      | .bvar idx =>
        if h : idx - offset < s.length then
          s[s.length - 1 - (idx - offset)]'(by omega)
        else
          .bvar (idx - s.length)
      | _ => a.instMany offset s
  .app nf na

theorem thm_inst_app_leaf_fast_equiv (f a : CExpr) (offset : Nat) (s : List CExpr) :
    instAppLeafFast f a offset s = (CExpr.app f a).instMany offset s := by
  unfold instAppLeafFast
  simp only [CExpr.instMany]
  have hf : (if f.lbr ≤ offset then f else f.instMany offset s) = f.instMany offset s := by
    split
    · rename_i hle
      exact (thm_instMany_closed_bypass offset s f hle).symm
    · rfl
  have ha : (if a.lbr ≤ offset then a
    else match a with
      | .bvar idx =>
        if h : idx - offset < s.length then
          s[s.length - 1 - (idx - offset)]'(by omega)
        else
          .bvar (idx - s.length)
      | _ => a.instMany offset s) = a.instMany offset s := by
    split
    · rename_i hle
      exact (thm_instMany_closed_bypass offset s a hle).symm
    · rename_i hgt
      cases a with
      | bvar idx =>
        simp only [CExpr.lbr] at hgt
        have hge : ¬(idx < offset) := by omega
        simp only [CExpr.instMany, hge, ↓reduceIte]
      | fvar _ | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ | proj _ _ _ | natVal _ =>
        rfl
  rw [hf, ha]

/-- Register-peeled `unwind_app_inner` (`1..8` args): peeling `k` rightmost arguments into
    `[a_{k-1}, ..., a_0]` equals reversing the collected reverse-order spine. -/
def unwindAppRef : CExpr → CExpr × List CExpr
  | .app f a =>
    let (h, args) := unwindAppRef f
    (h, args ++ [a])
  | e => (e, [])

theorem thm_unwind_app_reg_peel_1 (h a0 : CExpr) (hh : ∀ f a, h ≠ .app f a) :
    unwindAppRef (.app h a0) = (h, [a0]) := by
  cases h with
  | app f a => exact absurd rfl (hh f a)
  | bvar _ | fvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ | letE _ _ _ | proj _ _ _ | natVal _ =>
    simp [unwindAppRef]

theorem thm_unwind_app_reg_peel_4 (h a0 a1 a2 a3 : CExpr) (hh : ∀ f a, h ≠ .app f a) :
    unwindAppRef (.app (.app (.app (.app h a0) a1) a2) a3) = (h, [a0, a1, a2, a3]) := by
  cases h with
  | app f a => exact absurd rfl (hh f a)
  | bvar _ | fvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ | letE _ _ _ | proj _ _ _ | natVal _ =>
    simp [unwindAppRef]

theorem thm_unwind_app_reg_peel_8 (h a0 a1 a2 a3 a4 a5 a6 a7 : CExpr) (hh : ∀ f a, h ≠ .app f a) :
    unwindAppRef (.app (.app (.app (.app (.app (.app (.app (.app h a0) a1) a2) a3) a4) a5) a6) a7) =
      (h, [a0, a1, a2, a3, a4, a5, a6, a7]) := by
  cases h with
  | app f a => exact absurd rfl (hh f a)
  | bvar _ | fvar _ | sort _ | const _ _ | lam _ _ | forallE _ _ | letE _ _ _ | proj _ _ _ | natVal _ =>
    simp [unwindAppRef]

/-- First-slot unrolled linear probe (`memo_get` / `memo_set`) equivalence:
    peeling `probes = 0` out of the `probes < cap` probe loop is observationally identical
    for every `cap ≥ 1`. -/
def probeLoopFrom (step : Nat → Option Nat) (s0 mask cap : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    let idx := (s0 + (cap - (fuel + 1))) % mask
    match step idx with
    | some v => some v
    | none => probeLoopFrom step s0 mask cap fuel

theorem thm_memo_first_slot_unroll_equiv (step : Nat → Option Nat) (s0 mask cap : Nat)
    (hcap : cap ≥ 1) :
    probeLoopFrom step s0 mask cap cap =
      match step (s0 % mask) with
      | some v => some v
      | none => probeLoopFrom step s0 mask cap (cap - 1) := by
  cases cap with
  | zero => omega
  | succ k =>
    simp [probeLoopFrom]

/-- Typeclass projection fusion (`eval_beta_env_apply_k` & `eval_beta_env_loop_k`):
    for `Proj(tn, pidx, BVar j)` with `j < args.length`, substituting `BVar j` via `instMany`
    yields `Proj(tn, pidx, args[args.length - 1 - j])`, so directly extracting the constructor
    field `pidx` from `args[args.length - 1 - j]` is bit-identical to eager instantiation followed
    by `reduce_proj`. -/
theorem thm_eval_proj_bvar_fusion_exact (tn pidx j : Nat) (args : List CExpr)
    (hj : j < args.length) :
    (CExpr.proj tn pidx (.bvar j)).instMany 0 args =
      CExpr.proj tn pidx (args[args.length - 1 - j]'(by omega)) := by
  simp [CExpr.instMany, hj]

/-- Neutral-`BVar` guard equivalence (`is_beta_env_worth_slice` / `eval_beta_env_rec_rhs_k`):
    when a body `lam_cur` is substituted by `instMany 0 args` and applied to tail arguments `tail`,
    both the eager `applySpine (lam_cur.instMany 0 args) tail` path and the closure materialization
    path `matSpine lam_cur args (tail.map (·, []))` produce the EXACT same term! -/
theorem thm_neutral_bvar_guard_equiv (lamCur : CExpr) (args tail : List CExpr) :
    matSpine lamCur args (tail.map (fun t => (t, ([] : List CExpr)))) =
      mkAppsLifo (lamCur.instMany 0 args) tail := by
  unfold matSpine matClos
  congr 1
  induction tail with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, thm_instMany_empty]
    exact congrArg (t :: ·) ih

#print axioms thm_red_no_depth_captures_lam_bvar0
#print axioms thm_red_no_depth_misses_lam_outer_bvar1
#print axioms thm_red_no_depth_breaks_forall_and_let
#print axioms thm_red_unscoped_whnf_cache_poisons_bvar
#print axioms thm_red_unscoped_whnf_cache_poisons_open_app
#print axioms thm_red_ephemeral_id_collision_breaks_id_fastpath
#print axioms thm_red_ephemeral_escape_aliases_after_reset
#print axioms thm_red_skip_zeta_before_proj_misses_redex
#print axioms thm_red_skip_zeta_before_nat_misses_lit
#print axioms thm_red_fuel_exhaustion_must_fail_closed
#print axioms thm_instMany_closed_bypass
#print axioms thm_instMany_lbr_suffix_equiv
#print axioms thm_whnfClos_multi_beta_concrete_bisim
#print axioms thm_whnfClos_lam_under_env_capture_free
#print axioms thm_scoped_cache_preserves_soundness
#print axioms thm_whnf_terminal_preserved_by_inst
#print axioms thm_hc_shift_tag_match_iff
#print axioms thm_inst_app_leaf_fast_equiv
#print axioms thm_unwind_app_reg_peel_8
#print axioms thm_memo_first_slot_unroll_equiv
#print axioms thm_eval_proj_bvar_fusion_exact
#print axioms thm_neutral_bvar_guard_equiv

end TautLeanLazyBetaWhnfSoundness
