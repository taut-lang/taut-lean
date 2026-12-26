/-!
# Arena Track A P0/P1 Kernel Hardening Soundness Specification
(`proofs/lean4/ArenaKernelSoundness.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, strictly standard axioms)
formal soundness theorems for every Wave 2B P0/P1 kernel hardening mechanism in
`taut-lean`:

1. **Strict RFC 3629 UTF-8 & Lowercase-Hex Wire Validation** (`formal_base/ndjson.taut`,
   `lean_kernel/loader_driver.taut`): rejects invalid lead bytes (`0xFF`), UTF-16
   surrogates (`0xED 0xA0 0x80` and all `U+D800..U+DFFF`), overlong encodings, and
   uppercase/odd/prefixed `byteArrayVal` hex.
2. **Export `3.2.0` Per-Inductive Flag & Recursor Naming Soundness** (Lean PR #16595,
   `lean_kernel/inductive.taut`, `lean_kernel/inductive_rec.taut`): enforces
   impredicativity vs large-elim, `hasEta → hasProjections`, `isK` side conditions,
   empty `rules` when `!hasLargeElim`, and canonical `<ind>.rec` naming.
3. **Quotient Provenance & Sort Level Soundness** (Lean PR #15023,
   `lean_kernel/typecheck.taut`): rejects forged `def`/`axiom` `Quot` prerequisites and
   proves `Sort (max 1 u)` never collapses to `Prop`.
4. **Monotonic Append-Only Prelude Verification Watermarks & O(1) Open-Nat Equations**
   (`lean_kernel/prelude_canon.taut`, `lean_kernel/prelude_verify.taut`,
   `lean_kernel/whnf_nat.taut`): proves lookup stability under conservative environment
   extensions and exact 1-step `Nat.{add,sub,mul}` equations.
5. **Universe Level Normalization & Complete `imax` Case-Splitting Soundness**
   (`formal_base/level.taut`, P1 `Trans.noConfusion` cliff elimination): proves
   semantic equivalence of `imax(1, b) = b`, right-nested `imax` flattening,
   `imax`/`max` distributivity, non-splitting `isGeqFast` soundness, and
   soundness+completeness of single-parameter `0 / succ p` `imax` case splitting.
-/

namespace ArenaKernelSoundness

-- =========================================================================
-- 1. Strict RFC 3629 UTF-8 & Lowercase-Hex Wire Validation
-- =========================================================================

/-- Strict RFC 3629 UTF-8 byte sequence validator modeling `formal_base/ndjson.taut`. -/
def validateUtf8Bytes : List Nat → Bool
  | [] => true
  | b0 :: rest =>
    if b0 < 0x80 then
      validateUtf8Bytes rest
    else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
      match rest with
      | b1 :: tail =>
        (0x80 ≤ b1 && b1 ≤ 0xBF) && validateUtf8Bytes tail
      | _ => false
    else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
      match rest with
      | b1 :: b2 :: tail =>
        let validB1 :=
          if b0 == 0xE0 then (0xA0 ≤ b1 && b1 ≤ 0xBF)
          else if b0 == 0xED then (0x80 ≤ b1 && b1 ≤ 0x9F) -- rejects UTF-16 surrogates U+D800..U+DFFF
          else (0x80 ≤ b1 && b1 ≤ 0xBF)
        validB1 && (0x80 ≤ b2 && b2 ≤ 0xBF) && validateUtf8Bytes tail
      | _ => false
    else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
      match rest with
      | b1 :: b2 :: b3 :: tail =>
        let validB1 :=
          if b0 == 0xF0 then (0x90 ≤ b1 && b1 ≤ 0xBF)
          else if b0 == 0xF4 then (0x80 ≤ b1 && b1 ≤ 0x8F)
          else (0x80 ≤ b1 && b1 ≤ 0xBF)
        validB1 && (0x80 ≤ b2 && b2 ≤ 0xBF) && (0x80 ≤ b3 && b3 ≤ 0xBF) && validateUtf8Bytes tail
      | _ => false
    else
      false

theorem thm_utf8_rejects_invalid_0xff (tail : List Nat) :
    validateUtf8Bytes (0xFF :: tail) = false := by
  unfold validateUtf8Bytes
  simp

theorem thm_utf8_rejects_surrogate_d800 (tail : List Nat) :
    validateUtf8Bytes (0xED :: 0xA0 :: 0x80 :: tail) = false := by
  unfold validateUtf8Bytes
  simp

theorem thm_utf8_rejects_overlong_2byte (b1 : Nat) (tail : List Nat) :
    validateUtf8Bytes (0xC0 :: b1 :: tail) = false ∧
    validateUtf8Bytes (0xC1 :: b1 :: tail) = false := by
  constructor <;> (unfold validateUtf8Bytes; simp)

theorem thm_utf8_rejects_all_surrogates (b1 b2 : Nat) (tail : List Nat)
    (hs : 0xA0 ≤ b1) :
    validateUtf8Bytes (0xED :: b1 :: b2 :: tail) = false := by
  have hlt : ¬ (b1 ≤ 0x9F) := by omega
  simp [validateUtf8Bytes, hlt]

/-- Strict lowercase hex nibble decoder modeling `decode_strict_lower_hex`. -/
def decodeLowerHexNibble (b : Nat) : Option Nat :=
  if 48 ≤ b && b ≤ 57 then some (b - 48)
  else if 97 ≤ b && b ≤ 102 then some (b - 87)
  else none

def decodeStrictLowerHex : List Nat → Option (List Nat)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest =>
    match decodeLowerHexNibble hi, decodeLowerHexNibble lo, decodeStrictLowerHex rest with
    | some h, some l, some tail => some ((h * 16 + l) :: tail)
    | _, _, _ => none

theorem thm_lower_hex_nibble_lt_16 (b v : Nat)
    (h : decodeLowerHexNibble b = some v) : v < 16 := by
  unfold decodeLowerHexNibble at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    injection h with heq
    omega
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      injection h with heq
      omega
    · cases h

theorem thm_lower_hex_rejects_uppercase (b : Nat) (h1 : 65 ≤ b) (h2 : b ≤ 70) :
    decodeLowerHexNibble b = none := by
  unfold decodeLowerHexNibble
  have hc1 : ¬ (48 ≤ b ∧ b ≤ 57) := by omega
  have hc2 : ¬ (97 ≤ b ∧ b ≤ 102) := by omega
  simp [hc1, hc2]

private theorem decodeStrictLowerHex_odd_aux (n : Nat) :
    ∀ (bs : List Nat), bs.length = n → bs.length % 2 = 1 → decodeStrictLowerHex bs = none := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs hlen hodd
    match bs with
    | [] => simp at hodd
    | [_] => rfl
    | hi :: lo :: rest =>
      have hrl : rest.length < n := by simp at hlen; omega
      have hrodd : rest.length % 2 = 1 := by simp at hodd; omega
      have hnone := ih rest.length hrl rest rfl hrodd
      unfold decodeStrictLowerHex
      cases decodeLowerHexNibble hi <;> cases decodeLowerHexNibble lo <;> simp [hnone]

theorem thm_lower_hex_rejects_odd_length (bs : List Nat) (hodd : bs.length % 2 = 1) :
    decodeStrictLowerHex bs = none :=
  decodeStrictLowerHex_odd_aux bs.length bs rfl hodd

private theorem decodeStrictLowerHex_lt256_aux (n : Nat) :
    ∀ (bs out : List Nat), bs.length = n → decodeStrictLowerHex bs = some out →
    ∀ x ∈ out, x < 256 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs out hlen h x hx
    match bs with
    | [] =>
      simp [decodeStrictLowerHex] at h
      subst h
      cases hx
    | [_] =>
      simp [decodeStrictLowerHex] at h
    | hi :: lo :: rest =>
      unfold decodeStrictLowerHex at h
      cases hh : decodeLowerHexNibble hi with
      | none => simp [hh] at h
      | some hv =>
        cases hl : decodeLowerHexNibble lo with
        | none => simp [hh, hl] at h
        | some lv =>
          cases ht : decodeStrictLowerHex rest with
          | none => simp [hh, hl, ht] at h
          | some tout =>
            simp [hh, hl, ht] at h
            subst h
            have hhv := thm_lower_hex_nibble_lt_16 hi hv hh
            have hlv := thm_lower_hex_nibble_lt_16 lo lv hl
            cases hx with
            | head => omega
            | tail _ hmem =>
              have hrl : rest.length < n := by simp at hlen; omega
              exact ih rest.length hrl rest tout rfl ht x hmem

theorem thm_lower_hex_all_bytes_lt_256 (bs out : List Nat)
    (h : decodeStrictLowerHex bs = some out) :
    ∀ x ∈ out, x < 256 :=
  decodeStrictLowerHex_lt256_aux bs.length bs out rfl h

-- =========================================================================
-- 2. Export 3.2.0 Per-Inductive Flag & Recursor Naming Soundness (PR #16595)
-- =========================================================================

structure IndFlags320 where
  isImpredicative : Bool
  isK             : Bool
  hasProjections  : Bool
  hasEta          : Bool
  hasLargeElim    : Bool
  deriving DecidableEq

structure IndShape where
  isProp        : Bool
  numCtors      : Nat
  numIndices    : Nat
  numFields0    : Nat
  allFieldsProp : Bool
  isRec         : Bool
  numNested     : Nat
  blockSize     : Nat
  deriving DecidableEq

/-- Exact Lean PR #16595 per-inductive flag validator mirroring `lean_kernel/inductive.taut`. -/
def checkIndFlags320 (sh : IndShape) (fl : IndFlags320) : Bool :=
  let subsingletonProp := sh.isProp && (sh.numCtors == 0 || (sh.numCtors == 1 && sh.allFieldsProp))
  let impredOk := if fl.isImpredicative then sh.isProp else true
  let largeElimOk :=
    if fl.hasLargeElim then
      (!fl.isImpredicative) || subsingletonProp
    else
      sh.isProp
  let projOk :=
    if fl.hasProjections then
      sh.numCtors == 1 && sh.numIndices == 0 && (fl.hasLargeElim || !sh.isProp || sh.allFieldsProp)
    else
      true
  let etaOk :=
    if fl.hasEta then
      fl.hasProjections && !sh.isRec && sh.numNested == 0 && sh.blockSize == 1
    else
      true
  let kOk :=
    if fl.isK then
      sh.isProp && sh.numCtors == 1 && sh.numFields0 == 0 && fl.hasLargeElim
    else
      true
  impredOk && largeElimOk && projOk && etaOk && kOk

theorem thm_ind_flags_impredicative_large_elim_requires_subsingleton
    (sh : IndShape) (fl : IndFlags320)
    (hok : checkIndFlags320 sh fl = true)
    (himp : fl.isImpredicative = true)
    (hle : fl.hasLargeElim = true) :
    sh.isProp = true ∧ (sh.numCtors = 0 ∨ (sh.numCtors = 1 ∧ sh.allFieldsProp = true)) := by
  unfold checkIndFlags320 at hok
  simp [himp, hle] at hok
  rcases hok with ⟨⟨⟨⟨hprop, hsub⟩, _⟩, _⟩, _⟩
  exact ⟨hprop, hsub⟩

theorem thm_ind_flags_eta_implies_proj_nonrec
    (sh : IndShape) (fl : IndFlags320)
    (hok : checkIndFlags320 sh fl = true)
    (heta : fl.hasEta = true) :
    fl.hasProjections = true ∧ sh.numCtors = 1 ∧ sh.numIndices = 0 ∧
    sh.isRec = false ∧ sh.numNested = 0 ∧ sh.blockSize = 1 := by
  unfold checkIndFlags320 at hok
  simp only [heta, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok
  have hfp : fl.hasProjections = true := hok.1.2.1.1.1
  have hrec : sh.isRec = false := hok.1.2.1.1.2
  have hnest : sh.numNested = 0 := hok.1.2.1.2
  have hblk : sh.blockSize = 1 := hok.1.2.2
  have hproj := hok.1.1.2
  simp only [hfp, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hproj
  exact ⟨hfp, hproj.1.1, hproj.1.2, hrec, hnest, hblk⟩

theorem thm_ind_flags_k_implies_prop_zero_fields
    (sh : IndShape) (fl : IndFlags320)
    (hok : checkIndFlags320 sh fl = true)
    (hk : fl.isK = true) :
    sh.isProp = true ∧ sh.numCtors = 1 ∧ sh.numFields0 = 0 ∧ fl.hasLargeElim = true := by
  unfold checkIndFlags320 at hok
  simp only [hk, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hok
  exact ⟨hok.2.1.1.1, hok.2.1.1.2, hok.2.1.2, hok.2.2⟩

/-- Format 3.2.0 recursor rules arity gate (`hasLargeElim = false` requires `rules = []`). -/
def checkRecRulesCount320 (hasLargeElim : Bool) (numCtors numRules : Nat) : Bool :=
  if hasLargeElim then numRules == numCtors else numRules == 0

theorem thm_no_large_elim_rejects_nonempty_rules (numCtors numRules : Nat)
    (hne : numRules > 0) :
    checkRecRulesCount320 false numCtors numRules = false := by
  unfold checkRecRulesCount320
  simp
  omega

/-- Canonical recursor naming rule (`<ind>.rec` for primary, `<ind0>.rec_<k>` for mutual). -/
def canonicalRecName (ind0 indK : String) (k : Nat) : String :=
  if k == 0 then indK ++ ".rec" else ind0 ++ ".rec_" ++ toString k

def checkRecName (ind0 indK recName : String) (k : Nat) : Bool :=
  recName == canonicalRecName ind0 indK k

theorem thm_rec_name_rejects_misnamed (ind0 indK recName : String) (k : Nat)
    (hne : recName ≠ canonicalRecName ind0 indK k) :
    checkRecName ind0 indK recName k = false := by
  unfold checkRecName
  exact beq_false_of_ne hne

-- =========================================================================
-- 3. Quotient Provenance & Sort Level Soundness (PR #15023)
-- =========================================================================

inductive DeclKindTag where
  | dkAxiom | dkDef | dkThm | dkOpaque | dkInd | dkCtor | dkRec | dkQuot
  deriving DecidableEq

/-- Exact prerequisite kind gate mirroring `check_quot` in `lean_kernel/typecheck.taut`. -/
def checkQuotPrereq (quotKindIdx : Nat) (kQuot kEq kQuotMk : Option DeclKindTag) : Bool :=
  let okQuot := if quotKindIdx != 0 then kQuot == some .dkQuot else true
  let okEq := if quotKindIdx == 2 then kEq == some .dkInd else true
  let okMk := if quotKindIdx == 3 then kQuotMk == some .dkQuot else true
  okQuot && okEq && okMk

theorem thm_quot_rejects_forged_def_quot (kEq kQuotMk : Option DeclKindTag)
    (qidx : Nat) (hq : qidx ≠ 0) :
    checkQuotPrereq qidx (some .dkDef) kEq kQuotMk = false := by
  unfold checkQuotPrereq
  have hne : (qidx != 0) = true := bne_iff_ne.mpr hq
  simp [hne]

theorem thm_quot_320_sort_never_prop (u : Nat) : max 1 u ≥ 1 := by
  omega

-- =========================================================================
-- 4. Monotonic Append-Only Prelude Watermarks & O(1) Open-Nat Equations
-- =========================================================================

/-- Append-only environment modeled as a list of `(name, declVal)` pairs. -/
def lookupLim {α : Type} (env : List (String × α)) (lim : Nat) (nm : String) : Option α :=
  (env.take lim).lookup nm

theorem thm_env_append_lookup_monotone {α : Type}
    (env ext : List (String × α)) (lim0 lim : Nat) (nm : String) (v : α)
    (hle : lim0 ≤ lim)
    (hlim0 : lim0 ≤ env.length)
    (hfound : lookupLim env lim0 nm = some v) :
    lookupLim (env ++ ext) lim nm = some v := by
  unfold lookupLim at hfound ⊢
  have htake : (env ++ ext).take lim =
      env.take lim0 ++ ((env ++ ext).take lim).drop lim0 := by
    have hsplit : (env ++ ext).take lim =
        ((env ++ ext).take lim).take lim0 ++ ((env ++ ext).take lim).drop lim0 :=
      (List.take_append_drop lim0 _).symm
    have hpref : ((env ++ ext).take lim).take lim0 = env.take lim0 := by
      rw [List.take_take, Nat.min_eq_left hle, List.take_append_of_le_length hlim0]
    rw [hpref] at hsplit
    exact hsplit
  rw [htake]
  have hlu : ∀ (l1 l2 : List (String × α)) (k : String) (w : α),
      l1.lookup k = some w → (l1 ++ l2).lookup k = some w := by
    intro l1 l2 k w h
    induction l1 with
    | nil => simp [List.lookup] at h
    | cons hd tl ih =>
      rcases hd with ⟨k', v'⟩
      simp only [List.cons_append, List.lookup] at h ⊢
      cases hbeq : (k == k')
      · simp [hbeq] at h ⊢
        exact ih h
      · simp [hbeq] at h ⊢
        exact h
  exact hlu _ _ nm v hfound

/-- Verified O(1) 1-step open-literal equations used by `lean_kernel/whnf_nat.taut::eval_nat_op_k`. -/
theorem thm_open_nat_step_equations (a b : Nat) (hb : b > 0) :
    a + b = Nat.succ (a + (b - 1)) ∧
    a - b = Nat.pred (a - (b - 1)) ∧
    a * b = a * (b - 1) + a := by
  cases b with
  | zero => omega
  | succ k =>
    refine ⟨?_, ?_, ?_⟩
    · omega
    · simp only [Nat.pred_eq_sub_one]; omega
    · exact Nat.mul_succ a k

-- =========================================================================
-- 5. Universe Level Normalization & Complete `imax` Splitting Soundness
-- =========================================================================

inductive LvlExpr where
  | zero
  | succ (u : LvlExpr)
  | max (u v : LvlExpr)
  | imax (u v : LvlExpr)
  | param (p : Nat)
  deriving DecidableEq

/-- Standard Lean 4 universe level semantics (`imax a b = if b = 0 then 0 else max a b`). -/
def LvlExpr.eval (ρ : Nat → Nat) : LvlExpr → Nat
  | .zero => 0
  | .succ u => u.eval ρ + 1
  | .max u v => Max.max (u.eval ρ) (v.eval ρ)
  | .imax u v => if v.eval ρ = 0 then 0 else Max.max (u.eval ρ) (v.eval ρ)
  | .param p => ρ p

/-- Syntactic universe parameter substitution `p ↦ repl`. -/
def LvlExpr.substParam (u : LvlExpr) (p : Nat) (repl : LvlExpr) : LvlExpr :=
  match u with
  | .zero => .zero
  | .succ a => .succ (a.substParam p repl)
  | .max a b => .max (a.substParam p repl) (b.substParam p repl)
  | .imax a b => .imax (a.substParam p repl) (b.substParam p repl)
  | .param q => if q == p then repl else .param q

def setEnv (ρ : Nat → Nat) (p val : Nat) : Nat → Nat :=
  fun q => if q == p then val else ρ q

theorem thm_lvl_eval_substParam (u : LvlExpr) (p : Nat) (repl : LvlExpr) (ρ : Nat → Nat) :
    (u.substParam p repl).eval ρ = u.eval (setEnv ρ p (repl.eval ρ)) := by
  induction u with
  | zero => rfl
  | succ a ih => simp [LvlExpr.substParam, LvlExpr.eval, ih]
  | max a b iha ihb => simp [LvlExpr.substParam, LvlExpr.eval, iha, ihb]
  | imax a b iha ihb => simp [LvlExpr.substParam, LvlExpr.eval, iha, ihb]
  | param q =>
    unfold LvlExpr.substParam setEnv
    cases h : (q == p) <;> simp [LvlExpr.eval, h]

/-- `imax(1, b) = b` (`formal_base/level.taut::push_max_args`). -/
theorem thm_imax_one_left (ρ : Nat → Nat) (b : LvlExpr) :
    (LvlExpr.imax (.succ .zero) b).eval ρ = b.eval ρ := by
  simp only [LvlExpr.eval]
  split <;> omega

/-- `imax(a, imax(b, c)) = max(imax(a, c), imax(b, c))` (`formal_base/level.taut::push_max_args`). -/
theorem thm_imax_nested_right (ρ : Nat → Nat) (a b c : LvlExpr) :
    (LvlExpr.imax a (.imax b c)).eval ρ =
    (LvlExpr.max (.imax a c) (.imax b c)).eval ρ := by
  simp only [LvlExpr.eval]
  by_cases hc : c.eval ρ = 0
  · simp [hc]
  · have hpos : max (b.eval ρ) (c.eval ρ) ≠ 0 := by omega
    simp [hc, hpos]
    omega

/-- `imax(a, max(b, c)) = max(imax(a, b), imax(a, c))`. -/
theorem thm_imax_dist_max_right (ρ : Nat → Nat) (a b c : LvlExpr) :
    (LvlExpr.imax a (.max b c)).eval ρ =
    (LvlExpr.max (.imax a b) (.imax a c)).eval ρ := by
  simp only [LvlExpr.eval]
  by_cases hb : b.eval ρ = 0 <;> by_cases hc : c.eval ρ = 0
  · simp [hb, hc]
  · simp [hb, hc]
  · simp [hb, hc]
  · have hm : max (b.eval ρ) (c.eval ρ) ≠ 0 := by omega
    simp [hb, hc, hm]
    omega

/-- `imax(max(a, b), c) = max(imax(a, c), imax(b, c))`. -/
theorem thm_imax_dist_max_left (ρ : Nat → Nat) (a b c : LvlExpr) :
    (LvlExpr.imax (.max a b) c).eval ρ =
    (LvlExpr.max (.imax a c) (.imax b c)).eval ρ := by
  simp only [LvlExpr.eval]
  by_cases hc : c.eval ρ = 0
  · simp [hc]
  · simp [hc]
    omega

/-- Soundness & completeness of single-parameter `0 / succ p` `imax` case splitting
    (`formal_base/level.taut::is_geq_norm`, eliminating the `Trans.noConfusion` 1T cliff). -/
theorem thm_imax_case_split_sound_complete (l1 l2 : LvlExpr) (p : Nat) :
    (∀ ρ, l2.eval ρ ≤ l1.eval ρ) ↔
    (∀ ρ, (l2.substParam p .zero).eval ρ ≤ (l1.substParam p .zero).eval ρ) ∧
    (∀ ρ, (l2.substParam p (.succ (.param p))).eval ρ ≤
          (l1.substParam p (.succ (.param p))).eval ρ) := by
  constructor
  · intro hall
    constructor <;> intro ρ <;> rw [thm_lvl_eval_substParam, thm_lvl_eval_substParam]
    · exact hall _
    · exact hall _
  · rintro ⟨hz, hs⟩ ρ
    cases hval : ρ p with
    | zero =>
      have h0 := hz ρ
      rw [thm_lvl_eval_substParam, thm_lvl_eval_substParam] at h0
      have heq : setEnv ρ p (LvlExpr.zero.eval ρ) = ρ := by
        funext q
        unfold setEnv LvlExpr.eval
        cases hq : (q == p)
        · rfl
        · have : q = p := beq_iff_eq.mp hq
          subst this
          exact hval.symm
      rw [heq] at h0
      exact h0
    | succ k =>
      let ρ' := setEnv ρ p k
      have h1 := hs ρ'
      rw [thm_lvl_eval_substParam, thm_lvl_eval_substParam] at h1
      have heq : setEnv ρ' p ((LvlExpr.succ (.param p)).eval ρ') = ρ := by
        funext q
        show (if (q == p) = true then (if (p == p) = true then k else ρ p) + 1 else (if (q == p) = true then k else ρ q)) = ρ q
        cases hq : (q == p)
        · rfl
        · have : q = p := beq_iff_eq.mp hq
          subst this
          simp [hval]
      rw [heq] at h1
      exact h1

/-- Non-splitting syntactic `is_geq_fast` mirroring `formal_base/level.taut::is_geq_fast`. -/
def peelSuccLvl : LvlExpr → LvlExpr × Nat
  | .succ u => let (b, k) := peelSuccLvl u; (b, k + 1)
  | u => (u, 0)

theorem thm_peelSuccLvl_eval (u : LvlExpr) (ρ : Nat → Nat) :
    (peelSuccLvl u).1.eval ρ + (peelSuccLvl u).2 = u.eval ρ := by
  induction u with
  | zero => simp [peelSuccLvl, LvlExpr.eval]
  | succ a ih =>
    simp only [peelSuccLvl, LvlExpr.eval]
    omega
  | max a b _ _ => simp [peelSuccLvl, LvlExpr.eval]
  | imax a b _ _ => simp [peelSuccLvl, LvlExpr.eval]
  | param p => simp [peelSuccLvl, LvlExpr.eval]

def isGeqFast : Nat → LvlExpr → LvlExpr → Nat → Bool
  | 0, _, _, _ => false
  | d + 1, l1, l2, extraK2 =>
    if extraK2 == 0 && (l1 == l2 || l2 == .zero) then
      true
    else
      let (b2, k2_0) := peelSuccLvl l2
      let k2 := k2_0 + extraK2
      match b2 with
      | .max a2 c2 =>
        isGeqFast d l1 a2 k2 && isGeqFast d l1 c2 k2
      | .imax a2 c2 =>
        if isGeqFast d l1 a2 k2 && isGeqFast d l1 c2 k2 then true
        else
          match l1 with
          | .max a1 c1 => isGeqFast d a1 b2 k2 || isGeqFast d c1 b2 k2
          | _ =>
            let (b1, k1) := peelSuccLvl l1
            (b1 == b2 && k1 ≥ k2) || (b2 == .zero && k1 ≥ k2)
      | _ =>
        match l1 with
        | .max a1 c1 => isGeqFast d a1 b2 k2 || isGeqFast d c1 b2 k2
        | _ =>
          let (b1, k1) := peelSuccLvl l1
          (b1 == b2 && k1 ≥ k2) || (b2 == .zero && k1 ≥ k2)

private theorem peelSucc_leaf_sound (lhs rhs : LvlExpr) (off : Nat) (ρ : Nat → Nat)
    (hcond : (let (b1, k1) := peelSuccLvl lhs; (b1 == rhs && k1 ≥ off) || (rhs == .zero && k1 ≥ off)) = true) :
    rhs.eval ρ + off ≤ lhs.eval ρ := by
  have hpeel1 := thm_peelSuccLvl_eval lhs ρ
  cases hb1 : peelSuccLvl lhs with
  | mk b1 k1 =>
    rw [hb1] at hcond hpeel1
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    simp only at hpeel1
    cases hcond with
    | inl heq => rcases heq with ⟨hbEq, hge⟩; subst hbEq; omega
    | inr hz => rcases hz with ⟨hzEq, hge⟩; subst hzEq; simp [LvlExpr.eval] at *; omega

theorem thm_isGeqFast_sound (depth : Nat) (l1 l2 : LvlExpr) (k2 : Nat)
    (h : isGeqFast depth l1 l2 k2 = true) :
    ∀ ρ, l2.eval ρ + k2 ≤ l1.eval ρ := by
  induction depth generalizing l1 l2 k2 with
  | zero => simp [isGeqFast] at h
  | succ d ih =>
    intro ρ
    unfold isGeqFast at h
    split at h
    · rename_i hfast
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hfast
      rcases hfast with ⟨hk0, hEq | hZ⟩
      · subst hk0; subst hEq; omega
      · subst hk0; subst hZ; simp [LvlExpr.eval]
    · have hpeel2 := thm_peelSuccLvl_eval l2 ρ
      cases hb2 : peelSuccLvl l2 with
      | mk b2 k2_0 =>
        rw [hb2] at h hpeel2
        simp only at h hpeel2
        have hleaf : ∀ (lhs : LvlExpr) (rhs : LvlExpr) (off : Nat),
            (match lhs with
             | .max a1 c1 => isGeqFast d a1 rhs off || isGeqFast d c1 rhs off
             | _ =>
               let (b1, k1) := peelSuccLvl lhs
               (b1 == rhs && k1 ≥ off) || (rhs == .zero && k1 ≥ off)) = true →
            rhs.eval ρ + off ≤ lhs.eval ρ := by
          intro lhs rhs off hcond
          cases lhs with
          | max a1 c1 =>
            simp only [Bool.or_eq_true] at hcond
            simp only [LvlExpr.eval]
            cases hcond with
            | inl ha => have := ih a1 rhs off ha ρ; omega
            | inr hc => have := ih c1 rhs off hc ρ; omega
          | _ => exact peelSucc_leaf_sound _ rhs off ρ hcond
        cases b2 with
        | max a2 c2 =>
          simp only [Bool.and_eq_true] at h
          have ha := ih l1 a2 (k2_0 + k2) h.1 ρ
          have hc := ih l1 c2 (k2_0 + k2) h.2 ρ
          simp only [LvlExpr.eval] at hpeel2
          omega
        | imax a2 c2 =>
          by_cases him : (isGeqFast d l1 a2 (k2_0 + k2) && isGeqFast d l1 c2 (k2_0 + k2)) = true
          · simp only [Bool.and_eq_true] at him
            have ha := ih l1 a2 (k2_0 + k2) him.1 ρ
            have hc := ih l1 c2 (k2_0 + k2) him.2 ρ
            simp only [LvlExpr.eval] at hpeel2
            by_cases hcz : c2.eval ρ = 0
            · simp [hcz] at hpeel2; omega
            · simp [hcz] at hpeel2; omega
          · simp only [him] at h
            have := hleaf l1 (.imax a2 c2) (k2_0 + k2) h
            omega
        | zero =>
          have := hleaf l1 .zero (k2_0 + k2) h; omega
        | succ u =>
          have := hleaf l1 (.succ u) (k2_0 + k2) h; omega
        | param p =>
          have := hleaf l1 (.param p) (k2_0 + k2) h; omega

-- =========================================================================
-- 6. Kernel Arena / Mathlib Perf Optimization Soundness Invariants
--    (`lean_kernel/kcache.taut`, `lean_kernel/expr.taut`,
--     `lean_kernel/typecheck_iter.taut`, `lean_kernel/env.taut`)
-- =========================================================================

/-- Exact 31-bit non-negative pair packing used by `FastPairCache` (`(a <<< 32) ||| b`). -/
def packPairU31 (a b : Nat) : Nat :=
  a * 2^32 + b

theorem thm_fast_pair_key_injective (a1 b1 a2 b2 : Nat)
    (hb1 : b1 < 2^31) (hb2 : b2 < 2^31)
    (heq : packPairU31 a1 b1 = packPairU31 a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  unfold packPairU31 at heq
  omega

/-- Packed 63-bit hash-consing slot word used by `ExprArena.alloc_packed`:
    `((gen & 19b) << 44) | ((tag16) << 28) | (id & 28b)`. -/
def packHcEntry (gen tag16 id28 : Nat) : Nat :=
  (gen * 2^16 + tag16) * 2^28 + id28

def hcEntryHi (entry : Nat) : Nat := entry / 2^28
def hcEntryGen (entry : Nat) : Nat := entry / 2^44
def hcEntryId (entry : Nat) : Nat := entry % 2^28

theorem thm_hc_entry_fingerprint_sound (g1 t1 id1 g2 t2 id2 : Nat)
    (ht1 : t1 < 2^16) (ht2 : t2 < 2^16)
    (hid1 : id1 < 2^28) (hid2 : id2 < 2^28) :
    (hcEntryHi (packHcEntry g1 t1 id1) = hcEntryHi (packHcEntry g2 t2 id2) → g1 = g2 ∧ t1 = t2) ∧
    (hcEntryGen (packHcEntry g1 t1 id1) = g1) ∧
    (hcEntryId (packHcEntry g1 t1 id1) = id1) := by
  unfold packHcEntry hcEntryHi hcEntryGen hcEntryId
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-- Abstract state of the monotonic `FVarId` allocator and active open-binder stack
    (`LocalCtx` + `subst` in `lean_kernel/typecheck_iter.taut`). -/
structure FVarStackState where
  nextId : Nat
  active : List Nat
  history : Nat → Option (List Nat)

/-- Soundness invariant: every allocated `FVarId < nextId`, every unallocated `id ≥ nextId`
    has empty history, and every active stack prefix is permanently anchored by its top `FVarId`. -/
def FVarStackInv (st : FVarStackState) : Prop :=
  (∀ x, x ∈ st.active → x < st.nextId) ∧
  (∀ id, id ≥ st.nextId → st.history id = none) ∧
  (∀ top tail, st.active = top :: tail → st.history top = some (top :: tail))

def FVarStackState.init : FVarStackState :=
  { nextId := 0, active := [], history := fun _ => none }

def FVarStackState.pushBinder (st : FVarStackState) : FVarStackState :=
  let fv := st.nextId
  let newActive := fv :: st.active
  { nextId := fv + 1
    active := newActive
    history := fun k => if k = fv then some newActive else st.history k }

def FVarStackState.popBinder (st : FVarStackState) : FVarStackState :=
  match st.active with
  | [] => st
  | _ :: tail => { st with active := tail }

theorem thm_fvar_stack_init_inv : FVarStackInv FVarStackState.init := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx; cases hx
  · intro _ _; rfl
  · intro _ _ h; cases h

theorem thm_fvar_stack_push_inv (st : FVarStackState) (h : FVarStackInv st) :
    FVarStackInv st.pushBinder ∧
    (∀ k v, st.history k = some v → st.pushBinder.history k = some v) := by
  rcases h with ⟨hact, hnone, hhist⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [FVarStackState.pushBinder, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · simp [FVarStackState.pushBinder]
    · have := hact x hmem; simp [FVarStackState.pushBinder]; omega
  · intro id hid
    simp only [FVarStackState.pushBinder] at hid ⊢
    have hne : id ≠ st.nextId := by omega
    simp [hne, hnone id (by omega)]
  · intro top tail heq
    simp only [FVarStackState.pushBinder] at heq ⊢
    injection heq with h1 h2
    subst h1; subst h2
    simp
  · intro k v hkv
    simp only [FVarStackState.pushBinder]
    by_cases hkeq : k = st.nextId
    · subst hkeq
      have hcontra := hnone st.nextId (Nat.le_refl _)
      rw [hcontra] at hkv
      cases hkv
    · simp [hkeq, hkv]

/-- Unique Monotonic `FVarId` Stack Top Theorem: if two states along any push/pop trace share
    the same top `FVarId`, their ENTIRE active `subst` stacks are identical (`zero cache poisoning`
    for `open_check_cache`, `open_infer_cache`, and `open_inst_cache`). -/
theorem thm_fvar_stack_top_injective
    (s1 s2 : FVarStackState)
    (hinv1 : FVarStackInv s1) (hinv2 : FVarStackInv s2)
    (hmono : ∀ k v, s1.history k = some v → s2.history k = some v)
    (top : Nat) (tail1 tail2 : List Nat)
    (h1 : s1.active = top :: tail1) (h2 : s2.active = top :: tail2) :
    s1.active = s2.active := by
  have hrec1 : s1.history top = some (top :: tail1) := hinv1.2.2 top tail1 h1
  have hrec2a : s2.history top = some (top :: tail1) := hmono top (top :: tail1) hrec1
  have hrec2b : s2.history top = some (top :: tail2) := hinv2.2.2 top tail2 h2
  rw [hrec2a] at hrec2b
  injection hrec2b with heq
  rw [h1, h2, heq]

/-- Minimal De Bruijn expression fragment proving `lbr(e) ≤ subst.len` guarantees closed
    materialization (`lbr(instRev e 0 subst) = 0`) in `infer_type_env_iter_k`. -/
inductive DbExpr where
  | bvar (idx : Nat)
  | fvar (id : Nat)
  | app (f a : DbExpr)
  | lam (ty body : DbExpr)

def DbExpr.lbr : DbExpr → Nat
  | .bvar i => i + 1
  | .fvar _ => 0
  | .app f a => max f.lbr a.lbr
  | .lam ty body => max ty.lbr (body.lbr - 1)

def DbExpr.instRev (e : DbExpr) (offset : Nat) (subst : List DbExpr) : DbExpr :=
  match e with
  | .bvar idx =>
    if idx < offset then
      .bvar idx
    else
      let rel := idx - offset
      if h : rel < subst.length then
        subst[subst.length - 1 - rel]'(by omega)
      else
        .bvar (idx - subst.length)
  | .fvar id => .fvar id
  | .app f a => .app (f.instRev offset subst) (a.instRev offset subst)
  | .lam ty body => .lam (ty.instRev offset subst) (body.instRev (offset + 1) subst)

theorem thm_instRev_lbr_bound (e : DbExpr) (offset : Nat) (subst : List DbExpr)
    (hclosed : ∀ v ∈ subst, v.lbr = 0)
    (hlbr : e.lbr ≤ offset + subst.length) :
    (e.instRev offset subst).lbr ≤ offset := by
  induction e generalizing offset with
  | fvar id =>
    simp [DbExpr.instRev, DbExpr.lbr]
  | bvar idx =>
    simp only [DbExpr.lbr] at hlbr
    unfold DbExpr.instRev
    split
    · rename_i hlt
      simp only [DbExpr.lbr]
      omega
    · rename_i hge
      have hrel : idx - offset < subst.length := by omega
      simp only [hrel, ↓reduceDIte]
      have hmem : subst[subst.length - 1 - (idx - offset)]'(by omega) ∈ subst :=
        List.getElem_mem _
      rw [hclosed _ hmem]
      omega
  | app f a ihf iha =>
    simp only [DbExpr.lbr, Nat.max_le] at hlbr
    simp only [DbExpr.instRev, DbExpr.lbr, Nat.max_le]
    exact ⟨ihf offset hlbr.1, iha offset hlbr.2⟩
  | lam ty body iht ihb =>
    simp only [DbExpr.lbr, Nat.max_le] at hlbr
    simp only [DbExpr.instRev, DbExpr.lbr, Nat.max_le]
    refine ⟨iht offset hlbr.1, ?_⟩
    have hb := ihb (offset + 1) (by omega)
    omega

theorem thm_materialize_closed_sound (e : DbExpr) (subst : List DbExpr)
    (hclosed : ∀ v ∈ subst, v.lbr = 0)
    (hlbr : e.lbr ≤ subst.length) :
    (e.instRev 0 subst).lbr = 0 := by
  have h := thm_instRev_lbr_bound e 0 subst hclosed (by omega)
  omega

/-- Transitive argument-discard soundness (`compute_def_discards_arity`): if `f` ignores all `m`
    arguments and `g` forwards `m` computed subexpressions of its `k` arguments to `f`, then
    `g` is constant in all `k` arguments. -/
theorem thm_discard_chain_transitive_sound {α β : Type}
    (m k : Nat)
    (f : List α → β)
    (argMap : List α → List α)
    (hf : ∀ xs ys, xs.length = m → ys.length = m → f xs = f ys)
    (hmap : ∀ xs, xs.length = k → (argMap xs).length = m) :
    ∀ xs ys, xs.length = k → ys.length = k → f (argMap xs) = f (argMap ys) := by
  intro xs ys hxs hys
  exact hf (argMap xs) (argMap ys) (hmap xs hxs) (hmap ys hys)

end ArenaKernelSoundness

-- Axiom audit (strictly standard Lean axioms only, 0 sorry):
#print axioms ArenaKernelSoundness.thm_utf8_rejects_invalid_0xff
#print axioms ArenaKernelSoundness.thm_utf8_rejects_surrogate_d800
#print axioms ArenaKernelSoundness.thm_utf8_rejects_overlong_2byte
#print axioms ArenaKernelSoundness.thm_utf8_rejects_all_surrogates
#print axioms ArenaKernelSoundness.thm_lower_hex_rejects_uppercase
#print axioms ArenaKernelSoundness.thm_lower_hex_rejects_odd_length
#print axioms ArenaKernelSoundness.thm_lower_hex_all_bytes_lt_256
#print axioms ArenaKernelSoundness.thm_ind_flags_impredicative_large_elim_requires_subsingleton
#print axioms ArenaKernelSoundness.thm_ind_flags_eta_implies_proj_nonrec
#print axioms ArenaKernelSoundness.thm_ind_flags_k_implies_prop_zero_fields
#print axioms ArenaKernelSoundness.thm_no_large_elim_rejects_nonempty_rules
#print axioms ArenaKernelSoundness.thm_rec_name_rejects_misnamed
#print axioms ArenaKernelSoundness.thm_quot_rejects_forged_def_quot
#print axioms ArenaKernelSoundness.thm_quot_320_sort_never_prop
#print axioms ArenaKernelSoundness.thm_env_append_lookup_monotone
#print axioms ArenaKernelSoundness.thm_open_nat_step_equations
#print axioms ArenaKernelSoundness.thm_imax_one_left
#print axioms ArenaKernelSoundness.thm_imax_nested_right
#print axioms ArenaKernelSoundness.thm_imax_dist_max_right
#print axioms ArenaKernelSoundness.thm_imax_dist_max_left
#print axioms ArenaKernelSoundness.thm_imax_case_split_sound_complete
#print axioms ArenaKernelSoundness.thm_isGeqFast_sound
#print axioms ArenaKernelSoundness.thm_fast_pair_key_injective
#print axioms ArenaKernelSoundness.thm_hc_entry_fingerprint_sound
#print axioms ArenaKernelSoundness.thm_fvar_stack_init_inv
#print axioms ArenaKernelSoundness.thm_fvar_stack_push_inv
#print axioms ArenaKernelSoundness.thm_fvar_stack_top_injective
#print axioms ArenaKernelSoundness.thm_instRev_lbr_bound
#print axioms ArenaKernelSoundness.thm_materialize_closed_sound
#print axioms ArenaKernelSoundness.thm_discard_chain_transitive_sound
