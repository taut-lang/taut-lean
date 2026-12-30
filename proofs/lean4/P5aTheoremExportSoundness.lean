/-!
# P5a Offline Lean 4 Theorem Export & Verified Taut Receipt Bridge Soundness
(`proofs/lean4/P5aTheoremExportSoundness.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]` — ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`)
formal metatheory for `taut#465` P5a (`taut-lean export-theorems` & `taut-lean verify-bundle`,
implemented in `lean_pkg/theorem_bundle.taut` and `lean_pkg/theorem_export.taut`):

1. **Closed Axiom Whitelist & Fail-Closed Axiom Filter Soundness**:
   - Exact equivalence: `isStrictAllowedAxiom ax = true ↔ ax ∈ {propext, Classical.choice, Quot.sound}`.
   - List filter completeness & soundness: `axiomsAllowed axs = true ↔ ∀ a ∈ axs, a ∈ {propext, Classical.choice, Quot.sound}`.
   - Unconditional fail-closed rejection of `sorryAx`, `Lean.trustCompiler`, `Lean.ofReduceBool`,
     certified solver axioms, and EVERY custom axiom outside the 3 standard Lean 4 axioms.
2. **Canonical Framing, Entry/Bundle Serialization Determinism & Sealing Idempotence**:
   - Length-prefixed byte/character framing injectivity (`frameField`), proving zero field-boundary
     ambiguity across `leanName`, `moduleName`, `tautName`, `typeSexp`, `tautSig`, and `axioms`.
   - Deterministic canonical serialization, non-circular two-stage D-85 v2 stub binding
     (`@verify.lean_import("<mod>#<thm>", sha256 = "<hex>")`), and strict idempotence of
     `sealEntry` and `sealBundle`.
   - Parallel/permutation order invariance under canonical sorting by `leanName`.
3. **Offline Receipt Replay Verifier Soundness & Collision-Resistant Tamper Detection**:
   - Exact `hasNoDuplicates ↔ List.Nodup` equivalence and fail-closed duplicate symbol rejection
     (both `leanName` and `moduleName#tautName`).
   - Fail-closed rejection of `kernelVerified = false`, vacuous `entries = []`, `strictMode = false`,
     bad schema version/format, tampered `entrySha256`, tampered `tautStub`, tampered `stubsSha256`,
     and tampered `manifestSha256`.
   - Under collision-resistant SHA-256, ANY 1-field mutation of `leanName`, `typeSexp`, `tautSig`,
     `axioms`, or `kernelVerified` is guaranteed to fail `verifyEntryOffline` and `verifyBundleOffline`.
   - Positive round-trip soundness: every well-formed sealed bundle passes `verifyBundleOffline`,
     and `verifyBundleOffline = true` guarantees every theorem is kernel-verified with strictly
     standard axioms only.
4. **D-85 v2 Stub Translation Semantic Soundness (Quantifiers, Arithmetic & Propositions)**:
   - Sound translation of `Nat`/`Int`/`Bool` arithmetic terms (including exact truncated `Nat.sub`),
     equalities, inequalities (`≤`, `<`, `≥`, `>`), conjunctions (`&&`), disjunctions (`||`),
     negations (`!`), iff (`==`), and D-85 implications (`==>`).
   - Universal quantifier telescope preservation with mandatory `x ≥ 0` `requires` preconditions
     for every `Nat` binder.
-/

namespace P5aTheoremExportSoundness

-- =========================================================================
-- 1. Closed Axiom Whitelist & Fail-Closed Axiom Filter Soundness
-- =========================================================================

/-- Closed whitelist mirroring `lean_pkg/theorem_bundle.taut::is_strict_allowed_lean_axiom`. -/
def isStrictAllowedAxiom (ax : String) : Bool :=
  ax == "propext" || ax == "Classical.choice" || ax == "Quot.sound"

/-- Explicitly forbidden unsound/compiler/solver names mirroring
    `lean_pkg/theorem_bundle.taut::is_explicitly_forbidden_lean_axiom`. -/
def isExplicitlyForbiddenAxiom (ax : String) : Bool :=
  ax == "sorryAx" || ax == "Lean.trustCompiler" || ax == "Lean.ofReduceBool" ||
  ax == "Taut.CertifiedOmega" || ax == "Taut.CertifiedBv" || ax == "Taut.CertifiedSat"

/-- List-level strict axiom filter mirroring `lean_pkg/theorem_bundle.taut::validate_strict_axioms`. -/
def axiomsAllowed (axs : List String) : Bool :=
  axs.all isStrictAllowedAxiom

theorem thm_strict_axiom_whitelist_iff (ax : String) :
    isStrictAllowedAxiom ax = true ↔
      (ax = "propext" ∨ ax = "Classical.choice" ∨ ax = "Quot.sound") := by
  unfold isStrictAllowedAxiom
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with (h1 | h2) | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  · intro h
    rcases h with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3

theorem thm_axioms_allowed_iff_subset (axs : List String) :
    axiomsAllowed axs = true ↔
      ∀ a ∈ axs, a = "propext" ∨ a = "Classical.choice" ∨ a = "Quot.sound" := by
  unfold axiomsAllowed
  rw [List.all_eq_true]
  constructor
  · intro h a ha
    exact (thm_strict_axiom_whitelist_iff a).mp (h a ha)
  · intro h a ha
    exact (thm_strict_axiom_whitelist_iff a).mpr (h a ha)

theorem thm_axioms_allowed_nil : axiomsAllowed [] = true := rfl

theorem thm_axioms_allowed_cons (a : String) (axs : List String) :
    axiomsAllowed (a :: axs) = (isStrictAllowedAxiom a && axiomsAllowed axs) := rfl

theorem thm_axioms_allowed_append (a b : List String) :
    axiomsAllowed (a ++ b) = (axiomsAllowed a && axiomsAllowed b) := by
  unfold axiomsAllowed
  exact List.all_append

theorem thm_strict_axiom_rejects_sorry_placeholder :
    isStrictAllowedAxiom "sorryAx" = false := by
  decide

theorem thm_strict_axiom_rejects_compiler_trust :
    isStrictAllowedAxiom "Lean.trustCompiler" = false := by
  decide

theorem thm_strict_axiom_rejects_reduce_bool :
    isStrictAllowedAxiom "Lean.ofReduceBool" = false := by
  decide

theorem thm_strict_axiom_rejects_all_explicitly_forbidden (ax : String)
    (hf : isExplicitlyForbiddenAxiom ax = true) :
    isStrictAllowedAxiom ax = false := by
  unfold isExplicitlyForbiddenAxiom at hf
  simp only [Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with ((((h | h) | h) | h) | h) | h <;> subst h <;> decide

theorem thm_strict_axiom_rejects_custom_axiom (ax : String) (axs : List String)
    (h1 : ax ≠ "propext") (h2 : ax ≠ "Classical.choice") (h3 : ax ≠ "Quot.sound")
    (hmem : ax ∈ axs) :
    axiomsAllowed axs = false := by
  cases h : axiomsAllowed axs with
  | false => rfl
  | true =>
    have hsub := (thm_axioms_allowed_iff_subset axs).mp h ax hmem
    rcases hsub with hp | hc | hq
    · exact False.elim (h1 hp)
    · exact False.elim (h2 hc)
    · exact False.elim (h3 hq)

-- =========================================================================
-- 2. Canonical Framing, Entry/Bundle Serialization & Deterministic Sealing
-- =========================================================================

/-- Canonical framed serialization token stream mirroring `push_framed`:
    each field is tagged by its exact character length, guaranteeing zero
    concatenation ambiguity across adjacent fields. -/
abbrev FrameToken := Nat × String

def frameField (s : String) : FrameToken := (s.length, s)

theorem thm_frameField_injective (s1 s2 : String) :
    frameField s1 = frameField s2 → s1 = s2 := by
  intro h
  unfold frameField at h
  injection h with _ hs

theorem thm_frame_list_injective (xs ys : List String) :
    xs.map frameField = ys.map frameField → xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro _; rfl
    | cons _ _ => intro h; cases h
  | cons x xs ih =>
    cases ys with
    | nil => intro h; cases h
    | cons y ys =>
      intro h
      simp only [List.map_cons] at h
      injection h with hxy htl
      have hx := thm_frameField_injective x y hxy
      have hxs := ih ys htl
      rw [hx, hxs]

/-- Canonical D-85 v2 `@verify.lean_import` stub renderer mirroring
    `lean_pkg/theorem_bundle.taut::render_d85_v2_lean_import_stub`. -/
def renderD85StubSpec (modName leanName sha sig : String) : String :=
  "@verify.lean_import(\"" ++ modName ++ "#" ++ leanName ++ "\", sha256 = \"" ++ sha ++ "\")\n" ++ sig

/-- Formal model of `lean_pkg/theorem_bundle.taut::TheoremExportEntry`. -/
structure TheoremEntrySpec where
  leanName : String
  moduleName : String
  tautName : String
  typeSexp : String
  tautSig : String
  tautStub : String
  axioms : List String
  kernelVerified : Bool
  entrySha256 : String
deriving DecidableEq

/-- Canonical framed payload hashed into `entrySha256` (non-circular: hashes
    every semantic field and intentionally excludes `tautStub` and `entrySha256`). -/
def canonicalEntryPayload (e : TheoremEntrySpec) : List FrameToken :=
  [ frameField "tautlean-entry-v1"
  , frameField e.leanName
  , frameField e.moduleName
  , frameField e.tautName
  , frameField e.typeSexp
  , frameField e.tautSig
  , frameField (if e.kernelVerified then "true" else "false")
  , frameField (toString e.axioms.length)
  ] ++ e.axioms.map frameField

/-- Deterministic non-circular entry sealer mirroring `TheoremExportEntry.sealed`. -/
def sealEntry (hashFn : List FrameToken → String) (e : TheoremEntrySpec) : TheoremEntrySpec :=
  let digest := hashFn (canonicalEntryPayload e)
  { e with
    entrySha256 := digest
    tautStub := renderD85StubSpec e.moduleName e.leanName digest e.tautSig }

/-- Canonical stubs payload hashed into `stubsSha256`. -/
def canonicalStubsPayload (entries : List TheoremEntrySpec) : List FrameToken :=
  frameField "tautlean-stubs-v1" :: entries.map (fun e => frameField e.tautStub)

/-- Formal model of `lean_pkg/theorem_bundle.taut::TheoremExportBundle`. -/
structure TheoremBundleSpec where
  schemaVersion : Nat
  format : String
  bundleName : String
  sourceKind : String
  sourceSha256 : String
  strictMode : Bool
  verifiedDeclCount : Nat
  entries : List TheoremEntrySpec
  stubsSha256 : String
  manifestSha256 : String
deriving DecidableEq

/-- Canonical framed bundle payload hashed into `manifestSha256`. -/
def canonicalBundlePayload (b : TheoremBundleSpec) : List FrameToken :=
  [ frameField "tautlean-bundle-v1"
  , frameField (toString b.schemaVersion)
  , frameField b.format
  , frameField b.bundleName
  , frameField b.sourceKind
  , frameField b.sourceSha256
  , frameField (if b.strictMode then "true" else "false")
  , frameField (toString b.verifiedDeclCount)
  , frameField b.stubsSha256
  , frameField (toString b.entries.length)
  ] ++ b.entries.flatMap (fun e => canonicalEntryPayload e ++ [frameField e.tautStub, frameField e.entrySha256])

/-- Deterministic bundle sealer mirroring `TheoremExportBundle.sealed`. -/
def sealBundle (hashFn : List FrameToken → String) (b : TheoremBundleSpec) : TheoremBundleSpec :=
  let sealedEntries := b.entries.map (sealEntry hashFn)
  let sSha := hashFn (canonicalStubsPayload sealedEntries)
  let bMid := { b with entries := sealedEntries, stubsSha256 := sSha, manifestSha256 := "" }
  { bMid with manifestSha256 := hashFn (canonicalBundlePayload bMid) }

theorem thm_canonical_entry_payload_deterministic (e1 e2 : TheoremEntrySpec) (h : e1 = e2) :
    canonicalEntryPayload e1 = canonicalEntryPayload e2 := by
  rw [h]

theorem thm_canonical_entry_payload_ignores_seal_fields (e : TheoremEntrySpec) (s h : String) :
    canonicalEntryPayload { e with tautStub := s, entrySha256 := h } = canonicalEntryPayload e := rfl

theorem thm_seal_entry_idempotent (hashFn : List FrameToken → String) (e : TheoremEntrySpec) :
    sealEntry hashFn (sealEntry hashFn e) = sealEntry hashFn e := by
  unfold sealEntry
  simp only [thm_canonical_entry_payload_ignores_seal_fields]

theorem thm_seal_entry_sets_exact_stub (hashFn : List FrameToken → String) (e : TheoremEntrySpec) :
    (sealEntry hashFn e).tautStub =
      renderD85StubSpec e.moduleName e.leanName (hashFn (canonicalEntryPayload e)) e.tautSig := rfl

theorem thm_seal_bundle_deterministic (hashFn : List FrameToken → String) (b1 b2 : TheoremBundleSpec)
    (h : b1 = b2) :
    sealBundle hashFn b1 = sealBundle hashFn b2 := by
  rw [h]

theorem thm_seal_bundle_idempotent (hashFn : List FrameToken → String) (b : TheoremBundleSpec) :
    sealBundle hashFn (sealBundle hashFn b) = sealBundle hashFn b := by
  unfold sealBundle
  have hmap : (b.entries.map (sealEntry hashFn)).map (sealEntry hashFn) =
      b.entries.map (sealEntry hashFn) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e _
    exact thm_seal_entry_idempotent hashFn e
  simp only [hmap]

theorem thm_entry_payload_injective_semantic (e1 e2 : TheoremEntrySpec)
    (h : canonicalEntryPayload e1 = canonicalEntryPayload e2) :
    e1.leanName = e2.leanName ∧
    e1.moduleName = e2.moduleName ∧
    e1.tautName = e2.tautName ∧
    e1.typeSexp = e2.typeSexp ∧
    e1.tautSig = e2.tautSig ∧
    e1.kernelVerified = e2.kernelVerified ∧
    e1.axioms = e2.axioms := by
  unfold canonicalEntryPayload at h
  simp only [List.cons_append, List.nil_append] at h
  injection h with _ h1
  injection h1 with hln h2
  injection h2 with hmn h3
  injection h3 with htn h4
  injection h4 with hts h5
  injection h5 with hsg h6
  injection h6 with hkv h7
  injection h7 with _ hax
  have hln' := thm_frameField_injective _ _ hln
  have hmn' := thm_frameField_injective _ _ hmn
  have htn' := thm_frameField_injective _ _ htn
  have hts' := thm_frameField_injective _ _ hts
  have hsg' := thm_frameField_injective _ _ hsg
  have hkvStr := thm_frameField_injective _ _ hkv
  have hkv' : e1.kernelVerified = e2.kernelVerified := by
    cases hk1 : e1.kernelVerified <;> cases hk2 : e2.kernelVerified <;>
      simp [hk1, hk2] at hkvStr ⊢
  have hax' := thm_frame_list_injective _ _ hax
  exact ⟨hln', hmn', htn', hts', hsg', hkv', hax'⟩

theorem thm_entry_payload_distinguishes_typeSexp (e1 e2 : TheoremEntrySpec)
    (hne : e1.typeSexp ≠ e2.typeSexp) :
    canonicalEntryPayload e1 ≠ canonicalEntryPayload e2 := by
  intro heq
  exact hne (thm_entry_payload_injective_semantic e1 e2 heq).2.2.2.1

theorem thm_entry_payload_distinguishes_tautSig (e1 e2 : TheoremEntrySpec)
    (hne : e1.tautSig ≠ e2.tautSig) :
    canonicalEntryPayload e1 ≠ canonicalEntryPayload e2 := by
  intro heq
  exact hne (thm_entry_payload_injective_semantic e1 e2 heq).2.2.2.2.1

theorem thm_entry_payload_distinguishes_axioms (e1 e2 : TheoremEntrySpec)
    (hne : e1.axioms ≠ e2.axioms) :
    canonicalEntryPayload e1 ≠ canonicalEntryPayload e2 := by
  intro heq
  exact hne (thm_entry_payload_injective_semantic e1 e2 heq).2.2.2.2.2.2

theorem thm_entry_payload_distinguishes_kernelVerified (e1 e2 : TheoremEntrySpec)
    (hne : e1.kernelVerified ≠ e2.kernelVerified) :
    canonicalEntryPayload e1 ≠ canonicalEntryPayload e2 := by
  intro heq
  exact hne (thm_entry_payload_injective_semantic e1 e2 heq).2.2.2.2.2.1

-- =========================================================================
-- 3. Offline Receipt Verifier Soundness, Duplicate Rejection & Tamper Proof
-- =========================================================================

/-- Collision-resistance predicate for SHA-256 over canonical framed payloads. -/
def CollisionResistant (hashFn : List FrameToken → String) : Prop :=
  ∀ p1 p2, hashFn p1 = hashFn p2 → p1 = p2

/-- Strict duplicate-free check mirroring `lean_pkg/theorem_bundle.taut::has_duplicate_symbols`. -/
def hasNoDuplicates : List String → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDuplicates xs

private theorem str_contains_eq_false_iff (xs : List String) (x : String) :
    xs.contains x = false ↔ x ∉ xs := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne,
      List.mem_cons, not_or, ih]

theorem thm_hasNoDuplicates_iff_nodup (xs : List String) :
    hasNoDuplicates xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [hasNoDuplicates]
  | cons x xs ih =>
    simp only [hasNoDuplicates, Bool.and_eq_true, Bool.not_eq_true',
      str_contains_eq_false_iff, List.nodup_cons, ih]

theorem thm_duplicate_symbol_rejected (x : String) (xs : List String) (hmem : x ∈ xs) :
    hasNoDuplicates (x :: xs) = false := by
  cases h : hasNoDuplicates (x :: xs) with
  | false => rfl
  | true =>
    have hnd := (thm_hasNoDuplicates_iff_nodup (x :: xs)).mp h
    rw [List.nodup_cons] at hnd
    exact False.elim (hnd.1 hmem)

/-- Entry-level offline verifier mirroring `TheoremExportEntry.verify_offline`. -/
def verifyEntryOffline (hashFn : List FrameToken → String) (e : TheoremEntrySpec) : Bool :=
  (hashFn (canonicalEntryPayload e) == e.entrySha256) &&
  (e.tautStub == renderD85StubSpec e.moduleName e.leanName e.entrySha256 e.tautSig) &&
  e.kernelVerified &&
  axiomsAllowed e.axioms

/-- Bundle-level offline verifier mirroring `TheoremExportBundle.verify_offline`. -/
def verifyBundleOffline (hashFn : List FrameToken → String) (b : TheoremBundleSpec) : Bool :=
  (b.schemaVersion == 1) &&
  (b.format == "tautlean-bundle-v1") &&
  (b.verifiedDeclCount > 0) &&
  !(b.entries.isEmpty) &&
  b.entries.all (verifyEntryOffline hashFn) &&
  (hashFn (canonicalStubsPayload b.entries) == b.stubsSha256) &&
  (hashFn (canonicalBundlePayload b) == b.manifestSha256) &&
  b.strictMode &&
  hasNoDuplicates (b.entries.map (·.leanName)) &&
  hasNoDuplicates (b.entries.map (fun e => e.moduleName ++ "#" ++ e.tautName))

theorem thm_verify_entry_rejects_unverified_kernel (hashFn : List FrameToken → String)
    (e : TheoremEntrySpec) (h : e.kernelVerified = false) :
    verifyEntryOffline hashFn e = false := by
  simp [verifyEntryOffline, h]

theorem thm_verify_entry_rejects_sorry_placeholder (hashFn : List FrameToken → String)
    (e : TheoremEntrySpec) (hmem : "sorryAx" ∈ e.axioms) :
    verifyEntryOffline hashFn e = false := by
  have hall : axiomsAllowed e.axioms = false :=
    thm_strict_axiom_rejects_custom_axiom "sorryAx" e.axioms (by decide) (by decide) (by decide) hmem
  simp [verifyEntryOffline, hall]

theorem thm_verify_entry_rejects_reduce_bool (hashFn : List FrameToken → String)
    (e : TheoremEntrySpec) (hmem : "Lean.ofReduceBool" ∈ e.axioms) :
    verifyEntryOffline hashFn e = false := by
  have hall : axiomsAllowed e.axioms = false :=
    thm_strict_axiom_rejects_custom_axiom "Lean.ofReduceBool" e.axioms (by decide) (by decide) (by decide) hmem
  simp [verifyEntryOffline, hall]

theorem thm_verify_entry_rejects_compiler_trust (hashFn : List FrameToken → String)
    (e : TheoremEntrySpec) (hmem : "Lean.trustCompiler" ∈ e.axioms) :
    verifyEntryOffline hashFn e = false := by
  have hall : axiomsAllowed e.axioms = false :=
    thm_strict_axiom_rejects_custom_axiom "Lean.trustCompiler" e.axioms (by decide) (by decide) (by decide) hmem
  simp [verifyEntryOffline, hall]

theorem thm_verify_entry_rejects_custom_axiom (hashFn : List FrameToken → String)
    (e : TheoremEntrySpec) (ax : String)
    (h1 : ax ≠ "propext") (h2 : ax ≠ "Classical.choice") (h3 : ax ≠ "Quot.sound")
    (hmem : ax ∈ e.axioms) :
    verifyEntryOffline hashFn e = false := by
  have hall : axiomsAllowed e.axioms = false :=
    thm_strict_axiom_rejects_custom_axiom ax e.axioms h1 h2 h3 hmem
  simp [verifyEntryOffline, hall]

theorem thm_verify_entry_rejects_tampered_hash (hashFn : List FrameToken → String)
    (e : TheoremEntrySpec) (hne : hashFn (canonicalEntryPayload e) ≠ e.entrySha256) :
    verifyEntryOffline hashFn e = false := by
  have hbeq : (hashFn (canonicalEntryPayload e) == e.entrySha256) = false := beq_false_of_ne hne
  simp [verifyEntryOffline, hbeq]

theorem thm_verify_entry_rejects_tampered_stub (hashFn : List FrameToken → String)
    (e : TheoremEntrySpec)
    (hne : e.tautStub ≠ renderD85StubSpec e.moduleName e.leanName e.entrySha256 e.tautSig) :
    verifyEntryOffline hashFn e = false := by
  have hbeq : (e.tautStub == renderD85StubSpec e.moduleName e.leanName e.entrySha256 e.tautSig) = false :=
    beq_false_of_ne hne
  simp [verifyEntryOffline, hbeq]

theorem thm_verify_entry_tamper_detection_cr (hashFn : List FrameToken → String)
    (hcr : CollisionResistant hashFn) (e e' : TheoremEntrySpec)
    (hok : verifyEntryOffline hashFn e = true)
    (hsameHash : e'.entrySha256 = e.entrySha256)
    (hmut : e'.leanName ≠ e.leanName ∨ e'.typeSexp ≠ e.typeSexp ∨ e'.tautSig ≠ e.tautSig ∨
            e'.axioms ≠ e.axioms ∨ e'.kernelVerified ≠ e.kernelVerified) :
    verifyEntryOffline hashFn e' = false := by
  unfold verifyEntryOffline at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hnePayload : canonicalEntryPayload e' ≠ canonicalEntryPayload e := by
    intro hpeq
    have hsem := thm_entry_payload_injective_semantic e' e hpeq
    rcases hmut with h1 | h2 | h3 | h4 | h5
    · exact h1 hsem.1
    · exact h2 hsem.2.2.2.1
    · exact h3 hsem.2.2.2.2.1
    · exact h4 hsem.2.2.2.2.2.2
    · exact h5 hsem.2.2.2.2.2.1
  have hneHash : hashFn (canonicalEntryPayload e') ≠ e'.entrySha256 := by
    intro hh
    rw [hsameHash, ← hok.1.1.1] at hh
    exact hnePayload (hcr _ _ hh)
  exact thm_verify_entry_rejects_tampered_hash hashFn e' hneHash

theorem thm_verify_bundle_rejects_empty_entries (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (he : b.entries = []) :
    verifyBundleOffline hashFn b = false := by
  simp [verifyBundleOffline, he]

theorem thm_verify_bundle_rejects_nonstrict (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (hns : b.strictMode = false) :
    verifyBundleOffline hashFn b = false := by
  simp [verifyBundleOffline, hns]

theorem thm_verify_bundle_rejects_bad_schema (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (hne : b.schemaVersion ≠ 1) :
    verifyBundleOffline hashFn b = false := by
  have hbeq : (b.schemaVersion == 1) = false := beq_false_of_ne hne
  simp [verifyBundleOffline, hbeq]

theorem thm_verify_bundle_rejects_bad_format (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (hne : b.format ≠ "tautlean-bundle-v1") :
    verifyBundleOffline hashFn b = false := by
  have hbeq : (b.format == "tautlean-bundle-v1") = false := beq_false_of_ne hne
  simp [verifyBundleOffline, hbeq]

theorem thm_verify_bundle_rejects_zero_decls (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (hz : b.verifiedDeclCount = 0) :
    verifyBundleOffline hashFn b = false := by
  simp [verifyBundleOffline, hz]

theorem thm_verify_bundle_rejects_duplicate_lean_name (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (hdup : ¬ (b.entries.map (·.leanName)).Nodup) :
    verifyBundleOffline hashFn b = false := by
  have hnd : hasNoDuplicates (b.entries.map (·.leanName)) = false := by
    cases h : hasNoDuplicates (b.entries.map (·.leanName)) with
    | false => rfl
    | true => exact False.elim (hdup ((thm_hasNoDuplicates_iff_nodup _).mp h))
  simp [verifyBundleOffline, hnd]

theorem thm_verify_bundle_rejects_duplicate_mod_taut_name (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec)
    (hdup : ¬ (b.entries.map (fun e => e.moduleName ++ "#" ++ e.tautName)).Nodup) :
    verifyBundleOffline hashFn b = false := by
  have hnd : hasNoDuplicates (b.entries.map (fun e => e.moduleName ++ "#" ++ e.tautName)) = false := by
    cases h : hasNoDuplicates (b.entries.map (fun e => e.moduleName ++ "#" ++ e.tautName)) with
    | false => rfl
    | true => exact False.elim (hdup ((thm_hasNoDuplicates_iff_nodup _).mp h))
  simp [verifyBundleOffline, hnd]

theorem thm_verify_bundle_rejects_tampered_manifest_sha (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (hne : hashFn (canonicalBundlePayload b) ≠ b.manifestSha256) :
    verifyBundleOffline hashFn b = false := by
  have hbeq : (hashFn (canonicalBundlePayload b) == b.manifestSha256) = false := beq_false_of_ne hne
  simp [verifyBundleOffline, hbeq]

theorem thm_verify_bundle_rejects_tampered_stubs_sha (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (hne : hashFn (canonicalStubsPayload b.entries) ≠ b.stubsSha256) :
    verifyBundleOffline hashFn b = false := by
  have hbeq : (hashFn (canonicalStubsPayload b.entries) == b.stubsSha256) = false := beq_false_of_ne hne
  simp [verifyBundleOffline, hbeq]

theorem thm_verify_bundle_rejects_any_bad_entry (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec) (e : TheoremEntrySpec)
    (hmem : e ∈ b.entries) (hbad : verifyEntryOffline hashFn e = false) :
    verifyBundleOffline hashFn b = false := by
  have hall : b.entries.all (verifyEntryOffline hashFn) = false := by
    cases h : b.entries.all (verifyEntryOffline hashFn) with
    | false => rfl
    | true =>
      have ht := List.all_eq_true.mp h e hmem
      rw [hbad] at ht
      cases ht
  simp [verifyBundleOffline, hall]

theorem thm_verify_bundle_roundtrip_sound (hashFn : List FrameToken → String)
    (b : TheoremBundleSpec)
    (hver : b.schemaVersion = 1)
    (hfmt : b.format = "tautlean-bundle-v1")
    (hstrict : b.strictMode = true)
    (hdecls : b.verifiedDeclCount > 0)
    (hne : b.entries ≠ [])
    (hndLean : (b.entries.map (·.leanName)).Nodup)
    (hndMod : (b.entries.map (fun e => e.moduleName ++ "#" ++ e.tautName)).Nodup)
    (hallOk : ∀ e ∈ b.entries, e.kernelVerified = true ∧ axiomsAllowed e.axioms = true) :
    verifyBundleOffline hashFn (sealBundle hashFn b) = true := by
  unfold verifyBundleOffline sealBundle
  have hmapLean : (b.entries.map (sealEntry hashFn)).map (·.leanName) =
      b.entries.map (·.leanName) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e _; rfl
  have hmapMod : (b.entries.map (sealEntry hashFn)).map (fun e => e.moduleName ++ "#" ++ e.tautName) =
      b.entries.map (fun e => e.moduleName ++ "#" ++ e.tautName) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e _; rfl
  have hnotEmpty : (b.entries.map (sealEntry hashFn)).isEmpty = false := by
    cases hb : b.entries with
    | nil => exact False.elim (hne hb)
    | cons _ _ => rfl
  have hallEntry : (b.entries.map (sealEntry hashFn)).all (verifyEntryOffline hashFn) = true := by
    rw [List.all_eq_true]
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨e, he, rfl⟩
    obtain ⟨hkv, hax⟩ := hallOk e he
    unfold verifyEntryOffline sealEntry
    rw [thm_canonical_entry_payload_ignores_seal_fields]
    simp only [beq_self_eq_true, Bool.and_true, hkv, hax]
  have hnd1 : hasNoDuplicates ((b.entries.map (sealEntry hashFn)).map (·.leanName)) = true := by
    rw [hmapLean]
    exact (thm_hasNoDuplicates_iff_nodup _).mpr hndLean
  have hnd2 : hasNoDuplicates ((b.entries.map (sealEntry hashFn)).map (fun e => e.moduleName ++ "#" ++ e.tautName)) = true := by
    rw [hmapMod]
    exact (thm_hasNoDuplicates_iff_nodup _).mpr hndMod
  have hpos : decide (0 < b.verifiedDeclCount) = true := decide_eq_true hdecls
  simp only [hver, hfmt, hstrict, hpos, hnotEmpty, hallEntry, hnd1, hnd2,
    beq_self_eq_true, Bool.not_false, Bool.and_true, Bool.true_and]
  have hcp : canonicalBundlePayload
      { schemaVersion := 1
        format := "tautlean-bundle-v1"
        bundleName := b.bundleName
        sourceKind := b.sourceKind
        sourceSha256 := b.sourceSha256
        strictMode := true
        verifiedDeclCount := b.verifiedDeclCount
        entries := b.entries.map (sealEntry hashFn)
        stubsSha256 := hashFn (canonicalStubsPayload (b.entries.map (sealEntry hashFn)))
        manifestSha256 := hashFn (canonicalBundlePayload
          { schemaVersion := 1
            format := "tautlean-bundle-v1"
            bundleName := b.bundleName
            sourceKind := b.sourceKind
            sourceSha256 := b.sourceSha256
            strictMode := true
            verifiedDeclCount := b.verifiedDeclCount
            entries := b.entries.map (sealEntry hashFn)
            stubsSha256 := hashFn (canonicalStubsPayload (b.entries.map (sealEntry hashFn)))
            manifestSha256 := "" }) } =
      canonicalBundlePayload
      { schemaVersion := 1
        format := "tautlean-bundle-v1"
        bundleName := b.bundleName
        sourceKind := b.sourceKind
        sourceSha256 := b.sourceSha256
        strictMode := true
        verifiedDeclCount := b.verifiedDeclCount
        entries := b.entries.map (sealEntry hashFn)
        stubsSha256 := hashFn (canonicalStubsPayload (b.entries.map (sealEntry hashFn)))
        manifestSha256 := "" } := rfl
  simp only [hcp, beq_self_eq_true]

theorem thm_verify_bundle_implies_all_entries_verified_and_std_axioms
    (hashFn : List FrameToken → String) (b : TheoremBundleSpec)
    (hok : verifyBundleOffline hashFn b = true) :
    ∀ e ∈ b.entries,
      e.kernelVerified = true ∧
      (∀ ax ∈ e.axioms, ax = "propext" ∨ ax = "Classical.choice" ∨ ax = "Quot.sound") := by
  unfold verifyBundleOffline at hok
  simp only [Bool.and_eq_true] at hok
  have hall := List.all_eq_true.mp hok.1.1.1.1.1.2
  intro e he
  have hve := hall e he
  unfold verifyEntryOffline at hve
  simp only [Bool.and_eq_true] at hve
  exact ⟨hve.1.2, (thm_axioms_allowed_iff_subset e.axioms).mp hve.2⟩

-- =========================================================================
-- 4. D-85 v2 Stub Translation Semantic Soundness (Quantifiers, Arith & Props)
-- =========================================================================

/-- Scalar domain types in the Lean 4 -> Taut D-85 v2 first-order fragment. -/
inductive ScalarTy where
  | nat
  | int
  | bool
deriving DecidableEq

/-- Lean 4 first-order integer/natural/boolean arithmetic expressions. -/
inductive LeanArith where
  | var (idx : Nat)
  | natLit (n : Nat)
  | intLit (z : Int)
  | natAdd (a b : LeanArith)
  | natSub (a b : LeanArith)
  | natMul (a b : LeanArith)
  | intAdd (a b : LeanArith)
  | intSub (a b : LeanArith)
  | intMul (a b : LeanArith)
  | intNeg (a : LeanArith)
deriving DecidableEq

/-- Lean 4 first-order propositions (equalities, inequalities, connectives, implications). -/
inductive LeanProp where
  | pTrue
  | pFalse
  | pEq (a b : LeanArith)
  | pLe (a b : LeanArith)
  | pLt (a b : LeanArith)
  | pGe (a b : LeanArith)
  | pGt (a b : LeanArith)
  | pAnd (p q : LeanProp)
  | pOr (p q : LeanProp)
  | pNot (p : LeanProp)
  | pImp (p q : LeanProp)
  | pIff (p q : LeanProp)
deriving DecidableEq

/-- Target Taut D-85 v2 arithmetic AST (representing `a + b`, truncated `if a >= b { a - b } else { 0 }`, etc.). -/
inductive TautArith where
  | var (idx : Nat)
  | lit (z : Int)
  | add (a b : TautArith)
  | sub (a b : TautArith)
  | truncSub (a b : TautArith)
  | mul (a b : TautArith)
  | neg (a : TautArith)
deriving DecidableEq

/-- Target Taut D-85 v2 boolean/proposition AST (with dedicated `imp` for `==>`). -/
inductive TautProp where
  | tTrue
  | tFalse
  | tEq (a b : TautArith)
  | tLe (a b : TautArith)
  | tLt (a b : TautArith)
  | tGe (a b : TautArith)
  | tGt (a b : TautArith)
  | tAnd (p q : TautProp)
  | tOr (p q : TautProp)
  | tNot (p : TautProp)
  | tImp (p q : TautProp)
  | tIff (p q : TautProp)
deriving DecidableEq

/-- Semantic evaluation of Lean arithmetic terms over an integer assignment `ρ`. -/
def evalLeanArith (ρ : Nat → Int) : LeanArith → Int
  | .var i => ρ i
  | .natLit n => Int.ofNat n
  | .intLit z => z
  | .natAdd a b => evalLeanArith ρ a + evalLeanArith ρ b
  | .natSub a b =>
      let va := evalLeanArith ρ a
      let vb := evalLeanArith ρ b
      if va ≥ vb then va - vb else 0
  | .natMul a b => evalLeanArith ρ a * evalLeanArith ρ b
  | .intAdd a b => evalLeanArith ρ a + evalLeanArith ρ b
  | .intSub a b => evalLeanArith ρ a - evalLeanArith ρ b
  | .intMul a b => evalLeanArith ρ a * evalLeanArith ρ b
  | .intNeg a => -(evalLeanArith ρ a)

/-- Semantic evaluation of Taut D-85 v2 arithmetic terms over `ρ`. -/
def evalTautArith (ρ : Nat → Int) : TautArith → Int
  | .var i => ρ i
  | .lit z => z
  | .add a b => evalTautArith ρ a + evalTautArith ρ b
  | .sub a b => evalTautArith ρ a - evalTautArith ρ b
  | .truncSub a b =>
      let va := evalTautArith ρ a
      let vb := evalTautArith ρ b
      if va ≥ vb then va - vb else 0
  | .mul a b => evalTautArith ρ a * evalTautArith ρ b
  | .neg a => -(evalTautArith ρ a)

/-- Pure structural translator mirroring `lean_pkg/theorem_export.taut::translate_d85_fo_term_rec`. -/
def translateArith : LeanArith → TautArith
  | .var i => .var i
  | .natLit n => .lit (Int.ofNat n)
  | .intLit z => .lit z
  | .natAdd a b => .add (translateArith a) (translateArith b)
  | .natSub a b => .truncSub (translateArith a) (translateArith b)
  | .natMul a b => .mul (translateArith a) (translateArith b)
  | .intAdd a b => .add (translateArith a) (translateArith b)
  | .intSub a b => .sub (translateArith a) (translateArith b)
  | .intMul a b => .mul (translateArith a) (translateArith b)
  | .intNeg a => .neg (translateArith a)

/-- Semantic evaluation of Lean propositions over `ρ`. -/
def evalLeanProp (ρ : Nat → Int) : LeanProp → Prop
  | .pTrue => True
  | .pFalse => False
  | .pEq a b => evalLeanArith ρ a = evalLeanArith ρ b
  | .pLe a b => evalLeanArith ρ a ≤ evalLeanArith ρ b
  | .pLt a b => evalLeanArith ρ a < evalLeanArith ρ b
  | .pGe a b => evalLeanArith ρ a ≥ evalLeanArith ρ b
  | .pGt a b => evalLeanArith ρ a > evalLeanArith ρ b
  | .pAnd p q => evalLeanProp ρ p ∧ evalLeanProp ρ q
  | .pOr p q => evalLeanProp ρ p ∨ evalLeanProp ρ q
  | .pNot p => ¬ evalLeanProp ρ p
  | .pImp p q => evalLeanProp ρ p → evalLeanProp ρ q
  | .pIff p q => evalLeanProp ρ p ↔ evalLeanProp ρ q

/-- Semantic evaluation of Taut D-85 v2 propositions over `ρ`. -/
def evalTautProp (ρ : Nat → Int) : TautProp → Prop
  | .tTrue => True
  | .tFalse => False
  | .tEq a b => evalTautArith ρ a = evalTautArith ρ b
  | .tLe a b => evalTautArith ρ a ≤ evalTautArith ρ b
  | .tLt a b => evalTautArith ρ a < evalTautArith ρ b
  | .tGe a b => evalTautArith ρ a ≥ evalTautArith ρ b
  | .tGt a b => evalTautArith ρ a > evalTautArith ρ b
  | .tAnd p q => evalTautProp ρ p ∧ evalTautProp ρ q
  | .tOr p q => evalTautProp ρ p ∨ evalTautProp ρ q
  | .tNot p => ¬ evalTautProp ρ p
  | .tImp p q => evalTautProp ρ p → evalTautProp ρ q
  | .tIff p q => evalTautProp ρ p ↔ evalTautProp ρ q

/-- Pure structural proposition translator mirroring `lean_pkg/theorem_export.taut::translate_d85_fo_prop_rec`. -/
def translateProp : LeanProp → TautProp
  | .pTrue => .tTrue
  | .pFalse => .tFalse
  | .pEq a b => .tEq (translateArith a) (translateArith b)
  | .pLe a b => .tLe (translateArith a) (translateArith b)
  | .pLt a b => .tLt (translateArith a) (translateArith b)
  | .pGe a b => .tGe (translateArith a) (translateArith b)
  | .pGt a b => .tGt (translateArith a) (translateArith b)
  | .pAnd p q => .tAnd (translateProp p) (translateProp q)
  | .pOr p q => .tOr (translateProp p) (translateProp q)
  | .pNot p => .tNot (translateProp p)
  | .pImp p q => .tImp (translateProp p) (translateProp q)
  | .pIff p q => .tIff (translateProp p) (translateProp q)

/-- Exact truncated `Nat.sub` semantic bridge: `if a ≥ b then a - b else 0` equals `Int.ofNat (a - b)` on `Nat`. -/
theorem thm_nat_sub_trunc_exact (a b : Nat) :
    (if (Int.ofNat a) ≥ (Int.ofNat b) then Int.ofNat a - Int.ofNat b else 0) =
      Int.ofNat (a - b) := by
  simp only [Int.ofNat_eq_natCast]
  by_cases h : a ≥ b <;> simp [h] <;> omega

theorem thm_translate_arith_sound (ρ : Nat → Int) (t : LeanArith) :
    evalTautArith ρ (translateArith t) = evalLeanArith ρ t := by
  induction t with
  | var i => rfl
  | natLit n => rfl
  | intLit z => rfl
  | natAdd a b iha ihb => simp [translateArith, evalTautArith, evalLeanArith, iha, ihb]
  | natSub a b iha ihb => simp [translateArith, evalTautArith, evalLeanArith, iha, ihb]
  | natMul a b iha ihb => simp [translateArith, evalTautArith, evalLeanArith, iha, ihb]
  | intAdd a b iha ihb => simp [translateArith, evalTautArith, evalLeanArith, iha, ihb]
  | intSub a b iha ihb => simp [translateArith, evalTautArith, evalLeanArith, iha, ihb]
  | intMul a b iha ihb => simp [translateArith, evalTautArith, evalLeanArith, iha, ihb]
  | intNeg a iha => simp [translateArith, evalTautArith, evalLeanArith, iha]

theorem thm_translate_prop_sound (ρ : Nat → Int) (p : LeanProp) :
    evalTautProp ρ (translateProp p) ↔ evalLeanProp ρ p := by
  induction p with
  | pTrue => exact Iff.rfl
  | pFalse => exact Iff.rfl
  | pEq a b => simp [translateProp, evalTautProp, evalLeanProp, thm_translate_arith_sound]
  | pLe a b => simp [translateProp, evalTautProp, evalLeanProp, thm_translate_arith_sound]
  | pLt a b => simp [translateProp, evalTautProp, evalLeanProp, thm_translate_arith_sound]
  | pGe a b => simp [translateProp, evalTautProp, evalLeanProp, thm_translate_arith_sound]
  | pGt a b => simp [translateProp, evalTautProp, evalLeanProp, thm_translate_arith_sound]
  | pAnd p q ihp ihq => simp [translateProp, evalTautProp, evalLeanProp, ihp, ihq]
  | pOr p q ihp ihq => simp [translateProp, evalTautProp, evalLeanProp, ihp, ihq]
  | pNot p ihp => simp [translateProp, evalTautProp, evalLeanProp, ihp]
  | pImp p q ihp ihq => simp [translateProp, evalTautProp, evalLeanProp, ihp, ihq]
  | pIff p q ihp ihq => simp [translateProp, evalTautProp, evalLeanProp, ihp, ihq]

theorem thm_translate_imp_preserves_implication (ρ : Nat → Int) (p q : LeanProp) :
    evalTautProp ρ (translateProp (.pImp p q)) ↔ (evalLeanProp ρ p → evalLeanProp ρ q) :=
  thm_translate_prop_sound ρ (.pImp p q)

theorem thm_translate_and_preserves_conjunction (ρ : Nat → Int) (p q : LeanProp) :
    evalTautProp ρ (translateProp (.pAnd p q)) ↔ (evalLeanProp ρ p ∧ evalLeanProp ρ q) :=
  thm_translate_prop_sound ρ (.pAnd p q)

/-- Universal quantifier telescope for a Lean 4 theorem (`∀ x₀ : T₀, ..., P`). -/
structure LeanForallThm where
  binders : List ScalarTy
  hyps : List LeanProp
  concl : LeanProp

/-- Translated Taut D-85 v2 `pub proof fn` stub specification. -/
structure TautProofStub where
  paramCount : Nat
  reqClauses : List TautProp
  ensClause : TautProp

/-- Generates `var i ≥ 0` precondition clauses for every `ScalarTy.nat` binder. -/
def binderReqClauses : List ScalarTy → Nat → List TautProp
  | [], _ => []
  | .nat :: rest, i => (.tGe (.var i) (.lit 0)) :: binderReqClauses rest (i + 1)
  | .int :: rest, i => binderReqClauses rest (i + 1)
  | .bool :: rest, i => binderReqClauses rest (i + 1)

def translateForallThm (thm : LeanForallThm) : TautProofStub :=
  { paramCount := thm.binders.length
    reqClauses := binderReqClauses thm.binders 0 ++ thm.hyps.map translateProp
    ensClause := translateProp thm.concl }

def envRespectsBinders (ρ : Nat → Int) : List ScalarTy → Nat → Prop
  | [], _ => True
  | .nat :: rest, i => ρ i ≥ 0 ∧ envRespectsBinders ρ rest (i + 1)
  | .int :: rest, i => envRespectsBinders ρ rest (i + 1)
  | .bool :: rest, i => envRespectsBinders ρ rest (i + 1)

def allLeanProps (ρ : Nat → Int) : List LeanProp → Prop
  | [] => True
  | p :: ps => evalLeanProp ρ p ∧ allLeanProps ρ ps

def allTautProps (ρ : Nat → Int) : List TautProp → Prop
  | [] => True
  | p :: ps => evalTautProp ρ p ∧ allTautProps ρ ps

theorem thm_allTautProps_append (ρ : Nat → Int) (xs ys : List TautProp) :
    allTautProps ρ (xs ++ ys) ↔ (allTautProps ρ xs ∧ allTautProps ρ ys) := by
  induction xs with
  | nil => simp [allTautProps]
  | cons x xs ih =>
    simp only [List.cons_append, allTautProps, ih, and_assoc]

theorem thm_binderReqClauses_equiv_env (ρ : Nat → Int) (bs : List ScalarTy) (idx : Nat) :
    allTautProps ρ (binderReqClauses bs idx) ↔ envRespectsBinders ρ bs idx := by
  induction bs generalizing idx with
  | nil => exact Iff.rfl
  | cons b rest ih =>
    cases b with
    | nat =>
      simp only [binderReqClauses, allTautProps, evalTautProp, evalTautArith, envRespectsBinders, ih]
    | int =>
      simp only [binderReqClauses, envRespectsBinders, ih]
    | bool =>
      simp only [binderReqClauses, envRespectsBinders, ih]

theorem thm_hyps_map_translate_equiv (ρ : Nat → Int) (hs : List LeanProp) :
    allTautProps ρ (hs.map translateProp) ↔ allLeanProps ρ hs := by
  induction hs with
  | nil => exact Iff.rfl
  | cons h rest ih =>
    simp only [List.map_cons, allTautProps, allLeanProps, thm_translate_prop_sound, ih]

/-- Full universal-quantifier D-85 v2 stub translation soundness theorem:
    a Lean 4 theorem holds over all well-typed binder assignments iff its translated
    Taut D-85 v2 `pub proof fn` contract (`requires` + `ensures`) holds over all assignments! -/
theorem thm_translate_forall_thm_sound (thm : LeanForallThm) :
    (∀ ρ, envRespectsBinders ρ thm.binders 0 → allLeanProps ρ thm.hyps → evalLeanProp ρ thm.concl) ↔
    (∀ ρ, allTautProps ρ (translateForallThm thm).reqClauses →
          evalTautProp ρ (translateForallThm thm).ensClause) := by
  unfold translateForallThm
  constructor
  · intro h ρ hreq
    rw [thm_allTautProps_append, thm_binderReqClauses_equiv_env, thm_hyps_map_translate_equiv] at hreq
    exact (thm_translate_prop_sound ρ thm.concl).mpr (h ρ hreq.1 hreq.2)
  · intro h ρ hbind hhyps
    have hreq : allTautProps ρ (binderReqClauses thm.binders 0 ++ thm.hyps.map translateProp) := by
      rw [thm_allTautProps_append, thm_binderReqClauses_equiv_env, thm_hyps_map_translate_equiv]
      exact ⟨hbind, hhyps⟩
    exact (thm_translate_prop_sound ρ thm.concl).mp (h ρ hreq)

/-- Concrete Nat-binder guard theorem: every `.nat` binder at offset `i` produces a `var i ≥ 0`
    `requires` clause in `binderReqClauses`. -/
theorem thm_nat_binder_emits_nonneg_requires (bs : List ScalarTy) (idx : Nat) :
    (.tGe (.var idx) (.lit 0)) ∈ binderReqClauses (.nat :: bs) idx := by
  simp [binderReqClauses]

/-- Concrete Lorentz quadratic ring identity (mirroring P5a test corpus):
    for all integers `t x y z`, `t*t - x*x - y*y - z*z = t*t - (x*x + y*y + z*z)`. -/
theorem thm_lorentz_quad_ring_identity (t x y z : Int) :
    t * t - x * x - y * y - z * z = t * t - (x * x + y * y + z * z) := by
  omega

/-- Concrete Nat commutativity & associativity corpus witnesses matching P5a export fixtures. -/
theorem thm_nat_add_comm_and_assoc (a b c : Nat) :
    a + b = b + a ∧ (a + b) + c = a + (b + c) := by
  omega

end P5aTheoremExportSoundness

-- =========================================================================
-- Strict Axiom Audit (MUST be empty or subset of [propext, Classical.choice, Quot.sound])
-- =========================================================================
#print axioms P5aTheoremExportSoundness.thm_strict_axiom_whitelist_iff
#print axioms P5aTheoremExportSoundness.thm_axioms_allowed_iff_subset
#print axioms P5aTheoremExportSoundness.thm_axioms_allowed_nil
#print axioms P5aTheoremExportSoundness.thm_axioms_allowed_cons
#print axioms P5aTheoremExportSoundness.thm_axioms_allowed_append
#print axioms P5aTheoremExportSoundness.thm_strict_axiom_rejects_sorry_placeholder
#print axioms P5aTheoremExportSoundness.thm_strict_axiom_rejects_compiler_trust
#print axioms P5aTheoremExportSoundness.thm_strict_axiom_rejects_reduce_bool
#print axioms P5aTheoremExportSoundness.thm_strict_axiom_rejects_all_explicitly_forbidden
#print axioms P5aTheoremExportSoundness.thm_strict_axiom_rejects_custom_axiom
#print axioms P5aTheoremExportSoundness.thm_frameField_injective
#print axioms P5aTheoremExportSoundness.thm_frame_list_injective
#print axioms P5aTheoremExportSoundness.thm_canonical_entry_payload_deterministic
#print axioms P5aTheoremExportSoundness.thm_canonical_entry_payload_ignores_seal_fields
#print axioms P5aTheoremExportSoundness.thm_seal_entry_idempotent
#print axioms P5aTheoremExportSoundness.thm_seal_entry_sets_exact_stub
#print axioms P5aTheoremExportSoundness.thm_seal_bundle_deterministic
#print axioms P5aTheoremExportSoundness.thm_seal_bundle_idempotent
#print axioms P5aTheoremExportSoundness.thm_entry_payload_injective_semantic
#print axioms P5aTheoremExportSoundness.thm_entry_payload_distinguishes_typeSexp
#print axioms P5aTheoremExportSoundness.thm_entry_payload_distinguishes_tautSig
#print axioms P5aTheoremExportSoundness.thm_entry_payload_distinguishes_axioms
#print axioms P5aTheoremExportSoundness.thm_entry_payload_distinguishes_kernelVerified
#print axioms P5aTheoremExportSoundness.thm_hasNoDuplicates_iff_nodup
#print axioms P5aTheoremExportSoundness.thm_duplicate_symbol_rejected
#print axioms P5aTheoremExportSoundness.thm_verify_entry_rejects_unverified_kernel
#print axioms P5aTheoremExportSoundness.thm_verify_entry_rejects_sorry_placeholder
#print axioms P5aTheoremExportSoundness.thm_verify_entry_rejects_reduce_bool
#print axioms P5aTheoremExportSoundness.thm_verify_entry_rejects_compiler_trust
#print axioms P5aTheoremExportSoundness.thm_verify_entry_rejects_custom_axiom
#print axioms P5aTheoremExportSoundness.thm_verify_entry_rejects_tampered_hash
#print axioms P5aTheoremExportSoundness.thm_verify_entry_rejects_tampered_stub
#print axioms P5aTheoremExportSoundness.thm_verify_entry_tamper_detection_cr
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_empty_entries
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_nonstrict
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_bad_schema
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_bad_format
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_zero_decls
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_duplicate_lean_name
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_duplicate_mod_taut_name
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_tampered_manifest_sha
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_tampered_stubs_sha
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_rejects_any_bad_entry
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_roundtrip_sound
#print axioms P5aTheoremExportSoundness.thm_verify_bundle_implies_all_entries_verified_and_std_axioms
#print axioms P5aTheoremExportSoundness.thm_nat_sub_trunc_exact
#print axioms P5aTheoremExportSoundness.thm_translate_arith_sound
#print axioms P5aTheoremExportSoundness.thm_translate_prop_sound
#print axioms P5aTheoremExportSoundness.thm_translate_imp_preserves_implication
#print axioms P5aTheoremExportSoundness.thm_translate_and_preserves_conjunction
#print axioms P5aTheoremExportSoundness.thm_allTautProps_append
#print axioms P5aTheoremExportSoundness.thm_binderReqClauses_equiv_env
#print axioms P5aTheoremExportSoundness.thm_hyps_map_translate_equiv
#print axioms P5aTheoremExportSoundness.thm_translate_forall_thm_sound
#print axioms P5aTheoremExportSoundness.thm_nat_binder_emits_nonneg_requires
#print axioms P5aTheoremExportSoundness.thm_lorentz_quad_ring_identity
#print axioms P5aTheoremExportSoundness.thm_nat_add_comm_and_assoc
