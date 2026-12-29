# P4 — Versioned Common CIC Fragment (`taut-cic-fragment-v1`) & Dual-Kernel Alignment

This document specifies the **Versioned Common CIC Fragment (`taut-cic-fragment-v1`, `schema_version = 1`)** shared between Taut's two independent Pure-Taut proof kernels:

1. **`taut-kernel` (`packages/taut-kernel/dep_*.taut`)** — the zero-dependency De Bruijn dependent type checker inside `taut-lang/taut`.
2. **`taut-lean` (`lean_kernel/*.taut`)** — the independent Lean 4.36–4.38 proof kernel inside `taut-lang/taut-lean`.

The common-fragment codec, validator, untrusted translator, and CLI runner live in **`lean_fragment/`** (Layer 2c, depending strictly on `std.*`, `formal_base`, and read-only `lean_kernel` — **0 TCB delta**, **0 `unsafe{}`**, **0 changes to `lean_kernel/`**).

---

## 1. Bundle Envelope & Cryptographic Seal (`taut-cic-fragment-v1`)

A `taut-cic-fragment-v1` bundle is a strict RFC 3629 UTF-8, strict RFC 8259 JSON object (zero duplicate keys at any depth, zero trailing characters, nesting depth `<= 128`):

```json
{
  "format": "taut-cic-fragment-v1",
  "schema_version": 1,
  "fixture_id": "pos_07_nat_add_comm_full",
  "expected": "accept",
  "category": "nat_induction",
  "description": "Complete machine-checked proof of Nat addition commutativity",
  "decls": [ ... ],
  "bundle_sha256": "<64 lowercase hex>"
}
```

### Envelope Rules (Fail-Closed)
- **`format`** (required): `"taut-cic-fragment-v1"` (canonical) or `"taut-dep-kernel-cert-v1"` (direct interoperability with `taut-kernel`'s native `DepBundleCodec`). Any other format fails closed (`FragUnsupportedVersion`).
- **`schema_version`** (required for `taut-cic-fragment-v1`): MUST equal `1` (`FragUnsupportedVersion` on any other version).
- **`decls`** (required): non-empty JSON array (`decls.len() >= 1`, else `FragEmptyDecls`).
- **`bundle_sha256`** (required): 64 lowercase hexadecimal characters verified **before** AST allowlist decoding as:
  ```text
  SHA-256(format || 0x00 || compact_json(decls))
  ```
  where `compact_json(decls)` preserves exact JSON object key order with zero insignificant whitespace, matching `taut-kernel`'s `ReceiptAuditor.compute_dep_bundle_sha256` byte-for-byte (`FragTamperedHash` on any mismatch).
- **Optional fixture metadata** (strictly allowlisted, no unknown top-level keys): `fixture_id`, `expected` (`"accept"` | `"reject"`), `category`, `description`.

---

## 2. Exact Construct & Semantic Boundary (`taut-cic-fragment-v1` vs Kernel-Only Extensions)

Every bundle accepted by `taut-cic-fragment-v1` MUST stay strictly inside the **common intersection** column below. Out-of-fragment constructs are rejected fail-closed (`FragOutOfFragment`) before reaching `lean_kernel`.

| Feature Area | Inside `taut-cic-fragment-v1` (100% Parity Target) | Lean-4 / `taut-lean`-Only (Out of Fragment) | `taut-kernel`-Only (Out of Fragment) |
|---|---|---|---|
| **Universe Levels** | `"Zero"`, `{"Succ": L}`, `{"Max": [L, L]}`, `{"IMax": [L, L]}`, `{"Param": "u"}` with declared, duplicate-free `level_params` | Full `imax` parameter case-splitting (`imax(0, u) = u`, `imax(1, u) = u`), `Succ(Max(u, v)) = Max(Succ u, Succ v)` distributivity | — |
| **Shared Level Laws** | Concrete `Nat` ordering (`0 <= 1 <= ...`), `Max` symmetry/associativity/idempotence/zero-identity, `IMax(a, 0) = 0`, `IMax(a, Succ b) = Max(a, Succ b)`, `IMax(x, x) = x`, `Succ` monotonicity | — | — |
| **Closed Term AST** | `Sort`, `BVar` (`idx >= 0`), `Const` (`[name, levels]`), `App`, `Lam`, `Pi`, `Let` | `Proj` (primitive structure projection), `NatVal`, `StrVal`, `ByteArrayVal`, `MVar` | `Fix` (guarded primitive structural fixpoint), serialized `FVar` (rejected as unbound/open) |
| **Declarations** | Single `Inductive` (parameterized and/or indexed), `Def` (`is_theorem: false`, transparent), `Def` (`is_theorem: true`, opaque, `ty : Prop`), `Axiom` (forbidden in default strict / `no-sorry` mode; only explicitly allowlisted non-sorry axioms via `--allow-axiom`) | `Quot` (`Quot`/`Quot.mk`/`Quot.lift`/`Quot.ind`), `Opaque`, `MutualInductive` blocks, `unsafe`/`partial` defs, `sorryAx` | Unfiltered `Axiom` acceptance in `DepBundleCodec` (see Finding K5 below) |
| **Inductive Families** | Single inductive (`num_params >= 0`, `num_indices >= 0`); strictly positive first-order direct recursive fields (`I params indices`); uniform parameters and uniform `level_params` in constructor return types; return indices free of `I`; universe predicativity (`Type u` field sorts `<= res_level`; impredicative `Prop`) | Mutual inductives (`mutual inductive Even / Odd`), nested inductives (`List Tree`), reflexive/higher-order recursive fields (`(Nat -> Tree) -> Tree`), Export 3.2.0 `isImpredicative`/`hasProjections`/`hasEta`/`isK` | Non-uniform return-head levels / `Sort u` field bypass / nested-ctor index recovery (see Findings K1, K3, K8) |
| **`Prop -> Type` Large Elimination** | `Prop` (`Sort 0`) generates `I.rec.{u_elim, lps...}` ONLY for subsingletons: `0` constructors (`False`), or `1` constructor whose non-`Prop` fields appear directly as `FVar` in `ret_indices` (`True`, `And`, `Eq`, direct-index `BoxIdx`). `>= 2` constructors (`Or`) or unindexed non-`Prop` fields (`Exists`) eliminate ONLY into `Prop` (`I.rec.{lps...}`). | K-reduction (`rec.k = true` on `Eq.rec` / `True.rec`) | Nested data-constructor index recovery (`I (Nat.succ x)`) in `dep_inductive.taut` |
| **Definitional Equality** | Alpha-equivalence (De Bruijn), `beta`, `delta` (transparent `Def` only; `is_theorem: true` opaque), `zeta` (`Let`), `iota` (`I.rec` on constructor major premise), `Prop` proof irrelevance, function `eta` (`λ x. f x ≡ f`) | Structure `eta`, unit-like `eta` (`x ≡ y : Unit`), K-reduction, primitive `Proj`/`Nat`/`String`/`ByteArray`/`Quot` reductions | Guarded `Fix` unfolding on constructor `rec_arg` |
| **Termination** | Total structural recursion exclusively via kernel-synthesized & kernel-verified `I.rec` recursors (`0` axioms, `0` `sorry` in strict mode) | — | Guarded `Fix` (`DepFixGuard`) |

> **Zero-TCB Parity Mechanism**: For every non-`Prop` (`Type u`) inductive translated into `taut-lean`, `lean_fragment/translator.taut` passes explicit Export 3.2.0 flags (`has_eta = false, has_projections = false, is_k = false, is_impredicative = false, has_large_elim = true`) to `KernelState.check_inductive_block_with_flags`, and sets `rec.k = false` on all recursors. Thus Lean-4-only structure/unit-like eta and K-reduction are disabled inside `check-fragment` with **zero modifications to `lean_kernel/`** (verified by `neg_29` and `neg_30`).

---

## 3. CLI Usage (`taut-lean check-fragment`)

```bash
# Verify the entire versioned common-fragment corpus (reports exact parity; exits 0 iff 100% parity)
taut-lean check-fragment tests/common_fragment_v1 --verbose
taut-lean check-fragment tests/common_fragment_v1 --json

# Verify a single common-fragment bundle or native `taut-dep-kernel-cert-v1` file
taut-lean check-fragment tests/common_fragment_v1/pos_07_nat_add_comm_full.json --json
```

---

## 4. Shared Corpus (`tests/common_fragment_v1/` — 60 Fixtures, 100% Parity)

Live verification against `taut-lean check-fragment` (aligned with `taut-kernel` `DepBundleCodec`):

- **Total Shared Fixtures**: **60** (`26` positive + `34` adversarial negative controls)
- **Parity**: **60 / 60 (`100.0%`, `0` divergences)**
- **Axioms Used in Positive Corpus**: **0** (100% constructive, `0` `sorry`)

### Positive Fixtures (`26/26` ACCEPTED)
| Fixture ID | Category | Coverage |
|---|---|---|
| `pos_01_poly_id_compose` | `polymorphism` | Universe-polymorphic `id.{u}`, `compose.{u,v,w}`, beta reduction |
| `pos_02_prop_proof_irrelevance` | `proof_irrelevance` | `Prop`, `True`, and `And` definitional proof irrelevance |
| `pos_03_eq_symm_trans_congr` | `equality` | `Eq.rec` symmetry, transitivity, congruence, dependent transport |
| `pos_04_eq_large_elim_cast` | `subsingleton_elim` | `Eq` `Prop -> Type` large elimination (`cast`) + iota reduction |
| `pos_05_nat_add_mul_iota` | `nat_arithmetic` | `Nat.rec` addition & multiplication + `2+3=5`, `2*3=6` via `Eq.refl` |
| `pos_06_nat_add_zero_induction` | `nat_induction` | Structural induction proof `∀ n, nat_add n 0 = n` |
| `pos_07_nat_add_comm_full` | `nat_induction` | Complete proof of `nat_add_zero`, `nat_add_succ`, `nat_add_comm` |
| `pos_08_list_rev_involutive` | `list_induction` | Polymorphic `List.{u}`, `append`, `rev`, and complete `rev (rev xs) = xs` |
| `pos_09_fin_indexed_family` | `indexed_inductive` | Indexed `Fin : Nat -> Type 0`, `fin_to_nat` with indexed recursive IH |
| `pos_10_empty_false_fin0_absurd` | `absurd_elimination` | `Empty.rec`, `False.rec`, `nat_zero_ne_succ`, and `Fin 0 -> A` absurd elimination |
| `pos_11_dependent_pi_sigma` | `dependent_types` | Dependent `Pi` and `Sigma.{u,v}` with dependent `sigma_fst` / `sigma_snd` |
| `pos_12_universe_level_polymorphism` | `universe_levels` | `Max` symmetry/idempotence/zero, `IMax` zero/succ, `Succ` monotonicity, `PProd` |
| `pos_13_beta_delta_zeta_iota_eta` | `definitional_equality` | Combined `beta` + `delta` + `zeta` (`Let`) + `iota` + function `eta` |
| `pos_14_bool_and_or_subsingleton` | `logic_subsingleton` | `Bool` induction, `And.rec` `Prop -> Type` large elim, `Or.rec` small elim |
| `pos_15_option_prod_sum_parameterized` | `parameterized_inductives` | Parameterized `Option`/`Prod`/`Sum` + `prod_swap_swap`/`sum_swap_swap` |
| `pos_16_vec_indexed_param` | `indexed_inductive` | Parameterized + indexed `Vec.{u} A n` + `vec_len` correctness proof |
| `pos_17_parity_indexed_mutual` | `indexed_prop` | Indexed `Parity : Bool -> Nat -> Prop` encoding mutual Even/Odd |
| `pos_18_le_nat_indexed_prop` | `indexed_prop` | Indexed `Le n m : Prop` with `zero_le` and `le_trans` via `Le.rec` |
| `pos_19_tree_multi_rec_mirror` | `multi_rec_inductive` | Binary `Tree.{u}` (2 recursive fields) + complete `mirror (mirror t) = t` |
| `pos_20_dependent_let_telescope` | `zeta_reduction` | Dependent `Let` bindings (`let T : Type 0 := Nat in let x : T := ...`) |
| `pos_21_opaque_theorem_proof_irrel` | `theorem_opacity` | Opaque `is_theorem: true` proofs identified via proof irrelevance |
| `pos_22_subsingleton_indexed_prop_elim` | `subsingleton_elim` | 1-ctor indexed `BoxIdx : Nat -> Prop` with direct-index `Prop -> Type` elim |
| `pos_23_nat_add_assoc_induction` | `nat_induction` | Complete `Nat.rec` induction proof of `nat_add` associativity |
| `pos_24_either_functor_map_id` | `parameterized_inductives` | Universe-polymorphic `Either.{u,v}` functor `map` + `Either.rec` identity law |
| `pos_25_curry_uncurry_eta_beta` | `definitional_equality` | Polymorphic `Prod.{u,v}` curry/uncurry roundtrip exercising `Prod.rec`, `beta`, `delta`, and function `eta` |
| `pos_26_eq_symm_involutive` | `proof_irrelevance` | `Eq.symm` involution theorem exercising `Eq.rec` and `Prop` proof irrelevance |

### Adversarial Negative Controls (`34/34` REJECTED)
| Fixture ID(s) | Attack Class | `taut-lean` Verdict | `taut-kernel` Verdict |
|---|---|---|---|
| `neg_01` – `neg_06` | Universe inconsistency (`Type u : Type u`, `Type 0 : Type 0`, inductive field universe overflow, cyclic `u = u+1`, `Prop`/`Type 0` confusion) | `FragKernelRejected` (`TypeMismatch` / `UniverseError`) | `TypeMismatch` / `UniverseMismatch` |
| `neg_07` – `neg_09` | Non-strictly-positive inductives (`(Bad -> Prop) -> Bad`, double negation, self-occurrence in recursive field index) | `FragKernelRejected` (`InvalidInductive`) | `NonPositiveInductive` |
| `neg_10` – `neg_12` | `Prop -> Type` large elimination violations (`Or.rec.{1}`, `Exists.rec.{1,1}`, `Or.rec` with `Type 0` motive) | `FragKernelRejected` (`UniverseError` / `TypeMismatch`) | `PropLargeElim` / `TypeMismatch` |
| `neg_13` – `neg_16` | Type mismatches (application arg, non-Sort lambda domain, let value, false theorem `0 = 1`) | `FragKernelRejected` (`TypeMismatch` / `ExpectedSort`) | `TypeMismatch` |
| `neg_17` | Non-terminating `Fix` (`loop n := loop n`) | `FragOutOfFragment` | `NonTerminatingFix` |
| `neg_18` – `neg_20` | Bogus recursor motive, bogus base minor premise, bogus step minor missing IH | `FragKernelRejected` (`TypeMismatch`) | `TypeMismatch` |
| `neg_21` – `neg_23`, `neg_25` – `neg_27` | Dangling `sorryAx` ref, duplicate decl, tampered SHA-256, loose `BVar 0`, non-uniform param, forged ill-typed `Axiom` | `FragKernelRejected` / `FragTamperedHash` / `FragForbiddenAxiom` | `UnknownConst` / `InvalidInput` / `DigestMismatch` / `UnboundBVar` / `TypeMismatch` |
| `neg_24`, `neg_28` | Out-of-fragment construct smuggling (`Proj`, `Quot`) with valid SHA-256 | `FragOutOfFragment` | `InvalidFormat` |
| `neg_29`, `neg_30` | Lean-4-only reductions disabled in common fragment (`Unit`-like eta, K-reduction) | `FragKernelRejected` (`TypeMismatch`) | `TypeMismatch` |
| `neg_31` – `neg_34` | Self-referential cyclic def (`loop := loop`), forged `Taut.sorry` axiom, `K3` ctor return universe mismatch, forged `0 = 1` `Eq.refl` proof step | `FragKernelRejected` / `FragForbiddenAxiom` | `UnknownConst` / `TypeMismatch` / `ForbiddenAxiom` |

---

## 5. Documented `taut-kernel` Findings Discovered During Alignment Audit

During the cross-kernel audit of `taut/packages/taut-kernel/dep_*.taut` against `taut-lean/lean_kernel/`, **7 soundness/policy gaps (`K1`–`K6`, `K8`)** and **1 level-completeness difference (`K7`)** were identified and empirically verified live (`taut-lean` rejects all 7 invalid probes fail-closed; `taut-kernel` currently accepts them):

1. **`K1` (Soundness — `Sort u` impredicative field bypass, `dep_inductive.taut:204,421`)**: `is_prop` is computed as `!is_definitely_nonzero(sort_level)`, which is `true` for `Param("u")`. Line 421 then skips constructor-field universe containment (`if !is_prop && !leq(fsort, sort_level)`), allowing `Ind K1Bad.{u} : Sort u` with `K1Bad.mk : Type 0 -> K1Bad.{u}` (violating predicativity at `u = 1`). Fix in `taut-kernel`: separate `is_true_prop = (node(sort_level).tag == Zero)` (for field predicativity) from `!is_definitely_nonzero` (for large-elim conservatism).
2. **`K2` (Well-formedness — undeclared/duplicate universe params, `dep_check.taut`, `dep_inductive.taut`)**: `taut-kernel` does not check that every `Level.Param` occurring in a declaration is bound in `level_params`, nor that `level_params` has no duplicates (`Def k2_bad : Sort (u+1) := Sort u` with `level_params = []` is accepted).
3. **`K3` (Soundness — constructor return-head universe arguments ignored, `dep_inductive.taut:457`)**: `Some((rn, _))` ignores universe arguments on the constructor return head, accepting `Ind K3U.{u} : Type u` with `K3U.mk : K3U.{u+1}`.
4. **`K4` (Well-formedness — intra-inductive duplicate constructor names, `dep_inductive.taut:233,575`)**: `has_entry(ctor.name)` runs before any constructors of the inductive are inserted, accepting two identically-named constructors `K4.mk` in one inductive (and not checking pre-existing `I.rec` collisions).
5. **`K5` (Policy — `DepBundleCodec` lacks `no-sorry` / axiom-policy gate, `dep_codec.taut:369`, `dep_check.taut:987`)**: `DepBundleCodec.audit_bundle` accepts arbitrary well-typed `Axiom` declarations including `Axiom sorryAx : ∀ (P : Prop), P`.
6. **`K6` (Well-formedness — `is_theorem: true` does not require `ty : Prop`, `dep_check.taut:1019`)**: `add_def` accepts `is_theorem = true` with `ty = Nat : Type 0`.
7. **`K7` (Completeness — conservative `IMax`/`Succ`-over-`Max` normalization, `dep_level.taut:244-370`)**: `taut-kernel` does not prove `IMax(0, u) = u`, `IMax(1, u) = u`, or `Succ(Max(u, v)) = Max(Succ u, Succ v)` (soundly conservative; kept outside `taut-cic-fragment-v1` shared laws).
8. **`K8` (Positivity — inductive self-occurrence in constructor return index, `dep_inductive.taut:450-472`)**: `dep_inductive.taut` does not forbid `decl.name` in `ret_indices`, accepting `Ind SelfIdx : Prop -> Prop` with `SelfIdx.mk : SelfIdx (SelfIdx True)`.
