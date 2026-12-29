/-!
# Tier-3 Borrow-Free 64-Bit SWAR Scanners & Dynamic Work-Stealing Kernel Soundness
(`proofs/lean4/SwarAndParallelSoundness.lean`)

Machine-checked Lean 4 (`v4.36.0`, zero Mathlib, `0 sorry`, strictly standard axioms
`[propext, Classical.choice, Quot.sound]` — ZERO `Lean.ofReduceBool` / `Lean.trustCompiler`)
formal verification of `taut-lean` Tier-3 Extreme Velocity accelerators:

1. **Borrow-Free 64-Bit SWAR Lane Algebra** (`formal_base/swar_scan.taut`):
   - Zero cross-lane carry/borrow addition across all `2^64` words (`thm_swar_add_no_carry`).
   - Exact per-lane MSB masks for `swar64_has_zero_byte`, `swar64_has_byte`,
     `swar64_has_lt_const`, `swar64_has_lt_0x20`, `swar64_json_str_stop_mask`,
     `swar64_json_key_stop_mask`, `swar64_json_ws_mask`, `swar64_hws_mask`,
     `swar64_ascii_range_mask`, case-folded `swar64_ascii_alpha_mask` (`b ||| 0x20`),
     `swar64_ascii_digit_mask`, `swar64_ascii_ident_mask`, `swar64_lean_ident_cont_mask`,
     exact complement `(~m) &&& HI8`, minimal `firstMatchLane` (`ctz >> 3`),
     maximal `lastMatchLane` (`7 - (clz >> 3)`), and prefix-masked newline counting.
2. **SWAR vs Scalar Streaming Scanner Equivalence** (`formal_base/ndjson.taut`,
   `lean_front/lexer_swar.taut`):
   - Exact bit-for-bit equivalence between 8-byte SWAR scans (with arbitrary `len % 8 == 0..7`
     tails) and scalar byte-by-byte reference scans for JSON whitespace, unescaped JSON
     string runs, NDJSON forward/backward `\n` framing, Lean identifiers, decimal digits,
     `--` ASCII line comments, and plain ASCII `.lean` string literals.
3. **Deterministic Dynamic Work-Stealing Multi-Core Verification & Fast Hash-Consing**
   (`lean_kernel/parallel.taut`, `lean_kernel/expr.taut`):
   - Completeness of 4-bucket LPT scheduling and adaptive dynamic chunk partitioning.
   - Soundness of atomic `globalMinFail` early pruning (`threads=1 == threads=N` exact
     verdict and exact lowest failing declaration index; fail-closed on any single error).
   - Single-comparison generation+fingerprint fast path soundness in `ExprArena.alloc_packed`.
-/

namespace SwarAndParallelSoundness

-- =========================================================================
-- 1. Borrow-Free 64-Bit SWAR Lane Algebra (Zero Cross-Lane Carry/Borrow)
-- =========================================================================

def SWAR_ONE : Nat := 0x0101010101010101
def SWAR_LO7 : Nat := 0x7F7F7F7F7F7F7F7F
def SWAR_HI8 : Nat := 0x8080808080808080
def SWAR_U64 : Nat := 18446744073709551616

/-- Extracts little-endian byte lane `k` (`0 ≤ k < 8`) from a 64-bit word `w`. -/
def getLane (w k : Nat) : Nat := (w / 256 ^ k) % 256

/-- Replicates byte `c` across all 8 lanes (`c * 0x0101010101010101`). -/
def swarSplat (c : Nat) : Nat := (c % 256) * SWAR_ONE

/-- 64-bit bitwise complement `~w mod 2^64`. -/
def not64 (w : Nat) : Nat := (SWAR_U64 - 1) - (w % SWAR_U64)

theorem thm_getLane_lt_256 (w k : Nat) : getLane w k < 256 := by
  unfold getLane
  exact Nat.mod_lt _ (by omega)

/-- Fundamental byte-lane split: any `w` decomposes uniquely into low byte + upper lanes. -/
private theorem getLane_succ (w k : Nat) :
    getLane w (k + 1) = getLane (w / 256) k := by
  unfold getLane
  rw [Nat.pow_succ, Nat.mul_comm (256 ^ k) 256, ← Nat.div_div_eq_div_mul]

/-- Zero cross-lane carry/borrow addition theorem: if every lane `0..k` sums to `< 256`,
    then addition of packed words adds lane `k` with ZERO incoming carry from lanes `< k`. -/
theorem thm_swar_add_no_carry_gen (k : Nat) :
    ∀ a b : Nat,
      (∀ j ≤ k, getLane a j + getLane b j < 256) →
      getLane (a + b) k = getLane a k + getLane b k := by
  induction k with
  | zero =>
    intro a b h
    have h0 := h 0 (Nat.le_refl 0)
    unfold getLane at h0 ⊢
    simp only [Nat.pow_zero, Nat.div_one] at h0 ⊢
    omega
  | succ k ih =>
    intro a b h
    have h0 := h 0 (Nat.zero_le _)
    unfold getLane at h0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv : (a + b) / 256 = a / 256 + b / 256 := by omega
    rw [getLane_succ, hdiv]
    have hsub : ∀ j ≤ k, getLane (a / 256) j + getLane (b / 256) j < 256 := by
      intro j hj
      rw [← getLane_succ, ← getLane_succ]
      exact h (j + 1) (Nat.succ_le_succ hj)
    have hrec := ih (a / 256) (b / 256) hsub
    rw [← getLane_succ, ← getLane_succ] at hrec
    exact hrec

/-- Specialized 8-lane zero-carry addition theorem across all 64-bit words. -/
theorem thm_swar_add_no_carry (a b : Nat) (k : Nat) (hk : k < 8)
    (h : ∀ j < 8, getLane a j + getLane b j < 256) :
    getLane (a + b) k = getLane a k + getLane b k :=
  thm_swar_add_no_carry_gen k a b (fun j hj => h j (by omega))

private theorem lane_cons_zero (a b : Nat) (ha : a < 256) :
    getLane (a + 256 * b) 0 = a := by
  unfold getLane
  simp only [Nat.pow_zero, Nat.div_one]
  omega

private theorem lane_cons_succ (a b k : Nat) (ha : a < 256) :
    getLane (a + 256 * b) (k + 1) = getLane b k := by
  rw [getLane_succ]
  have hd : (a + 256 * b) / 256 = b := by omega
  rw [hd]

/-- Exact lane value of `swarSplat c` for all `c < 256` and all lanes `k < 8`. -/
theorem thm_swar_splat_lane (c k : Nat) (hc : c < 256) (hk : k < 8) :
    getLane (swarSplat c) k = c := by
  unfold swarSplat SWAR_ONE
  have hcm : c % 256 = c := Nat.mod_eq_of_lt hc
  rw [hcm]
  have h0 : c * 0x0101010101010101 =
      c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * (c + 256 * c)))))) := by omega
  rw [h0]
  match k with
  | 0 => exact lane_cons_zero _ _ hc
  | 1 => rw [lane_cons_succ _ _ 0 hc]; exact lane_cons_zero _ _ hc
  | 2 => rw [lane_cons_succ _ _ 1 hc, lane_cons_succ _ _ 0 hc]; exact lane_cons_zero _ _ hc
  | 3 => rw [lane_cons_succ _ _ 2 hc, lane_cons_succ _ _ 1 hc, lane_cons_succ _ _ 0 hc]; exact lane_cons_zero _ _ hc
  | 4 => rw [lane_cons_succ _ _ 3 hc, lane_cons_succ _ _ 2 hc, lane_cons_succ _ _ 1 hc, lane_cons_succ _ _ 0 hc]; exact lane_cons_zero _ _ hc
  | 5 => rw [lane_cons_succ _ _ 4 hc, lane_cons_succ _ _ 3 hc, lane_cons_succ _ _ 2 hc, lane_cons_succ _ _ 1 hc, lane_cons_succ _ _ 0 hc]; exact lane_cons_zero _ _ hc
  | 6 => rw [lane_cons_succ _ _ 5 hc, lane_cons_succ _ _ 4 hc, lane_cons_succ _ _ 3 hc, lane_cons_succ _ _ 2 hc, lane_cons_succ _ _ 1 hc, lane_cons_succ _ _ 0 hc]; exact lane_cons_zero _ _ hc
  | 7 =>
    rw [lane_cons_succ _ _ 6 hc, lane_cons_succ _ _ 5 hc, lane_cons_succ _ _ 4 hc,
        lane_cons_succ _ _ 3 hc, lane_cons_succ _ _ 2 hc, lane_cons_succ _ _ 1 hc, lane_cons_succ _ _ 0 hc]
    unfold getLane; simp only [Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt hc

theorem thm_swar_lo7_lane (k : Nat) (hk : k < 8) : getLane SWAR_LO7 k = 127 := by
  have h : SWAR_LO7 = swarSplat 127 := rfl
  rw [h]
  exact thm_swar_splat_lane 127 k (by omega) hk

theorem thm_swar_hi8_lane (k : Nat) (hk : k < 8) : getLane SWAR_HI8 k = 128 := by
  have h : SWAR_HI8 = swarSplat 128 := rfl
  rw [h]
  exact thm_swar_splat_lane 128 k (by omega) hk

/-- Bitwise operations on `Nat` are strictly byte-lane-local (zero cross-lane interaction). -/
private theorem testBit_getLane (w k i : Nat) (hi : i < 8) :
    (getLane w k).testBit i = w.testBit (8 * k + i) := by
  unfold getLane
  have hpow : 256 ^ k = 2 ^ (8 * k) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  rw [hpow, show (256 : Nat) = 2 ^ 8 by rfl, Nat.testBit_mod_two_pow]
  simp only [hi, decide_true, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

private theorem pow2_ge_256_of_ge8 (i : Nat) (hi : ¬ i < 8) : 256 ≤ 2 ^ i := by
  have h8 : 8 ≤ i := Nat.le_of_not_lt hi
  have hp := Nat.pow_le_pow_right (n := 2) (by omega) h8
  simpa using hp

theorem thm_getLane_and (a b k : Nat) :
    getLane (a &&& b) k = getLane a k &&& getLane b k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [testBit_getLane _ _ _ hi, Nat.testBit_and, Nat.testBit_and,
        testBit_getLane _ _ _ hi, testBit_getLane _ _ _ hi]
  · have h256 := pow2_ge_256_of_ge8 i hi
    have h1 : getLane (a &&& b) k < 2 ^ i := Nat.lt_of_lt_of_le (thm_getLane_lt_256 _ _) h256
    have h2 : getLane a k < 2 ^ i := Nat.lt_of_lt_of_le (thm_getLane_lt_256 _ _) h256
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_and, Nat.testBit_lt_two_pow h2, Bool.false_and]

theorem thm_getLane_or (a b k : Nat) :
    getLane (a ||| b) k = getLane a k ||| getLane b k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [testBit_getLane _ _ _ hi, Nat.testBit_or, Nat.testBit_or,
        testBit_getLane _ _ _ hi, testBit_getLane _ _ _ hi]
  · have h256 := pow2_ge_256_of_ge8 i hi
    have h1 : getLane (a ||| b) k < 2 ^ i := Nat.lt_of_lt_of_le (thm_getLane_lt_256 _ _) h256
    have h2 : getLane a k < 2 ^ i := Nat.lt_of_lt_of_le (thm_getLane_lt_256 _ _) h256
    have h3 : getLane b k < 2 ^ i := Nat.lt_of_lt_of_le (thm_getLane_lt_256 _ _) h256
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_or, Nat.testBit_lt_two_pow h2,
        Nat.testBit_lt_two_pow h3, Bool.false_or]

theorem thm_getLane_xor (a b k : Nat) :
    getLane (a ^^^ b) k = getLane a k ^^^ getLane b k := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · rw [testBit_getLane _ _ _ hi, Nat.testBit_xor, Nat.testBit_xor,
        testBit_getLane _ _ _ hi, testBit_getLane _ _ _ hi]
  · have h256 := pow2_ge_256_of_ge8 i hi
    have h1 : getLane (a ^^^ b) k < 2 ^ i := Nat.lt_of_lt_of_le (thm_getLane_lt_256 _ _) h256
    have h2 : getLane a k < 2 ^ i := Nat.lt_of_lt_of_le (thm_getLane_lt_256 _ _) h256
    have h3 : getLane b k < 2 ^ i := Nat.lt_of_lt_of_le (thm_getLane_lt_256 _ _) h256
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_xor, Nat.testBit_lt_two_pow h2,
        Nat.testBit_lt_two_pow h3]
    rfl

/-- 64-bit complement acts lane-by-lane as `255 - getLane w k` for every lane `k < 8`. -/
theorem thm_getLane_not64 (w k : Nat) (hk : k < 8) :
    getLane (not64 w) k = 255 - getLane w k := by
  unfold not64 SWAR_U64 getLane
  match k with
  | 0 => change ((18446744073709551615 - w % 18446744073709551616) / 1) % 256 = 255 - (w / 1) % 256; omega
  | 1 => change ((18446744073709551615 - w % 18446744073709551616) / 256) % 256 = 255 - (w / 256) % 256; omega
  | 2 => change ((18446744073709551615 - w % 18446744073709551616) / 65536) % 256 = 255 - (w / 65536) % 256; omega
  | 3 => change ((18446744073709551615 - w % 18446744073709551616) / 16777216) % 256 = 255 - (w / 16777216) % 256; omega
  | 4 => change ((18446744073709551615 - w % 18446744073709551616) / 4294967296) % 256 = 255 - (w / 4294967296) % 256; omega
  | 5 => change ((18446744073709551615 - w % 18446744073709551616) / 1099511627776) % 256 = 255 - (w / 1099511627776) % 256; omega
  | 6 => change ((18446744073709551615 - w % 18446744073709551616) / 281474976710656) % 256 = 255 - (w / 281474976710656) % 256; omega
  | 7 => change ((18446744073709551615 - w % 18446744073709551616) / 72057594037927936) % 256 = 255 - (w / 72057594037927936) % 256; omega

-- Fast O(1) algebraic byte primitives (0 extra axioms, 0 recursion blowup).
private theorem byte_testBit7_exact (x : Nat) (hx : x < 256) :
    x.testBit 7 = decide (128 ≤ x) := by
  unfold Nat.testBit
  rw [Nat.shiftRight_eq_div_pow]
  change ((1 &&& x / 128) != 0) = decide (128 ≤ x)
  by_cases h : 128 ≤ x
  · have hd : x / 128 = 1 := by omega
    rw [hd]; simp [h]
  · have hd : x / 128 = 0 := by omega
    rw [hd]; simp [h]

private theorem byte_hi8_exact (x : Nat) (hx : x < 256) :
    x &&& 128 = if 128 ≤ x then 128 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i = 7
  · subst hi
    rw [Nat.testBit_and, byte_testBit7_exact x hx]
    by_cases h : 128 ≤ x <;> simp [h]
  · have h128 : (128 : Nat).testBit i = false := by
      rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
      · match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by omega) hgt))
    rw [Nat.testBit_and, h128, Bool.and_false]
    by_cases h : 128 ≤ x <;> simp [h, h128]

private theorem byte_has_zero_exact (b : Nat) (hb : b < 256) :
    (255 - (((b &&& 127) + 127) ||| b)) &&& 128 = if b = 0 then 128 else 0 := by
  have hb_and : b &&& 127 = b % 128 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hsum_lt256 : (b &&& 127) + 127 < 256 := by omega
  have h_or_lt : (((b &&& 127) + 127) ||| b) < 256 := by
    have hlt := Nat.or_lt_two_pow (x := (b &&& 127) + 127) (y := b) (n := 8) (by omega) (by omega)
    simpa using hlt
  rw [byte_hi8_exact _ (by omega)]
  by_cases hbz : b = 0
  · subst hbz; decide
  · have hor_bit7 : ((((b &&& 127) + 127) ||| b)).testBit 7 = true := by
      rw [Nat.testBit_or, byte_testBit7_exact _ hsum_lt256, byte_testBit7_exact b hb]
      by_cases hge : 128 ≤ b
      · simp [hge]
      · have hs : 128 ≤ (b &&& 127) + 127 := by omega
        simp [hs]
    rw [byte_testBit7_exact _ h_or_lt, decide_eq_true_eq] at hor_bit7
    have hnot : ¬ (128 ≤ 255 - (((b &&& 127) + 127) ||| b)) := by omega
    simp [hbz, hnot]

private theorem nat_xor_eq_zero_iff (a b : Nat) : (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi : (a ^^^ b).testBit i = (0 : Nat).testBit i := by rw [h]
    rw [Nat.testBit_xor, Nat.zero_testBit] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢
  · intro h
    subst h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> rfl

/-- Exact lane-level specification of `formal_base/swar_scan.taut::swar64_has_zero_byte`. -/
def swar64HasZeroByte (w : Nat) : Nat :=
  not64 (((w &&& SWAR_LO7) + SWAR_LO7) ||| w) &&& SWAR_HI8

/-- Borrow-free `swar64_has_zero_byte` is 100% exact on every lane `k < 8` across ALL `2^64` words! -/
theorem thm_swar64_has_zero_byte_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64HasZeroByte w) k = if getLane w k = 0 then 128 else 0 := by
  unfold swar64HasZeroByte
  rw [thm_getLane_and, thm_swar_hi8_lane k hk, thm_getLane_not64 _ k hk, thm_getLane_or]
  have hnc : ∀ j < 8, getLane (w &&& SWAR_LO7) j + getLane SWAR_LO7 j < 256 := by
    intro j hj
    rw [thm_getLane_and, thm_swar_lo7_lane j hj]
    have hmod : getLane w j &&& 127 = getLane w j % 128 := by
      rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [thm_swar_add_no_carry _ _ k hk hnc, thm_getLane_and, thm_swar_lo7_lane k hk]
  exact byte_has_zero_exact (getLane w k) (thm_getLane_lt_256 w k)

/-- Exact lane-level specification of `formal_base/swar_scan.taut::swar64_has_byte`. -/
def swar64HasByte (w c : Nat) : Nat :=
  swar64HasZeroByte (w ^^^ swarSplat c)

/-- Borrow-free `swar64_has_byte` is 100% exact on every lane `k < 8` across ALL `2^64` words! -/
theorem thm_swar64_has_byte_exact (w c k : Nat) (hc : c < 256) (hk : k < 8) :
    getLane (swar64HasByte w c) k = if getLane w k = c then 128 else 0 := by
  unfold swar64HasByte
  rw [thm_swar64_has_zero_byte_exact _ k hk, thm_getLane_xor, thm_swar_splat_lane c k hc hk]
  have hiff := nat_xor_eq_zero_iff (getLane w k) c
  by_cases heq : getLane w k = c
  · simp [heq]
  · have hnz : getLane w k ^^^ c ≠ 0 := fun h => heq (hiff.mp h)
    simp [heq, hnz]

/-- Exact lane-level specification of `formal_base/swar_scan.taut::swar64_has_lt_const` (`1 ≤ n ≤ 128`). -/
def swar64HasLtConst (w n : Nat) : Nat :=
  not64 (((w &&& SWAR_LO7) + swarSplat (128 - n)) ||| w) &&& SWAR_HI8

/-- Exact lane-level specification of `formal_base/swar_scan.taut::swar64_has_lt_0x20`. -/
def swar64HasLt20 (w : Nat) : Nat := swar64HasLtConst w 32

private theorem byte_has_lt_const_exact (b n : Nat) (hb : b < 256) (hn1 : 1 ≤ n) (hn2 : n ≤ 128) :
    (255 - (((b &&& 127) + (128 - n)) ||| b)) &&& 128 = if b < n then 128 else 0 := by
  have hb_and : b &&& 127 = b % 128 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hsum_lt256 : (b &&& 127) + (128 - n) < 256 := by omega
  have h_or_lt : (((b &&& 127) + (128 - n)) ||| b) < 256 := by
    have hlt := Nat.or_lt_two_pow (x := (b &&& 127) + (128 - n)) (y := b) (n := 8) (by omega) (by omega)
    simpa using hlt
  rw [byte_hi8_exact _ (by omega)]
  by_cases hlt : b < n
  · have hsum_lt128 : (b &&& 127) + (128 - n) < 128 := by omega
    have hor_lt128 : (((b &&& 127) + (128 - n)) ||| b) < 128 := by
      have h := Nat.or_lt_two_pow (x := (b &&& 127) + (128 - n)) (y := b) (n := 7) (by omega) (by omega)
      simpa using h
    have hge : 128 ≤ 255 - (((b &&& 127) + (128 - n)) ||| b) := by omega
    simp [hlt, hge]
  · have hor_bit7 : ((((b &&& 127) + (128 - n)) ||| b)).testBit 7 = true := by
      rw [Nat.testBit_or, byte_testBit7_exact _ hsum_lt256, byte_testBit7_exact b hb]
      by_cases hge : 128 ≤ b
      · simp [hge]
      · have hs : 128 ≤ (b &&& 127) + (128 - n) := by omega
        simp [hs]
    rw [byte_testBit7_exact _ h_or_lt, decide_eq_true_eq] at hor_bit7
    have hnot : ¬ (128 ≤ 255 - (((b &&& 127) + (128 - n)) ||| b)) := by omega
    simp [hlt, hnot]

/-- Borrow-free `swar64_has_lt_const` is 100% exact on every lane `k < 8` for all `1 ≤ n ≤ 128`! -/
theorem thm_swar64_has_lt_const_exact (w n k : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ 128) (hk : k < 8) :
    getLane (swar64HasLtConst w n) k = if getLane w k < n then 128 else 0 := by
  unfold swar64HasLtConst
  rw [thm_getLane_and, thm_swar_hi8_lane k hk, thm_getLane_not64 _ k hk, thm_getLane_or]
  have hnc : ∀ j < 8, getLane (w &&& SWAR_LO7) j + getLane (swarSplat (128 - n)) j < 256 := by
    intro j hj
    rw [thm_getLane_and, thm_swar_lo7_lane j hj, thm_swar_splat_lane (128 - n) j (by omega) hj]
    have hmod : getLane w j &&& 127 = getLane w j % 128 := by
      rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [thm_swar_add_no_carry _ _ k hk hnc, thm_getLane_and, thm_swar_lo7_lane k hk,
      thm_swar_splat_lane (128 - n) k (by omega) hk]
  exact byte_has_lt_const_exact (getLane w k) n (thm_getLane_lt_256 w k) hn1 hn2

/-- Borrow-free `swar64_has_lt_0x20` detects RFC 8259 unescaped control bytes `< 0x20` exactly! -/
theorem thm_swar64_has_lt_0x20_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64HasLt20 w) k = if getLane w k < 32 then 128 else 0 :=
  thm_swar64_has_lt_const_exact w 32 k (by omega) (by omega) hk

/-- Helper: bitwise OR of two lane-MSB masks `{0, 128}` equals disjunction. -/
private theorem msb_or_exact (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 128 else 0) ||| (if q then 128 else 0)) = if (p ∨ q) then 128 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

/-- Helper: complement of a lane-MSB mask `{0, 128}` masked with `128` equals negation. -/
private theorem msb_not_exact (p : Prop) [Decidable p] :
    ((255 - (if p then 128 else 0)) &&& 128) = if ¬ p then 128 else 0 := by
  by_cases hp : p <;> simp [hp]

/-- Exact lane-level specification of `swar64_json_str_stop_mask`: `"` (34), `\` (92), or `< 0x20`. -/
def swar64JsonStrStop (w : Nat) : Nat :=
  swar64HasByte w 34 ||| swar64HasByte w 92 ||| swar64HasLt20 w

theorem thm_swar64_json_str_stop_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64JsonStrStop w) k =
      if (getLane w k = 34 ∨ getLane w k = 92 ∨ getLane w k < 32) then 128 else 0 := by
  unfold swar64JsonStrStop
  rw [thm_getLane_or, thm_getLane_or,
      thm_swar64_has_byte_exact w 34 k (by omega) hk,
      thm_swar64_has_byte_exact w 92 k (by omega) hk,
      thm_swar64_has_lt_0x20_exact w k hk,
      msb_or_exact, msb_or_exact]
  by_cases h1 : getLane w k = 34 <;> by_cases h2 : getLane w k = 92 <;> by_cases h3 : getLane w k < 32 <;>
    simp [h1, h2, h3]

/-- Exact lane-level specification of `swar64_json_key_stop_mask`: `"` (34) or `\` (92). -/
def swar64JsonKeyStop (w : Nat) : Nat :=
  swar64HasByte w 34 ||| swar64HasByte w 92

theorem thm_swar64_json_key_stop_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64JsonKeyStop w) k =
      if (getLane w k = 34 ∨ getLane w k = 92) then 128 else 0 := by
  unfold swar64JsonKeyStop
  rw [thm_getLane_or,
      thm_swar64_has_byte_exact w 34 k (by omega) hk,
      thm_swar64_has_byte_exact w 92 k (by omega) hk,
      msb_or_exact]

/-- Exact lane-level specification of `swar64_json_ws_mask` (`' '`, `'\t'`, `'\r'`, `'\n'`). -/
def swar64JsonWsMask (w : Nat) : Nat :=
  swar64HasByte w 32 ||| swar64HasByte w 9 ||| swar64HasByte w 13 ||| swar64HasByte w 10

theorem thm_swar64_json_ws_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64JsonWsMask w) k =
      if (getLane w k = 32 ∨ getLane w k = 9 ∨ getLane w k = 13 ∨ getLane w k = 10) then 128 else 0 := by
  unfold swar64JsonWsMask
  rw [thm_getLane_or, thm_getLane_or, thm_getLane_or,
      thm_swar64_has_byte_exact w 32 k (by omega) hk,
      thm_swar64_has_byte_exact w 9 k (by omega) hk,
      thm_swar64_has_byte_exact w 13 k (by omega) hk,
      thm_swar64_has_byte_exact w 10 k (by omega) hk,
      msb_or_exact, msb_or_exact, msb_or_exact]
  by_cases h1 : getLane w k = 32 <;> by_cases h2 : getLane w k = 9 <;>
    by_cases h3 : getLane w k = 13 <;> by_cases h4 : getLane w k = 10 <;>
    simp [h1, h2, h3, h4]

/-- Exact lane-level specification of `swar64_hws_mask` (`' '`, `'\t'`, `'\r'`). -/
def swar64HwsMask (w : Nat) : Nat :=
  swar64HasByte w 32 ||| swar64HasByte w 9 ||| swar64HasByte w 13

theorem thm_swar64_hws_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64HwsMask w) k =
      if (getLane w k = 32 ∨ getLane w k = 9 ∨ getLane w k = 13) then 128 else 0 := by
  unfold swar64HwsMask
  rw [thm_getLane_or, thm_getLane_or,
      thm_swar64_has_byte_exact w 32 k (by omega) hk,
      thm_swar64_has_byte_exact w 9 k (by omega) hk,
      thm_swar64_has_byte_exact w 13 k (by omega) hk,
      msb_or_exact, msb_or_exact]
  by_cases h1 : getLane w k = 32 <;> by_cases h2 : getLane w k = 9 <;> by_cases h3 : getLane w k = 13 <;>
    simp [h1, h2, h3]

/-- Exact lane-level specification of `swar64_ascii_range_mask` (`1 ≤ lo ≤ hi ≤ 127`). -/
def swar64AsciiRangeMask (w lo hi : Nat) : Nat :=
  let w7 := w &&& SWAR_LO7
  let ascii := not64 w &&& SWAR_HI8
  let geLo := (w7 + swarSplat (128 - lo)) &&& ascii
  let gtHi := (w7 + swarSplat (127 - hi)) &&& ascii
  geLo &&& not64 gtHi

private theorem byte_ascii_range_exact (b lo hi : Nat) (hb : b < 256)
    (hlo : 1 ≤ lo) (hhi : hi ≤ 127) (hle : lo ≤ hi) :
    let ascii := (255 - b) &&& 128
    let geLo := ((b &&& 127) + (128 - lo)) &&& ascii
    let gtHi := ((b &&& 127) + (127 - hi)) &&& ascii
    (geLo &&& (255 - gtHi)) = if (lo ≤ b ∧ b ≤ hi) then 128 else 0 := by
  have hb_and : b &&& 127 = b % 128 := by
    rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  dsimp only
  rw [byte_hi8_exact (255 - b) (by omega)]
  by_cases hasc : b < 128
  · have ha1 : 128 ≤ 255 - b := by omega
    simp only [ha1, ite_true]
    rw [byte_hi8_exact _ (by omega), byte_hi8_exact _ (by omega)]
    have hge_iff : (128 ≤ (b &&& 127) + (128 - lo)) ↔ (lo ≤ b) := by omega
    have hgt_iff : (128 ≤ (b &&& 127) + (127 - hi)) ↔ (hi < b) := by omega
    by_cases h1 : lo ≤ b <;> by_cases h2 : b ≤ hi
    · have ha : 128 ≤ (b &&& 127) + (128 - lo) := hge_iff.mpr h1
      have hb2 : ¬ (128 ≤ (b &&& 127) + (127 - hi)) := by omega
      simp [h1, h2, ha, hb2]
    · have ha : 128 ≤ (b &&& 127) + (128 - lo) := hge_iff.mpr h1
      have hb2 : 128 ≤ (b &&& 127) + (127 - hi) := hgt_iff.mpr (by omega)
      simp [h1, h2, ha, hb2]
    · have ha : ¬ (128 ≤ (b &&& 127) + (128 - lo)) := by omega
      simp [h1, ha]
    · have ha : ¬ (128 ≤ (b &&& 127) + (128 - lo)) := by omega
      simp [h1, ha]
  · have ha0 : ¬ (128 ≤ 255 - b) := by omega
    have hnot : ¬ (lo ≤ b ∧ b ≤ hi) := by omega
    simp [ha0, hnot]

/-- Borrow-free `swar64_ascii_range_mask` is 100% exact across all 8 lanes (`1 ≤ lo ≤ hi ≤ 127`)! -/
theorem thm_swar64_ascii_range_exact (w lo hi k : Nat)
    (hlo : 1 ≤ lo) (hhi : hi ≤ 127) (hle : lo ≤ hi) (hk : k < 8) :
    getLane (swar64AsciiRangeMask w lo hi) k =
      if (lo ≤ getLane w k ∧ getLane w k ≤ hi) then 128 else 0 := by
  unfold swar64AsciiRangeMask
  dsimp only
  have hnc1 : ∀ j < 8, getLane (w &&& SWAR_LO7) j + getLane (swarSplat (128 - lo)) j < 256 := by
    intro j hj
    rw [thm_getLane_and, thm_swar_lo7_lane j hj, thm_swar_splat_lane (128 - lo) j (by omega) hj]
    have hmod : getLane w j &&& 127 = getLane w j % 128 := by
      rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hnc2 : ∀ j < 8, getLane (w &&& SWAR_LO7) j + getLane (swarSplat (127 - hi)) j < 256 := by
    intro j hj
    rw [thm_getLane_and, thm_swar_lo7_lane j hj, thm_swar_splat_lane (127 - hi) j (by omega) hj]
    have hmod : getLane w j &&& 127 = getLane w j % 128 := by
      rw [show (127 : Nat) = 2 ^ 7 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [thm_getLane_and, thm_getLane_not64 _ k hk, thm_swar_hi8_lane k hk,
      thm_swar_add_no_carry _ _ k hk hnc1, thm_swar_add_no_carry _ _ k hk hnc2,
      thm_swar_lo7_lane k hk, thm_swar_splat_lane (128 - lo) k (by omega) hk,
      thm_swar_splat_lane (127 - hi) k (by omega) hk]
  exact byte_ascii_range_exact (getLane w k) lo hi (thm_getLane_lt_256 w k) hlo hhi hle

private theorem nat_or_32_eq (b : Nat) :
    b ||| 32 = if (b / 32) % 2 = 0 then b + 32 else b := by
  have h32 : ∀ i, (32 : Nat).testBit i = decide (i = 5) := by
    intro i
    by_cases hi : i = 5
    · subst hi; rfl
    · rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
      · match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
        | 3 => rfl
        | 4 => rfl
        | _ + 5 => omega
      · have h32lt : 32 < 2 ^ i :=
          Nat.lt_of_lt_of_le (show 32 < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by omega) (show 6 ≤ i by omega))
        simp [hi, Nat.testBit_lt_two_pow h32lt]
  have hb5 : b.testBit 5 = decide ((b / 32) % 2 = 1) := by
    unfold Nat.testBit
    rw [Nat.shiftRight_eq_div_pow]
    change ((1 &&& b / 32) != 0) = decide ((b / 32) % 2 = 1)
    have h1 : 1 &&& b / 32 = (b / 32) % 2 := by
      rw [Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [h1]
    by_cases hm : (b / 32) % 2 = 1
    · simp [hm]
    · have h0 : (b / 32) % 2 = 0 := by omega
      simp [h0]
  split
  · rename_i hz
    have hlo : b + 32 = b ^^^ 32 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, h32]
      by_cases hi : i = 5
      · subst hi
        have hbf : b.testBit 5 = false := by rw [hb5]; simp [hz]
        have hp5 : (b + 32).testBit 5 = true := by
          unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow]
          have hd : (b + 32) / 32 = b / 32 + 1 := by omega
          change ((1 &&& (b + 32) / 32) != 0) = true
          rw [hd, Nat.and_comm, show (1 : Nat) = 2 ^ 1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          have hm : (b / 32 + 1) % 2 = 1 := by omega
          rw [hm]; rfl
        rw [hp5, hbf]; rfl
      · rcases Nat.lt_or_gt_of_ne hi with hlt | hgt
        · simp only [hi, decide_false, Bool.bne_false]
          have hdiv : (b + 32) / 2 ^ i = b / 2 ^ i + 32 / 2 ^ i := by
            match i with
            | 0 => change (b + 32) / 1 = b / 1 + 32 / 1; omega
            | 1 => change (b + 32) / 2 = b / 2 + 32 / 2; omega
            | 2 => change (b + 32) / 4 = b / 4 + 32 / 4; omega
            | 3 => change (b + 32) / 8 = b / 8 + 32 / 8; omega
            | 4 => change (b + 32) / 16 = b / 16 + 32 / 16; omega
            | _ + 5 => omega
          have heven : (32 / 2 ^ i) % 2 = 0 := by
            match i with
            | 0 => rfl
            | 1 => rfl
            | 2 => rfl
            | 3 => rfl
            | 4 => rfl
            | _ + 5 => omega
          unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
          rw [Nat.and_comm 1 _, Nat.and_comm 1 _, show (1 : Nat) = 2 ^ 1 - 1 by rfl,
              Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
          have hmod : (b / 2 ^ i + 32 / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by omega
          rw [hmod]
        · simp only [hi, decide_false, Bool.bne_false]
          have h64 : 64 ∣ 2 ^ i := by
            have := Nat.pow_dvd_pow 2 (show 6 ≤ i by omega)
            simpa using this
          obtain ⟨q, hq⟩ := h64
          have hdiv : (b + 32) / 2 ^ i = b / 2 ^ i := by
            rw [hq, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
            have h64eq : (b + 32) / 64 = b / 64 := by omega
            rw [h64eq]
          unfold Nat.testBit; rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv]
    rw [hlo]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, Nat.testBit_xor, h32]
    by_cases hi : i = 5
    · subst hi
      have hbf : b.testBit 5 = false := by rw [hb5]; simp [hz]
      rw [hbf]; rfl
    · simp [hi]
  · rename_i hnz
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or, h32]
    by_cases hi : i = 5
    · subst hi
      have hm1 : (b / 32) % 2 = 1 := by omega
      have hbt : b.testBit 5 = true := by rw [hb5, hm1]; rfl
      rw [hbt]; rfl
    · simp [hi]

/-- Case-folding equivalence for SWAR ASCII letters: `(b ||| 0x20) ∈ ['a'..'z'] ↔ b ∈ ['A'..'Z'] ∪ ['a'..'z']`. -/
theorem thm_ascii_or20_alpha_iff (b : Nat) (hb : b < 256) :
    (97 ≤ (b ||| 32) ∧ (b ||| 32) ≤ 122) ↔ ((65 ≤ b ∧ b ≤ 90) ∨ (97 ≤ b ∧ b ≤ 122)) := by
  rw [nat_or_32_eq]
  split <;> omega

/-- Borrow-free case-folded ASCII alpha mask (`[A-Za-z]` in 1 range check via `w ||| 0x2020...`). -/
def swar64AsciiAlphaMask (w : Nat) : Nat :=
  swar64AsciiRangeMask (w ||| swarSplat 32) 97 122

theorem thm_swar64_ascii_alpha_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64AsciiAlphaMask w) k =
      if ((65 ≤ getLane w k ∧ getLane w k ≤ 90) ∨ (97 ≤ getLane w k ∧ getLane w k ≤ 122))
      then 128 else 0 := by
  unfold swar64AsciiAlphaMask
  rw [thm_swar64_ascii_range_exact _ 97 122 k (by omega) (by omega) (by omega) hk,
      thm_getLane_or, thm_swar_splat_lane 32 k (by omega) hk]
  have hiff := thm_ascii_or20_alpha_iff (getLane w k) (thm_getLane_lt_256 w k)
  by_cases hp : (65 ≤ getLane w k ∧ getLane w k ≤ 90) ∨ (97 ≤ getLane w k ∧ getLane w k ≤ 122)
  · simp [hp, hiff.mpr hp]
  · have hnp : ¬ (97 ≤ (getLane w k ||| 32) ∧ (getLane w k ||| 32) ≤ 122) := fun h => hp (hiff.mp h)
    simp [hp, hnp]

/-- Borrow-free ASCII decimal digit mask (`[0-9]`). -/
def swar64AsciiDigitMask (w : Nat) : Nat :=
  swar64AsciiRangeMask w 48 57

theorem thm_swar64_ascii_digit_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64AsciiDigitMask w) k =
      if (48 ≤ getLane w k ∧ getLane w k ≤ 57) then 128 else 0 :=
  thm_swar64_ascii_range_exact w 48 57 k (by omega) (by omega) (by omega) hk

/-- Borrow-free ASCII identifier mask (`[A-Za-z0-9_']`). -/
def swar64AsciiIdentMask (w : Nat) : Nat :=
  swar64AsciiAlphaMask w ||| swar64AsciiDigitMask w ||| swar64HasByte w 95 ||| swar64HasByte w 39

def isAsciiIdentByte (b : Nat) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) || b == 95 || b == 39

theorem thm_swar64_ascii_ident_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64AsciiIdentMask w) k = if isAsciiIdentByte (getLane w k) then 128 else 0 := by
  unfold swar64AsciiIdentMask isAsciiIdentByte
  rw [thm_getLane_or, thm_getLane_or, thm_getLane_or,
      thm_swar64_ascii_alpha_exact w k hk,
      thm_swar64_ascii_digit_exact w k hk,
      thm_swar64_has_byte_exact w 95 k (by omega) hk,
      thm_swar64_has_byte_exact w 39 k (by omega) hk,
      msb_or_exact, msb_or_exact, msb_or_exact]
  by_cases h1 : 65 ≤ getLane w k ∧ getLane w k ≤ 90 <;>
    by_cases h2 : 97 ≤ getLane w k ∧ getLane w k ≤ 122 <;>
    by_cases h3 : 48 ≤ getLane w k ∧ getLane w k ≤ 57 <;>
    by_cases h4 : getLane w k = 95 <;>
    by_cases h5 : getLane w k = 39 <;>
    simp [h1, h2, h3, h4, h5]

/-- Borrow-free Lean 4 ASCII identifier continuation mask (`[A-Za-z0-9_'!?]`). -/
def swar64LeanIdentContMask (w : Nat) : Nat :=
  swar64AsciiIdentMask w ||| swar64HasByte w 33 ||| swar64HasByte w 63

def isLeanAsciiIdentCont (b : Nat) : Bool :=
  isAsciiIdentByte b || b == 33 || b == 63

theorem thm_swar64_lean_ident_cont_exact (w k : Nat) (hk : k < 8) :
    getLane (swar64LeanIdentContMask w) k = if isLeanAsciiIdentCont (getLane w k) then 128 else 0 := by
  unfold swar64LeanIdentContMask isLeanAsciiIdentCont
  rw [thm_getLane_or, thm_getLane_or,
      thm_swar64_ascii_ident_exact w k hk,
      thm_swar64_has_byte_exact w 33 k (by omega) hk,
      thm_swar64_has_byte_exact w 63 k (by omega) hk,
      msb_or_exact, msb_or_exact]
  cases ha : isAsciiIdentByte (getLane w k) <;>
    by_cases hb : getLane w k = 33 <;>
    by_cases hc : getLane w k = 63 <;>
    simp [hb, hc]

/-- Exact complement of any lane-MSB mask (`(~m) &&& HI8`). -/
def swar64InvertMask (m : Nat) : Nat := not64 m &&& SWAR_HI8

theorem thm_swar64_invert_mask_exact (m : Nat) (P : Nat → Prop) [∀ k, Decidable (P k)]
    (h : ∀ k < 8, getLane m k = if P k then 128 else 0) (k : Nat) (hk : k < 8) :
    getLane (swar64InvertMask m) k = if ¬ P k then 128 else 0 := by
  unfold swar64InvertMask
  rw [thm_getLane_and, thm_getLane_not64 m k hk, thm_swar_hi8_lane k hk, h k hk]
  exact msb_not_exact (P k)

-- =========================================================================
-- 2. First-Match / Last-Match Lane Extraction & Prefix Newline POPCNT
-- =========================================================================

/-- Canonical first matching lane index in `0..7`, or `8` if all 8 lanes are `0`. -/
def firstMatchLaneAux (m : Nat) : Nat → Nat
  | 0 => 8
  | r + 1 =>
    let k := 7 - r
    if getLane m k ≠ 0 then k else firstMatchLaneAux m r

def firstMatchLane (m : Nat) : Nat := firstMatchLaneAux m 8

private theorem firstMatchLaneAux_spec (m : Nat) :
    ∀ r ≤ 8,
      firstMatchLaneAux m r ≤ 8 ∧
      (firstMatchLaneAux m r < 8 →
        8 - r ≤ firstMatchLaneAux m r ∧
        getLane m (firstMatchLaneAux m r) ≠ 0 ∧
        ∀ j, 8 - r ≤ j → j < firstMatchLaneAux m r → getLane m j = 0) ∧
      (firstMatchLaneAux m r = 8 → ∀ j, 8 - r ≤ j → j < 8 → getLane m j = 0) := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨by unfold firstMatchLaneAux; omega, ?_, ?_⟩
    · intro h; unfold firstMatchLaneAux at h; omega
    · intro _ j h1 h2; omega
  | succ r ih =>
    intro hr
    have ih' := ih (by omega)
    unfold firstMatchLaneAux
    dsimp only
    split
    · rename_i hz
      refine ⟨by omega, ?_, ?_⟩
      · intro _
        refine ⟨by omega, hz, ?_⟩
        intro j h1 h2; omega
      · intro h; omega
    · rename_i hz
      have hz0 : getLane m (7 - r) = 0 := Classical.not_not.mp hz
      refine ⟨ih'.1, ?_, ?_⟩
      · intro hlt
        obtain ⟨hlo, hne, hprev⟩ := ih'.2.1 hlt
        refine ⟨by omega, hne, ?_⟩
        intro j hj1 hj2
        by_cases hjeq : j = 7 - r
        · subst hjeq; exact hz0
        · exact hprev j (by omega) hj2
      · intro heq j hj1 hj2
        by_cases hjeq : j = 7 - r
        · subst hjeq; exact hz0
        · exact ih'.2.2 heq j (by omega) hj2

theorem thm_swar64_first_match_bounds (m : Nat) : firstMatchLane m ≤ 8 :=
  (firstMatchLaneAux_spec m 8 (Nat.le_refl 8)).1

theorem thm_swar64_first_match_hit_exact (m : Nat) (h : firstMatchLane m < 8) :
    getLane m (firstMatchLane m) ≠ 0 ∧
    ∀ j < firstMatchLane m, getLane m j = 0 := by
  obtain ⟨_, hne, hprev⟩ := (firstMatchLaneAux_spec m 8 (Nat.le_refl 8)).2.1 h
  exact ⟨hne, fun j hj => hprev j (by omega) hj⟩

theorem thm_swar64_first_match_miss_exact (m : Nat) (h : firstMatchLane m = 8) :
    ∀ j < 8, getLane m j = 0 := by
  have hall := (firstMatchLaneAux_spec m 8 (Nat.le_refl 8)).2.2 h
  exact fun j hj => hall j (by omega) hj

/-- Canonical last matching lane index in `0..7`, or `none` if all 8 lanes are `0`. -/
def lastMatchLaneAux (m : Nat) : Nat → Option Nat
  | 0 => none
  | k + 1 => if getLane m k ≠ 0 then some k else lastMatchLaneAux m k

def lastMatchLane (m : Nat) : Option Nat := lastMatchLaneAux m 8

private theorem lastMatchLaneAux_spec (m : Nat) :
    ∀ n ≤ 8,
      (∀ k, lastMatchLaneAux m n = some k →
        k < n ∧ getLane m k ≠ 0 ∧ ∀ j, k < j → j < n → getLane m j = 0) ∧
      (lastMatchLaneAux m n = none → ∀ j < n, getLane m j = 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · intro _ h; unfold lastMatchLaneAux at h; cases h
    · intro _ _ hj; omega
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    unfold lastMatchLaneAux
    split
    · rename_i hz
      refine ⟨?_, ?_⟩
      · intro k hk
        injection hk with hk
        subst hk
        exact ⟨by omega, hz, fun j h1 h2 => by omega⟩
      · intro h; cases h
    · rename_i hz
      have hz0 : getLane m n = 0 := Classical.not_not.mp hz
      refine ⟨?_, ?_⟩
      · intro k hk
        obtain ⟨hlt, hne, hafter⟩ := ih'.1 k hk
        refine ⟨by omega, hne, ?_⟩
        intro j hj1 hj2
        by_cases hjeq : j = n
        · subst hjeq; exact hz0
        · exact hafter j hj1 (by omega)
      · intro hnone j hj
        by_cases hjeq : j = n
        · subst hjeq; exact hz0
        · exact ih'.2 hnone j (by omega)

theorem thm_swar64_last_match_hit_exact (m k : Nat) (h : lastMatchLane m = some k) :
    k < 8 ∧ getLane m k ≠ 0 ∧ ∀ j, k < j → j < 8 → getLane m j = 0 :=
  (lastMatchLaneAux_spec m 8 (Nat.le_refl 8)).1 k h

theorem thm_swar64_last_match_miss_exact (m : Nat) (h : lastMatchLane m = none) :
    ∀ j < 8, getLane m j = 0 :=
  (lastMatchLaneAux_spec m 8 (Nat.le_refl 8)).2 h

/-- Prefix newline count over the first `k ≤ 8` lanes of a byte-lane MSB mask. -/
def countMaskLanes (m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countMaskLanes m n + (if getLane m n = 128 then 1 else 0)

def countByteLanes (w target : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countByteLanes w target n + (if getLane w n = target then 1 else 0)

theorem thm_swar64_nl_prefix_count_exact (w k : Nat) (hk : k ≤ 8) :
    countMaskLanes (swar64HasByte w 10) k = countByteLanes w 10 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold countMaskLanes countByteLanes
    rw [ih (by omega), thm_swar64_has_byte_exact w 10 k (by omega) (by omega)]
    by_cases h : getLane w k = 10 <;> simp [h]

-- =========================================================================
-- 3. SWAR vs Scalar Streaming Scanner Equivalence (Arbitrary Lengths!)
-- =========================================================================

/-- Packs 8 bytes starting at offset `pos` in little-endian order into a 64-bit word. -/
def readU64Le (bs : List Nat) (pos : Nat) : Nat :=
  let b i := bs.getD (pos + i) 0 % 256
  b 0 + 256 * (b 1 + 256 * (b 2 + 256 * (b 3 + 256 * (b 4 + 256 * (b 5 + 256 * (b 6 + 256 * b 7))))))

theorem thm_readU64Le_lane (bs : List Nat) (pos k : Nat) (hk : k < 8) :
    getLane (readU64Le bs pos) k = bs.getD (pos + k) 0 % 256 := by
  unfold readU64Le
  dsimp only
  have hlt : ∀ i, bs.getD (pos + i) 0 % 256 < 256 := fun _ => Nat.mod_lt _ (by omega)
  have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2; have h3 := hlt 3
  have h4 := hlt 4; have h5 := hlt 5; have h6 := hlt 6; have h7 := hlt 7
  match k with
  | 0 => exact lane_cons_zero _ _ h0
  | 1 => rw [lane_cons_succ _ _ 0 h0]; exact lane_cons_zero _ _ h1
  | 2 => rw [lane_cons_succ _ _ 1 h0, lane_cons_succ _ _ 0 h1]; exact lane_cons_zero _ _ h2
  | 3 => rw [lane_cons_succ _ _ 2 h0, lane_cons_succ _ _ 1 h1, lane_cons_succ _ _ 0 h2]; exact lane_cons_zero _ _ h3
  | 4 => rw [lane_cons_succ _ _ 3 h0, lane_cons_succ _ _ 2 h1, lane_cons_succ _ _ 1 h2, lane_cons_succ _ _ 0 h3]; exact lane_cons_zero _ _ h4
  | 5 => rw [lane_cons_succ _ _ 4 h0, lane_cons_succ _ _ 3 h1, lane_cons_succ _ _ 2 h2, lane_cons_succ _ _ 1 h3, lane_cons_succ _ _ 0 h4]; exact lane_cons_zero _ _ h5
  | 6 => rw [lane_cons_succ _ _ 5 h0, lane_cons_succ _ _ 4 h1, lane_cons_succ _ _ 3 h2, lane_cons_succ _ _ 2 h3, lane_cons_succ _ _ 1 h4, lane_cons_succ _ _ 0 h5]; exact lane_cons_zero _ _ h6
  | 7 =>
    rw [lane_cons_succ _ _ 6 h0, lane_cons_succ _ _ 5 h1, lane_cons_succ _ _ 4 h2,
        lane_cons_succ _ _ 3 h3, lane_cons_succ _ _ 2 h4, lane_cons_succ _ _ 1 h5, lane_cons_succ _ _ 0 h6]
    unfold getLane; simp only [Nat.pow_zero, Nat.div_one]; exact Nat.mod_eq_of_lt h7

/-- Scalar byte-by-byte reference scanner: advances while `pos < bs.length` and `pred (bs[pos])`. -/
def scalarScanWhile (pred : Nat → Bool) (bs : List Nat) (pos : Nat) : Nat :=
  if _ : pos < bs.length then
    if pred (bs.getD pos 0 % 256) then scalarScanWhile pred bs (pos + 1) else pos
  else
    pos
termination_by bs.length - pos

/-- 8-byte SWAR chunk scanner with scalar `< 8` tail: uses any exact lane-MSB `stopMask`
    satisfying `getLane (stopMask w) k = if !pred (getLane w k) then 128 else 0`. -/
def swarScanWhile (pred : Nat → Bool) (stopMask : Nat → Nat) (bs : List Nat) (pos : Nat) : Nat :=
  if _ : pos + 8 ≤ bs.length then
    let w := readU64Le bs pos
    let lane := firstMatchLane (stopMask w)
    if lane < 8 then
      pos + lane
    else
      swarScanWhile pred stopMask bs (pos + 8)
  else
    scalarScanWhile pred bs pos
termination_by bs.length - pos

private theorem scalarScanWhile_step_all_true (pred : Nat → Bool) (bs : List Nat)
    (pos n : Nat) (hbound : pos + n ≤ bs.length)
    (hall : ∀ j < n, pred (bs.getD (pos + j) 0 % 256) = true) :
    scalarScanWhile pred bs pos = scalarScanWhile pred bs (pos + n) := by
  induction n generalizing pos with
  | zero => simp
  | succ n ih =>
    rw [scalarScanWhile]
    have hlt : pos < bs.length := by omega
    have hp0 : pred (bs.getD pos 0 % 256) = true := by simpa using hall 0 (by omega)
    simp only [hlt, dite_true, hp0, ite_true]
    have hrec := ih (pos + 1) (by omega) (fun j hj => by
      have := hall (j + 1) (by omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    rw [hrec]
    congr 1
    omega

private theorem scalarScanWhile_stop_at (pred : Nat → Bool) (bs : List Nat)
    (pos lane : Nat) (hbound : pos + lane < bs.length)
    (hprev : ∀ j < lane, pred (bs.getD (pos + j) 0 % 256) = true)
    (hstop : pred (bs.getD (pos + lane) 0 % 256) = false) :
    scalarScanWhile pred bs pos = pos + lane := by
  rw [scalarScanWhile_step_all_true pred bs pos lane (by omega) hprev]
  unfold scalarScanWhile
  simp only [hbound, dite_true, hstop, Bool.false_eq_true, ite_false]

/-- Master SWAR-vs-Scalar Equivalence Theorem: for ANY byte predicate `pred` and ANY
    borrow-free 64-bit `stopMask` exact on all 8 lanes, `swarScanWhile` returns the
    EXACT same stop offset as `scalarScanWhile` across ALL byte buffers (all lengths & tails)! -/
theorem thm_swar_scan_while_equiv_scalar (pred : Nat → Bool) (stopMask : Nat → Nat)
    (hmask : ∀ w k, k < 8 → getLane (stopMask w) k = if !pred (getLane w k) then 128 else 0)
    (bs : List Nat) (pos : Nat) :
    swarScanWhile pred stopMask bs pos = scalarScanWhile pred bs pos := by
  unfold swarScanWhile
  split
  · rename_i h8
    dsimp only
    split
    · rename_i hlane
      obtain ⟨hne, hprev⟩ := thm_swar64_first_match_hit_exact (stopMask (readU64Le bs pos)) hlane
      have hstop_b : pred (bs.getD (pos + firstMatchLane (stopMask (readU64Le bs pos))) 0 % 256) = false := by
        have hm := hmask (readU64Le bs pos) (firstMatchLane (stopMask (readU64Le bs pos))) hlane
        rw [thm_readU64Le_lane bs pos _ hlane] at hm
        cases hp : pred (bs.getD (pos + firstMatchLane (stopMask (readU64Le bs pos))) 0 % 256)
        · rfl
        · rw [hp] at hm; simp at hm; exact False.elim (hne hm)
      have hprev_b : ∀ j < firstMatchLane (stopMask (readU64Le bs pos)),
          pred (bs.getD (pos + j) 0 % 256) = true := by
        intro j hj
        have hj8 : j < 8 := by omega
        have hm := hmask (readU64Le bs pos) j hj8
        rw [thm_readU64Le_lane bs pos j hj8] at hm
        have hz := hprev j hj
        cases hp : pred (bs.getD (pos + j) 0 % 256)
        · rw [hp] at hm; simp at hm; omega
        · rfl
      exact (scalarScanWhile_stop_at pred bs pos _ (by omega) hprev_b hstop_b).symm
    · rename_i hge
      have hle := thm_swar64_first_match_bounds (stopMask (readU64Le bs pos))
      have heq8 : firstMatchLane (stopMask (readU64Le bs pos)) = 8 := by omega
      have hall0 := thm_swar64_first_match_miss_exact (stopMask (readU64Le bs pos)) heq8
      have hall_b : ∀ j < 8, pred (bs.getD (pos + j) 0 % 256) = true := by
        intro j hj
        have hm := hmask (readU64Le bs pos) j hj
        rw [thm_readU64Le_lane bs pos j hj] at hm
        have hz := hall0 j hj
        cases hp : pred (bs.getD (pos + j) 0 % 256)
        · rw [hp] at hm; simp at hm; omega
        · rfl
      rw [thm_swar_scan_while_equiv_scalar pred stopMask hmask bs (pos + 8)]
      exact (scalarScanWhile_step_all_true pred bs pos 8 h8 hall_b).symm
  · rfl
termination_by bs.length - pos

theorem thm_scalarScanWhile_bounds (pred : Nat → Bool) (bs : List Nat) (pos : Nat) :
    pos ≤ scalarScanWhile pred bs pos ∧
    (pos ≤ bs.length → scalarScanWhile pred bs pos ≤ bs.length) := by
  unfold scalarScanWhile
  split
  · rename_i hlt
    split
    · have ih := thm_scalarScanWhile_bounds pred bs (pos + 1)
      exact ⟨by omega, fun _ => ih.2 (by omega)⟩
    · exact ⟨Nat.le_refl _, fun _ => by omega⟩
  · exact ⟨Nat.le_refl _, fun h => h⟩
termination_by bs.length - pos

theorem thm_swar_scan_while_bounds (pred : Nat → Bool) (stopMask : Nat → Nat)
    (hmask : ∀ w k, k < 8 → getLane (stopMask w) k = if !pred (getLane w k) then 128 else 0)
    (bs : List Nat) (pos : Nat) (hpos : pos ≤ bs.length) :
    pos ≤ swarScanWhile pred stopMask bs pos ∧ swarScanWhile pred stopMask bs pos ≤ bs.length := by
  rw [thm_swar_scan_while_equiv_scalar pred stopMask hmask bs pos]
  have hb := thm_scalarScanWhile_bounds pred bs pos
  exact ⟨hb.1, hb.2 hpos⟩

-- Concrete specialization theorems for every SWAR scanner in `formal_base/` and `lean_front/`!

def isJsonWsByte (b : Nat) : Bool := b == 32 || b == 9 || b == 13 || b == 10
def isJsonPlainStrByte (b : Nat) : Bool := !(b == 34 || b == 92 || b < 32)
def isNotNlByte (b : Nat) : Bool := b != 10
def isAsciiDigitByte (b : Nat) : Bool := 48 ≤ b && b ≤ 57
def isLeanCommentAsciiByte (b : Nat) : Bool := b < 128 && b != 10
def isLeanPlainStrByte (stopLbrace : Bool) (b : Nat) : Bool :=
  b < 128 && b != 34 && b != 92 && b != 10 && !(stopLbrace && b == 123)

theorem thm_swar_skip_json_ws_equiv_scalar (bs : List Nat) (pos : Nat) :
    swarScanWhile isJsonWsByte (fun w => swar64InvertMask (swar64JsonWsMask w)) bs pos =
    scalarScanWhile isJsonWsByte bs pos := by
  apply thm_swar_scan_while_equiv_scalar
  intro w k hk
  rw [thm_swar64_invert_mask_exact (swar64JsonWsMask w)
        (fun j => getLane w j = 32 ∨ getLane w j = 9 ∨ getLane w j = 13 ∨ getLane w j = 10)
        (fun j hj => thm_swar64_json_ws_exact w j hj) k hk]
  unfold isJsonWsByte
  by_cases h1 : getLane w k = 32 <;> by_cases h2 : getLane w k = 9 <;>
    by_cases h3 : getLane w k = 13 <;> by_cases h4 : getLane w k = 10 <;>
    simp [h1, h2, h3, h4]

theorem thm_swar_scan_json_str_equiv_scalar (bs : List Nat) (pos : Nat) :
    swarScanWhile isJsonPlainStrByte swar64JsonStrStop bs pos =
    scalarScanWhile isJsonPlainStrByte bs pos := by
  apply thm_swar_scan_while_equiv_scalar
  intro w k hk
  rw [thm_swar64_json_str_stop_exact w k hk]
  unfold isJsonPlainStrByte
  by_cases h1 : getLane w k = 34 <;> by_cases h2 : getLane w k = 92 <;>
    by_cases h3 : getLane w k < 32 <;> simp [h1, h2, h3]

theorem thm_swar_find_nl_equiv_scalar (bs : List Nat) (pos : Nat) :
    swarScanWhile isNotNlByte (fun w => swar64HasByte w 10) bs pos =
    scalarScanWhile isNotNlByte bs pos := by
  apply thm_swar_scan_while_equiv_scalar
  intro w k hk
  rw [thm_swar64_has_byte_exact w 10 k (by omega) hk]
  unfold isNotNlByte
  by_cases h : getLane w k = 10 <;> simp [h]

theorem thm_swar_scan_lean_ident_equiv_scalar (bs : List Nat) (pos : Nat) :
    swarScanWhile isLeanAsciiIdentCont (fun w => swar64InvertMask (swar64LeanIdentContMask w)) bs pos =
    scalarScanWhile isLeanAsciiIdentCont bs pos := by
  apply thm_swar_scan_while_equiv_scalar
  intro w k hk
  rw [thm_swar64_invert_mask_exact (swar64LeanIdentContMask w)
        (fun j => isLeanAsciiIdentCont (getLane w j) = true)
        (fun j hj => by simpa using thm_swar64_lean_ident_cont_exact w j hj) k hk]
  cases h : isLeanAsciiIdentCont (getLane w k) <;> simp

theorem thm_swar_scan_ascii_digits_equiv_scalar (bs : List Nat) (pos : Nat) :
    swarScanWhile isAsciiDigitByte (fun w => swar64InvertMask (swar64AsciiDigitMask w)) bs pos =
    scalarScanWhile isAsciiDigitByte bs pos := by
  apply thm_swar_scan_while_equiv_scalar
  intro w k hk
  rw [thm_swar64_invert_mask_exact (swar64AsciiDigitMask w)
        (fun j => 48 ≤ getLane w j ∧ getLane w j ≤ 57)
        (fun j hj => thm_swar64_ascii_digit_exact w j hj) k hk]
  unfold isAsciiDigitByte
  by_cases h1 : 48 ≤ getLane w k <;> by_cases h2 : getLane w k ≤ 57 <;> simp [h1, h2]

/-- Exact stop mask for Lean `--` line comment ASCII run: `\n` or any non-ASCII byte `≥ 0x80`. -/
def swar64CommentAsciiStop (w : Nat) : Nat :=
  swar64HasByte w 10 ||| (w &&& SWAR_HI8)

theorem thm_swar_scan_lean_line_comment_equiv_scalar (bs : List Nat) (pos : Nat) :
    swarScanWhile isLeanCommentAsciiByte swar64CommentAsciiStop bs pos =
    scalarScanWhile isLeanCommentAsciiByte bs pos := by
  apply thm_swar_scan_while_equiv_scalar
  intro w k hk
  unfold swar64CommentAsciiStop isLeanCommentAsciiByte
  rw [thm_getLane_or, thm_swar64_has_byte_exact w 10 k (by omega) hk,
      thm_getLane_and, thm_swar_hi8_lane k hk,
      byte_hi8_exact (getLane w k) (thm_getLane_lt_256 w k),
      msb_or_exact]
  by_cases h1 : getLane w k = 10 <;> by_cases h2 : 128 ≤ getLane w k <;> simp [h1, h2] <;> omega

/-- Exact stop mask for Lean plain ASCII string literal run: `"`, `\`, `\n`, optional `{`, or `≥ 0x80`. -/
def swar64LeanStrStop (stopLbrace : Bool) (w : Nat) : Nat :=
  let base := swar64HasByte w 34 ||| swar64HasByte w 92 ||| swar64HasByte w 10 ||| (w &&& SWAR_HI8)
  if stopLbrace then base ||| swar64HasByte w 123 else base

private theorem lean_str_stop_bool_eq (stopLbrace : Bool) (b : Nat) :
    ((b = 34 ∨ b = 92 ∨ b = 10 ∨ 128 ≤ b ∨ (stopLbrace = true ∧ b = 123)) ↔
      (!isLeanPlainStrByte stopLbrace b) = true) := by
  unfold isLeanPlainStrByte
  constructor
  · intro h
    rcases h with rfl | rfl | rfl | h128 | ⟨rfl, rfl⟩
    · cases stopLbrace <;> decide
    · cases stopLbrace <;> decide
    · cases stopLbrace <;> decide
    · have hlt : ¬ (b < 128) := by omega
      simp [hlt]
    · decide
  · intro h
    by_cases h128 : 128 ≤ b
    · right; right; right; left; exact h128
    · have hlt : b < 128 := by omega
      by_cases h34 : b = 34
      · left; exact h34
      · by_cases h92 : b = 92
        · right; left; exact h92
        · by_cases h10 : b = 10
          · right; right; left; exact h10
          · cases stopLbrace
            · simp [hlt, h34, h92, h10] at h
            · by_cases h123 : b = 123
              · right; right; right; right; exact ⟨rfl, h123⟩
              · simp [hlt, h34, h92, h10, h123] at h

theorem thm_swar_scan_lean_str_plain_equiv_scalar (stopLbrace : Bool) (bs : List Nat) (pos : Nat) :
    swarScanWhile (isLeanPlainStrByte stopLbrace) (swar64LeanStrStop stopLbrace) bs pos =
    scalarScanWhile (isLeanPlainStrByte stopLbrace) bs pos := by
  apply thm_swar_scan_while_equiv_scalar
  intro w k hk
  unfold swar64LeanStrStop
  have hiff := lean_str_stop_bool_eq stopLbrace (getLane w k)
  cases stopLbrace
  · dsimp only
    simp only [Bool.false_eq_true, ite_false]
    rw [thm_getLane_or, thm_getLane_or, thm_getLane_or,
        thm_swar64_has_byte_exact w 34 k (by omega) hk,
        thm_swar64_has_byte_exact w 92 k (by omega) hk,
        thm_swar64_has_byte_exact w 10 k (by omega) hk,
        thm_getLane_and, thm_swar_hi8_lane k hk,
        byte_hi8_exact (getLane w k) (thm_getLane_lt_256 w k),
        msb_or_exact, msb_or_exact, msb_or_exact]
    have hp : ((((getLane w k = 34 ∨ getLane w k = 92) ∨ getLane w k = 10) ∨ 128 ≤ getLane w k) ↔
        (!isLeanPlainStrByte false (getLane w k)) = true) := by
      constructor
      · intro h; apply hiff.mp; rcases h with (((h | h) | h) | h) <;> simp [h]
      · intro h; rcases hiff.mpr h with h | h | h | h | ⟨h, _⟩
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · cases h
    by_cases h : (((getLane w k = 34 ∨ getLane w k = 92) ∨ getLane w k = 10) ∨ 128 ≤ getLane w k)
    · simp only [h, ↓reduceIte, hp.mp h]
    · have hnf : (!isLeanPlainStrByte false (getLane w k)) = false := by
        cases hb : (!isLeanPlainStrByte false (getLane w k))
        · rfl
        · exact False.elim (h (hp.mpr hb))
      simp only [h, ↓reduceIte, hnf, Bool.false_eq_true]
  · dsimp only
    simp only [ite_true]
    rw [thm_getLane_or, thm_getLane_or, thm_getLane_or, thm_getLane_or,
        thm_swar64_has_byte_exact w 34 k (by omega) hk,
        thm_swar64_has_byte_exact w 92 k (by omega) hk,
        thm_swar64_has_byte_exact w 10 k (by omega) hk,
        thm_getLane_and, thm_swar_hi8_lane k hk,
        byte_hi8_exact (getLane w k) (thm_getLane_lt_256 w k),
        thm_swar64_has_byte_exact w 123 k (by omega) hk,
        msb_or_exact, msb_or_exact, msb_or_exact, msb_or_exact]
    have hp : (((((getLane w k = 34 ∨ getLane w k = 92) ∨ getLane w k = 10) ∨ 128 ≤ getLane w k) ∨ getLane w k = 123) ↔
        (!isLeanPlainStrByte true (getLane w k)) = true) := by
      constructor
      · intro h; apply hiff.mp; rcases h with ((((h | h) | h) | h) | h) <;> simp [h]
      · intro h; rcases hiff.mpr h with h | h | h | h | ⟨_, h⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
    by_cases h : (((((getLane w k = 34 ∨ getLane w k = 92) ∨ getLane w k = 10) ∨ 128 ≤ getLane w k) ∨ getLane w k = 123))
    · simp only [h, ↓reduceIte, hp.mp h]
    · have hnf : (!isLeanPlainStrByte true (getLane w k)) = false := by
        cases hb : (!isLeanPlainStrByte true (getLane w k))
        · rfl
        · exact False.elim (h (hp.mpr hb))
      simp only [h, ↓reduceIte, hnf, Bool.false_eq_true]

/-- Backward `\n` scanner specification: returns greatest index `i < limit` with `bs[i] = 10`. -/
def scalarRfindNl (bs : List Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if bs.getD n 0 % 256 = 10 then some n else scalarRfindNl bs n

def rfindStep (base m : Nat) (cont : Option Nat) : Option Nat :=
  match lastMatchLane m with
  | some k => some (base + k)
  | none => cont

def swarRfindNlAux (bs : List Nat) : Nat → Nat → Option Nat
  | _, 0 => none
  | n, fuel + 1 =>
    if 8 ≤ n then
      rfindStep (n - 8) (swar64HasByte (readU64Le bs (n - 8)) 10) (swarRfindNlAux bs (n - 8) fuel)
    else
      scalarRfindNl bs n

def swarRfindNl (bs : List Nat) (n : Nat) : Option Nat :=
  swarRfindNlAux bs n (n + 1)

private theorem scalarRfindNl_skip_none (bs : List Nat) (pos m : Nat)
    (hnone : ∀ j < m, bs.getD (pos + j) 0 % 256 ≠ 10) :
    scalarRfindNl bs (pos + m) = scalarRfindNl bs pos := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : pos + (m + 1) = (pos + m) + 1 := by omega
    rw [hstep, scalarRfindNl]
    have hne := hnone m (by omega)
    simp only [hne, ite_false]
    exact ih (fun j hj => hnone j (by omega))

private theorem scalarRfindNl_hit_top (bs : List Nat) (pos k m : Nat) (hkm : k < m)
    (hhit : bs.getD (pos + k) 0 % 256 = 10)
    (hafter : ∀ j, k < j → j < m → bs.getD (pos + j) 0 % 256 ≠ 10) :
    scalarRfindNl bs (pos + m) = some (pos + k) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have hstep : pos + (m + 1) = (pos + m) + 1 := by omega
    rw [hstep, scalarRfindNl]
    by_cases heq : k = m
    · subst heq; simp only [hhit, ↓reduceIte]
    · have hne := hafter m (by omega) (by omega)
      simp only [hne, ite_false]
      exact ih (by omega) (fun j h1 h2 => hafter j h1 (by omega))

private theorem rfind_step_equiv (bs : List Nat) (base m : Nat) (cont : Option Nat)
    (hcont : cont = scalarRfindNl bs base)
    (hm : ∀ j < 8, getLane m j = if bs.getD (base + j) 0 % 256 = 10 then 128 else 0) :
    rfindStep base m cont = scalarRfindNl bs (base + 8) := by
  unfold rfindStep
  cases h : lastMatchLane m with
  | some k =>
    obtain ⟨hk8, hne, hafter⟩ := thm_swar64_last_match_hit_exact m k h
    have hhit : bs.getD (base + k) 0 % 256 = 10 := by
      have hlane := hm k hk8
      by_cases h10 : bs.getD (base + k) 0 % 256 = 10
      · exact h10
      · simp only [h10, ite_false] at hlane; exact False.elim (hne hlane)
    have hafter' : ∀ j, k < j → j < 8 → bs.getD (base + j) 0 % 256 ≠ 10 := by
      intro j h1 h2
      have hlane := hm j h2
      have hz := hafter j h1 h2
      intro h10; simp only [h10, ite_true] at hlane; omega
    exact (scalarRfindNl_hit_top bs base k 8 hk8 hhit hafter').symm
  | none =>
    have hall := thm_swar64_last_match_miss_exact m h
    have hnone : ∀ j < 8, bs.getD (base + j) 0 % 256 ≠ 10 := by
      intro j hj
      have hlane := hm j hj
      have hz := hall j hj
      intro h10; simp only [h10, ite_true] at hlane; omega
    rw [hcont, scalarRfindNl_skip_none bs base 8 hnone]

private theorem swarRfindNlAux_equiv_scalar (bs : List Nat) :
    ∀ fuel n, n < fuel → swarRfindNlAux bs n fuel = scalarRfindNl bs n := by
  intro fuel
  induction fuel with
  | zero => intro n hn; omega
  | succ fuel ih =>
    intro n hn
    unfold swarRfindNlAux
    by_cases h8 : 8 ≤ n
    · simp only [h8, ↓reduceIte]
      have hpos8 : (n - 8) + 8 = n := by omega
      have hrec := ih (n - 8) (by omega)
      have hm : ∀ j < 8, getLane (swar64HasByte (readU64Le bs (n - 8)) 10) j =
          if bs.getD ((n - 8) + j) 0 % 256 = 10 then 128 else 0 := by
        intro j hj
        rw [thm_swar64_has_byte_exact (readU64Le bs (n - 8)) 10 j (by omega) hj,
            thm_readU64Le_lane bs (n - 8) j hj]
      have hres := rfind_step_equiv bs (n - 8) (swar64HasByte (readU64Le bs (n - 8)) 10)
          (swarRfindNlAux bs (n - 8) fuel) hrec hm
      rw [hpos8] at hres
      exact hres
    · simp only [h8, ↓reduceIte]

theorem thm_swar_rfind_nl_equiv_scalar (bs : List Nat) (n : Nat) :
    swarRfindNl bs n = scalarRfindNl bs n :=
  swarRfindNlAux_equiv_scalar bs (n + 1) n (by omega)

/-- 4-lane SWAR word hash step over `Nat mod 2^64` (models `swar_hash_text` / `swar_hash_bytes`). -/
def swarHashMix (h word : Nat) : Nat :=
  let a := ((h ^^^ word) * 11400714819323198485) % SWAR_U64
  a ^^^ (a / 4294967296)

def swarHashWords (seed : Nat) : List Nat → Nat
  | [] => seed % SWAR_U64
  | w :: ws => swarHashWords (swarHashMix seed w) ws

theorem thm_swar_hash_deterministic (seed : Nat) (ws1 ws2 : List Nat) (h : ws1 = ws2) :
    swarHashWords seed ws1 = swarHashWords seed ws2 := by
  subst h; rfl

theorem thm_swar_hash_bucket_in_bounds (seed cap : Nat) (ws : List Nat) (hcap : 0 < cap) :
    swarHashWords seed ws % cap < cap :=
  Nat.mod_lt _ hcap

-- =========================================================================
-- 4. Deterministic Multi-Core Dynamic Work-Stealing Kernel Verification
--    (`lean_kernel/parallel.taut`, `lean_kernel/expr.taut`)
-- =========================================================================

/-- Exact sequential verification verdict on `0..n-1`:
    `none` iff all declarations pass; `some k` for the unique lowest failing index `k < n`. -/
def seqVerifyAux (check : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | idx, fuel + 1 =>
    if check idx then seqVerifyAux check (idx + 1) fuel else some idx

def seqVerify (check : Nat → Bool) (n : Nat) : Option Nat := seqVerifyAux check 0 n

private theorem seqVerifyAux_spec (check : Nat → Bool) :
    ∀ fuel idx,
      (seqVerifyAux check idx fuel = none ↔ ∀ k, idx ≤ k → k < idx + fuel → check k = true) ∧
      (∀ f, seqVerifyAux check idx fuel = some f →
        idx ≤ f ∧ f < idx + fuel ∧ check f = false ∧
        ∀ j, idx ≤ j → j < f → check j = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx
    refine ⟨⟨fun _ k h1 h2 => by omega, fun _ => rfl⟩, fun f h => by cases h⟩
  | succ fuel ih =>
    intro idx
    have ih' := ih (idx + 1)
    unfold seqVerifyAux
    cases hc : check idx with
    | true =>
      simp only [ite_true]
      refine ⟨?_, ?_⟩
      · constructor
        · intro hnone k hk1 hk2
          by_cases heq : k = idx
          · subst heq; exact hc
          · exact ih'.1.mp hnone k (by omega) (by omega)
        · intro hall
          exact ih'.1.mpr (fun k h1 h2 => hall k (by omega) (by omega))
      · intro f hf
        obtain ⟨hlo, hhi, hbad, hprev⟩ := ih'.2 f hf
        refine ⟨by omega, by omega, hbad, ?_⟩
        intro j hj1 hj2
        by_cases hjeq : j = idx
        · subst hjeq; exact hc
        · exact hprev j (by omega) hj2
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine ⟨?_, ?_⟩
      · constructor
        · intro h; cases h
        · intro hall
          have htrue := hall idx (Nat.le_refl _) (by omega)
          rw [hc] at htrue; cases htrue
      · intro f hf
        injection hf with hf
        subst hf
        exact ⟨Nat.le_refl _, by omega, hc, fun j h1 h2 => by omega⟩

theorem thm_seqVerify_none_iff_all_pass (check : Nat → Bool) (n : Nat) :
    seqVerify check n = none ↔ ∀ k < n, check k = true := by
  have hs := (seqVerifyAux_spec check n 0).1
  simpa [seqVerify] using hs

theorem thm_seqVerify_some_minimal (check : Nat → Bool) (n f : Nat)
    (h : seqVerify check n = some f) :
    f < n ∧ check f = false ∧ ∀ j < f, check j = true := by
  obtain ⟨_, hlt, hbad, hprev⟩ := (seqVerifyAux_spec check n 0).2 f h
  exact ⟨by omega, hbad, fun j hj => hprev j (Nat.zero_le _) hj⟩

/-- Atomic min-fail watermark update mirroring `atomic_min_store` in `lean_kernel/parallel.taut`. -/
def minFailUpdate (cur cand : Nat) : Nat := if cand < cur then cand else cur

/-- Dynamic work-stealing execution over an arbitrary schedule permutation `order` with
    atomic early pruning (`idx < minFail`): models ANY interleaving of dynamic worker
    chunk claims (`fetch_add(chunk)`) sharing `globalMinFail` initialized to `n`. -/
def workStealRun (check : Nat → Bool) (n : Nat) (curMin : Nat) : List Nat → Nat
  | [] => curMin
  | idx :: rest =>
    if idx < n ∧ idx < curMin then
      if check idx then
        workStealRun check n curMin rest
      else
        workStealRun check n (minFailUpdate curMin idx) rest
    else
      workStealRun check n curMin rest

def parallelWorkStealVerdict (check : Nat → Bool) (n : Nat) (order : List Nat) : Option Nat :=
  let m := workStealRun check n n order
  if m < n then some m else none

/-- Monotonicity: `workStealRun` only ever decreases `curMin`. -/
theorem thm_workStealRun_le_init (check : Nat → Bool) (n curMin : Nat) (order : List Nat) :
    workStealRun check n curMin order ≤ curMin := by
  induction order generalizing curMin with
  | nil => exact Nat.le_refl _
  | cons idx rest ih =>
    unfold workStealRun
    split
    · split
      · exact ih curMin
      · have hle := ih (minFailUpdate curMin idx)
        have hm : minFailUpdate curMin idx ≤ curMin := by
          unfold minFailUpdate; split <;> omega
        exact Nat.le_trans hle hm
    · exact ih curMin

/-- Soundness invariant: if `curMin < n` implies `check curMin = false`, then `workStealRun`
    preserves that invariant (so any returned `< n` value is a genuine failing declaration!). -/
theorem thm_workStealRun_only_real_fails (check : Nat → Bool) (n : Nat) (order : List Nat) :
    ∀ curMin, (curMin < n → check curMin = false) →
      (workStealRun check n curMin order < n → check (workStealRun check n curMin order) = false) := by
  induction order with
  | nil => intro curMin h; exact h
  | cons idx rest ih =>
    intro curMin hinv
    unfold workStealRun
    split
    · cases hc : check idx with
      | true =>
        simp only [ite_true]
        exact ih curMin hinv
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        apply ih (minFailUpdate curMin idx)
        intro hmn
        unfold minFailUpdate at hmn ⊢
        split at hmn
        · rename_i hlt2; simp [hlt2, hc]
        · rename_i hge; simp [hge]; exact hinv hmn
    · exact ih curMin hinv

/-- Early-pruning completeness: for any failing `f ∈ order` with `f < n`, `workStealRun ≤ f`!
    Skipping `idx ≥ curMin` NEVER hides a failure `f < curMin` because `curMin` only shrinks! -/
theorem thm_workStealRun_catches_member_fail (check : Nat → Bool) (n : Nat) (order : List Nat) :
    ∀ curMin f, f ∈ order → f < n → check f = false →
      workStealRun check n curMin order ≤ f := by
  induction order with
  | nil => intro _ _ h; cases h
  | cons idx rest ih =>
    intro curMin f hmem hfn hbad
    unfold workStealRun
    cases List.mem_cons.mp hmem with
    | inl heq =>
      subst heq
      split
      · rename_i hcnd
        rw [hbad]
        simp only [Bool.false_eq_true, ite_false]
        have hle := thm_workStealRun_le_init check n (minFailUpdate curMin f) rest
        have hm : minFailUpdate curMin f = f := by
          unfold minFailUpdate; split <;> omega
        rw [hm] at hle ⊢
        exact hle
      · rename_i hncnd
        have hle := thm_workStealRun_le_init check n curMin rest
        omega
    | inr hrest =>
      split
      · split
        · exact ih curMin f hrest hfn hbad
        · exact ih (minFailUpdate curMin idx) f hrest hfn hbad
      · exact ih curMin f hrest hfn hbad

/-- Master Parallel Equivalence Theorem (`threads=1 == threads=N`):
    For ANY complete schedule `order` covering `0..n-1` (such as 4-bucket LPT with dynamic
    work-stealing), `parallelWorkStealVerdict` returns the EXACT same verdict and EXACT same
    lowest failing declaration index as sequential verification `seqVerify`! -/
theorem thm_parallel_worksteal_eq_sequential (check : Nat → Bool) (n : Nat) (order : List Nat)
    (hcover : ∀ k < n, k ∈ order) :
    parallelWorkStealVerdict check n order = seqVerify check n := by
  unfold parallelWorkStealVerdict
  cases hseq : seqVerify check n with
  | none =>
    have hall := (thm_seqVerify_none_iff_all_pass check n).mp hseq
    have hreal := thm_workStealRun_only_real_fails check n order n (fun h => by omega)
    by_cases hlt : workStealRun check n n order < n
    · have hbad := hreal hlt
      have hgood := hall _ hlt
      rw [hgood] at hbad; cases hbad
    · simp [hlt]
  | some f =>
    obtain ⟨hfn, hbad, hprev⟩ := thm_seqVerify_some_minimal check n f hseq
    have hle := thm_workStealRun_catches_member_fail check n order n f (hcover f hfn) hfn hbad
    have hlt : workStealRun check n n order < n := by omega
    simp only [hlt, ite_true]
    have hreal := thm_workStealRun_only_real_fails check n order n (fun h => by omega) hlt
    have hge : f ≤ workStealRun check n n order :=
      Classical.byContradiction (fun hlt2 => by
        have hgood := hprev (workStealRun check n n order) (by omega)
        rw [hgood] at hreal
        cases hreal)
    have heq : workStealRun check n n order = f := by omega
    rw [heq]

/-- Fail-closed corollary: if ANY declaration `k < n` fails, parallel dynamic work-stealing
    ALWAYS rejects with some `m ≤ k` (NEVER silently accepts!). -/
theorem thm_parallel_worksteal_fail_closed (check : Nat → Bool) (n k : Nat) (order : List Nat)
    (hcover : ∀ j < n, j ∈ order) (hk : k < n) (hbad : check k = false) :
    ∃ m ≤ k, parallelWorkStealVerdict check n order = some m := by
  rw [thm_parallel_worksteal_eq_sequential check n order hcover]
  cases hseq : seqVerify check n with
  | none =>
    have hgood := (thm_seqVerify_none_iff_all_pass check n).mp hseq k hk
    rw [hgood] at hbad; cases hbad
  | some m =>
    obtain ⟨_, _, hprev⟩ := thm_seqVerify_some_minimal check n m hseq
    have hmk : m ≤ k :=
      Classical.byContradiction (fun hgt => by
        have hgood := hprev k (by omega)
        rw [hgood] at hbad
        cases hbad)
    exact ⟨m, hmk, rfl⟩

/-- Accept-iff-all-pass corollary for parallel dynamic work-stealing. -/
theorem thm_parallel_worksteal_accept_iff (check : Nat → Bool) (n : Nat) (order : List Nat)
    (hcover : ∀ j < n, j ∈ order) :
    parallelWorkStealVerdict check n order = none ↔ ∀ k < n, check k = true := by
  rw [thm_parallel_worksteal_eq_sequential check n order hcover]
  exact thm_seqVerify_none_iff_all_pass check n

/-- 4-bucket LPT partition completeness: partitioning `0..n-1` by any 4-way bucket classifier
    and concatenating the reversed buckets preserves membership of EVERY index `0..n-1`! -/
def bucketFilter (cls : Nat → Nat) (b : Nat) (xs : List Nat) : List Nat :=
  xs.filter (fun i => cls i == b)

def lpt4Schedule (cls : Nat → Nat) (n : Nat) : List Nat :=
  let all := List.range n
  (bucketFilter cls 0 all).reverse ++
  (bucketFilter cls 1 all).reverse ++
  (bucketFilter cls 2 all).reverse ++
  (bucketFilter cls 3 all).reverse

theorem thm_lpt4_schedule_covers_all (cls : Nat → Nat) (n : Nat)
    (hcls : ∀ k < n, cls k < 4) :
    ∀ k < n, k ∈ lpt4Schedule cls n := by
  intro k hk
  unfold lpt4Schedule bucketFilter
  have hmem : k ∈ List.range n := List.mem_range.mpr hk
  have hlt := hcls k hk
  simp only [List.mem_append, List.mem_reverse, List.mem_filter, beq_iff_eq]
  match hck : cls k with
  | 0 => left; left; left; exact ⟨hmem, rfl⟩
  | 1 => left; left; right; exact ⟨hmem, rfl⟩
  | 2 => left; right; exact ⟨hmem, rfl⟩
  | 3 => right; exact ⟨hmem, rfl⟩
  | c + 4 => omega

/-- Dynamic adaptive work-stealing chunk sizing (`chunkSize` always `≥ 1` so cursor strictly advances!). -/
def adaptiveChunkSize (slot total heavyEnd medEnd : Nat) : Nat :=
  if slot < heavyEnd then 1
  else if slot < medEnd then 2
  else if slot + 16 ≤ total then 16
  else 1

theorem thm_adaptive_chunk_pos (slot total heavyEnd medEnd : Nat) :
    1 ≤ adaptiveChunkSize slot total heavyEnd medEnd := by
  unfold adaptiveChunkSize
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- Single-comparison hash-cons fast-path soundness in `ExprArena.alloc_packed`:
    packing `(gen << 44) | (tag16 << 28) | id28` guarantees that matching the upper 36 bits
    `(e &&& HC_HI_MASK) == wantHi` IMPLIES BOTH `(e >>> 44) == gen` AND tag16 equality! -/
def packHcEntry (gen tag16 id28 : Nat) : Nat :=
  gen * 17592186044416 + tag16 * 268435456 + id28

theorem thm_hc_fast_hi_match_implies_gen_and_tag (gen1 gen2 tag1 tag2 id1 id2 : Nat)
    (ht1 : tag1 < 65536) (ht2 : tag2 < 65536)
    (hi1 : id1 < 268435456) (hi2 : id2 < 268435456)
    (heq : packHcEntry gen1 tag1 id1 / 268435456 = packHcEntry gen2 tag2 id2 / 268435456) :
    gen1 = gen2 ∧ tag1 = tag2 := by
  unfold packHcEntry at heq
  have hmul : ∀ g t d, d < 268435456 → (g * 17592186044416 + t * 268435456 + d) / 268435456 = g * 65536 + t := by
    intro g t d hd
    have hrew : g * 17592186044416 + t * 268435456 + d = d + (g * 65536 + t) * 268435456 := by
      rw [Nat.add_mul, Nat.mul_assoc]
      have hc : 65536 * 268435456 = 17592186044416 := rfl
      rw [hc, Nat.add_comm]
    rw [hrew, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  rw [hmul gen1 tag1 id1 hi1, hmul gen2 tag2 id2 hi2] at heq
  omega

end SwarAndParallelSoundness

-- Strict axiom audit (standard axioms only, 0 sorry, 0 ofReduceBool/trustCompiler):
#print axioms SwarAndParallelSoundness.thm_getLane_lt_256
#print axioms SwarAndParallelSoundness.thm_swar_add_no_carry_gen
#print axioms SwarAndParallelSoundness.thm_swar_add_no_carry
#print axioms SwarAndParallelSoundness.thm_swar_splat_lane
#print axioms SwarAndParallelSoundness.thm_swar_lo7_lane
#print axioms SwarAndParallelSoundness.thm_swar_hi8_lane
#print axioms SwarAndParallelSoundness.thm_getLane_and
#print axioms SwarAndParallelSoundness.thm_getLane_or
#print axioms SwarAndParallelSoundness.thm_getLane_xor
#print axioms SwarAndParallelSoundness.thm_getLane_not64
#print axioms SwarAndParallelSoundness.thm_swar64_has_zero_byte_exact
#print axioms SwarAndParallelSoundness.thm_swar64_has_byte_exact
#print axioms SwarAndParallelSoundness.thm_swar64_has_lt_const_exact
#print axioms SwarAndParallelSoundness.thm_swar64_has_lt_0x20_exact
#print axioms SwarAndParallelSoundness.thm_swar64_json_str_stop_exact
#print axioms SwarAndParallelSoundness.thm_swar64_json_key_stop_exact
#print axioms SwarAndParallelSoundness.thm_swar64_json_ws_exact
#print axioms SwarAndParallelSoundness.thm_swar64_hws_exact
#print axioms SwarAndParallelSoundness.thm_swar64_ascii_range_exact
#print axioms SwarAndParallelSoundness.thm_ascii_or20_alpha_iff
#print axioms SwarAndParallelSoundness.thm_swar64_ascii_alpha_exact
#print axioms SwarAndParallelSoundness.thm_swar64_ascii_digit_exact
#print axioms SwarAndParallelSoundness.thm_swar64_ascii_ident_exact
#print axioms SwarAndParallelSoundness.thm_swar64_lean_ident_cont_exact
#print axioms SwarAndParallelSoundness.thm_swar64_invert_mask_exact
#print axioms SwarAndParallelSoundness.thm_swar64_first_match_bounds
#print axioms SwarAndParallelSoundness.thm_swar64_first_match_hit_exact
#print axioms SwarAndParallelSoundness.thm_swar64_first_match_miss_exact
#print axioms SwarAndParallelSoundness.thm_swar64_last_match_hit_exact
#print axioms SwarAndParallelSoundness.thm_swar64_last_match_miss_exact
#print axioms SwarAndParallelSoundness.thm_swar64_nl_prefix_count_exact
#print axioms SwarAndParallelSoundness.thm_readU64Le_lane
#print axioms SwarAndParallelSoundness.thm_swar_scan_while_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_scalarScanWhile_bounds
#print axioms SwarAndParallelSoundness.thm_swar_scan_while_bounds
#print axioms SwarAndParallelSoundness.thm_swar_skip_json_ws_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_swar_scan_json_str_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_swar_find_nl_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_swar_scan_lean_ident_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_swar_scan_ascii_digits_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_swar_scan_lean_line_comment_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_swar_scan_lean_str_plain_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_swar_rfind_nl_equiv_scalar
#print axioms SwarAndParallelSoundness.thm_swar_hash_deterministic
#print axioms SwarAndParallelSoundness.thm_swar_hash_bucket_in_bounds
#print axioms SwarAndParallelSoundness.thm_seqVerify_none_iff_all_pass
#print axioms SwarAndParallelSoundness.thm_seqVerify_some_minimal
#print axioms SwarAndParallelSoundness.thm_workStealRun_le_init
#print axioms SwarAndParallelSoundness.thm_workStealRun_only_real_fails
#print axioms SwarAndParallelSoundness.thm_workStealRun_catches_member_fail
#print axioms SwarAndParallelSoundness.thm_parallel_worksteal_eq_sequential
#print axioms SwarAndParallelSoundness.thm_parallel_worksteal_fail_closed
#print axioms SwarAndParallelSoundness.thm_parallel_worksteal_accept_iff
#print axioms SwarAndParallelSoundness.thm_lpt4_schedule_covers_all
#print axioms SwarAndParallelSoundness.thm_adaptive_chunk_pos
#print axioms SwarAndParallelSoundness.thm_hc_fast_hi_match_implies_gen_and_tag
