-- lean_front/prelude/lin.lean
-- 0-Axiom Kernel-Checked `Int` Ring, Order, and Euclidean Division/Modulo Theorems.
-- Embedded into `.rodata` via `@embed("prelude/")` and verified directly by `lean_kernel` (axioms = []).

theorem Int.pos_sub_neg_eq (a b : Nat) :
    Nat.add (Int.posPart (Int.subNatNat a b)) b = Nat.add a (Int.negPart (Int.subNatNat a b)) := by
  have h : Nat.ble b a = false ∨ Nat.ble b a = true := Bool.eq_false_or_eq_true (Nat.ble b a)
  dsimp only [Int.subNatNat]
  cases h with
  | inl hf =>
    rw [hf]
    have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf
    have hp : Nat.lt 0 (Nat.sub b a) := by
      apply @Nat.le_of_add_le_add_right 1 (Nat.sub b a) a
      rw [Nat.sub_add_cancel (Nat.le_of_lt hab), Nat.add_comm 1 a]; exact hab
    dsimp only [Int.posPart, Int.negPart]
    rw [Nat.zero_add, Nat.succ_pred_of_pos hp, Nat.add_sub_of_le (Nat.le_of_lt hab)]
  | inr ht =>
    rw [ht]
    dsimp only [Int.posPart, Int.negPart]
    rw [Nat.sub_add_cancel ht, Nat.add_zero]

theorem Int.add_eq_subNatNat (x y : Int) :
    Int.add x y = Int.subNatNat (Nat.add (Int.posPart x) (Int.posPart y)) (Nat.add (Int.negPart x) (Int.negPart y)) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => rfl
    | negSucc b =>
      dsimp only [Int.add, Int.posPart, Int.negPart]
      apply Int.subNatNat_eq_of_add_eq
      rw [Nat.zero_add, Nat.add_zero]
  | negSucc a =>
    cases y with
    | ofNat b =>
      dsimp only [Int.add, Int.posPart, Int.negPart]
      apply Int.subNatNat_eq_of_add_eq
      rw [Nat.zero_add, Nat.add_zero]
    | negSucc b =>
      dsimp only [Int.add, Int.posPart, Int.negPart]
      change Int.subNatNat 0 (Nat.succ (Nat.succ (Nat.add a b))) = Int.subNatNat (Nat.add 0 0) (Nat.add (Nat.succ a) (Nat.succ b))
      apply Int.subNatNat_eq_of_add_eq
      rw [Nat.zero_add, Nat.zero_add, Nat.succ_add, Nat.add_succ]

theorem Int.subNatNat_add (a b c d : Nat) :
    Int.add (Int.subNatNat a b) (Int.subNatNat c d) = Int.subNatNat (Nat.add a c) (Nat.add b d) := by
  rw [Int.add_eq_subNatNat]
  apply Int.subNatNat_eq_of_add_eq
  have h1 := Int.pos_sub_neg_eq a b
  have h2 := Int.pos_sub_neg_eq c d
  have hs : Nat.add (Nat.add (Int.posPart (Int.subNatNat a b)) b) (Nat.add (Int.posPart (Int.subNatNat c d)) d) =
      Nat.add (Nat.add a (Int.negPart (Int.subNatNat a b))) (Nat.add c (Int.negPart (Int.subNatNat c d))) := by
    rw [h1, h2]
  have hL : Nat.add (Nat.add (Int.posPart (Int.subNatNat a b)) (Int.posPart (Int.subNatNat c d))) (Nat.add b d) =
      Nat.add (Nat.add (Int.posPart (Int.subNatNat a b)) b) (Nat.add (Int.posPart (Int.subNatNat c d)) d) := by
    rw [Nat.add_assoc, ← Nat.add_assoc (Int.posPart (Int.subNatNat c d)) b d, Nat.add_comm (Int.posPart (Int.subNatNat c d)) b, Nat.add_assoc b, ← Nat.add_assoc]
  have hR : Nat.add (Nat.add a c) (Nat.add (Int.negPart (Int.subNatNat a b)) (Int.negPart (Int.subNatNat c d))) =
      Nat.add (Nat.add a (Int.negPart (Int.subNatNat a b))) (Nat.add c (Int.negPart (Int.subNatNat c d))) := by
    rw [Nat.add_assoc, ← Nat.add_assoc c (Int.negPart (Int.subNatNat a b)), Nat.add_comm c (Int.negPart (Int.subNatNat a b)), Nat.add_assoc (Int.negPart (Int.subNatNat a b)), ← Nat.add_assoc]
  rw [hL, hR]; exact hs

theorem Int.neg_eq_subNatNat (x : Int) : Int.neg x = Int.subNatNat (Int.negPart x) (Int.posPart x) := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => rfl
  | negSucc n => rfl

theorem Int.subNatNat_neg (a b : Nat) : Int.neg (Int.subNatNat a b) = Int.subNatNat b a := by
  rw [Int.neg_eq_subNatNat]
  apply Int.subNatNat_eq_of_add_eq
  rw [Nat.add_comm (Int.negPart (Int.subNatNat a b)) a, Nat.add_comm b (Int.posPart (Int.subNatNat a b))]
  exact Eq.symm (Int.pos_sub_neg_eq a b)

theorem Int.mul_eq_subNatNat (x y : Int) :
    Int.mul x y = Int.subNatNat
      (Nat.add (Nat.mul (Int.posPart x) (Int.posPart y)) (Nat.mul (Int.negPart x) (Int.negPart y)))
      (Nat.add (Nat.mul (Int.posPart x) (Int.negPart y)) (Nat.mul (Int.negPart x) (Int.posPart y))) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      dsimp only [Int.mul, Int.posPart, Int.negPart]
      rw [Nat.zero_mul b]; try rfl
    | negSucc b =>
      dsimp only [Int.mul, Int.posPart, Int.negPart]
      rw [Int.neg_eq_subNatNat]
      dsimp only [Int.posPart, Int.negPart]
      rw [Nat.zero_mul (Nat.succ b)]; try rfl
  | negSucc a =>
    cases y with
    | ofNat b =>
      dsimp only [Int.mul, Int.posPart, Int.negPart]
      rw [Int.neg_eq_subNatNat]
      dsimp only [Int.posPart, Int.negPart]
      rw [Nat.zero_mul b, Nat.zero_add, Nat.zero_add]; try rfl
    | negSucc b =>
      dsimp only [Int.mul, Int.posPart, Int.negPart]
      rw [Nat.zero_mul (Nat.succ b), Nat.zero_add, Nat.zero_add]; try rfl

theorem Int.le_of_eq {x y : Int} (h : x = y) : Int.le x y := by
  rw [h]; exact Int.le_refl y

theorem Int.le_iff_parts_mp {x y : Int} (h : Int.le x y) :
    Nat.le (Nat.add (Int.posPart x) (Int.negPart y)) (Nat.add (Int.posPart y) (Int.negPart x)) := by
  apply Int.nat_le_of_subNatNat_le
  rw [Int.subNatNat_pos_neg, Int.subNatNat_pos_neg]
  exact h

theorem Int.le_iff_parts_mpr {x y : Int}
    (h : Nat.le (Nat.add (Int.posPart x) (Int.negPart y)) (Nat.add (Int.posPart y) (Int.negPart x))) :
    Int.le x y := by
  rw [← Int.subNatNat_pos_neg x, ← Int.subNatNat_pos_neg y]
  exact Int.subNatNat_le_of_nat_le (Int.posPart x) (Int.negPart x) (Int.posPart y) (Int.negPart y) h

theorem Int.le_trans {x y z : Int} (h1 : Int.le x y) (h2 : Int.le y z) : Int.le x z := by
  apply Int.le_iff_parts_mpr
  apply @Nat.le_of_add_le_add_right (Nat.add (Int.posPart x) (Int.negPart z)) (Nat.add (Int.posPart z) (Int.negPart x)) (Nat.add (Int.posPart y) (Int.negPart y))
  have s1 := Int.le_iff_parts_mp h1
  have s2 := Int.le_iff_parts_mp h2
  have s12 := Nat.add_le_add s1 s2
  have hL : Nat.add (Nat.add (Int.posPart x) (Int.negPart z)) (Nat.add (Int.posPart y) (Int.negPart y)) =
      Nat.add (Nat.add (Int.posPart x) (Int.negPart y)) (Nat.add (Int.posPart y) (Int.negPart z)) := by
    rw [Nat.add_assoc, ← Nat.add_assoc (Int.negPart z), Nat.add_comm (Int.negPart z) (Int.posPart y)]
    rw [Nat.add_assoc (Int.posPart y), Nat.add_comm (Int.negPart z) (Int.negPart y), ← Nat.add_assoc (Int.posPart y), Nat.add_comm (Int.posPart y) (Int.negPart y), Nat.add_assoc (Int.negPart y), ← Nat.add_assoc]
  have hR : Nat.add (Nat.add (Int.posPart z) (Int.negPart x)) (Nat.add (Int.posPart y) (Int.negPart y)) =
      Nat.add (Nat.add (Int.posPart y) (Int.negPart x)) (Nat.add (Int.posPart z) (Int.negPart y)) := by
    rw [Nat.add_assoc, ← Nat.add_assoc (Int.negPart x), Nat.add_comm (Int.negPart x) (Int.posPart y), Nat.add_assoc (Int.posPart y), ← Nat.add_assoc, Nat.add_comm (Int.posPart z) (Int.posPart y), Nat.add_assoc (Int.posPart y), ← Nat.add_assoc (Int.posPart z), Nat.add_comm (Int.posPart z) (Int.negPart x), Nat.add_assoc (Int.negPart x), ← Nat.add_assoc]
  rw [hL, hR]; exact s12

theorem Int.le_antisymm {x y : Int} (h1 : Int.le x y) (h2 : Int.le y x) : x = y := by
  rw [← Int.subNatNat_pos_neg x, ← Int.subNatNat_pos_neg y]
  exact Int.subNatNat_eq_of_add_eq (Int.posPart x) (Int.negPart x) (Int.posPart y) (Int.negPart y) (Nat.le_antisymm (Int.le_iff_parts_mp h1) (Int.le_iff_parts_mp h2))

theorem Int.add_comm (x y : Int) : Int.add x y = Int.add y x := by
  rw [Int.add_eq_subNatNat x y, Int.add_eq_subNatNat y x, Nat.add_comm (Int.posPart x), Nat.add_comm (Int.negPart x)]

theorem Int.add_zero (x : Int) : Int.add x (Int.ofNat 0) = x := by
  rw [Int.add_eq_subNatNat]; dsimp only [Int.posPart, Int.negPart]
  rw [Nat.add_zero, Nat.add_zero]; exact Int.subNatNat_pos_neg x

theorem Int.zero_add (x : Int) : Int.add (Int.ofNat 0) x = x := by
  rw [Int.add_comm]; exact Int.add_zero x

theorem Int.add_assoc (x y z : Int) : Int.add (Int.add x y) z = Int.add x (Int.add y z) := by
  rw [← Int.subNatNat_pos_neg x, ← Int.subNatNat_pos_neg y, ← Int.subNatNat_pos_neg z]
  rw [Int.subNatNat_add, Int.subNatNat_add, Int.subNatNat_add, Int.subNatNat_add, Nat.add_assoc, Nat.add_assoc]

theorem Int.add_neg_cancel (x : Int) : Int.add x (Int.neg x) = Int.ofNat 0 := by
  have h1 : Int.add (Int.subNatNat (Int.posPart x) (Int.negPart x)) (Int.subNatNat (Int.negPart x) (Int.posPart x)) = Int.add x (Int.neg x) := by
    rw [Int.subNatNat_pos_neg, ← Int.neg_eq_subNatNat]
  rw [← h1, Int.subNatNat_add]
  change Int.subNatNat (Nat.add (Int.posPart x) (Int.negPart x)) (Nat.add (Int.negPart x) (Int.posPart x)) = Int.subNatNat 0 0
  apply Int.subNatNat_eq_of_add_eq
  rw [Nat.add_zero, Nat.zero_add, Nat.add_comm]

theorem Int.neg_add_cancel (x : Int) : Int.add (Int.neg x) x = Int.ofNat 0 := by
  rw [Int.add_comm]; exact Int.add_neg_cancel x

theorem Int.neg_neg (x : Int) : Int.neg (Int.neg x) = x := by
  rw [Int.neg_eq_subNatNat x, Int.subNatNat_neg]; exact Int.subNatNat_pos_neg x

theorem Int.neg_add (x y : Int) : Int.neg (Int.add x y) = Int.add (Int.neg x) (Int.neg y) := by
  rw [Int.add_eq_subNatNat, Int.subNatNat_neg, Int.neg_eq_subNatNat x, Int.neg_eq_subNatNat y, Int.subNatNat_add]

theorem Int.add_le_add_right {x y : Int} (h : Int.le x y) (z : Int) : Int.le (Int.add x z) (Int.add y z) := by
  rw [Int.add_eq_subNatNat x z, Int.add_eq_subNatNat y z]
  apply Int.subNatNat_le_of_nat_le
  have s := Nat.add_le_add_right (Int.le_iff_parts_mp h) (Nat.add (Int.posPart z) (Int.negPart z))
  have hL : Nat.add (Nat.add (Int.posPart x) (Int.posPart z)) (Nat.add (Int.negPart y) (Int.negPart z)) =
      Nat.add (Nat.add (Int.posPart x) (Int.negPart y)) (Nat.add (Int.posPart z) (Int.negPart z)) := by
    rw [Nat.add_assoc, ← Nat.add_assoc (Int.posPart z) (Int.negPart y), Nat.add_comm (Int.posPart z) (Int.negPart y), Nat.add_assoc (Int.negPart y), ← Nat.add_assoc]
  have hR : Nat.add (Nat.add (Int.posPart y) (Int.posPart z)) (Nat.add (Int.negPart x) (Int.negPart z)) =
      Nat.add (Nat.add (Int.posPart y) (Int.negPart x)) (Nat.add (Int.posPart z) (Int.negPart z)) := by
    rw [Nat.add_assoc, ← Nat.add_assoc (Int.posPart z) (Int.negPart x), Nat.add_comm (Int.posPart z) (Int.negPart x), Nat.add_assoc (Int.negPart x), ← Nat.add_assoc]
  rw [hL, hR]; exact s

theorem Int.add_le_add_left {x y : Int} (h : Int.le x y) (z : Int) : Int.le (Int.add z x) (Int.add z y) := by
  rw [Int.add_comm z x, Int.add_comm z y]; exact Int.add_le_add_right h z

theorem Int.add_le_add {a b c d : Int} (h1 : Int.le a b) (h2 : Int.le c d) : Int.le (Int.add a c) (Int.add b d) :=
  Int.le_trans (Int.add_le_add_right h1 c) (Int.add_le_add_left h2 b)

theorem Int.le_of_lt {x y : Int} (h : Int.lt x y) : Int.le x y := by
  have h01 : Int.le (Int.ofNat 0) (Int.ofNat 1) := rfl
  have s := Int.add_le_add_left h01 x
  rw [Int.add_zero x] at s
  exact Int.le_trans s h

theorem Int.le_or_gt (x y : Int) : Int.le x y ∨ Int.lt y x := by
  have hc := Nat.le_or_gt (Nat.add (Int.posPart x) (Int.negPart y)) (Nat.add (Int.posPart y) (Int.negPart x))
  cases hc with
  | inl hle => left; exact Int.le_iff_parts_mpr hle
  | inr hgt =>
    right
    dsimp only [Int.lt]
    rw [Int.add_eq_subNatNat y (Int.ofNat 1), ← Int.subNatNat_pos_neg x]
    apply Int.subNatNat_le_of_nat_le
    dsimp only [Int.posPart, Int.negPart]
    rw [Nat.add_zero, Nat.add_comm (Int.posPart y) 1, Nat.succ_add, Nat.zero_add, Nat.succ_add]
    exact hgt

theorem Int.not_lt_self (x : Int) : ¬ (Int.lt x x) := by
  intro h
  have h1 : Int.le (Int.subNatNat (Nat.add (Int.posPart x) 1) (Nat.add (Int.negPart x) 0)) (Int.subNatNat (Int.posPart x) (Int.negPart x)) := by
    rw [Int.subNatNat_pos_neg x]
    have ha := Int.add_eq_subNatNat x (Int.ofNat 1)
    dsimp only [Int.posPart, Int.negPart] at ha
    rw [← ha]; exact h
  have s := Int.nat_le_of_subNatNat_le (Nat.add (Int.posPart x) 1) (Nat.add (Int.negPart x) 0) (Int.posPart x) (Int.negPart x) h1
  have hs : Nat.le (Nat.succ (Nat.add (Int.posPart x) (Int.negPart x))) (Nat.add (Int.posPart x) (Int.negPart x)) := by
    rw [Nat.add_zero (Int.negPart x), Nat.add_comm (Int.posPart x) 1, Nat.succ_add, Nat.zero_add, Nat.succ_add] at s
    exact s
  exact Nat.not_le_of_gt (Nat.le_refl (Nat.succ (Nat.add (Int.posPart x) (Int.negPart x)))) hs

theorem Int.not_le_of_gt {x y : Int} (h : Int.lt y x) : ¬ (Int.le x y) := by
  intro hle; exact Int.not_lt_self y (Int.le_trans h hle)

theorem Int.le_of_not_lt {x y : Int} (h : ¬ (Int.lt y x)) : Int.le x y := by
  have hc := Int.le_or_gt x y
  cases hc with
  | inl hle => exact hle
  | inr hlt => exfalso; exact h hlt

theorem Int.lt_of_not_le {x y : Int} (h : ¬ (Int.le x y)) : Int.lt y x := by
  have hc := Int.le_or_gt x y
  cases hc with
  | inl hle => exfalso; exact h hle
  | inr hlt => exact hlt

theorem Int.lt_or_gt_of_ne {x y : Int} (h : ¬ (x = y)) : Int.lt x y ∨ Int.lt y x := by
  have hc := Int.le_or_gt x y
  cases hc with
  | inl hle =>
    have hc2 := Int.le_or_gt y x
    cases hc2 with
    | inl hle2 => exfalso; exact h (Int.le_antisymm hle hle2)
    | inr hlt => left; exact hlt
  | inr hgt => right; exact hgt

theorem Int.mul_comm (x y : Int) : Int.mul x y = Int.mul y x := by
  rw [Int.mul_eq_subNatNat x y, Int.mul_eq_subNatNat y x]
  rw [Nat.mul_comm (Int.posPart x) (Int.posPart y), Nat.mul_comm (Int.negPart x) (Int.negPart y)]
  rw [Nat.mul_comm (Int.posPart x) (Int.negPart y), Nat.mul_comm (Int.negPart x) (Int.posPart y)]
  rw [Nat.add_comm (Nat.mul (Int.negPart y) (Int.posPart x)) (Nat.mul (Int.posPart y) (Int.negPart x))]

theorem Int.mul_zero (x : Int) : Int.mul x (Int.ofNat 0) = Int.ofNat 0 := by
  cases x with
  | ofNat a => dsimp only [Int.mul]; rw [Nat.mul_zero]
  | negSucc a => dsimp only [Int.mul]; rw [Nat.mul_zero]; try rfl

theorem Int.zero_mul (x : Int) : Int.mul (Int.ofNat 0) x = Int.ofNat 0 := by
  rw [Int.mul_comm]; exact Int.mul_zero x

theorem Int.one_mul (x : Int) : Int.mul (Int.ofNat 1) x = x := by
  cases x with
  | ofNat a => dsimp only [Int.mul]; rw [Nat.one_mul]
  | negSucc a => dsimp only [Int.mul]; rw [Nat.one_mul]; try rfl

theorem Int.mul_one (x : Int) : Int.mul x (Int.ofNat 1) = x := by
  rw [Int.mul_comm]; exact Int.one_mul x

theorem Int.neg_mul (x y : Int) : Int.mul (Int.neg x) y = Int.neg (Int.mul x y) := by
  cases x with
  | ofNat a =>
    cases a with
    | zero =>
      change Int.mul (Int.ofNat 0) y = Int.neg (Int.mul (Int.ofNat 0) y)
      rw [Int.zero_mul]; try rfl
    | succ k =>
      cases y with
      | ofNat b => rfl
      | negSucc b =>
        dsimp only [Int.neg, Int.mul]
        exact Eq.symm (Int.neg_neg (Int.ofNat (Nat.mul (Nat.succ k) (Nat.succ b))))
  | negSucc a =>
    cases y with
    | ofNat b =>
      dsimp only [Int.neg, Int.mul]
      exact Eq.symm (Int.neg_neg (Int.ofNat (Nat.mul (Nat.succ a) b)))
    | negSucc b => rfl

theorem Int.mul_neg (x y : Int) : Int.mul x (Int.neg y) = Int.neg (Int.mul x y) := by
  rw [Int.mul_comm x (Int.neg y), Int.neg_mul, Int.mul_comm]

theorem Int.subNatNat_mul_ofNat (a b c : Nat) :
    Int.mul (Int.subNatNat a b) (Int.ofNat c) = Int.subNatNat (Nat.mul a c) (Nat.mul b c) := by
  rw [Int.mul_eq_subNatNat]; dsimp only [Int.posPart, Int.negPart]
  rw [Nat.mul_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
  apply Int.subNatNat_eq_of_add_eq
  rw [← Nat.add_mul, ← Nat.add_mul, Int.pos_sub_neg_eq a b]

theorem Int.add_mul_ofNat (x y : Int) (c : Nat) :
    Int.mul (Int.add x y) (Int.ofNat c) = Int.add (Int.mul x (Int.ofNat c)) (Int.mul y (Int.ofNat c)) := by
  rw [← Int.subNatNat_pos_neg x, ← Int.subNatNat_pos_neg y]
  rw [Int.subNatNat_add, Int.subNatNat_mul_ofNat, Int.subNatNat_mul_ofNat, Int.subNatNat_mul_ofNat, Int.subNatNat_add]
  rw [Nat.add_mul, Nat.add_mul]

theorem Int.add_mul (x y z : Int) : Int.mul (Int.add x y) z = Int.add (Int.mul x z) (Int.mul y z) := by
  cases z with
  | ofNat c => exact Int.add_mul_ofNat x y c
  | negSucc c =>
    have hn : Int.negSucc c = Int.neg (Int.ofNat (Nat.succ c)) := rfl
    rw [hn, Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.add_mul_ofNat, Int.neg_add]

theorem Int.mul_add (x y z : Int) : Int.mul x (Int.add y z) = Int.add (Int.mul x y) (Int.mul x z) := by
  rw [Int.mul_comm x (Int.add y z), Int.add_mul, Int.mul_comm y x, Int.mul_comm z x]

theorem Int.mul_sub (a b c : Int) : Int.mul a (Int.sub b c) = Int.sub (Int.mul a b) (Int.mul a c) := by
  dsimp only [Int.sub]; rw [Int.mul_add, Int.mul_neg]

theorem Int.sub_mul (a b c : Int) : Int.mul (Int.sub a b) c = Int.sub (Int.mul a c) (Int.mul b c) := by
  dsimp only [Int.sub]; rw [Int.add_mul, Int.neg_mul]

theorem Int.mul_nonneg {a b : Int} (ha : Int.le (Int.ofNat 0) a) (hb : Int.le (Int.ofNat 0) b) :
    Int.le (Int.ofNat 0) (Int.mul a b) := by
  revert ha; revert hb
  cases a with
  | ofNat an =>
    cases b with
    | ofNat bn => intro _ _; rfl
    | negSucc bn => intro hb _; exfalso; exact Bool.false_ne_true hb
  | negSucc an => intro _ ha; exfalso; exact Bool.false_ne_true ha

theorem Int.mul_assoc_ofNat (x y : Int) (c : Nat) :
    Int.mul (Int.mul x y) (Int.ofNat c) = Int.mul x (Int.mul y (Int.ofNat c)) := by
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b => dsimp only [Int.mul]; rw [Nat.mul_assoc]
    | negSucc b =>
      have hn : Int.negSucc b = Int.neg (Int.ofNat (Nat.succ b)) := rfl
      rw [hn, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg]
      dsimp only [Int.mul]; rw [Nat.mul_assoc]
  | negSucc a =>
    have ha : Int.negSucc a = Int.neg (Int.ofNat (Nat.succ a)) := rfl
    rw [ha, Int.neg_mul, Int.neg_mul, Int.neg_mul]
    cases y with
    | ofNat b => dsimp only [Int.mul]; rw [Nat.mul_assoc]
    | negSucc b =>
      have hb : Int.negSucc b = Int.neg (Int.ofNat (Nat.succ b)) := rfl
      rw [hb, Int.mul_neg, Int.neg_mul, Int.neg_mul, Int.mul_neg]
      dsimp only [Int.mul]; rw [Nat.mul_assoc]

theorem Int.mul_assoc (x y z : Int) : Int.mul (Int.mul x y) z = Int.mul x (Int.mul y z) := by
  cases z with
  | ofNat c => exact Int.mul_assoc_ofNat x y c
  | negSucc c =>
    have hc : Int.negSucc c = Int.neg (Int.ofNat (Nat.succ c)) := rfl
    rw [hc, Int.mul_neg, Int.mul_neg, Int.mul_neg, Int.mul_assoc_ofNat]

theorem Int.mul_le_mul_ofNat_left {x y : Int} (w : Nat) (h : Int.le x y) :
    Int.le (Int.mul (Int.ofNat w) x) (Int.mul (Int.ofNat w) y) := by
  rw [Int.mul_comm (Int.ofNat w) x, Int.mul_comm (Int.ofNat w) y]
  rw [← Int.subNatNat_pos_neg x, ← Int.subNatNat_pos_neg y, Int.subNatNat_mul_ofNat, Int.subNatNat_mul_ofNat]
  apply Int.subNatNat_le_of_nat_le
  rw [← Nat.add_mul, ← Nat.add_mul]
  exact Nat.mul_le_mul_right w (Int.le_iff_parts_mp h)

theorem Int.mul_lt_mul_ofNat_left {x y : Int} {w : Nat} (hw : Nat.lt 0 w) (h : Int.lt x y) :
    Int.lt (Int.mul (Int.ofNat w) x) (Int.mul (Int.ofNat w) y) := by
  have s := Int.mul_le_mul_ofNat_left w h
  rw [Int.mul_add (Int.ofNat w) x (Int.ofNat 1), Int.mul_one (Int.ofNat w)] at s
  have hw1 : Int.le (Int.ofNat 1) (Int.ofNat w) := hw
  exact Int.le_trans (Int.add_le_add_left hw1 (Int.mul (Int.ofNat w) x)) s

theorem Int.ediv_add_emod (a b : Int) : Int.add (Int.mul b (Int.div a b)) (Int.mod a b) = a := by
  dsimp only [Int.mod, Int.sub]
  rw [Int.add_comm (Int.mul b (Int.div a b)), Int.add_assoc, Int.neg_add_cancel, Int.add_zero]

theorem Int.emod_nonneg_nat (a : Int) {k : Nat} (hk : Nat.lt 0 k) : Int.le (Int.ofNat 0) (Int.mod a (Int.ofNat k)) := by
  revert hk
  cases k with
  | zero => intro hk; exfalso; exact Nat.not_le_of_gt hk (Nat.le_refl 0)
  | succ d =>
    intro _
    cases a with
    | ofNat m =>
      dsimp only [Int.mod, Int.div, Int.sub, Int.mul]
      rw [Int.neg_eq_subNatNat]; dsimp only [Int.posPart, Int.negPart]
      change Int.le (Int.subNatNat 0 0) (Int.add (Int.subNatNat m 0) (Int.subNatNat 0 (Nat.mul (Nat.succ d) (Nat.div m (Nat.succ d)))))
      rw [Int.subNatNat_add, Nat.add_zero, Nat.zero_add]
      apply Int.subNatNat_le_of_nat_le
      rw [Nat.zero_add, Nat.add_zero]
      exact Nat.div_mul_le m (Nat.succ d)
    | negSucc m =>
      dsimp only [Int.mod, Int.div, Int.sub]
      have hq : Int.mul (Int.ofNat (Nat.succ d)) (Int.negSucc (Nat.div m (Nat.succ d))) =
          Int.neg (Int.ofNat (Nat.mul (Nat.succ d) (Nat.succ (Nat.div m (Nat.succ d))))) := rfl
      rw [hq, Int.neg_neg]
      change Int.le (Int.subNatNat 0 0) (Int.add (Int.subNatNat 0 (Nat.succ m)) (Int.subNatNat (Nat.mul (Nat.succ d) (Nat.succ (Nat.div m (Nat.succ d)))) 0))
      rw [Int.subNatNat_add, Nat.zero_add, Nat.add_zero]
      apply Int.subNatNat_le_of_nat_le
      rw [Nat.zero_add, Nat.add_zero]
      exact Nat.lt_mul_div_succ m (Nat.succ d) (Nat.succ_le_succ (Nat.zero_le d))

theorem Int.emod_lt (a : Int) {k : Nat} (hk : Nat.lt 0 k) : Int.lt (Int.mod a (Int.ofNat k)) (Int.ofNat k) := by
  revert hk
  cases k with
  | zero => intro hk; exfalso; exact Nat.not_le_of_gt hk (Nat.le_refl 0)
  | succ d =>
    intro _
    cases a with
    | ofNat m =>
      dsimp only [Int.lt, Int.mod, Int.div, Int.sub, Int.mul]
      rw [Int.neg_eq_subNatNat]; dsimp only [Int.posPart, Int.negPart]
      change Int.le (Int.add (Int.add (Int.subNatNat m 0) (Int.subNatNat 0 (Nat.mul (Nat.succ d) (Nat.div m (Nat.succ d))))) (Int.subNatNat 1 0)) (Int.subNatNat (Nat.succ d) 0)
      rw [Int.subNatNat_add, Int.subNatNat_add, Nat.zero_add]
      change Int.le (Int.subNatNat (Nat.add m 1) (Nat.mul (Nat.succ d) (Nat.div m (Nat.succ d)))) (Int.subNatNat (Nat.succ d) 0)
      apply Int.subNatNat_le_of_nat_le
      rw [Nat.add_comm (Nat.succ d)]
      exact Nat.lt_mul_div_succ m (Nat.succ d) (Nat.succ_le_succ (Nat.zero_le d))
    | negSucc m =>
      dsimp only [Int.lt, Int.mod, Int.div, Int.sub]
      have hq : Int.mul (Int.ofNat (Nat.succ d)) (Int.negSucc (Nat.div m (Nat.succ d))) =
          Int.neg (Int.ofNat (Nat.mul (Nat.succ d) (Nat.succ (Nat.div m (Nat.succ d))))) := rfl
      rw [hq, Int.neg_neg]
      change Int.le (Int.add (Int.subNatNat (Nat.mul (Nat.succ d) (Nat.succ (Nat.div m (Nat.succ d)))) (Nat.succ m)) (Int.subNatNat 1 0)) (Int.subNatNat (Nat.succ d) 0)
      rw [Int.subNatNat_add]
      change Int.le (Int.subNatNat (Nat.add (Nat.mul (Nat.succ d) (Nat.succ (Nat.div m (Nat.succ d)))) 1) (Nat.succ m)) (Int.subNatNat (Nat.succ d) 0)
      apply Int.subNatNat_le_of_nat_le
      change Nat.le (Nat.add (Nat.add (Nat.mul (Nat.succ d) (Nat.div m (Nat.succ d))) (Nat.succ d)) 1) (Nat.add (Nat.succ d) (Nat.succ m))
      rw [Nat.add_comm (Nat.mul (Nat.succ d) (Nat.div m (Nat.succ d))) (Nat.succ d), Nat.add_assoc]
      exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.div_mul_le m (Nat.succ d))) (Nat.succ d)

theorem Int.le_ediv_of_mul_le_nat {x r : Int} {d : Nat} (hd : Nat.lt 0 d)
    (h : Int.le (Int.mul (Int.ofNat d) x) r) : Int.le x (Int.div r (Int.ofNat d)) := by
  apply Int.le_of_not_lt
  intro hlt
  have hm := Int.mul_le_mul_ofNat_left d hlt
  rw [Int.mul_add (Int.ofNat d) (Int.div r (Int.ofNat d)) (Int.ofNat 1), Int.mul_one (Int.ofNat d)] at hm
  have hr := Int.ediv_add_emod r (Int.ofNat d)
  have hrm := Int.emod_lt r hd
  have h1 := Int.add_le_add_left hrm (Int.mul (Int.ofNat d) (Int.div r (Int.ofNat d)))
  rw [← Int.add_assoc (Int.mul (Int.ofNat d) (Int.div r (Int.ofNat d))) (Int.mod r (Int.ofNat d)) (Int.ofNat 1), hr] at h1
  exact Int.not_le_of_gt h1 (Int.le_trans hm h)

theorem Int.neg_mul_neg (a b : Int) : Int.mul (Int.neg a) (Int.neg b) = Int.mul a b := by
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem Int.natCast_mul (a b : Nat) : Int.ofNat (Nat.mul a b) = Int.mul (Int.ofNat a) (Int.ofNat b) := rfl

theorem Int.sub_zero (a : Int) : Int.sub a (Int.ofNat 0) = a := Int.add_zero a
