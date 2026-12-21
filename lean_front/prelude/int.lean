-- lean_front/prelude/int.lean
-- 0-Axiom Kernel-Checked `Bool`, `Nat` Order/Div/Mod, and `Int` Parts/Order Theorems.
-- Embedded into `.rodata` via `@embed("prelude/")` and verified directly by `lean_kernel` (axioms = []).

-- Part 1: Bool & Nat Order / Division / Modulo Theorems
theorem Bool.eq_true_of_not_eq_false (b : Bool) (h : ¬ (b = false)) : b = true := by
  cases b with
  | false => exfalso; exact h rfl
  | true => rfl

theorem Bool.eq_false_of_not_eq_true (b : Bool) (h : ¬ (b = true)) : b = false := by
  cases b with
  | false => rfl
  | true => exfalso; exact h rfl

theorem Bool.eq_false_or_eq_true (b : Bool) : b = false ∨ b = true := by
  cases b with
  | false => left; rfl
  | true => right; rfl

theorem Bool.and_left {a b : Bool} (h : Bool.and a b = true) : a = true := by
  cases a with
  | false => exact h
  | true => rfl

theorem Bool.and_right {a b : Bool} (h : Bool.and a b = true) : b = true := by
  cases a with
  | false => exfalso; exact Bool.false_ne_true h
  | true => exact h

theorem Nat.ble_eq_false_of_lt {a b : Nat} (h : Nat.lt b a) : Nat.ble a b = false := by
  revert h; revert b
  induction a with
  | zero => intro b h; exfalso; exact Bool.false_ne_true h
  | succ a ih =>
    intro b
    cases b with
    | zero => intro _; rfl
    | succ b => intro h; exact @ih b h

theorem Nat.lt_of_ble_eq_false {a b : Nat} (h : Nat.ble a b = false) : Nat.lt b a := by
  revert h; revert b
  induction a with
  | zero => intro b h; exfalso; exact Bool.true_ne_false h
  | succ a ih =>
    intro b
    cases b with
    | zero => intro _; rfl
    | succ b => intro h; exact @ih b h

theorem Nat.le_or_gt (a b : Nat) : Nat.le a b ∨ Nat.lt b a := by
  have hc : Nat.ble a b = false ∨ Nat.ble a b = true := Bool.eq_false_or_eq_true (Nat.ble a b)
  cases hc with
  | inl hf => right; exact Nat.lt_of_ble_eq_false hf
  | inr ht => left; exact ht

theorem Nat.le_of_not_lt {a b : Nat} (h : ¬ (Nat.lt b a)) : Nat.le a b := by
  have hc : Nat.le a b ∨ Nat.lt b a := Nat.le_or_gt a b
  cases hc with
  | inl hle => exact hle
  | inr hlt => exfalso; exact h hlt

theorem Nat.not_le_of_gt {a b : Nat} (h : Nat.lt b a) : ¬ (Nat.le a b) := by
  intro hle
  have hf : Nat.ble a b = false := Nat.ble_eq_false_of_lt h
  exact Bool.false_ne_true (Eq.trans (Eq.symm hf) hle)

theorem Nat.not_lt_of_ge {n m : Nat} (h : Nat.le m n) : ¬ (Nat.lt n m) :=
  fun hlt => @Nat.not_le_of_gt m n hlt h

theorem Nat.not_lt {n m : Nat} : ¬ (Nat.lt n m) ↔ Nat.le m n :=
  Iff.intro (fun h => @Nat.le_of_not_lt m n h) (fun h => @Nat.not_lt_of_ge n m h)

theorem Nat.not_le {n m : Nat} : ¬ (Nat.le n m) ↔ Nat.lt m n :=
  Iff.intro
    (fun h => match Nat.le_or_gt n m with | Or.inl hle => False.elim (h hle) | Or.inr hlt => hlt)
    (fun h => @Nat.not_le_of_gt n m h)

theorem Nat.dvd_refl (a : Nat) : Nat.dvd a a :=
  ⟨1, Eq.symm (Nat.mul_one a)⟩

theorem Nat.dvd_trans {a b c : Nat} (h1 : Nat.dvd a b) (h2 : Nat.dvd b c) : Nat.dvd a c := by
  cases h1 with
  | intro k1 hk1 =>
    cases h2 with
    | intro k2 hk2 =>
      exact ⟨Nat.mul k1 k2, by rw [hk2, hk1, Nat.mul_assoc]⟩

theorem Nat.dvd_add {a b c : Nat} (h1 : Nat.dvd a b) (h2 : Nat.dvd a c) : Nat.dvd a (Nat.add b c) := by
  cases h1 with
  | intro k1 hk1 =>
    cases h2 with
    | intro k2 hk2 =>
      exact ⟨Nat.add k1 k2, by rw [hk1, hk2, Nat.mul_add]⟩

theorem Nat.dvd_mul_right (a b : Nat) : Nat.dvd a (Nat.mul a b) := ⟨b, rfl⟩

theorem Nat.dvd_mul_left (a b : Nat) : Nat.dvd b (Nat.mul a b) := ⟨a, Nat.mul_comm a b⟩

theorem List.take_succ_eq_append_getElem {α : Type} {l : List α} {i : Nat} (h : Nat.lt i l.length) :
    List.take (Nat.succ i) l = List.append (List.take i l) [List.getElem l i h] := by
  revert h; revert i
  induction l with
  | nil =>
    intro i h; exfalso; exact Bool.false_ne_true h
  | cons hd tl ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ k =>
      dsimp only [List.take, List.append]
      rw [@ih k h]
      try rfl

theorem List.mem_filter {α : Type} {x : α} {p : α → Bool} {l : List α} :
    List.mem x (List.filter p l) ↔ List.mem x l ∧ p x = true := by
  induction l with
  | nil =>
    exact Iff.intro (fun h => False.elim h) (fun h => False.elim h.1)
  | cons hd tl ih =>
    dsimp only [List.filter]
    cases hp : p hd with
    | false =>
      dsimp only
      exact Iff.intro
        (fun h => let r := ih.mp h; ⟨Or.inr r.1, r.2⟩)
        (fun h => match h.1 with
          | Or.inl heq => False.elim (Bool.false_ne_true (Eq.trans (Eq.symm hp) (Eq.trans (congrArg p (Eq.symm heq)) h.2)))
          | Or.inr htl => ih.mpr ⟨htl, h.2⟩)
    | true =>
      dsimp only
      exact Iff.intro
        (fun h => match h with
          | Or.inl heq => ⟨Or.inl heq, Eq.trans (congrArg p heq) hp⟩
          | Or.inr htl => let r := ih.mp htl; ⟨Or.inr r.1, r.2⟩)
        (fun h => match h.1 with
          | Or.inl heq => Or.inl heq
          | Or.inr htl => Or.inr (ih.mpr ⟨htl, h.2⟩))

theorem List.length_filter_le {α : Type} (p : α → Bool) (l : List α) :
    Nat.le (List.filter p l).length l.length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons hd tl ih =>
    dsimp only [List.filter]
    cases p hd with
    | false => exact Nat.le_step ih
    | true => exact Nat.succ_le_succ ih

theorem List.take_add {α : Type} {l : List α} {i j : Nat} :
    List.take (Nat.add i j) l = List.append (List.take i l) (List.take j (List.drop i l)) := by
  revert l
  induction i with
  | zero =>
    intro l
    rw [Nat.zero_add, List.take_zero, List.drop_zero]
    rfl
  | succ k ih =>
    intro l
    cases l with
    | nil =>
      simp only [List.take_nil, List.drop_nil]
    | cons hd tl =>
      rw [Nat.succ_add, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons]
      dsimp only [List.append]
      rw [ih]

theorem List.mem_append {α : Type} {a : α} {s t : List α} :
    List.mem a (List.append s t) ↔ List.mem a s ∨ List.mem a t := by
  induction s with
  | nil =>
    exact Iff.intro (fun h => Or.inr h) (fun h => match h with | Or.inl hf => False.elim hf | Or.inr ht => ht)
  | cons hd tl ih =>
    exact Iff.intro
      (fun h => match h with
        | Or.inl heq => Or.inl (Or.inl heq)
        | Or.inr htl => match ih.mp htl with | Or.inl hs => Or.inl (Or.inr hs) | Or.inr ht => Or.inr ht)
      (fun h => match h with
        | Or.inl hs => match hs with | Or.inl heq => Or.inl heq | Or.inr htl => Or.inr (ih.mpr (Or.inl htl))
        | Or.inr ht => Or.inr (ih.mpr (Or.inr ht)))

theorem List.mem_nil_iff {α : Type} (a : α) : List.mem a List.nil ↔ False := Iff.refl False

theorem List.map_nil {α β : Type} (f : α → β) : List.map f List.nil = List.nil := rfl

theorem List.map_cons {α β : Type} (f : α → β) (a : α) (l : List α) :
    List.map f (List.cons a l) = List.cons (f a) (List.map f l) := rfl

def List.isEmpty {α : Type} (l : List α) : Bool :=
  @List.rec α (fun _ => Bool) true (fun _ _ _ => false) l

def List.all {α : Type} (l : List α) (p : α → Bool) : Bool :=
  @List.rec α (fun _ => Bool) true (fun x _ ih => Bool.and (p x) ih) l

def List.any {α : Type} (l : List α) (p : α → Bool) : Bool :=
  @List.rec α (fun _ => Bool) false (fun x _ ih => Bool.or (p x) ih) l

def List.contains {α : Type} [BEq α] (l : List α) (a : α) : Bool :=
  @List.rec α (fun _ => Bool) false (fun x _ ih => Bool.or (BEq.beq x a) ih) l

theorem Int.natCast_nonneg (n : Nat) : Int.le (Int.ofNat 0) (Int.ofNat n) := Nat.zero_le n

theorem Int.ofNat_lt {n m : Nat} : Int.lt (Int.ofNat n) (Int.ofNat m) ↔ Nat.lt n m :=
  Iff.refl (Nat.lt n m)

theorem Nat.le_succ_iff (n : Nat) : Nat.le n (Nat.succ n) ↔ True :=
  Iff.intro (fun _ => True.intro) (fun _ => Nat.le_succ n)

theorem Nat.lt_succ_self_iff (n : Nat) : Nat.lt n (Nat.succ n) ↔ True :=
  Iff.intro (fun _ => True.intro) (fun _ => Nat.lt_succ_self n)

theorem Nat.le_add_one_iff (n : Nat) : Nat.le n (Nat.add n 1) ↔ True :=
  Iff.intro (fun _ => True.intro) (fun _ => Nat.le_succ n)

theorem Nat.lt_add_one_iff (n : Nat) : Nat.lt n (Nat.add n 1) ↔ True :=
  Iff.intro (fun _ => True.intro) (fun _ => Nat.lt_succ_self n)

def List.Nodup {α : Type} (l : List α) : Prop :=
  @List.rec α (fun _ => Prop) True (fun x xs ih => Not (List.mem x xs) ∧ ih) l

theorem List.nodup_nil {α : Type} : List.Nodup (@List.nil α) ↔ True := Iff.refl True

theorem List.nodup_cons {α : Type} {a : α} {l : List α} :
    List.Nodup (List.cons a l) ↔ (Not (List.mem a l) ∧ List.Nodup l) :=
  Iff.refl (Not (List.mem a l) ∧ List.Nodup l)

theorem List.mem_map {α β : Type} {f : α → β} {b : β} {l : List α} :
    List.mem b (List.map f l) ↔ Exists (fun a : α => List.mem a l ∧ f a = b) := by
  induction l with
  | nil =>
    constructor
    · intro h; exact False.elim h
    · intro h; cases h with | intro _ hp => exact False.elim hp.1
  | cons x xs ih =>
    constructor
    · intro h
      cases h with
      | inl heq => exact Exists.intro x (And.intro (Or.inl rfl) (Eq.symm heq))
      | inr htl =>
        cases ih.mp htl with
        | intro a ha => exact Exists.intro a (And.intro (Or.inr ha.1) ha.2)
    · intro h
      cases h with
      | intro a ha =>
        cases ha.1 with
        | inl hax => exact Or.inl (Eq.trans (Eq.symm ha.2) (congrArg f hax))
        | inr htl => exact Or.inr (ih.mpr (Exists.intro a (And.intro htl ha.2)))

def List.erase {α : Type} [BEq α] (l : List α) (a : α) : List α :=
  @List.rec α (fun _ => List α) List.nil
    (fun x xs ih => match BEq.beq x a with | true => xs | false => List.cons x ih) l

theorem List.mem_erase_of_ne {α : Type} [BEq α] [LawfulBEq α] {a b : α} {l : List α} (h : a ≠ b) :
    List.mem a (List.erase l b) ↔ List.mem a l := by
  induction l with
  | nil => exact Iff.refl False
  | cons x xs ih =>
    dsimp only [List.erase]
    cases hxb : BEq.beq x b with
    | true =>
      have hx : x = b := LawfulBEq.eq_of_beq hxb
      subst hx
      constructor
      · intro hm; exact Or.inr hm
      · intro hm
        cases hm with
        | inl hae => exact False.elim (h hae)
        | inr htl => exact htl
    | false =>
      constructor
      · intro hm
        cases hm with
        | inl hae => exact Or.inl hae
        | inr htl => exact Or.inr (ih.mp htl)
      · intro hm
        cases hm with
        | inl hae => exact Or.inl hae
        | inr htl => exact Or.inr (ih.mpr htl)

theorem List.length_pos_of_mem {α : Type} {a : α} {l : List α} (h : List.mem a l) :
    Nat.lt 0 (List.length l) := by
  cases l with
  | nil => exact False.elim h
  | cons _ tl => exact Nat.succ_le_succ (Nat.zero_le (List.length tl))

theorem List.length_erase_of_mem {α : Type} [BEq α] [LawfulBEq α] {a : α} {l : List α} (h : List.mem a l) :
    List.length (List.erase l a) = Nat.sub (List.length l) 1 := by
  induction l with
  | nil => exact False.elim h
  | cons x xs ih =>
    dsimp only [List.erase]
    cases hxa : BEq.beq x a with
    | true =>
      exact Eq.symm (Nat.succ_sub_one (List.length xs))
    | false =>
      have hne : x ≠ a := (beq_eq_false_iff_ne.mp hxa)
      have htl : List.mem a xs := by
        cases h with
        | inl heq => exact False.elim (hne (Eq.symm heq))
        | inr hm => exact hm
      have hpos : Nat.lt 0 (List.length xs) := List.length_pos_of_mem htl
      have ih_len := ih htl
      dsimp only [List.length]
      rw [ih_len]
      have hstep : Nat.succ (Nat.sub (List.length xs) 1) = List.length xs := by
        cases hxs : List.length xs with
        | zero => rw [hxs] at hpos; exact False.elim (Bool.false_ne_true hpos)
        | succ k => rw [Nat.succ_sub_one]
      exact Eq.trans hstep (Eq.symm (Nat.succ_sub_one (List.length xs)))

def List.finRange (n : Nat) : List (Fin n) :=
  @Nat.rec (fun k => List (Fin k)) List.nil
    (fun k ih => List.cons (Fin.mk 0 (Nat.succ_le_succ (Nat.zero_le k)))
      (List.map (fun f : Fin k => Fin.mk (Nat.succ f.val) (Nat.succ_le_succ f.isLt)) ih))
    n

theorem List.length_map {α β : Type} (f : α → β) (l : List α) :
    List.length (List.map f l) = List.length l := by
  induction l with
  | nil => rfl
  | cons _ tl ih => dsimp only [List.map, List.length]; rw [ih]

theorem List.length_finRange (n : Nat) : List.length (List.finRange n) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [List.finRange, List.length]
    rw [List.length_map, ih]

theorem List.mem_finRange {n : Nat} (a : Fin n) : List.mem a (List.finRange n) := by
  revert a
  induction n with
  | zero => intro a; exact False.elim (Bool.false_ne_true a.isLt)
  | succ k ih =>
    intro a
    cases a with
    | mk v hv =>
      cases v with
      | zero => exact Or.inl rfl
      | succ v' =>
        right
        apply List.mem_map.mpr
        exact Exists.intro (Fin.mk v' (Nat.le_of_succ_le_succ hv)) (And.intro (ih (Fin.mk v' (Nat.le_of_succ_le_succ hv))) rfl)

theorem Nat.lt_of_mul_lt_mul_left {a b c : Nat} (h : Nat.lt (Nat.mul a b) (Nat.mul a c)) : Nat.lt b c :=
  match Nat.le_or_gt c b with
  | Or.inl hcb => False.elim (Nat.not_le_of_gt h (Nat.mul_le_mul_left a hcb))
  | Or.inr hbc => hbc

theorem Nat.lt_iff_false_of_le {a b : Nat} (h : Nat.le b a) : Nat.lt a b ↔ False :=
  Iff.intro (fun hlt => Nat.not_lt_of_ge h hlt) (fun hf => False.elim hf)

theorem Nat.le_antisymm {a b : Nat} (h1 : Nat.le a b) (h2 : Nat.le b a) : a = b := by
  revert h2; revert h1; revert b
  induction a with
  | zero =>
    intro b
    cases b with
    | zero => intro _ _; rfl
    | succ b => intro _ h2; exfalso; exact Bool.false_ne_true h2
  | succ a ih =>
    intro b
    cases b with
    | zero => intro h1 _; exfalso; exact Bool.false_ne_true h1
    | succ b => intro h1 h2; exact Nat.succ_congr a b (@ih b h1 h2)

theorem Nat.le_of_add_le_add_right {a b c : Nat} (h : Nat.le (Nat.add a c) (Nat.add b c)) : Nat.le a b := by
  revert h
  induction c with
  | zero => intro h; exact h
  | succ c ih => intro h; exact ih h

theorem Nat.add_right_cancel {a b c : Nat} (h : Nat.add a c = Nat.add b c) : a = b := by
  exact Nat.le_antisymm (Nat.le_of_add_le_add_right (Nat.le_of_eq h)) (Nat.le_of_add_le_add_right (Nat.le_of_eq (Eq.symm h)))

theorem Nat.sub_add_cancel {a b : Nat} (h : Nat.le b a) : Nat.add (Nat.sub a b) b = a := by
  rw [Nat.add_comm]; exact Nat.add_sub_of_le h

theorem Nat.mul_zero (a : Nat) : Nat.mul a 0 = 0 := rfl

theorem Nat.add_mul (a b c : Nat) : Nat.mul (Nat.add a b) c = Nat.add (Nat.mul a c) (Nat.mul b c) := by
  rw [Nat.mul_comm, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

theorem Nat.succ_pred_of_pos {n : Nat} (h : Nat.lt 0 n) : Nat.succ (Nat.pred n) = n := by
  revert h
  cases n with
  | zero => intro h; exfalso; exact Bool.false_ne_true h
  | succ k => intro _; rfl

theorem Nat.lt_of_lt_of_le {a b c : Nat} (h1 : Nat.lt a b) (h2 : Nat.le b c) : Nat.lt a c :=
  Nat.le_trans h1 h2

theorem Nat.one_le_two_pow {n : Nat} : Nat.le 1 (Nat.pow 2 n) :=
  Nat.two_pow_pos n

theorem Nat.sub_eq_zero_of_le {a b : Nat} (h : Nat.le a b) : Nat.sub a b = 0 := by
  revert h; revert b
  induction a with
  | zero =>
    intro b
    induction b with
    | zero => intro _; rfl
    | succ b ih2 => intro _; exact Nat.congr Nat.pred (ih2 (Nat.zero_le b))
  | succ a ih =>
    intro b
    cases b with
    | zero => intro h; exfalso; exact Bool.false_ne_true h
    | succ b => intro h; rw [Nat.sub_succ_succ]; exact @ih b h

theorem Nat.sub_le_of_le_add {a b c : Nat} (h : Nat.le a (Nat.add b c)) : Nat.le (Nat.sub a c) b := by
  have hc : Nat.le c a ∨ Nat.lt a c := Nat.le_or_gt c a
  cases hc with
  | inl hca =>
    apply Nat.le_of_add_le_add_right
    rw [Nat.sub_add_cancel hca]
    exact h
  | inr hac =>
    rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt hac)]

theorem Nat.divFuel_mul_le (fuel a b : Nat) : Nat.le (Nat.mul b (Nat.divFuel fuel a b)) a := by
  revert a
  induction fuel with
  | zero => intro a; exact Nat.zero_le a
  | succ f ih =>
    intro a
    have hcond : Bool.and (Nat.ble 1 b) (Nat.ble b a) = false ∨ Bool.and (Nat.ble 1 b) (Nat.ble b a) = true :=
      Bool.eq_false_or_eq_true (Bool.and (Nat.ble 1 b) (Nat.ble b a))
    dsimp only [Nat.divFuel]
    cases hcond with
    | inl hf => rw [hf]
    | inr ht =>
      rw [ht]
      have hba : Nat.le b a := Bool.and_right ht
      have hsub : Nat.le (Nat.mul b (Nat.divFuel f (Nat.sub a b) b)) (Nat.sub a b) := ih (Nat.sub a b)
      have hstep : Nat.le (Nat.add (Nat.mul b (Nat.divFuel f (Nat.sub a b) b)) b) (Nat.add (Nat.sub a b) b) :=
        Nat.add_le_add_right hsub b
      rw [Nat.sub_add_cancel hba] at hstep
      exact hstep

theorem Nat.div_mul_le (a b : Nat) : Nat.le (Nat.mul b (Nat.div a b)) a := by
  rw [Nat.div_eq_divFuel]
  exact Nat.divFuel_mul_le a a b

theorem Nat.divFuel_lt_mul (fuel a b : Nat) (hfa : Nat.le a fuel) (hb : Nat.lt 0 b) :
    Nat.lt a (Nat.mul b (Nat.succ (Nat.divFuel fuel a b))) := by
  revert hfa; revert a
  induction fuel with
  | zero =>
    intro a hfa
    have h1 : Nat.le (Nat.succ a) 1 := Nat.succ_le_succ hfa
    have h2 : Nat.le (Nat.succ a) b := Nat.le_trans h1 hb
    rw [Nat.mul_one]
    exact h2
  | succ f ih =>
    intro a hfa
    have hcond : Bool.and (Nat.ble 1 b) (Nat.ble b a) = false ∨ Bool.and (Nat.ble 1 b) (Nat.ble b a) = true :=
      Bool.eq_false_or_eq_true (Bool.and (Nat.ble 1 b) (Nat.ble b a))
    dsimp only [Nat.divFuel]
    cases hcond with
    | inl hf =>
      rw [hf]
      have hb1 : Nat.ble 1 b = true := hb
      rw [hb1] at hf
      have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf
      rw [Nat.mul_one]
      exact hab
    | inr ht =>
      rw [ht]
      have hba : Nat.le b a := Bool.and_right ht
      have hle : Nat.le a (Nat.add f b) := Nat.le_trans hfa (Nat.add_le_add_left hb f)
      have hsub_le : Nat.le (Nat.sub a b) f := Nat.sub_le_of_le_add hle
      have hih : Nat.lt (Nat.sub a b) (Nat.mul b (Nat.succ (Nat.divFuel f (Nat.sub a b) b))) := ih (Nat.sub a b) hsub_le
      have hstep : Nat.le (Nat.add (Nat.succ (Nat.sub a b)) b) (Nat.add (Nat.mul b (Nat.succ (Nat.divFuel f (Nat.sub a b) b))) b) :=
        Nat.add_le_add_right hih b
      rw [Nat.succ_add (Nat.sub a b) b, Nat.sub_add_cancel hba] at hstep
      exact hstep

theorem Nat.lt_mul_div_succ (a b : Nat) (hb : Nat.lt 0 b) : Nat.lt a (Nat.mul b (Nat.succ (Nat.div a b))) := by
  rw [Nat.div_eq_divFuel]
  exact Nat.divFuel_lt_mul a a b (Nat.le_refl a) hb

theorem Nat.div_le_of_le_mul {a b c : Nat} (hb : Nat.lt 0 b) (h : Nat.le a (Nat.mul b c)) : Nat.le (Nat.div a b) c := by
  apply Nat.le_of_not_lt
  intro hlt
  have hm1 : Nat.le (Nat.mul b (Nat.succ c)) (Nat.mul b (Nat.div a b)) := Nat.mul_le_mul_left b hlt
  have hm2 : Nat.le (Nat.mul b (Nat.succ c)) (Nat.mul b c) := Nat.le_trans hm1 (Nat.le_trans (Nat.div_mul_le a b) h)
  have hm3 : Nat.lt (Nat.mul b c) (Nat.mul b (Nat.succ c)) := Nat.add_le_add_left hb (Nat.mul b c)
  exact Nat.not_le_of_gt hm3 hm2

theorem Nat.le_div_of_mul_le {a b c : Nat} (hb : Nat.lt 0 b) (h : Nat.le (Nat.mul b c) a) : Nat.le c (Nat.div a b) := by
  apply Nat.le_of_not_lt
  intro hlt
  have hm1 : Nat.le (Nat.mul b (Nat.succ (Nat.div a b))) (Nat.mul b c) := Nat.mul_le_mul_left b hlt
  have hm2 : Nat.lt a (Nat.mul b c) := Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ a b hb) hm1
  exact Nat.not_le_of_gt hm2 h

theorem Nat.div_lt_of_lt_mul {m n k : Nat} (h : Nat.lt m (Nat.mul n k)) : Nat.lt (Nat.div m n) k := by
  apply Nat.le_of_not_lt
  intro hlt
  have hm1 : Nat.le (Nat.mul n k) (Nat.mul n (Nat.div m n)) := Nat.mul_le_mul_left n hlt
  have hm2 : Nat.le (Nat.mul n k) m := Nat.le_trans hm1 (Nat.div_mul_le m n)
  exact Nat.not_le_of_gt h hm2

theorem Nat.div_zero (a : Nat) : Nat.div a 0 = 0 := by
  rw [Nat.div_eq_divFuel]
  cases a with | zero => rfl | succ k => rfl

theorem Nat.zero_div (b : Nat) : Nat.div 0 b = 0 := by
  rw [Nat.div_eq_divFuel]; try rfl

theorem Nat.zero_mod (b : Nat) : Nat.mod 0 b = 0 := by
  dsimp only [Nat.mod]
  rw [Nat.zero_div, Nat.mul_zero]; try rfl

theorem Nat.mod_zero (a : Nat) : Nat.mod a 0 = a := by
  dsimp only [Nat.mod]
  rw [Nat.div_zero, Nat.mul_zero, Nat.sub_zero]

theorem Nat.div_le_div_right {a b c : Nat} (h : Nat.le a b) : Nat.le (Nat.div a c) (Nat.div b c) := by
  cases c with
  | zero => rw [Nat.div_zero, Nat.div_zero]
  | succ k =>
    have hpos : Nat.lt 0 (Nat.succ k) := rfl
    apply Nat.le_div_of_mul_le hpos
    exact Nat.le_trans (Nat.div_mul_le a (Nat.succ k)) h

theorem Nat.mul_div_cancel (m : Nat) {n : Nat} (h : Nat.lt 0 n) : Nat.div (Nat.mul m n) n = m := by
  apply Nat.le_antisymm
  · have hlt : Nat.lt (Nat.mul m n) (Nat.mul n (Nat.succ m)) := by
      rw [Nat.mul_comm n (Nat.succ m), Nat.succ_mul]
      exact Nat.add_le_add_left h (Nat.mul m n)
    exact Nat.le_of_succ_le_succ (Nat.div_lt_of_lt_mul hlt)
  · apply Nat.le_div_of_mul_le h
    rw [Nat.mul_comm]
    exact Nat.le_refl (Nat.mul m n)

theorem Nat.mul_left_comm (a b c : Nat) : Nat.mul a (Nat.mul b c) = Nat.mul b (Nat.mul a c) := by
  rw [← Nat.mul_assoc, Nat.mul_comm a b, Nat.mul_assoc]

theorem Nat.mul_div_cancel' {n m : Nat} (h : Nat.dvd n m) : Nat.mul n (Nat.div m n) = m := by
  cases h with
  | intro k hk =>
    cases n with
    | zero => rw [hk, Nat.zero_mul]; exact Eq.symm (Nat.zero_mul k)
    | succ n' =>
      rw [hk, Nat.mul_comm (Nat.succ n') k, Nat.mul_div_cancel k (Nat.succ_le_succ (Nat.zero_le n')), Nat.mul_comm]

theorem Nat.div_add_mod (a b : Nat) : Nat.add (Nat.mul b (Nat.div a b)) (Nat.mod a b) = a :=
  Nat.add_sub_of_le (Nat.div_mul_le a b)

theorem Nat.mod_lt (a : Nat) {b : Nat} (hb : Nat.lt 0 b) : Nat.lt (Nat.mod a b) b := by
  apply @Nat.le_of_add_le_add_right (Nat.succ (Nat.mod a b)) b (Nat.mul b (Nat.div a b))
  rw [Nat.succ_add, Nat.add_comm (Nat.mod a b), Nat.div_add_mod]
  rw [Nat.add_comm b]
  exact Nat.lt_mul_div_succ a b hb

-- Part 2: Int Positive/Negative Parts & `subNatNat` Equivalence / Order
def Int.posPart (x : Int) : Nat := @Int.rec (fun _ => Nat) (fun n => n) (fun _ => 0) x

def Int.negPart (x : Int) : Nat := @Int.rec (fun _ => Nat) (fun _ => 0) (fun n => Nat.succ n) x

theorem Int.subNatNat_pos_neg (x : Int) : Int.subNatNat (Int.posPart x) (Int.negPart x) = x := by
  cases x with | ofNat n => rfl | negSucc n => rfl

theorem Int.subNatNat_eq_of_add_eq (a b c d : Nat) (h : Nat.add a d = Nat.add c b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  have h1 : Nat.ble b a = false ∨ Nat.ble b a = true := Bool.eq_false_or_eq_true (Nat.ble b a)
  have h2 : Nat.ble d c = false ∨ Nat.ble d c = true := Bool.eq_false_or_eq_true (Nat.ble d c)
  dsimp only [Int.subNatNat]
  cases h1 with
  | inl hf1 =>
    rw [hf1]
    have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf1
    cases h2 with
    | inl hf2 =>
      rw [hf2]
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hsub : Nat.sub b a = Nat.sub d c := by
        apply @Nat.add_right_cancel (Nat.sub b a) (Nat.sub d c) (Nat.add a c)
        have hL : Nat.add (Nat.sub b a) (Nat.add a c) = Nat.add b c := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hab)]
        have hR : Nat.add (Nat.sub d c) (Nat.add a c) = Nat.add d a := by
          rw [Nat.add_comm a c, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hcd)]
        rw [hL, hR, Nat.add_comm b c, Nat.add_comm d a]
        exact Eq.symm h
      rw [hsub]
    | inr ht2 =>
      exfalso
      have hlt : Nat.lt (Nat.add a d) (Nat.add c b) := by
        have s1 : Nat.le (Nat.add (Nat.succ a) d) (Nat.add b c) := Nat.add_le_add hab ht2
        rw [Nat.succ_add a d, Nat.add_comm b c] at s1
        exact s1
      exact Nat.not_le_of_gt hlt (Nat.le_of_eq (Eq.symm h))
  | inr ht1 =>
    rw [ht1]
    cases h2 with
    | inl hf2 =>
      exfalso
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hlt : Nat.lt (Nat.add c b) (Nat.add a d) := by
        have s1 : Nat.le (Nat.add (Nat.succ c) b) (Nat.add d a) := Nat.add_le_add hcd ht1
        rw [Nat.succ_add c b, Nat.add_comm d a] at s1
        exact s1
      exact Nat.not_le_of_gt hlt (Nat.le_of_eq h)
    | inr ht2 =>
      rw [ht2]
      have hsub : Nat.sub a b = Nat.sub c d := by
        apply @Nat.add_right_cancel (Nat.sub a b) (Nat.sub c d) (Nat.add b d)
        have hL : Nat.add (Nat.sub a b) (Nat.add b d) = Nat.add a d := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel ht1]
        have hR : Nat.add (Nat.sub c d) (Nat.add b d) = Nat.add c b := by
          rw [Nat.add_comm b d, ← Nat.add_assoc, Nat.sub_add_cancel ht2]
        rw [hL, hR]
        exact h
      rw [hsub]

theorem Int.subNatNat_le_of_nat_le (a b c d : Nat) (h : Nat.le (Nat.add a d) (Nat.add c b)) :
    Int.le (Int.subNatNat a b) (Int.subNatNat c d) := by
  have h1 : Nat.ble b a = false ∨ Nat.ble b a = true := Bool.eq_false_or_eq_true (Nat.ble b a)
  have h2 : Nat.ble d c = false ∨ Nat.ble d c = true := Bool.eq_false_or_eq_true (Nat.ble d c)
  dsimp only [Int.subNatNat]
  cases h1 with
  | inl hf1 =>
    rw [hf1]
    have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf1
    cases h2 with
    | inl hf2 =>
      rw [hf2]
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hp1 : Nat.lt 0 (Nat.sub b a) := by
        apply @Nat.le_of_add_le_add_right 1 (Nat.sub b a) a
        rw [Nat.sub_add_cancel (Nat.le_of_lt hab), Nat.add_comm 1 a]
        exact hab
      have hp2 : Nat.lt 0 (Nat.sub d c) := by
        apply @Nat.le_of_add_le_add_right 1 (Nat.sub d c) c
        rw [Nat.sub_add_cancel (Nat.le_of_lt hcd), Nat.add_comm 1 c]
        exact hcd
      have hsub : Nat.le (Nat.sub d c) (Nat.sub b a) := by
        apply @Nat.le_of_add_le_add_right (Nat.sub d c) (Nat.sub b a) (Nat.add c a)
        have hL : Nat.add (Nat.sub d c) (Nat.add c a) = Nat.add d a := by
          rw [← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hcd)]
        have hR : Nat.add (Nat.sub b a) (Nat.add c a) = Nat.add b c := by
          rw [Nat.add_comm c a, ← Nat.add_assoc, Nat.sub_add_cancel (Nat.le_of_lt hab)]
        rw [hL, hR, Nat.add_comm d a, Nat.add_comm b c]
        exact h
      apply Nat.le_of_succ_le_succ
      rw [Nat.succ_pred_of_pos hp2, Nat.succ_pred_of_pos hp1]
      exact hsub
    | inr ht2 => rw [ht2]
  | inr ht1 =>
    rw [ht1]
    cases h2 with
    | inl hf2 =>
      exfalso
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hlt : Nat.lt (Nat.add c b) (Nat.add a d) := by
        have s1 : Nat.le (Nat.add (Nat.succ c) b) (Nat.add d a) := Nat.add_le_add hcd ht1
        rw [Nat.succ_add c b, Nat.add_comm d a] at s1
        exact s1
      exact Nat.not_le_of_gt hlt h
    | inr ht2 =>
      rw [ht2]
      apply @Nat.le_of_add_le_add_right (Nat.sub a b) (Nat.sub c d) (Nat.add b d)
      have hL : Nat.add (Nat.sub a b) (Nat.add b d) = Nat.add a d := by
        rw [← Nat.add_assoc, Nat.sub_add_cancel ht1]
      have hR : Nat.add (Nat.sub c d) (Nat.add b d) = Nat.add c b := by
        rw [Nat.add_comm b d, ← Nat.add_assoc, Nat.sub_add_cancel ht2]
      rw [hL, hR]
      exact h

theorem Int.nat_le_of_subNatNat_le (a b c d : Nat) (h : Int.le (Int.subNatNat a b) (Int.subNatNat c d)) :
    Nat.le (Nat.add a d) (Nat.add c b) := by
  apply Nat.le_of_not_lt
  intro hlt
  have h1 : Nat.ble b a = false ∨ Nat.ble b a = true := Bool.eq_false_or_eq_true (Nat.ble b a)
  have h2 : Nat.ble d c = false ∨ Nat.ble d c = true := Bool.eq_false_or_eq_true (Nat.ble d c)
  dsimp only [Int.subNatNat] at h
  cases h1 with
  | inl hf1 =>
    rw [hf1] at h
    have hab : Nat.lt a b := Nat.lt_of_ble_eq_false hf1
    cases h2 with
    | inl hf2 =>
      rw [hf2] at h
      have hcd : Nat.lt c d := Nat.lt_of_ble_eq_false hf2
      have hp1 : Nat.lt 0 (Nat.sub b a) := by
        apply @Nat.le_of_add_le_add_right 1 (Nat.sub b a) a
        rw [Nat.sub_add_cancel (Nat.le_of_lt hab), Nat.add_comm 1 a]; exact hab
      have hp2 : Nat.lt 0 (Nat.sub d c) := by
        apply @Nat.le_of_add_le_add_right 1 (Nat.sub d c) c
        rw [Nat.sub_add_cancel (Nat.le_of_lt hcd), Nat.add_comm 1 c]; exact hcd
      have hsub : Nat.le (Nat.sub d c) (Nat.sub b a) := by
        rw [← Nat.succ_pred_of_pos hp2, ← Nat.succ_pred_of_pos hp1]
        exact Nat.succ_le_succ h
      have hle : Nat.le (Nat.add a d) (Nat.add c b) := by
        have s1 : Nat.le (Nat.add (Nat.sub d c) (Nat.add c a)) (Nat.add (Nat.sub b a) (Nat.add c a)) :=
          Nat.add_le_add_right hsub (Nat.add c a)
        rw [← Nat.add_assoc (Nat.sub d c) c a, Nat.sub_add_cancel (Nat.le_of_lt hcd)] at s1
        rw [Nat.add_comm c a, ← Nat.add_assoc (Nat.sub b a) a c, Nat.sub_add_cancel (Nat.le_of_lt hab)] at s1
        rw [Nat.add_comm d a, Nat.add_comm b c] at s1
        exact s1
      exact Nat.not_le_of_gt hlt hle
    | inr ht2 =>
      have hle : Nat.le (Nat.add a d) (Nat.add c b) := by
        have s1 : Nat.le (Nat.add a d) (Nat.add b c) := Nat.add_le_add (Nat.le_of_lt hab) ht2
        rw [Nat.add_comm b c] at s1; exact s1
      exact Nat.not_le_of_gt hlt hle
  | inr ht1 =>
    rw [ht1] at h
    cases h2 with
    | inl hf2 => rw [hf2] at h; exact Bool.false_ne_true h
    | inr ht2 =>
      rw [ht2] at h
      have hle : Nat.le (Nat.add a d) (Nat.add c b) := by
        have s1 : Nat.le (Nat.add (Nat.sub a b) (Nat.add b d)) (Nat.add (Nat.sub c d) (Nat.add b d)) :=
          Nat.add_le_add_right h (Nat.add b d)
        rw [← Nat.add_assoc (Nat.sub a b) b d, Nat.sub_add_cancel ht1] at s1
        rw [Nat.add_comm b d, ← Nat.add_assoc (Nat.sub c d) d b, Nat.sub_add_cancel ht2] at s1
        exact s1
      exact Nat.not_le_of_gt hlt hle

theorem Nat.pow_succ (n m : Nat) : Nat.pow n (Nat.succ m) = Nat.mul (Nat.pow n m) n := rfl

theorem Nat.ne_of_lt {n m : Nat} (h : Nat.lt n m) : n ≠ m := by
  intro heq
  rw [heq] at h
  exact Nat.not_le_of_gt h (Nat.le_refl m)

theorem Nat.one_le_pow (n m : Nat) (h : Nat.lt 0 m) : Nat.le 1 (Nat.pow m n) :=
  Nat.pow_pos h

theorem Nat.div_mul_le_self (m n : Nat) : Nat.le (Nat.mul (Nat.div m n) n) m := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le m n

theorem Int.neg_negOfNat (n : Nat) : Int.neg (Int.negOfNat n) = Int.ofNat n := by
  cases n with
  | zero => rfl
  | succ k => rfl

theorem Int.neg_ofNat_eq_negOfNat (n : Nat) : Int.neg (Int.ofNat n) = Int.negOfNat n := by
  cases n with
  | zero => rfl
  | succ k => rfl

theorem Int.tdiv_neg (a b : Int) : Int.tdiv a (Int.neg b) = Int.neg (Int.tdiv a b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => dsimp only [Int.tdiv, Int.neg]; rw [Nat.div_zero]; try rfl
      | succ k => exact Eq.symm (Int.neg_ofNat_eq_negOfNat (Nat.div m (Nat.succ k)))
    | negSucc k => exact Eq.symm (Int.neg_negOfNat (Nat.div m (Nat.succ k)))
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => dsimp only [Int.tdiv, Int.neg]; rw [Nat.div_zero]; try rfl
      | succ k => exact Eq.symm (Int.neg_negOfNat (Nat.div (Nat.succ m) (Nat.succ k)))
    | negSucc k => exact Eq.symm (Int.neg_ofNat_eq_negOfNat (Nat.div (Nat.succ m) (Nat.succ k)))
