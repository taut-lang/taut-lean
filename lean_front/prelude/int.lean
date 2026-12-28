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
      simp only [List.take_nil, List.drop_nil, List.nil_append]
    | cons hd tl =>
      rw [Nat.succ_add, List.take_succ_cons, List.take_succ_cons, List.drop_succ_cons]
      dsimp only [List.append]
      rw [ih]
      rfl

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
  List.Pairwise (fun a b => a ≠ b) l

theorem List.Pairwise.imp {α : Type} {R S : α → α → Prop}
    (H : ∀ {a b : α}, R a b → S a b) {l : List α} (h : List.Pairwise R l) : List.Pairwise S l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    cases h with
    | cons ha hl => exact List.Pairwise.cons (fun b hb => H (ha b hb)) (ih hl)

theorem List.nodup_nil {α : Type} : List.Nodup (@List.nil α) := List.Pairwise.nil

theorem List.nodup_nil_iff {α : Type} : List.Nodup (@List.nil α) ↔ True :=
  Iff.intro (fun _ => True.intro) (fun _ => List.Pairwise.nil)

theorem List.nodup_cons {α : Type} {a : α} {l : List α} :
    List.Nodup (List.cons a l) ↔ (Not (List.mem a l) ∧ List.Nodup l) := by
  constructor
  · intro h
    cases h with
    | cons ha hl =>
      refine And.intro ?_ hl
      intro hm
      exact ha a hm rfl
  · intro h
    refine List.Pairwise.cons ?_ h.2
    intro b hb heq
    rw [heq] at h
    exact h.1 hb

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
    exact Nat.zero_le b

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
    | inl hf => rw [hf]; exact Nat.zero_le a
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
  rw [Nat.zero_div, Nat.mul_zero, Nat.sub_zero]

theorem Nat.mod_zero (a : Nat) : Nat.mod a 0 = a := by
  dsimp only [Nat.mod]
  rw [Nat.div_zero, Nat.mul_zero, Nat.sub_zero]

theorem Nat.div_le_div_right {a b c : Nat} (h : Nat.le a b) : Nat.le (Nat.div a c) (Nat.div b c) := by
  cases c with
  | zero => rw [Nat.div_zero, Nat.div_zero]; exact Nat.le_refl 0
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
    | inr ht2 => rw [ht2]; rfl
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

theorem Int.neg_tdiv (a b : Int) : Int.tdiv (Int.neg a) b = Int.neg (Int.tdiv a b) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      cases b with
      | ofNat n => dsimp only [Int.neg, Int.tdiv]; rw [Nat.zero_div]; try rfl
      | negSucc n => dsimp only [Int.neg, Int.tdiv]; rw [Nat.zero_div]; try rfl
    | succ m' =>
      cases b with
      | ofNat n =>
        cases n with
        | zero => dsimp only [Int.neg, Int.tdiv]; rw [Nat.div_zero]; try rfl
        | succ k => exact Eq.symm (Int.neg_ofNat_eq_negOfNat (Nat.div (Nat.succ m') (Nat.succ k)))
      | negSucc k => exact Eq.symm (Int.neg_negOfNat (Nat.div (Nat.succ m') (Nat.succ k)))
  | negSucc m =>
    cases b with
    | ofNat n =>
      cases n with
      | zero => dsimp only [Int.neg, Int.tdiv]; rw [Nat.div_zero]; try rfl
      | succ k => exact Eq.symm (Int.neg_negOfNat (Nat.div (Nat.succ m) (Nat.succ k)))
    | negSucc k => exact Eq.symm (Int.neg_ofNat_eq_negOfNat (Nat.div (Nat.succ m) (Nat.succ k)))

theorem Nat.lt_trans {n m k : Nat} (h1 : Nat.lt n m) (h2 : Nat.lt m k) : Nat.lt n k :=
  Nat.le_trans (Nat.le_step h1) h2

theorem List.append_assoc {α : Type u} (l₁ l₂ l₃ : List α) :
    List.append (List.append l₁ l₂) l₃ = List.append l₁ (List.append l₂ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.append]
    rw [ih]
    rfl

theorem List.getElem?_append_right {α : Type} {l₁ l₂ : List α} {i : Nat} (h : Nat.le l₁.length i) :
    List.getElem? (List.append l₁ l₂) i = List.getElem? l₂ (Nat.sub i l₁.length) := by
  revert h; revert i
  induction l₁ with
  | nil =>
    intro i _
    rw [Nat.sub_zero]
    rfl
  | cons x xs ih =>
    intro i h
    cases i with
    | zero => exfalso; exact Bool.false_ne_true h
    | succ k =>
      dsimp only [List.append, List.getElem?, List.length]
      rw [Nat.sub_succ_succ]
      exact @ih k h

theorem List.all_eq_true {α : Type} {l : List α} {p : α → Bool} :
    List.all l p = true ↔ (∀ x : α, List.mem x l → p x = true) := by
  induction l with
  | nil =>
    exact Iff.intro (fun _ _ hm => False.elim hm) (fun _ => rfl)
  | cons hd tl ih =>
    dsimp only [List.all]
    constructor
    · intro h x hx
      cases hx with
      | inl heq =>
        rw [heq]
        exact Bool.and_left h
      | inr htl =>
        exact ih.mp (Bool.and_right h) x htl
    · intro h
      have hhd : p hd = true := h hd (Or.inl rfl)
      have htl : List.all tl p = true := ih.mpr (fun x hx => h x (Or.inr hx))
      rw [hhd, htl]
      rfl

theorem Nat.mul_pos {a b : Nat} (ha : Nat.lt 0 a) (hb : Nat.lt 0 b) : Nat.lt 0 (Nat.mul a b) := by
  have h1 : Nat.le (Nat.mul 1 1) (Nat.mul a b) :=
    Nat.le_trans (Nat.mul_le_mul_right 1 ha) (Nat.mul_le_mul_left a hb)
  exact h1

theorem Nat.pos_of_ne_zero {n : Nat} (h : n ≠ 0) : Nat.lt 0 n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ k => exact Nat.succ_le_succ (Nat.zero_le k)

theorem Nat.le_of_mul_le_mul_left {a b c : Nat} (h : Nat.le (Nat.mul c a) (Nat.mul c b)) (hc : Nat.lt 0 c) :
    Nat.le a b := by
  cases Nat.le_or_gt a b with
  | inl hle => exact hle
  | inr hgt =>
    have h1 : Nat.le (Nat.mul c (Nat.succ b)) (Nat.mul c a) := Nat.mul_le_mul_left c hgt
    rw [Nat.mul_succ] at h1
    have h2 : Nat.lt (Nat.mul c b) (Nat.add (Nat.mul c b) c) := Nat.add_le_add_left hc (Nat.mul c b)
    exact False.elim (Nat.not_le_of_gt (Nat.le_trans h2 h1) h)

instance instDecidableListMem {α : Type} [inst : DecidableEq α] (x : α) (l : List α) :
    Decidable (List.mem x l) :=
  @List.rec α (fun l => Decidable (List.mem x l))
    (Decidable.isFalse (fun h => h))
    (fun hd tl ih =>
      match inst x hd with
      | Decidable.isTrue h => Decidable.isTrue (Or.inl h)
      | Decidable.isFalse hne =>
        match ih with
        | Decidable.isTrue htl => Decidable.isTrue (Or.inr htl)
        | Decidable.isFalse hntl =>
          Decidable.isFalse (fun hm =>
            match hm with
            | Or.inl h => hne h
            | Or.inr h => hntl h))
    l

theorem dif_pos.{u} {α : Sort u} {c : Prop} [inst : Decidable c] {t : c → α} {e : ¬ c → α} (hc : c) :
    dite c t e = t hc := by
  cases inst with
  | isFalse hnc => exfalso; exact hnc hc
  | isTrue hc' => rfl

theorem dif_neg.{u} {α : Sort u} {c : Prop} [inst : Decidable c] {t : c → α} {e : ¬ c → α} (hnc : ¬ c) :
    dite c t e = e hnc := by
  cases inst with
  | isFalse hnc' => rfl
  | isTrue hc => exfalso; exact hnc hc

theorem ite_eq_left_of_eq_true.{u} {α : Sort u} {c : Prop} {inst : Decidable c} (a b : α)
    (h : c = True) : ite c a b = a := by
  cases inst with
  | isFalse hnc => exfalso; rw [h] at hnc; exact hnc True.intro
  | isTrue _ => rfl

theorem ite_eq_right_of_eq_false.{u} {α : Sort u} {c : Prop} {inst : Decidable c} (a b : α)
    (h : c = False) : ite c a b = b := by
  cases inst with
  | isFalse _ => rfl
  | isTrue hc => exfalso; rw [h] at hc; exact hc

theorem Nat.succ_pos (n : Nat) : Nat.lt 0 (Nat.succ n) :=
  Nat.succ_le_succ (Nat.zero_le n)

theorem not_and {a b : Prop} : ¬ (a ∧ b) ↔ (a → ¬ b) :=
  Iff.intro (fun h ha hb => h (And.intro ha hb)) (fun h hab => h hab.1 hab.2)

theorem List.any_eq_false {α : Type} {l : List α} {p : α → Bool} :
    List.any l p = false ↔ (∀ x : α, List.mem x l → ¬ (p x = true)) := by
  induction l with
  | nil =>
    exact Iff.intro (fun _ _ hm => False.elim hm) (fun _ => rfl)
  | cons hd tl ih =>
    dsimp only [List.any]
    constructor
    · intro h x hx
      cases hhd : p hd with
      | true =>
        rw [hhd] at h
        exact False.elim (Bool.true_ne_false h)
      | false =>
        rw [hhd] at h
        cases hx with
        | inl heq =>
          rw [heq, hhd]
          exact Bool.false_ne_true
        | inr htl =>
          exact ih.mp h x htl
    · intro h
      have hhd : p hd = false := by
        cases hb : p hd with
        | false => rfl
        | true => exact False.elim (h hd (Or.inl rfl) hb)
      have htl : List.any tl p = false := ih.mpr (fun x hx => h x (Or.inr hx))
      rw [hhd, htl]
      rfl

def List.rangeAux (n : Nat) (acc : List Nat) : List Nat :=
  @Nat.rec (fun _ => List Nat → List Nat) (fun l => l) (fun k ih l => ih (List.cons k l)) n acc

def List.range (n : Nat) : List Nat := List.rangeAux n List.nil

theorem List.mem_rangeAux (n : Nat) (acc : List Nat) (i : Nat) :
    List.mem i (List.rangeAux n acc) ↔ (Nat.lt i n ∨ List.mem i acc) := by
  revert acc
  induction n with
  | zero =>
    intro acc
    dsimp only [List.rangeAux]
    constructor
    · intro h; exact Or.inr h
    · intro h
      cases h with
      | inl hlt => exact False.elim (Bool.false_ne_true hlt)
      | inr hm => exact hm
  | succ k ih =>
    intro acc
    dsimp only [List.rangeAux]
    rw [ih (List.cons k acc)]
    constructor
    · intro h
      cases h with
      | inl hlt => exact Or.inl (Nat.le_step hlt)
      | inr hm =>
        cases hm with
        | inl heq => rw [heq]; exact Or.inl (Nat.le_refl (Nat.succ k))
        | inr hacc => exact Or.inr hacc
    · intro h
      cases h with
      | inl hlt =>
        have hle : Nat.le i k := Nat.le_of_succ_le_succ hlt
        cases Nat.le_or_gt k i with
        | inl hki => exact Or.inr (Or.inl (Nat.le_antisymm hle hki))
        | inr hlk => exact Or.inl hlk
      | inr hacc => exact Or.inr (Or.inr hacc)

theorem List.mem_range {i n : Nat} : List.mem i (List.range n) ↔ Nat.lt i n := by
  dsimp only [List.range]
  rw [List.mem_rangeAux]
  constructor
  · intro h
    cases h with
    | inl hlt => exact hlt
    | inr hf => exact False.elim hf
  · intro h; exact Or.inl h

def Int.dvd (a b : Int) : Prop := ∃ c : Int, b = Int.mul a c

instance instDvdInt : Dvd Int := Dvd.mk Int.dvd

def Int.sign (x : Int) : Int :=
  @Int.rec (fun _ => Int) (fun n => @Nat.rec (fun _ => Int) (Int.ofNat 0) (fun _ _ => Int.ofNat 1) n) (fun _ => Int.negSucc 0) x

theorem Fin.ext {n : Nat} {i j : Fin n} (h : i.val = j.val) : i = j :=
  Fin.eq_of_val_eq h

theorem Nat.min_def (a b : Nat) : Nat.min a b = if Nat.le a b then a else b := by
  dsimp only [Nat.min]
  by_cases h : Nat.le a b
  · rw [if_pos h]; dsimp only [Nat.le] at h; rw [h]
  · rw [if_neg h]
    cases hb : Nat.ble a b with
    | false => rfl
    | true => exact False.elim (h hb)

theorem Nat.max_def (a b : Nat) : Nat.max a b = if Nat.le a b then b else a := by
  dsimp only [Nat.max]
  by_cases h : Nat.le a b
  · rw [if_pos h]; dsimp only [Nat.le] at h; rw [h]
  · rw [if_neg h]
    cases hb : Nat.ble a b with
    | false => rfl
    | true => exact False.elim (h hb)

theorem Int.zero_fdiv (b : Int) : Int.fdiv (Int.ofNat 0) b = Int.ofNat 0 := by
  cases b with
  | ofNat n => rfl
  | negSucc n => rfl

theorem Int.zero_tdiv (b : Int) : Int.tdiv (Int.ofNat 0) b = Int.ofNat 0 := by
  cases b with
  | ofNat n => dsimp only [Int.tdiv]; rw [Nat.zero_div]
  | negSucc n => dsimp only [Int.tdiv]; rw [Nat.zero_div]; try rfl

theorem List.nodup_map {α β : Type} {f : α → β} {l : List α}
    (hinj : ∀ x y : α, f x = f y → x = y) (h : List.Nodup l) : List.Nodup (List.map f l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    have hc := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      cases List.mem_map.mp hm with
      | intro x hx =>
        have heq : x = a := hinj x a hx.2
        rw [heq] at hx
        exact hc.1 hx.1
    · exact ih hc.2

theorem List.nodup_finRange (n : Nat) : List.Nodup (List.finRange n) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    dsimp only [List.finRange]
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      cases List.mem_map.mp hm with
      | intro f hf =>
        have hval : (Fin.mk (Nat.succ f.val) (Nat.succ_le_succ f.isLt)).val = (Fin.mk 0 (Nat.succ_le_succ (Nat.zero_le k))).val := by rw [hf.2]
        exact Nat.succ_ne_zero f.val hval
    · refine List.nodup_map ?_ ih
      intro x y hxy
      have hv : (Fin.mk (Nat.succ x.val) (Nat.succ_le_succ x.isLt)).val = (Fin.mk (Nat.succ y.val) (Nat.succ_le_succ y.isLt)).val := by rw [hxy]
      exact Fin.eq_of_val_eq (Nat.congr Nat.pred hv)

theorem List.nodup_append {α : Type} {l₁ l₂ : List α} :
    List.Nodup (List.append l₁ l₂) ↔ (List.Nodup l₁ ∧ List.Nodup l₂ ∧ ∀ a : α, List.mem a l₁ → ∀ b : α, List.mem b l₂ → a ≠ b) := by
  induction l₁ with
  | nil =>
    constructor
    · intro h
      exact And.intro List.Pairwise.nil (And.intro h (fun _ hf => False.elim hf))
    · intro h; exact h.2.1
  | cons x xs ih =>
    dsimp only [List.append]
    constructor
    · intro h
      have hc := List.nodup_cons.mp h
      have hsub := ih.mp hc.2
      refine And.intro (List.nodup_cons.mpr (And.intro (fun hxm => hc.1 (List.mem_append.mpr (Or.inl hxm))) hsub.1)) (And.intro hsub.2.1 ?_)
      intro a ha b hb
      cases ha with
      | inl hax =>
        rw [hax]
        intro hxb
        rw [hxb] at hc
        exact hc.1 (List.mem_append.mpr (Or.inr hb))
      | inr haxs => exact hsub.2.2 a haxs b hb
    · intro h
      have hc1 := List.nodup_cons.mp h.1
      apply List.nodup_cons.mpr
      refine And.intro ?_ (ih.mpr (And.intro hc1.2 (And.intro h.2.1 (fun a ha b hb => h.2.2 a (Or.inr ha) b hb))))
      intro hm
      cases List.mem_append.mp hm with
      | inl hxs => exact hc1.1 hxs
      | inr hl2 => exact h.2.2 x (Or.inl rfl) x hl2 rfl

theorem Nat.lt_irrefl (n : Nat) : ¬ (Nat.lt n n) := (Nat.lt_irrefl_iff n).mp

theorem Nat.sub_self (n : Nat) : Nat.sub n n = 0 := Nat.sub_eq_zero_of_le (Nat.le_refl n)

def Int.natAbs (x : Int) : Nat := Int.rec (fun _ => Nat) (fun n => n) (fun n => Nat.succ n) x

theorem not_or {a b : Prop} : ¬ (a ∨ b) ↔ (¬ a ∧ ¬ b) :=
  Iff.intro
    (fun h => And.intro (fun ha => h (Or.inl ha)) (fun hb => h (Or.inr hb)))
    (fun h hor => match hor with | Or.inl ha => h.1 ha | Or.inr hb => h.2 hb)

theorem bne_eq_not_beq {α : Type} [BEq α] (a b : α) : bne a b = Bool.not (BEq.beq a b) := rfl

theorem bne_self_eq_false {α : Type} [BEq α] [LawfulBEq α] (a : α) : bne a a = false :=
  congrArg Bool.not (beq_self_eq_true a)

theorem beq_eq_decide {α : Type} [BEq α] [LawfulBEq α] [DecidableEq α] (a b : α) :
    BEq.beq a b = decide (a = b) := by
  by_cases h : a = b
  · rw [decide_eq_true h]
    exact beq_iff_eq.mpr h
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr h

theorem Nat.beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · rw [decide_eq_true h, h]; exact Nat.beq_refl b
  · rw [decide_eq_false h]
    cases hb : Nat.beq a b with
    | false => rfl
    | true => exfalso; exact h (Nat.eq_of_beq_core a b hb)

theorem Nat.beq_inst_eq_decide (a b : Nat) : @BEq.beq Nat instBEqNat a b = decide (a = b) :=
  Nat.beq_eq_decide a b

theorem Int.sub_eq_add_neg (a b : Int) : Int.sub a b = Int.add a (Int.neg b) := rfl

def Bool.noConfusionType.{u} (P : Sort u) (v1 v2 : Bool) : Sort u :=
  @Bool.rec (fun _ => Sort u)
    (@Bool.rec (fun _ => Sort u) (P → P) P v2)
    (@Bool.rec (fun _ => Sort u) P (P → P) v2)
    v1

def Bool.noConfusion.{u} {P : Sort u} {v1 v2 : Bool} (h : v1 = v2) : Bool.noConfusionType P v1 v2 :=
  @Eq.rec Bool v1 (fun x _ => Bool.noConfusionType P v1 x)
    (@Bool.rec (fun b => Bool.noConfusionType P b b) (fun p => p) (fun p => p) v1)
    v2 h

theorem Int.natCast_zero : Int.ofNat 0 = Int.ofNat 0 := rfl

theorem List.cons.injEq {α : Type} (a : α) (as : List α) (b : α) (bs : List α) :
    (List.cons a as = List.cons b bs) ↔ (a = b ∧ as = bs) := by
  constructor
  · intro h
    injection h with h1 h2
    exact And.intro h1 h2
  · intro h
    rw [h.1, h.2]

theorem List.mem_append_left {α : Type} {a : α} {l₁ : List α} (l₂ : List α) (h : List.mem a l₁) :
    List.mem a (List.append l₁ l₂) :=
  List.mem_append.mpr (Or.inl h)

theorem List.mem_append_right {α : Type} {a : α} (l₁ : List α) {l₂ : List α} (h : List.mem a l₂) :
    List.mem a (List.append l₁ l₂) :=
  List.mem_append.mpr (Or.inr h)

theorem List.getElem_append_left {α : Type u} {i : Nat} {as bs : List α} (h : Nat.lt i as.length)
    {h' : Nat.lt i (List.append as bs).length} :
    List.getElem (List.append as bs) i h' = List.getElem as i h := by
  revert i
  induction as with
  | nil =>
    intro i h h'
    exfalso; exact Bool.false_ne_true h
  | cons a tl ih =>
    intro i h h'
    cases i with
    | zero => rfl
    | succ k => exact ih (Nat.le_of_succ_le_succ h)

theorem List.getElem_append_right {α : Type u} {as bs : List α} {i : Nat} (h1 : Nat.le as.length i)
    {h2 : Nat.lt i (List.append as bs).length} :
    List.getElem (List.append as bs) i h2 =
      List.getElem bs (Nat.sub i as.length) (by
        rw [List.length_append] at h2
        apply @Nat.le_of_add_le_add_right (Nat.succ (Nat.sub i as.length)) bs.length as.length
        rw [Nat.succ_add, Nat.sub_add_cancel h1, Nat.add_comm bs.length as.length]
        exact h2) := by
  revert i
  induction as with
  | nil =>
    intro i h1 h2
    rfl
  | cons a tl ih =>
    intro i h1 h2
    cases i with
    | zero => exfalso; exact Bool.false_ne_true h1
    | succ k =>
      have hk1 : Nat.le tl.length k := Nat.le_of_succ_le_succ h1
      have hres := ih hk1 (h2 := Nat.le_of_succ_le_succ h2)
      have hss : Nat.sub (Nat.succ k) (Nat.succ tl.length) = Nat.sub k tl.length := Nat.sub_succ_succ k tl.length
      exact Eq.trans hres (List.getElem_congr_idx (Eq.symm hss) _)

theorem List.add_lt_length_of_lt_drop {α : Type} (i : Nat) (xs : List α) (j : Nat)
    (h : Nat.lt j (List.drop i xs).length) : Nat.lt (Nat.add i j) xs.length := by
  revert xs j
  induction i with
  | zero => intro xs j h; rw [Nat.zero_add]; exact h
  | succ k ih =>
    intro xs j h
    cases xs with
    | nil => exfalso; exact Bool.false_ne_true h
    | cons a tl =>
      rw [Nat.succ_add]; dsimp only [List.length]
      exact Nat.succ_le_succ (ih tl j h)

theorem List.length_drop {α : Type} {i : Nat} {l : List α} :
    (List.drop i l).length = Nat.sub l.length i := by
  revert l
  induction i with
  | zero => intro l; exact Eq.symm (Nat.sub_zero l.length)
  | succ k ih =>
    intro l
    cases l with
    | nil => exact Eq.symm (Nat.zero_sub (Nat.succ k))
    | cons _ tl =>
      dsimp only [List.drop, List.length]
      exact Eq.trans (ih (l := tl)) (Eq.symm (Nat.sub_succ_succ tl.length k))

theorem List.getElem?_cons_zero {α : Type u} {a : α} {l : List α} :
    List.getElem? (List.cons a l) 0 = Option.some a := rfl

theorem List.getElem?_cons_succ {α : Type u} {a : α} {l : List α} {n : Nat} :
    List.getElem? (List.cons a l) (Nat.succ n) = List.getElem? l n := rfl

theorem List.getElem_drop {α : Type} {xs : List α} {i j : Nat}
    {h : Nat.lt j (List.drop i xs).length} :
    List.getElem (List.drop i xs) j h = List.getElem xs (Nat.add i j) (List.add_lt_length_of_lt_drop i xs j h) := by
  revert xs j
  induction i with
  | zero =>
    intro xs j h
    dsimp only [List.drop]
    exact List.getElem_congr_idx (Eq.symm (Nat.zero_add j)) h
  | succ k ih =>
    intro xs j h
    cases xs with
    | nil => exfalso; exact Bool.false_ne_true h
    | cons a tl =>
      have hsub := ih (xs := tl) (j := j) (h := h)
      have hstep : List.getElem (List.cons a tl) (Nat.succ (Nat.add k j)) (Nat.succ_le_succ (List.add_lt_length_of_lt_drop k tl j h)) =
          List.getElem (List.cons a tl) (Nat.add (Nat.succ k) j) (List.add_lt_length_of_lt_drop (Nat.succ k) (List.cons a tl) j h) :=
        List.getElem_congr_idx (Eq.symm (Nat.succ_add k j)) (Nat.succ_le_succ (List.add_lt_length_of_lt_drop k tl j h))
      exact Eq.trans hsub hstep

theorem List.range_zero : List.range 0 = List.nil := rfl

theorem List.rangeAux_append (n : Nat) (acc₁ acc₂ : List Nat) :
    List.rangeAux n (List.append acc₁ acc₂) = List.append (List.rangeAux n acc₁) acc₂ := by
  revert acc₁ acc₂
  induction n with
  | zero => intro acc₁ acc₂; rfl
  | succ k ih =>
    intro acc₁ acc₂
    dsimp only [List.rangeAux]
    exact ih (List.cons k acc₁) acc₂

theorem List.range_succ {n : Nat} : List.range (Nat.succ n) = List.append (List.range n) [n] := by
  dsimp only [List.range, List.rangeAux]
  exact List.rangeAux_append n List.nil [n]

theorem List.length_rangeAux (n : Nat) (acc : List Nat) :
    (List.rangeAux n acc).length = Nat.add n acc.length := by
  revert acc
  induction n with
  | zero => intro acc; dsimp only [List.rangeAux]; rw [Nat.zero_add]
  | succ k ih =>
    intro acc
    dsimp only [List.rangeAux]
    rw [ih (List.cons k acc)]
    dsimp only [List.length]
    rw [Nat.add_succ, Nat.succ_add]

theorem List.length_range {n : Nat} : (List.range n).length = n := by
  dsimp only [List.range]
  rw [List.length_rangeAux]

theorem List.rangeAux_succ_eq_map (n : Nat) (acc : List Nat) :
    List.rangeAux (Nat.succ n) (List.map Nat.succ acc) = List.cons 0 (List.map Nat.succ (List.rangeAux n acc)) := by
  revert acc
  induction n with
  | zero => intro acc; rfl
  | succ k ih =>
    intro acc
    dsimp only [List.rangeAux]
    have h1 : List.cons (Nat.succ k) (List.map Nat.succ acc) = List.map Nat.succ (List.cons k acc) := rfl
    rw [h1]
    exact ih (List.cons k acc)

theorem List.range_succ_eq_map {n : Nat} :
    List.range (Nat.add n 1) = List.cons 0 (List.map Nat.succ (List.range n)) := by
  dsimp only [List.range]
  exact List.rangeAux_succ_eq_map n List.nil

theorem List.pairwise_cons {α : Type} {R : α → α → Prop} {a : α} {l : List α} :
    List.Pairwise R (List.cons a l) ↔ ((∀ a' : α, List.mem a' l → R a a') ∧ List.Pairwise R l) := by
  constructor
  · intro h
    cases h with
    | cons ha hl => exact And.intro ha hl
  · intro h
    exact List.Pairwise.cons h.1 h.2

theorem List.pairwise_map {α β : Type} {R : β → β → Prop} {f : α → β} {l : List α} :
    List.Pairwise R (List.map f l) ↔ List.Pairwise (fun x y => R (f x) (f y)) l := by
  induction l with
  | nil =>
    dsimp only [List.map]
    constructor
    · intro _; exact List.Pairwise.nil
    · intro _; exact List.Pairwise.nil
  | cons a tl ih =>
    dsimp only [List.map]
    constructor
    · intro h
      have hp := List.pairwise_cons.mp h
      refine List.Pairwise.cons ?_ (ih.mp hp.2)
      intro x hx
      exact hp.1 (f x) (List.mem_map.mpr (Exists.intro x (And.intro hx rfl)))
    · intro h
      have hp := List.pairwise_cons.mp h
      refine List.Pairwise.cons ?_ (ih.mpr hp.2)
      intro y hy
      cases List.mem_map.mp hy with
      | intro x hx =>
        rw [← hx.2]
        exact hp.1 x hx.1

theorem List.nodup_range {n : Nat} : List.Nodup (List.range n) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ]
    apply List.nodup_append.mpr
    refine And.intro ih (And.intro (List.nodup_cons.mpr (And.intro (fun hf => False.elim hf) List.Pairwise.nil)) ?_)
    intro a ha b hb
    have ha_lt : Nat.lt a k := List.mem_range.mp ha
    have hb_eq : b = k := List.mem_singleton.mp hb
    rw [hb_eq]
    exact Nat.ne_of_lt ha_lt

theorem List.mem_iff_getElem {α : Type} {a : α} {l : List α} :
    List.mem a l ↔ ∃ (i : Nat) (h : Nat.lt i l.length), List.getElem l i h = a := by
  induction l with
  | nil =>
    constructor
    · intro hf; exact False.elim hf
    · intro h
      cases h with
      | intro i hi =>
        cases hi with
        | intro hlt _ => exact False.elim (Bool.false_ne_true hlt)
  | cons hd tl ih =>
    constructor
    · intro hm
      cases hm with
      | inl heq =>
        exact Exists.intro 0 (Exists.intro (Nat.succ_le_succ (Nat.zero_le tl.length)) (Eq.symm heq))
      | inr htl =>
        cases ih.mp htl with
        | intro i hi =>
          cases hi with
          | intro hlt heq =>
            exact Exists.intro (Nat.succ i) (Exists.intro (Nat.succ_le_succ hlt) heq)
    · intro h
      cases h with
      | intro i hi =>
        cases hi with
        | intro hlt heq =>
          cases i with
          | zero => exact Or.inl (Eq.symm heq)
          | succ k =>
            exact Or.inr (ih.mpr (Exists.intro k (Exists.intro (Nat.le_of_succ_le_succ hlt) heq)))

theorem Nat.add_left_cancel {n m k : Nat} (h : Nat.add n m = Nat.add n k) : m = k := by
  rw [Nat.add_comm n m, Nat.add_comm n k] at h
  exact Nat.add_right_cancel h

theorem Nat.add_lt_add_left {n m : Nat} (h : Nat.lt n m) (k : Nat) : Nat.lt (Nat.add k n) (Nat.add k m) := by
  dsimp only [Nat.lt]
  rw [← Nat.add_succ]
  exact Nat.add_le_add_left h k

theorem Nat.le_min {a b c : Nat} : Nat.le a (Nat.min b c) ↔ (Nat.le a b ∧ Nat.le a c) := by
  rw [Nat.min_def]
  by_cases hbc : Nat.le b c
  · rw [if_pos hbc]
    constructor
    · intro hab; exact And.intro hab (Nat.le_trans hab hbc)
    · intro h; exact h.1
  · rw [if_neg hbc]
    have hcb : Nat.le c b := Nat.le_of_lt (Nat.not_le.mp hbc)
    constructor
    · intro hac; exact And.intro (Nat.le_trans hac hcb) hac
    · intro h; exact h.2

theorem Nat.le_of_not_le {a b : Nat} (h : ¬ Nat.le a b) : Nat.le b a :=
  Nat.le_of_lt (Nat.not_le.mp h)

theorem Nat.le_sub_one_of_lt {a b : Nat} (h : Nat.lt a b) : Nat.le a (Nat.sub b 1) := by
  cases b with
  | zero => exfalso; exact Bool.false_ne_true h
  | succ k =>
    rw [Nat.sub_succ_succ]
    exact Nat.le_of_succ_le_succ h

theorem Nat.le_succ_of_le {a b : Nat} (h : Nat.le a b) : Nat.le a (Nat.succ b) := Nat.le_step h

theorem Nat.lt_or_ge (a b : Nat) : Nat.lt a b ∨ Nat.le b a := by
  cases Nat.le_or_gt b a with
  | inl h => exact Or.inr h
  | inr h => exact Or.inl h

theorem Nat.mod_le (a b : Nat) : Nat.le (Nat.mod a b) a := by
  have h := Nat.div_add_mod a b
  have hge : Nat.le (Nat.add 0 (Nat.mod a b)) (Nat.add (Nat.mul b (Nat.div a b)) (Nat.mod a b)) :=
    Nat.add_le_add_right (Nat.zero_le (Nat.mul b (Nat.div a b))) (Nat.mod a b)
  rw [Nat.zero_add, h] at hge
  exact hge

theorem Nat.ne_of_gt {a b : Nat} (h : Nat.lt b a) : a ≠ b :=
  fun heq => Nat.ne_of_lt h (Eq.symm heq)

theorem Nat.succ.inj {a b : Nat} (h : Nat.succ a = Nat.succ b) : a = b :=
  Nat.congr Nat.pred h

theorem Nat.succ_ne_self (n : Nat) : Nat.succ n ≠ n :=
  Nat.ne_of_gt (Nat.le_refl (Nat.succ n))

theorem Nat.zero_lt_one : Nat.lt 0 1 := Nat.le_refl 1

theorem List.cons_eq_nil_iff {α : Type} (a : α) (l : List α) : (a :: l = []) ↔ False :=
  Iff.intro (List.cons_ne_nil a l) False.elim

theorem List.nil_eq_cons_iff {α : Type} (a : α) (l : List α) : ([] = a :: l) ↔ False :=
  Iff.intro (List.nil_ne_cons a l) False.elim

theorem List.append_eq_nil_iff {α : Type} (l₁ l₂ : List α) : (l₁ ++ l₂ = []) ↔ l₁ = [] ∧ l₂ = [] := by
  cases l₁ with
  | nil =>
    exact Iff.intro (fun h => And.intro rfl h) (fun h => h.2)
  | cons a tl =>
    exact Iff.intro
      (fun h => False.elim (List.cons_ne_nil a (tl ++ l₂) h))
      (fun h => False.elim (List.cons_ne_nil a tl h.1))

theorem List.getElem?_eq_getElem {α : Type} {l : List α} {i : Nat} (h : Nat.lt i l.length) :
    List.getElem? l i = Option.some (List.getElem l i h) := by
  revert h; revert i
  induction l with
  | nil =>
    intro i h; exfalso; exact Bool.false_ne_true h
  | cons hd tl ih =>
    intro i
    cases i with
    | zero => intro _; rfl
    | succ k =>
      intro h
      exact ih h

theorem List.getElem?_eq_none {α : Type} {l : List α} {i : Nat} (h : Nat.le l.length i) :
    List.getElem? l i = Option.none := by
  revert h; revert i
  induction l with
  | nil =>
    intro i _; rfl
  | cons hd tl ih =>
    intro i
    cases i with
    | zero => intro h; exfalso; exact Bool.false_ne_true h
    | succ k =>
      intro h
      exact ih h

theorem Bool.and_eq_right {a b : Bool} : (Bool.and a b = b) ↔ (b = true → a = true) := by
  cases a with
  | false =>
    cases b with
    | false => exact Iff.intro (fun _ hf => False.elim (Bool.false_ne_true hf)) (fun _ => rfl)
    | true => exact Iff.intro (fun h _ => h) (fun h => h rfl)
  | true =>
    cases b with
    | false => exact Iff.intro (fun _ hf => False.elim (Bool.false_ne_true hf)) (fun _ => rfl)
    | true => exact Iff.intro (fun _ _ => rfl) (fun _ => rfl)

theorem Option.map_eq_some_iff {α β : Type} {f : α → β} {o : Option α} {b : β} :
    Option.map f o = Option.some b ↔ ∃ a, o = Option.some a ∧ f a = b := by
  cases o with
  | none =>
    exact Iff.intro (fun h => False.elim (Option.none_ne_some b h))
      (fun h => match h with | Exists.intro a ha => False.elim (Option.none_ne_some a ha.1))
  | some x =>
    exact Iff.intro (fun h => Exists.intro x (And.intro rfl (Option.some.inj h)))
      (fun h => match h with | Exists.intro a ha => Eq.trans (congrArg Option.some (congrArg f (Option.some.inj ha.1))) (congrArg Option.some ha.2))

theorem Option.map_eq_none_iff {α β : Type} {f : α → β} {o : Option α} :
    Option.map f o = Option.none ↔ o = Option.none := by
  cases o with
  | none => exact Iff.intro (fun _ => rfl) (fun _ => rfl)
  | some x =>
    exact Iff.intro (fun h => False.elim (Option.some_ne_none (f x) h))
      (fun h => False.elim (Option.some_ne_none x h))

theorem List.getElem_map {α β : Type} (f : α → β) {l : List α} {i : Nat}
    {h : Nat.lt i (List.map f l).length} :
    List.getElem (List.map f l) i h =
      f (List.getElem l i (by rw [List.length_map] at h; exact h)) := by
  revert h; revert i
  induction l with
  | nil =>
    intro i h; exfalso; exact Bool.false_ne_true h
  | cons a tl ih =>
    intro i
    cases i with
    | zero => intro _; rfl
    | succ k =>
      intro h
      exact ih (i := k) (h := Nat.le_of_succ_le_succ h)

theorem List.getElem_range {j n : Nat} (h : Nat.lt j (List.range n).length) :
    List.getElem (List.range n) j h = j := by
  revert h; revert j
  induction n with
  | zero =>
    intro j h; exfalso; exact Bool.false_ne_true h
  | succ k ih =>
    intro j h
    have hr : List.range (Nat.succ k) = List.cons 0 (List.map Nat.succ (List.range k)) := List.range_succ_eq_map
    have h2 : Nat.lt j (List.cons 0 (List.map Nat.succ (List.range k))).length := by rw [← hr]; exact h
    have hstep : List.getElem (List.range (Nat.succ k)) j h =
        List.getElem (List.cons 0 (List.map Nat.succ (List.range k))) j h2 := by
      revert h h2; rw [hr]; intro _ _; rfl
    rw [hstep]
    cases j with
    | zero => rfl
    | succ m =>
      have hm : Nat.lt m (List.map Nat.succ (List.range k)).length := Nat.le_of_succ_le_succ h2
      change List.getElem (List.map Nat.succ (List.range k)) m hm = Nat.succ m
      rw [List.getElem_map]
      exact congrArg Nat.succ (ih _)

theorem Nat.left_eq_add {a b : Nat} : a = Nat.add a b ↔ b = 0 :=
  Iff.intro
    (fun h => (Nat.add_eq_left).mp (Eq.symm h))
    (fun h => Eq.symm ((Nat.add_eq_left).mpr h))

theorem Nat.right_eq_add {a b : Nat} : b = Nat.add a b ↔ a = 0 :=
  Iff.intro
    (fun h => (Nat.add_eq_right).mp (Eq.symm h))
    (fun h => Eq.symm ((Nat.add_eq_right).mpr h))

theorem Nat.add_left_cancel_iff {n m k : Nat} : Nat.add n m = Nat.add n k ↔ m = k :=
  Iff.intro
    (fun h => Nat.add_left_cancel h)
    (fun h => congrArg (Nat.add n) h)

theorem Int.fdiv_zero (x : Int) : Int.fdiv x (Int.ofNat 0) = Int.ofNat 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => dsimp only [Int.fdiv]; exact congrArg Int.ofNat (Nat.div_zero (Nat.succ k))
  | negSucc n => rfl

theorem Int.tdiv_zero (x : Int) : Int.tdiv x (Int.ofNat 0) = Int.ofNat 0 := by
  cases x with
  | ofNat n => dsimp only [Int.tdiv]; exact congrArg Int.ofNat (Nat.div_zero n)
  | negSucc n => dsimp only [Int.tdiv]; rw [Nat.div_zero]; rfl

theorem Int.fmod_zero (x : Int) : Int.fmod x (Int.ofNat 0) = x := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => dsimp only [Int.fmod]; exact congrArg Int.ofNat (Nat.mod_zero (Nat.succ k))
  | negSucc n =>
    dsimp only [Int.fmod]
    rw [Nat.mod_zero]
    rfl

theorem Int.fdiv_one (x : Int) : Int.fdiv x (Int.ofNat 1) = x := by
  have hdiv1 : ∀ n : Nat, Nat.div n 1 = n := fun n => by
    have hlt : Nat.lt (Nat.mod n 1) 1 := Nat.mod_lt n (by decide)
    have hmod0 : Nat.mod n 1 = 0 := by
      cases hm : Nat.mod n 1 with
      | zero => rfl
      | succ m => exfalso; rw [hm] at hlt; exact Bool.false_ne_true hlt
    have hdm : Nat.add (Nat.mul 1 (Nat.div n 1)) (Nat.mod n 1) = n := Nat.div_add_mod n 1
    rw [Nat.one_mul, hmod0, Nat.add_zero] at hdm
    exact hdm
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => dsimp only [Int.fdiv]; exact congrArg Int.ofNat (hdiv1 (Nat.succ k))
  | negSucc n => dsimp only [Int.fdiv]; exact congrArg Int.negSucc (hdiv1 n)

theorem Int.sign_of_pos {x : Int} (h : Int.lt (Int.ofNat 0) x) : Int.sign x = Int.ofNat 1 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => exfalso; exact Bool.false_ne_true h
    | succ k => rfl
  | negSucc n => exfalso; exact Bool.false_ne_true h

theorem Int.sign_of_neg {x : Int} (h : Int.lt x (Int.ofNat 0)) : Int.sign x = Int.negSucc 0 := by
  cases x with
  | ofNat n => exfalso; exact Bool.false_ne_true h
  | negSucc n => rfl

theorem Int.eq_zero_of_sign_eq_zero {x : Int} (h : Int.sign x = Int.ofNat 0) : x = Int.ofNat 0 := by
  cases x with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k => dsimp only [Int.sign] at h; exfalso; exact Nat.succ_ne_zero 0 (congrArg Int.toNat h)
  | negSucc n => dsimp only [Int.sign] at h; exfalso; cases h

theorem Nat.le_of_not_le_int {a b : Nat} (h : ¬ Nat.le a b) : Nat.le b a :=
  Nat.le_of_not_lt (fun hlt => h (Nat.le_of_lt hlt))

theorem Nat.max_assoc (a b c : Nat) : Nat.max (Nat.max a b) c = Nat.max a (Nat.max b c) := by
  by_cases hab : Nat.le a b
  · have h1 : Nat.max a b = b := by rw [Nat.max_def, if_pos hab]
    rw [h1]
    by_cases hbc : Nat.le b c
    · have h2 : Nat.max b c = c := by rw [Nat.max_def, if_pos hbc]
      rw [h2, Nat.max_def, if_pos (Nat.le_trans hab hbc)]
    · have h2 : Nat.max b c = b := by rw [Nat.max_def, if_neg hbc]
      rw [h2, h1]
  · have hba : Nat.le b a := Nat.le_of_not_le_int hab
    have h1 : Nat.max a b = a := by rw [Nat.max_def, if_neg hab]
    rw [h1]
    by_cases hbc : Nat.le b c
    · have h2 : Nat.max b c = c := by rw [Nat.max_def, if_pos hbc]
      rw [h2]
    · have hcb : Nat.le c b := Nat.le_of_not_le_int hbc
      have h2 : Nat.max b c = b := by rw [Nat.max_def, if_neg hbc]
      rw [h2, h1, Nat.max_def]
      by_cases hac : Nat.le a c
      · rw [if_pos hac]; exact Nat.le_antisymm (Nat.le_trans hcb hba) hac
      · rw [if_neg hac]

theorem Nat.min_assoc (a b c : Nat) : Nat.min (Nat.min a b) c = Nat.min a (Nat.min b c) := by
  by_cases hab : Nat.le a b
  · have h1 : Nat.min a b = a := by rw [Nat.min_def, if_pos hab]
    rw [h1]
    by_cases hbc : Nat.le b c
    · have h2 : Nat.min b c = b := by rw [Nat.min_def, if_pos hbc]
      rw [h2, h1, Nat.min_def, if_pos (Nat.le_trans hab hbc)]
    · have h2 : Nat.min b c = c := by rw [Nat.min_def, if_neg hbc]
      rw [h2]
  · have hba : Nat.le b a := Nat.le_of_not_le_int hab
    have h1 : Nat.min a b = b := by rw [Nat.min_def, if_neg hab]
    rw [h1]
    by_cases hbc : Nat.le b c
    · have h2 : Nat.min b c = b := by rw [Nat.min_def, if_pos hbc]
      rw [h2, h1]
    · have hcb : Nat.le c b := Nat.le_of_not_le_int hbc
      have h2 : Nat.min b c = c := by rw [Nat.min_def, if_neg hbc]
      rw [h2, Nat.min_def]
      by_cases hac : Nat.le a c
      · rw [if_pos hac]; exact Nat.le_antisymm (Nat.le_trans hcb hba) hac
      · rw [if_neg hac]

theorem Nat.zero_max (a : Nat) : Nat.max 0 a = a := by
  rw [Nat.max_def, if_pos (Nat.zero_le a)]

theorem Nat.max_zero (a : Nat) : Nat.max a 0 = a := by
  cases a with
  | zero => rfl
  | succ k => rw [Nat.max_def, if_neg (fun h => Bool.false_ne_true h)]

theorem Nat.max_comm_int (a b : Nat) : Nat.max a b = Nat.max b a := by
  rw [Nat.max_def, Nat.max_def]
  by_cases h1 : Nat.le a b
  · rw [if_pos h1]
    by_cases h2 : Nat.le b a
    · rw [if_pos h2]; exact Nat.le_antisymm h2 h1
    · rw [if_neg h2]
  · rw [if_neg h1, if_pos (Nat.le_of_not_le_int h1)]

theorem Nat.min_comm_int (a b : Nat) : Nat.min a b = Nat.min b a := by
  rw [Nat.min_def, Nat.min_def]
  by_cases h1 : Nat.le a b
  · rw [if_pos h1]
    by_cases h2 : Nat.le b a
    · rw [if_pos h2]; exact Nat.le_antisymm h1 h2
    · rw [if_neg h2]
  · rw [if_neg h1, if_pos (Nat.le_of_not_le_int h1)]

instance instAssocNatMax : Std.Associative Nat.max := Std.Associative.mk Nat.max_assoc
instance instCommNatMax : Std.Commutative Nat.max := Std.Commutative.mk Nat.max_comm_int
instance instIdemNatMax : Std.IdempotentOp Nat.max := Std.IdempotentOp.mk (fun a => by rw [Nat.max_def, if_pos (Nat.le_refl a)])
instance instLawfulIdNatMax : Std.LawfulIdentity Nat.max 0 := Std.LawfulIdentity.mk Nat.zero_max Nat.max_zero
instance instAssocNatMin : Std.Associative Nat.min := Std.Associative.mk Nat.min_assoc
instance instCommNatMin : Std.Commutative Nat.min := Std.Commutative.mk Nat.min_comm_int
instance instIdemNatMin : Std.IdempotentOp Nat.min := Std.IdempotentOp.mk (fun a => by rw [Nat.min_def, if_pos (Nat.le_refl a)])

theorem Nat.pow_one (a : Nat) : Nat.pow a 1 = a := Nat.one_mul a

theorem Std.min_lt_iff {a b c : Nat} : Nat.lt (Nat.min a b) c ↔ Nat.lt a c ∨ Nat.lt b c := by
  rw [Nat.min_def]
  by_cases h : Nat.le a b
  · rw [if_pos h]
    exact Iff.intro (fun ha => Or.inl ha) (fun hor => by
      cases hor with
      | inl ha => exact ha
      | inr hb => exact Nat.le_trans (show Nat.le (Nat.succ a) (Nat.succ b) from h) hb)
  · rw [if_neg h]
    exact Iff.intro (fun hb => Or.inr hb) (fun hor => by
      cases hor with
      | inl ha => exact Nat.le_trans (show Nat.le (Nat.succ b) (Nat.succ a) from Nat.le_of_not_le_int h) ha
      | inr hb => exact hb)

theorem Std.max_lt_iff {a b c : Nat} : Nat.lt (Nat.max a b) c ↔ Nat.lt a c ∧ Nat.lt b c := by
  rw [Nat.max_def]
  by_cases h : Nat.le a b
  · rw [if_pos h]
    exact Iff.intro (fun hb => And.intro (Nat.le_trans (show Nat.le (Nat.succ a) (Nat.succ b) from h) hb) hb) (fun hand => hand.2)
  · rw [if_neg h]
    exact Iff.intro (fun ha => And.intro ha (Nat.le_trans (show Nat.le (Nat.succ b) (Nat.succ a) from Nat.le_of_not_le_int h) ha)) (fun hand => hand.1)

theorem Fin.val_zero {n : Nat} [h : NeZero n] : (0 : Fin n).val = 0 := by
  cases n with
  | zero => exact False.elim (@NeZero.out 0 h rfl)
  | succ k =>
    show (Fin.ofNat k 0).val = 0
    have hm : Nat.mod 0 (Nat.succ k) = 0 := Nat.zero_mod (Nat.succ k)
    have hlt : Nat.lt (Nat.mod 0 (Nat.succ k)) (Nat.succ k) := by
      rw [hm]
      exact rfl
    have hd : @dite (Fin (Nat.succ k)) (Nat.lt (Nat.mod 0 (Nat.succ k)) (Nat.succ k)) (Bool.decEq (Nat.ble (Nat.succ (Nat.mod 0 (Nat.succ k))) (Nat.succ k)) Bool.true) (fun hp => Fin.mk (Nat.mod 0 (Nat.succ k)) hp) (fun _ => Fin.mk 0 rfl) = Fin.mk (Nat.mod 0 (Nat.succ k)) hlt :=
      @dif_pos (Fin (Nat.succ k)) (Nat.lt (Nat.mod 0 (Nat.succ k)) (Nat.succ k)) (Bool.decEq (Nat.ble (Nat.succ (Nat.mod 0 (Nat.succ k))) (Nat.succ k)) Bool.true) (fun hp => Fin.mk (Nat.mod 0 (Nat.succ k)) hp) (fun _ => Fin.mk 0 rfl) hlt
    exact Eq.trans (congrArg Fin.val hd) hm

theorem Nat.mul_ne_zero_l3 {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) : Nat.mul a b ≠ 0 := by
  cases a with
  | zero => exact False.elim (ha rfl)
  | succ k =>
    cases b with
    | zero => exact False.elim (hb rfl)
    | succ m =>
      intro h0
      contradiction

instance instNeZeroNatPow {a n : Nat} [h : NeZero a] : NeZero (Nat.pow a n) := by
  induction n with
  | zero => exact NeZero.mk (by intro h0; contradiction)
  | succ k ih =>
    exact NeZero.mk (Nat.mul_ne_zero_l3 (@NeZero.out (Nat.pow a k) ih) (@NeZero.out a h))

theorem Nat.pow_le_pow_left {n m : Nat} (h : Nat.le n m) (i : Nat) : Nat.le (Nat.pow n i) (Nat.pow m i) := by
  induction i with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right n ih) (Nat.mul_le_mul_left (Nat.pow m k) h)

theorem Nat.dvd_mul_left_of_dvd {a b : Nat} (h : Nat.dvd a b) (c : Nat) : Nat.dvd a (Nat.mul c b) :=
  Nat.dvd_trans h (Nat.dvd_mul_left c b)

theorem Nat.dvd_add_right {a b c : Nat} (h : Nat.dvd a b) : Nat.dvd a (Nat.add b c) ↔ Nat.dvd a c := by
  refine Iff.intro ?_ (fun hc => Nat.dvd_add h hc)
  intro hbc
  rcases h with ⟨k1, hk1⟩
  rcases hbc with ⟨k2, hk2⟩
  refine ⟨Nat.sub k2 k1, ?_⟩
  have h1 : Nat.add (Nat.mul a k1) c = Nat.mul a k2 := by
    rw [← hk1, hk2]
  cases a with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add, Nat.zero_mul] at h1
    rw [Nat.zero_mul]
    exact h1
  | succ a' =>
    have hle_or : Nat.le k1 k2 ∨ Nat.lt k2 k1 := Nat.le_or_gt k1 k2
    have hle : Nat.le k1 k2 := by
      cases hle_or with
      | inl ok => exact ok
      | inr hlt =>
        have hmul_le : Nat.le (Nat.mul (Nat.succ a') k1) (Nat.mul (Nat.succ a') k2) := by
          rw [← h1]
          exact Nat.add_le_add_left (Nat.zero_le c) (Nat.mul (Nat.succ a') k1)
        have hs : Nat.le (Nat.mul (Nat.succ a') (Nat.succ k2)) (Nat.mul (Nat.succ a') k1) :=
          Nat.mul_le_mul_left (Nat.succ a') hlt
        have hgt : Nat.lt (Nat.mul (Nat.succ a') k2) (Nat.mul (Nat.succ a') k1) :=
          Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le a')) (Nat.mul (Nat.succ a') k2)) hs
        exact False.elim (Nat.not_le_of_gt hgt hmul_le)
    have hmul_sub : Nat.add (Nat.mul (Nat.succ a') k1) (Nat.mul (Nat.succ a') (Nat.sub k2 k1)) = Nat.mul (Nat.succ a') k2 := by
      rw [← Nat.mul_add, Nat.add_comm k1, Nat.sub_add_cancel hle]
    have hEq : Nat.add (Nat.mul (Nat.succ a') k1) c = Nat.add (Nat.mul (Nat.succ a') k1) (Nat.mul (Nat.succ a') (Nat.sub k2 k1)) :=
      Eq.trans h1 (Eq.symm hmul_sub)
    rw [Nat.add_comm (Nat.mul (Nat.succ a') k1) c, Nat.add_comm (Nat.mul (Nat.succ a') k1)] at hEq
    exact Nat.add_right_cancel hEq

theorem Nat.max_le {a b c : Nat} : Nat.le (Nat.max a b) c ↔ Nat.le a c ∧ Nat.le b c := by
  rw [Nat.max_def]
  by_cases h : Nat.le a b
  · rw [if_pos h]
    exact Iff.intro (fun hbc => And.intro (Nat.le_trans h hbc) hbc) (fun hand => hand.2)
  · rw [if_neg h]
    exact Iff.intro (fun hac => And.intro hac (Nat.le_trans (Nat.le_of_not_le_int h) hac)) (fun hand => hand.1)

theorem Bool.ite_eq_true_distrib (p : Prop) [h : Decidable p] (t f : Bool) :
    ((if p then t else f) = Bool.true) ↔ (if p then t = Bool.true else f = Bool.true) := by
  cases h with
  | isTrue hp => rw [if_pos hp, if_pos hp]
  | isFalse hnp => rw [if_neg hnp, if_neg hnp]

theorem Bool.ite_eq_false_distrib (p : Prop) [h : Decidable p] (t f : Bool) :
    ((if p then t else f) = Bool.false) ↔ (if p then t = Bool.false else f = Bool.false) := by
  cases h with
  | isTrue hp => rw [if_pos hp, if_pos hp]
  | isFalse hnp => rw [if_neg hnp, if_neg hnp]

theorem ite_false_left {p q : Prop} [h : Decidable p] : (if p then False else q) ↔ (¬p ∧ q) := by
  cases h with
  | isTrue hp =>
    rw [if_pos hp]
    exact Iff.intro (fun hf => False.elim hf) (fun hand => hand.1 hp)
  | isFalse hnp =>
    rw [if_neg hnp]
    exact Iff.intro (fun hq => And.intro hnp hq) (fun hand => hand.2)

theorem ite_false_right {p q : Prop} [h : Decidable p] : (if p then q else False) ↔ (p ∧ q) := by
  cases h with
  | isTrue hp =>
    rw [if_pos hp]
    exact Iff.intro (fun hq => And.intro hp hq) (fun hand => hand.2)
  | isFalse hnp =>
    rw [if_neg hnp]
    exact Iff.intro (fun hf => False.elim hf) (fun hand => hnp hand.1)

theorem ite_true_left {p q : Prop} [h : Decidable p] : (if p then True else q) ↔ (¬p → q) := by
  cases h with
  | isTrue hp =>
    rw [if_pos hp]
    exact Iff.intro (fun _ hnp => False.elim (hnp hp)) (fun _ => True.intro)
  | isFalse hnp =>
    rw [if_neg hnp]
    exact Iff.intro (fun hq _ => hq) (fun f => f hnp)

theorem ite_true_right {p q : Prop} [h : Decidable p] : (if p then q else True) ↔ (p → q) := by
  cases h with
  | isTrue hp =>
    rw [if_pos hp]
    exact Iff.intro (fun hq _ => hq) (fun f => f hp)
  | isFalse hnp =>
    rw [if_neg hnp]
    exact Iff.intro (fun _ hp => False.elim (hnp hp)) (fun _ => True.intro)

theorem if_false_left {p q : Prop} [h : Decidable p] : (if p then False else q) ↔ (¬p ∧ q) := ite_false_left
theorem if_false_right {p q : Prop} [h : Decidable p] : (if p then q else False) ↔ (p ∧ q) := ite_false_right
theorem if_true_left {p q : Prop} [h : Decidable p] : (if p then True else q) ↔ (¬p → q) := ite_true_left
theorem if_true_right {p q : Prop} [h : Decidable p] : (if p then q else True) ↔ (p → q) := ite_true_right

theorem TautSimp.ite_prop_congr {c : Prop} [h : Decidable c] {t t' e e' : Prop}
    (ht : t ↔ t') (he : e ↔ e') : (if c then t else e) ↔ (if c then t' else e') := by
  cases h with
  | isTrue hc => rw [if_pos hc, if_pos hc]; exact ht
  | isFalse hnc => rw [if_neg hnc, if_neg hnc]; exact he

theorem Nat.le_mul_self (n : Nat) : Nat.le n (Nat.mul n n) := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ k =>
    have h : Nat.le (Nat.mul (Nat.succ k) 1) (Nat.mul (Nat.succ k) (Nat.succ k)) :=
      Nat.mul_le_mul_left (Nat.succ k) (Nat.succ_le_succ (Nat.zero_le k))
    rw [Nat.mul_one] at h
    exact h

theorem Nat.le.refl {n : Nat} : Nat.le n n := Nat.le_refl n

theorem Nat.add_sub_cancel_right (n m : Nat) : Nat.sub (Nat.add n m) m = n :=
  Nat.add_sub_cancel n m

theorem Bool.bne_not_right (a b : Bool) : (a != !b) = (a == b) := by
  cases a <;> cases b <;> rfl

theorem not_imp {a b : Prop} [h : Decidable a] : (¬ (a → b)) ↔ (a ∧ ¬ b) := by
  cases h with
  | isTrue ha =>
    exact Iff.intro (fun hnab => And.intro ha (fun hb => hnab (fun _ => hb))) (fun hp hab => hp.2 (hab hp.1))
  | isFalse hna =>
    exact Iff.intro (fun hnab => False.elim (hnab (fun ha => False.elim (hna ha)))) (fun hp => False.elim (hna hp.1))

theorem Nat.lt_of_succ_lt {n m : Nat} (h : Nat.lt (Nat.succ n) m) : Nat.lt n m :=
  Nat.le_trans (Nat.le_succ (Nat.succ n)) h

theorem Nat.sub_lt {n k : Nat} (h₁ : Nat.lt 0 n) (h₂ : Nat.lt 0 k) : Nat.lt (Nat.sub n k) n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero 0 h₁)
  | succ n' =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero 0 h₂)
    | succ k' =>
      have hadd : Nat.le n' (Nat.add n' k') := by
        have h0 := Nat.add_le_add_left (Nat.zero_le k') n'
        rw [Nat.add_zero] at h0
        exact h0
      exact Nat.succ_le_succ (Nat.sub_le_of_le_add hadd)

theorem Fin.zero_eta {n : Nat} : (Fin.mk 0 (Nat.zero_lt_succ n) : Fin (Nat.succ n)) = (0 : Fin (Nat.succ n)) := by
  apply Fin.ext
  exact Eq.symm Fin.val_zero

theorem List.any_nil {α : Type} {p : α → Bool} : List.any ([] : List α) p = false := rfl

theorem List.any_cons {α : Type} {p : α → Bool} {a : α} {l : List α} :
    List.any (a :: l) p = (p a || List.any l p) := rfl

theorem List.all_nil {α : Type} {p : α → Bool} : List.all ([] : List α) p = true := rfl

theorem List.filter_append {α : Type} {p : α → Bool} {l₁ l₂ : List α} :
    List.filter p (l₁ ++ l₂) = List.filter p l₁ ++ List.filter p l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a tl ih =>
    rw [List.cons_append, List.filter_cons, List.filter_cons]
    cases p a <;> simp [ih]
