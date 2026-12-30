import Std

/-!
# The fixed-ring retract argument in Abelian Nielsen–Schreier, §5

We use actual finitely supported vectors over a commutative unital ring.
Finite witnesses are lists in a proposition, not arbitrarily selected functions.
The set of selected coordinates is a predicate with a finite cover, defined
without a family of representatives. The final conversion from Multiple
Choice to AC is the standard theorem invoked by the paper; this file checks
the new construction, not that background theorem or the ZF encoding.

The main construction treats the exact retraction as a special case of
a retraction modulo aG and handles the stated nonregular-ring variant.
-/

namespace AbelianRingRetract
open Lean.Grind
set_option autoImplicit false
universe u v w x

variable {R : Type u} [CommRing R]

private theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Ring.mul_neg]

private theorem sub_zero (a : R) : a - 0 = a := by
  simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_zero, Semiring.add_zero]

private theorem add_swap (a b c : R) : a + (b + c) = b + (a + c) := by
  rw [← Semiring.add_assoc, Semiring.add_comm a b, Semiring.add_assoc]

private theorem add_sub_add (a b c d : R) : (a + b) - (c + d) = (a - c) + (b - d) := by
  simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add, Semiring.add_assoc]
  rw [add_swap b (-c) (-d)]

theorem nodup_cover {A : Type v} [DecidableEq A] (l : List A) :
    ∃ L : List A, L.Nodup ∧ ∀ a, a ∈ l → a ∈ L := by
  induction l with
  | nil => exact ⟨[], List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a l ih =>
    obtain ⟨L,hL,hc⟩ := ih
    by_cases ha : a ∈ L
    · exact ⟨L,hL,fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ ha) (hc b)⟩
    · exact ⟨a :: L,List.nodup_cons.mpr ⟨ha,hL⟩,fun b hb =>
        (List.mem_cons.mp hb).elim (fun h => h ▸ List.mem_cons_self)
          (fun h => List.mem_cons_of_mem a (hc b h))⟩

private theorem perm_head {A : Type v} {a : A} {l : List A} (ha : a ∈ l) :
    ∃ L, l.Perm (a :: L) := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b l ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b
      exact ⟨l, List.Perm.refl _⟩
    · obtain ⟨L,hL⟩ := ih h
      exact ⟨b :: L, (List.Perm.cons b hL).trans (List.Perm.swap a b L)⟩

private theorem perm_exact {A : Type v} {l r : List A}
    (hl : l.Nodup) (hr : r.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.nil
    | cons a r => exact False.elim (List.not_mem_nil ((h a).mpr List.mem_cons_self))
  | cons a l ih =>
    obtain ⟨s, hs⟩ := perm_head ((h a).mp List.mem_cons_self)
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨hb, hs'⟩ := List.nodup_cons.mp (hs.nodup_iff.mp hr)
    apply (List.Perm.cons a (ih hl' hs' ?_)).trans hs.symm
    intro y
    constructor
    · intro hy
      have hx := hs.mem_iff.mp ((h y).mp (List.mem_cons_of_mem a hy))
      rcases List.mem_cons.mp hx with he | he
      · exact False.elim (ha (he ▸ hy))
      · exact he
    · intro hy
      have hx := (h y).mpr (hs.mem_iff.mpr (List.mem_cons_of_mem a hy))
      rcases List.mem_cons.mp hx with he | he
      · exact False.elim (hb (he ▸ hy))
      · exact he

def Covers {A : Type v} (f : A → R) (l : List A) : Prop :=
  ∀ j, f j ≠ 0 → j ∈ l

structure Vec (R : Type u) [CommRing R] (A : Type v) where
  coeff : A → R
  finite : ∃ l : List A, Covers coeff l

@[ext] theorem Vec.ext {A : Type v} {f g : Vec R A}
    (h : ∀ j, f.coeff j = g.coeff j) : f = g := by
  cases f; cases g
  congr
  exact funext h

def Vec.zero {A : Type v} : Vec R A :=
  ⟨fun _ => 0, ⟨[], fun _ h => False.elim (h rfl)⟩⟩

def Vec.add {A : Type v} [DecidableEq R] (f g : Vec R A) : Vec R A where
  coeff j := f.coeff j + g.coeff j
  finite := by
    obtain ⟨l, hl⟩ := f.finite
    obtain ⟨r, hr⟩ := g.finite
    refine ⟨l ++ r, fun j hj => ?_⟩
    by_cases h : f.coeff j = 0
    · exact List.mem_append_right _ (hr j (by simpa only [h, AddCommMonoid.zero_add] using hj))
    · exact List.mem_append_left _ (hl j h)

def Vec.sub {A : Type v} [DecidableEq R] (f g : Vec R A) : Vec R A where
  coeff j := f.coeff j - g.coeff j
  finite := by
    obtain ⟨l, hl⟩ := f.finite
    obtain ⟨r, hr⟩ := g.finite
    refine ⟨l ++ r, fun j hj => ?_⟩
    by_cases h : f.coeff j = 0
    · exact List.mem_append_right _ (hr j (fun h' => hj (show f.coeff j - g.coeff j = 0 by rw [h, h', AddCommGroup.sub_self])))
    · exact List.mem_append_left _ (hl j h)

def Vec.scale {A : Type v} (a : R) (f : Vec R A) : Vec R A where
  coeff j := a * f.coeff j
  finite := by
    obtain ⟨l, hl⟩ := f.finite
    exact ⟨l, fun j hj => hl j (fun h => hj (show a * f.coeff j = 0 by rw [h, Semiring.mul_zero]))⟩

def Vec.unit {A : Type v} [DecidableEq A] (a : A) : Vec R A where
  coeff j := if j = a then 1 else 0
  finite := by
    refine ⟨[a], fun j hj => ?_⟩
    by_cases h : j = a
    · simpa only [List.mem_singleton] using h
    · exact False.elim (hj (ite_eq_right h))

def Vec.restrict {A : Type v} (f : Vec R A) (P : A → Prop) [DecidablePred P] : Vec R A where
  coeff j := if P j then f.coeff j else 0
  finite := by
    obtain ⟨l, hl⟩ := f.finite
    exact ⟨l, fun j hj => by
      by_cases h : P j
      · exact hl j (fun hz => hj (show (if P j then f.coeff j else 0) = 0 by rw [ite_eq_left h,hz]))
      · exact False.elim (hj (ite_eq_right h))⟩

theorem Vec.scale_sub {A : Type v} [DecidableEq R] (a : R) (f g : Vec R A) :
    (f.sub g).scale a = (f.scale a).sub (g.scale a) :=
  Vec.ext (fun j => mul_sub a (f.coeff j) (g.coeff j))

theorem Vec.sub_add_cancel {A : Type v} [DecidableEq R] (f g : Vec R A) : (f.sub g).add g = f :=
  Vec.ext (fun _ => AddCommGroup.sub_add_cancel)

theorem Vec.add_sub_cancel {A : Type v} [DecidableEq R] (f g : Vec R A) : (f.add g).sub g = f :=
  Vec.ext (fun _ => AddCommGroup.add_sub_cancel)

theorem Vec.add_zero {A : Type v} [DecidableEq R] (f : Vec R A) : f.add Vec.zero = f :=
  Vec.ext (fun _ => Semiring.add_zero _)

theorem Vec.sub_eq_iff {A : Type v} [DecidableEq R] {f g h : Vec R A} : f.sub g = h ↔ f = h.add g := by
  constructor
  · intro e
    rw [← e, Vec.sub_add_cancel]
  · intro e
    rw [e, Vec.add_sub_cancel]

theorem Vec.head_decompose {A : Type v} [DecidableEq A] [DecidableEq R] (f : Vec R A) (j : A) :
    f = ((Vec.unit j).scale (f.coeff j)).add (f.restrict (fun k => k ≠ j)) := by
  ext k
  change f.coeff k =
    f.coeff j * (if k = j then 1 else 0) + (if k ≠ j then f.coeff k else 0)
  by_cases h : k = j
  · subst k
    simp [Semiring.mul_one, Semiring.add_zero]
  · rw [ite_eq_right h, ite_eq_left h, Semiring.mul_zero, AddCommMonoid.zero_add]

def val {A : Type v} (f : A → R) (l : List A) : R := (l.map f).sum

def Sum {A : Type v} (f : A → R) (z : R) : Prop :=
  ∃ l : List A, l.Nodup ∧ Covers f l ∧ val f l = z

private theorem val_perm {A : Type v} (f : A → R) {l r : List A} (h : l.Perm r) :
    val f l = val f r := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [val, List.map_cons, List.sum_cons] at *
    rw [ih]
  | swap a b l => exact add_swap (f b) (f a) (val f l)
  | trans _ _ ih ih' => exact ih.trans ih'

private theorem val_filter {A : Type v} [DecidableEq R] (f : A → R) (l : List A) :
    val f (l.filter (fun j => decide (f j ≠ 0))) = val f l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : f j = 0
    · simpa [h, val, AddCommMonoid.zero_add] using ih
    · simp [h, val] at *
      rw [ih]

theorem sum_unique {A : Type v} [DecidableEq R] {f : A → R} {a b : R}
    (ha : Sum f a) (hb : Sum f b) : a = b := by
  obtain ⟨l,hl,hc,rfl⟩ := ha
  obtain ⟨r,hr,hd,rfl⟩ := hb
  let p : A → Bool := fun j => decide (f j ≠ 0)
  have h : (l.filter p).Perm (r.filter p) := by
    apply perm_exact (List.filter_sublist.nodup hl) (List.filter_sublist.nodup hr)
    intro j
    simp only [List.mem_filter, p, decide_eq_true_eq]
    exact ⟨fun hj => ⟨hd j hj.2,hj.2⟩,fun hj => ⟨hc j hj.2,hj.2⟩⟩
  exact (val_filter f l).symm.trans ((val_perm f h).trans (val_filter f r))

theorem sum_exists {A : Type v} [DecidableEq A] (f : A → R)
    (hf : ∃ l, Covers f l) : ∃ z, Sum f z := by
  obtain ⟨l,hc⟩ := hf
  obtain ⟨L,hL,hl⟩ := nodup_cover l
  exact ⟨val f L,L,hL,fun j hj => hl j (hc j hj),rfl⟩

private theorem val_sub {A : Type v} (f g : A → R) (l : List A) :
    val (fun j => f j - g j) l = val f l - val g l := by
  induction l with
  | nil => exact (AddCommGroup.sub_self (a := (0 : R))).symm
  | cons j l ih =>
    simp only [val, List.map_cons, List.sum_cons] at *
    rw [ih, add_sub_add]

private theorem val_scale {A : Type v} (a : R) (f : A → R) (l : List A) :
    val (fun j => a * f j) l = a * val f l := by
  induction l with
  | nil => exact (Semiring.mul_zero a).symm
  | cons j l ih =>
    simp only [val, List.map_cons, List.sum_cons] at *
    rw [ih, Semiring.left_distrib]

theorem sum_sub {A : Type v} [DecidableEq A] [DecidableEq R] {f g : A → R} {a b : R}
    (hf : Sum f a) (hg : Sum g b) : Sum (fun j => f j - g j) (a - b) := by
  have ⟨l,_,hl,_⟩ := hf
  have ⟨r,_,hr,_⟩ := hg
  obtain ⟨L,hL,hc⟩ := nodup_cover (l ++ r)
  have h₁ : Covers f L := fun j hj => hc j (List.mem_append_left _ (hl j hj))
  have h₂ : Covers g L := fun j hj => hc j (List.mem_append_right _ (hr j hj))
  refine ⟨L,hL,fun j hj => ?_,?_⟩
  · by_cases h : f j = 0
    · exact h₂ j (fun he => hj (show f j - g j = 0 by rw [h,he,AddCommGroup.sub_self]))
    · exact h₁ j h
  · rw [val_sub, sum_unique ⟨L,hL,h₁,rfl⟩ hf, sum_unique ⟨L,hL,h₂,rfl⟩ hg]

theorem sum_scale {A : Type v} {f : A → R} {z : R} (a : R) (hf : Sum f z) :
    Sum (fun j => a * f j) (a * z) := by
  obtain ⟨l,hl,hc,he⟩ := hf
  exact ⟨l,hl,fun j hj => hc j (fun hz => hj (show a * f j = 0 by rw [hz,Semiring.mul_zero])),by rw [val_scale,he]⟩

/-- Each vector is an actual function vanishing off a finite list. If each
of its coefficients is an a-multiple then a single vector preimage exists,
in the finite-support space; its construction uses only finite elimination
of existential witnesses. No cancellation and no choice of a family of
preimages is used. -/
theorem Vec.finite_division {A : Type v} [DecidableEq A] [DecidableEq R] (a : R) (f : Vec R A)
    (hf : ∀ j, ∃ r, f.coeff j = a * r) : ∃ v : Vec R A, v.scale a = f := by
  obtain ⟨l,hl⟩ := f.finite
  induction l generalizing f with
  | nil =>
    refine ⟨Vec.zero,Vec.ext (fun j => ?_)⟩
    change a * 0 = f.coeff j
    rw [Semiring.mul_zero]
    by_cases h : f.coeff j = 0
    · exact h.symm
    · exact False.elim (List.not_mem_nil (hl j h))
  | cons j l ih =>
    let d := f.restrict (fun k => k ≠ j)
    have hd : Covers d.coeff l := by
      intro k hk
      change (if k ≠ j then f.coeff k else 0) ≠ 0 at hk
      by_cases h : k = j
      · exact False.elim (hk (ite_eq_right (fun h' => h' h)))
      · rw [ite_eq_left h] at hk
        exact (List.mem_cons.mp (hl k hk)).elim (fun he => False.elim (h he)) id
    have hm : ∀ k, ∃ r, d.coeff k = a * r := by
      intro k
      change ∃ r, (if k ≠ j then f.coeff k else 0) = a * r
      by_cases h : k = j
      · exact ⟨0,by rw [ite_eq_right (fun h' => h' h),Semiring.mul_zero]⟩
      · rw [ite_eq_left h]
        exact hf k
    obtain ⟨v,hv⟩ := ih d hm hd
    obtain ⟨r,hr⟩ := hf j
    refine ⟨((Vec.unit j).scale r).add v,Vec.ext (fun k => ?_)⟩
    have he : a * v.coeff k = d.coeff k := congrArg (fun w : Vec R A => w.coeff k) hv
    change a * (r * (Vec.unit j).coeff k + v.coeff k) = f.coeff k
    rw [Semiring.left_distrib, ← Semiring.mul_assoc, ← hr, he]
    exact (congrArg (fun w : Vec R A => w.coeff k) (Vec.head_decompose f j)).symm

theorem Vec.scale_add {A : Type v} [DecidableEq R] (a : R) (f g : Vec R A) :
    (f.add g).scale a = (f.scale a).add (g.scale a) :=
  Vec.ext (fun j => Semiring.left_distrib a (f.coeff j) (g.coeff j))

theorem Vec.add_comm {A : Type v} [DecidableEq R] (f g : Vec R A) : f.add g = g.add f :=
  Vec.ext (fun j => Semiring.add_comm (f.coeff j) (g.coeff j))

theorem Vec.sub_self {A : Type v} [DecidableEq R] (f : Vec R A) : f.sub f = Vec.zero :=
  Vec.ext (fun j => AddCommGroup.sub_self (f.coeff j))

theorem Vec.scale_zero {A : Type v} (a : R) : (Vec.zero : Vec R A).scale a = Vec.zero :=
  Vec.ext (fun _ => Semiring.mul_zero _)

private theorem add_add_add_comm (a b c d : R) :
    (a + b) + (c + d) = (a + c) + (b + d) := by
  simp only [Semiring.add_assoc]
  rw [add_swap b c d]

private theorem val_add {A : Type v} (f g : A → R) (l : List A) :
    val (fun j => f j + g j) l = val f l + val g l := by
  induction l with
  | nil => exact (Semiring.add_zero _).symm
  | cons j l ih =>
    simp only [val, List.map_cons, List.sum_cons] at *
    rw [ih, add_add_add_comm]

theorem sum_add {A : Type v} [DecidableEq A] [DecidableEq R] {f g : A → R} {a b : R}
    (hf : Sum f a) (hg : Sum g b) : Sum (fun j => f j + g j) (a + b) := by
  have ⟨l,_,hl,_⟩ := hf
  have ⟨r,_,hr,_⟩ := hg
  obtain ⟨L,hL,hc⟩ := nodup_cover (l ++ r)
  have h₁ : Covers f L := fun j hj => hc j (List.mem_append_left _ (hl j hj))
  have h₂ : Covers g L := fun j hj => hc j (List.mem_append_right _ (hr j hj))
  refine ⟨L,hL,fun j hj => ?_,?_⟩
  · by_cases h : f j = 0
    · exact h₂ j (by simpa only [h,AddCommMonoid.zero_add] using hj)
    · exact h₁ j h
  · rw [val_add, sum_unique ⟨L,hL,h₁,rfl⟩ hf, sum_unique ⟨L,hL,h₂,rfl⟩ hg]

/-- The ideal and its properness are given concretely below in both cases. -/
structure ProperIdeal (R : Type u) [CommRing R] where
  mem : R → Prop
  zero_mem : mem 0
  add_mem : ∀ {a b}, mem a → mem b → mem (a + b)
  sub_mem : ∀ {a b}, mem a → mem b → mem (a - b)
  mul_mem : ∀ a {b}, mem b → mem (a * b)
  not_one : ¬ mem 1

/-- Its witnesses are actual multipliers, not a quotient representative. -/
def Multiple (a b : R) : Prop := ∃ r, b = a * r

theorem multiple_zero (a : R) : Multiple a 0 := ⟨0, (Semiring.mul_zero a).symm⟩

theorem multiple_self (a : R) : Multiple a a := ⟨1, (Semiring.mul_one a).symm⟩

theorem multiple_add {a b c : R} (hb : Multiple a b) (hc : Multiple a c) :
    Multiple a (b + c) := by
  obtain ⟨r,rfl⟩ := hb
  obtain ⟨s,rfl⟩ := hc
  exact ⟨r + s, (Semiring.left_distrib _ _ _).symm⟩

theorem multiple_sub {a b c : R} (hb : Multiple a b) (hc : Multiple a c) :
    Multiple a (b - c) := by
  obtain ⟨r,rfl⟩ := hb
  obtain ⟨s,rfl⟩ := hc
  exact ⟨r - s, (mul_sub _ _ _).symm⟩

theorem multiple_mul (k : R) {a b : R} (hb : Multiple a b) : Multiple a (k * b) := by
  obtain ⟨r,rfl⟩ := hb
  exact ⟨k * r, by rw [← Semiring.mul_assoc, CommSemiring.mul_comm k a, Semiring.mul_assoc]⟩

theorem multiple_iff_of_sub_multiple {a b c : R} (h : Multiple a (b - c)) :
    Multiple a b ↔ Multiple a c := by
  have hb : (b - c) + c = b := AddCommGroup.sub_add_cancel
  have hc : b - (b - c) = c := by
    have h' : c + (b - c) = b := by rw [Semiring.add_comm]; exact hb
    exact AddCommGroup.sub_eq_iff.mpr h'.symm
  constructor
  · intro h'
    rw [← hc]
    exact multiple_sub h' h
  · intro h'
    rw [← hb]
    exact multiple_add h h'

def principal (a : R) (nonunit : ¬ Multiple a 1) : ProperIdeal R where
  mem := Multiple a
  zero_mem := multiple_zero a
  add_mem := multiple_add
  sub_mem := multiple_sub
  mul_mem := fun k {_} h => multiple_mul k h
  not_one := nonunit

def AnnSum (a b : R) : Prop := ∃ r h, a * h = 0 ∧ b = a * r + h

theorem annSum_contains_multiple {a b : R} (h : Multiple a b) : AnnSum a b := by
  obtain ⟨r,rfl⟩ := h
  exact ⟨r,0,Semiring.mul_zero a,(Semiring.add_zero _).symm⟩

theorem annSum_contains_annihilator {a b : R} (h : a * b = 0) : AnnSum a b :=
  ⟨0,b,h,by rw [Semiring.mul_zero,AddCommMonoid.zero_add]⟩

theorem annSum_not_one (a : R) (not_idempotent_multiple : ¬ Multiple (a * a) a) :
    ¬ AnnSum a 1 := by
  rintro ⟨r,h,ha,he⟩
  apply not_idempotent_multiple
  refine ⟨r,?_⟩
  calc
    a = a * 1 := (Semiring.mul_one a).symm
    _ = a * (a * r + h) := congrArg (fun x => a * x) he
    _ = (a * a) * r := by rw [Semiring.left_distrib,← Semiring.mul_assoc,ha,Semiring.add_zero]

def annIdeal (a : R) (nonregular : ¬ Multiple (a * a) a) : ProperIdeal R where
  mem := AnnSum a
  zero_mem := annSum_contains_multiple (multiple_zero a)
  add_mem := by
    rintro b c ⟨r,h,ha,rfl⟩ ⟨s,k,hk,rfl⟩
    refine ⟨r + s,h + k,by rw [Semiring.left_distrib,ha,hk,Semiring.add_zero],?_⟩
    rw [Semiring.left_distrib,add_add_add_comm _ h _ k]
  sub_mem := by
    rintro b c ⟨r,h,ha,rfl⟩ ⟨s,k,hk,rfl⟩
    refine ⟨r - s,h - k,by rw [mul_sub,ha,hk,AddCommGroup.sub_self],?_⟩
    rw [mul_sub,add_sub_add]
  mul_mem := by
    rintro k b ⟨r,h,ha,rfl⟩
    refine ⟨k * r,k * h,by rw [← Semiring.mul_assoc,CommSemiring.mul_comm a k,
      Semiring.mul_assoc,ha,Semiring.mul_zero],?_⟩
    rw [Semiring.left_distrib,← Semiring.mul_assoc k a,CommSemiring.mul_comm k a,
      Semiring.mul_assoc a k]
  not_one := annSum_not_one a nonregular

/-- Useful finite-list counterpart of "a block sum outside L has a
coordinate outside the annihilator of a". The search tests equality to
zero in the coefficient ring, not a set-indexed choice principle. -/
theorem nonannihilated_coefficient {A : Type v} [DecidableEq R] (L : ProperIdeal R)
    (a : R) (annInIdeal : ∀ b, a * b = 0 → L.mem b)
    (f : A → R) (l : List A) (hs : ¬ L.mem (val f l)) :
    ∃ j, j ∈ l ∧ a * f j ≠ 0 := by
  induction l with
  | nil => exact False.elim (hs L.zero_mem)
  | cons j l ih =>
    by_cases h : a * f j = 0
    · obtain ⟨k,hk,hn⟩ := ih (fun hl => hs (L.add_mem (annInIdeal _ h) hl))
      exact ⟨k,List.mem_cons_of_mem j hk,hn⟩
    · exact ⟨j,List.mem_cons_self,h⟩

section Blocks
variable {I : Type v} {X : I → Type w} [DecidableEq I]

def blockRestrict (i : I) (f : Vec R (Sigma X)) (y : Sigma X) : R :=
  if y.1 = i then f.coeff y else 0

def BlockSum (i : I) (f : Vec R (Sigma X)) (a : R) : Prop :=
  Sum (blockRestrict i f) a

def Kernel (L : ProperIdeal R) (f : Vec R (Sigma X)) : Prop :=
  ∀ i a, BlockSum i f a → L.mem a

abbrev KernelVec (L : ProperIdeal R) := {f : Vec R (Sigma X) // Kernel L f}

variable [DecidableEq (Sigma X)] [DecidableEq R]

omit [DecidableEq R] in
theorem block_exists (i : I) (f : Vec R (Sigma X)) : ∃ a, BlockSum i f a := by
  apply sum_exists
  obtain ⟨l, hl⟩ := f.finite
  refine ⟨l, fun j hj => hl j (fun hz => hj ?_)⟩
  unfold blockRestrict
  by_cases h : j.1 = i <;> simp [h,hz]

omit [DecidableEq (Sigma X)] [DecidableEq R] in
theorem block_zero (i : I) : BlockSum (X := X) i (Vec.zero : Vec R (Sigma X)) 0 :=
  ⟨[], List.nodup_nil, fun j hj => False.elim (hj (by simp [blockRestrict,Vec.zero])), rfl⟩

theorem block_add {i : I} {f g : Vec R (Sigma X)} {a b : R}
    (hf : BlockSum i f a) (hg : BlockSum i g b) : BlockSum i (f.add g) (a + b) := by
  have h : blockRestrict i (f.add g) = fun j => blockRestrict i f j + blockRestrict i g j := by
    funext j
    by_cases hj : j.1 = i <;> simp [blockRestrict,Vec.add,hj,Semiring.add_zero]
  unfold BlockSum
  rw [h]
  exact sum_add hf hg

theorem block_sub {i : I} {f g : Vec R (Sigma X)} {a b : R}
    (hf : BlockSum i f a) (hg : BlockSum i g b) : BlockSum i (f.sub g) (a - b) := by
  have h : blockRestrict i (f.sub g) = fun j => blockRestrict i f j - blockRestrict i g j := by
    funext j
    by_cases hj : j.1 = i <;> simp [blockRestrict,Vec.sub,hj,AddCommGroup.sub_self]
  unfold BlockSum
  rw [h]
  exact sum_sub hf hg

omit [DecidableEq (Sigma X)] [DecidableEq R] in
theorem block_scale {i : I} {f : Vec R (Sigma X)} {a : R}
    (r : R) (hf : BlockSum i f a) : BlockSum i (f.scale r) (r * a) := by
  have h : blockRestrict i (f.scale r) = fun j => r * blockRestrict i f j := by
    funext j
    by_cases hj : j.1 = i <;> simp [blockRestrict,Vec.scale,hj,Semiring.mul_zero]
  unfold BlockSum
  rw [h]
  exact sum_scale r hf

omit [DecidableEq R] in
theorem block_unit (i : I) (j : Sigma X) :
    BlockSum i (Vec.unit j) (if j.1 = i then (1 : R) else 0) := by
  refine ⟨[j],by simp,fun k hk => ?_,by simp [val,blockRestrict,Vec.unit,Semiring.add_zero]⟩
  by_cases h : k = j
  · simp [h]
  · exact False.elim (hk (by simp [blockRestrict,Vec.unit,h]))

omit [DecidableEq (Sigma X)] in
theorem kernel_zero (L : ProperIdeal R) : Kernel (X := X) L (Vec.zero : Vec R (Sigma X)) := by
  intro i z hz
  rw [sum_unique hz (block_zero i)]
  exact L.zero_mem

theorem kernel_sub (L : ProperIdeal R) {f g : Vec R (Sigma X)}
    (hf : Kernel L f) (hg : Kernel L g) : Kernel L (f.sub g) := by
  intro i z hz
  obtain ⟨a,ha⟩ := block_exists i f
  obtain ⟨b,hb⟩ := block_exists i g
  rw [sum_unique hz (block_sub ha hb)]
  exact L.sub_mem (hf i a ha) (hg i b hb)

theorem kernel_scale (L : ProperIdeal R) (a : R) {f : Vec R (Sigma X)}
    (hf : Kernel L f) : Kernel L (f.scale a) := by
  intro i z hz
  obtain ⟨r,hr⟩ := block_exists i f
  rw [sum_unique hz (block_scale a hr)]
  exact L.mul_mem a (hf i r hr)

theorem unit_diff_mem (L : ProperIdeal R) (i : I) (x y : X i) :
    Kernel L ((Vec.unit (⟨i,x⟩ : Sigma X)).sub (Vec.unit ⟨i,y⟩)) := by
  intro j z hz
  rw [sum_unique hz (block_sub (block_unit j (⟨i,x⟩ : Sigma X))
    (block_unit j (⟨i,y⟩ : Sigma X))), AddCommGroup.sub_self]
  exact L.zero_mem

theorem mul_unit_mem (L : ProperIdeal R) (a : R) (ha : L.mem a) (i : I) (x : X i) :
    Kernel L ((Vec.unit (⟨i,x⟩ : Sigma X)).scale a) := by
  intro j z hz
  rw [sum_unique hz (block_scale a (block_unit j (⟨i,x⟩ : Sigma X)))]
  by_cases h : i = j
  · simpa only [ite_eq_left h,Semiring.mul_one] using ha
  · rw [ite_eq_right h,Semiring.mul_zero]
    exact L.zero_mem

end Blocks

structure LinearMap (R : Type u) [CommRing R] [DecidableEq R] (A : Type v) (B : Type w) where
  map : Vec R A → Vec R B
  zero : map Vec.zero = Vec.zero
  add : ∀ f g, map (f.add g) = (map f).add (map g)
  scale : ∀ a f, map (f.scale a) = (map f).scale a

/-- The support of the image of a vector is contained in the union of the
supports of the images of basis vectors at its nonzero coordinates. This
extracts a single contributing basis coordinate without choosing witnesses
for any infinite family. -/
theorem LinearMap.support_witness {A : Type v} {B : Type w} [DecidableEq A]
    [DecidableEq R] (t : LinearMap R A B) (j : B) (f : Vec R A)
    (h : (t.map f).coeff j ≠ 0) :
    ∃ k, f.coeff k ≠ 0 ∧ (t.map (Vec.unit k)).coeff j ≠ 0 := by
  obtain ⟨l, hl⟩ := f.finite
  induction l generalizing f with
  | nil =>
    have hf : f = Vec.zero := by
      ext k
      change f.coeff k = 0
      by_cases hz : f.coeff k = 0
      · exact hz
      · exact False.elim (List.not_mem_nil (hl k hz))
    exact False.elim (h (by rw [hf,t.zero]; rfl))
  | cons k l ih =>
    let d := f.restrict (fun i => i ≠ k)
    have hd : Covers d.coeff l := by
      intro i hi
      change (if i ≠ k then f.coeff i else 0) ≠ 0 at hi
      by_cases he : i = k
      · exact False.elim (hi (ite_eq_right (fun hn => hn he)))
      · rw [ite_eq_left he] at hi
        exact (List.mem_cons.mp (hl i hi)).elim (fun he' => False.elim (he he')) id
    have heq : (t.map f).coeff j =
        f.coeff k * (t.map (Vec.unit k)).coeff j + (t.map d).coeff j := by
      have H := congrArg t.map (Vec.head_decompose f k)
      rw [t.add,t.scale] at H
      exact congrArg (fun v : Vec R B => v.coeff j) H
    by_cases he : f.coeff k * (t.map (Vec.unit k)).coeff j = 0
    · have hn : (t.map d).coeff j ≠ 0 := by
        rwa [heq,he,AddCommMonoid.zero_add] at h
      obtain ⟨i,h₁,h₂⟩ := ih d hn hd
      refine ⟨i,fun hz => h₁ ?_,h₂⟩
      change (if i ≠ k then f.coeff i else 0) = 0
      by_cases hi : i = k
      · rw [ite_eq_right (fun hn => hn hi)]
      · rw [ite_eq_left hi,hz]
    · exact ⟨k,fun hz => he (by rw [hz,Semiring.zero_mul]),
        fun hz => he (by rw [hz,Semiring.mul_zero])⟩

theorem LinearMap.finite_union_basis {A : Type v} {B : Type w} [DecidableEq A] [DecidableEq R]
    (t : LinearMap R A B) (l : List A) :
    ∃ L : List B, ∀ j, j ∈ l → Covers (t.map (Vec.unit j)).coeff L := by
  induction l with
  | nil => exact ⟨[],fun _ hj => False.elim (List.not_mem_nil hj)⟩
  | cons j l ih =>
    obtain ⟨r, hr⟩ := (t.map (Vec.unit j)).finite
    obtain ⟨s, hs⟩ := ih
    refine ⟨r ++ s, fun k hk b hb => ?_⟩
    rcases List.mem_cons.mp hk with he | he
    · subst k
      exact List.mem_append_left _ (hr b hb)
    · exact List.mem_append_right _ (hs k he b hb)

section Retraction
variable {I : Type v} {X : I → Type w} [DecidableEq I] [DecidableEq (Sigma X)]
  [DecidableEq R] {J : Type x}

/-- Maps between the actual congruence kernel and a free module.
No projectivity assumption and no choice of representatives are used.
The right-inverse law is provided separately, to allow retraction modulo aG. -/
structure SplitMaps (L : ProperIdeal R) (J : Type x) where
  s : KernelVec (X := X) L → Vec R J
  s_sub : ∀ f g : KernelVec (X := X) L,
    s ⟨f.val.sub g.val,kernel_sub L f.property g.property⟩ = (s f).sub (s g)
  s_scale : ∀ r (f : KernelVec (X := X) L),
    s ⟨f.val.scale r,kernel_scale L r f.property⟩ = (s f).scale r
  t : LinearMap R J (Sigma X)
  t_kernel : ∀ v, Kernel L (t.map v)

variable {L : ProperIdeal R} (M : SplitMaps (X := X) L J)
variable (a : R) (a_in : L.mem a)

def tagged (i : I) (z : X i) : KernelVec (X := X) L :=
  ⟨(Vec.unit (⟨i,z⟩ : Sigma X)).scale a,mul_unit_mem L a a_in i z⟩

def BadAt (i : I) (z : X i) (j : J) : Prop :=
  ¬ Multiple a ((M.s (tagged a a_in i z)).coeff j)

def CommonBad (i : I) (j : J) : Prop := ∃ z : X i, BadAt M a a_in i z j

variable [DecidableEq J]

omit [DecidableEq J] in
/-- The proof compares differences after applying the given linear map.
This is the exact independence of the auxiliary point in the paper. -/
theorem bad_independent (i : I) (x y : X i) (j : J) :
    BadAt M a a_in i x j ↔ BadAt M a a_in i y j := by
  let d : KernelVec (X := X) L :=
    ⟨(Vec.unit (⟨i,x⟩ : Sigma X)).sub (Vec.unit ⟨i,y⟩),unit_diff_mem L i x y⟩
  have he : (M.s (tagged a a_in i x)).sub (M.s (tagged a a_in i y)) = (M.s d).scale a := by
    rw [← M.s_sub,← M.s_scale]
    congr 1
    apply Subtype.ext
    exact (Vec.scale_sub a (Vec.unit (⟨i,x⟩ : Sigma X)) (Vec.unit (⟨i,y⟩ : Sigma X))).symm
  have hm : Multiple a ((M.s (tagged a a_in i x)).coeff j -
      (M.s (tagged a a_in i y)).coeff j) :=
    ⟨(M.s d).coeff j,congrArg (fun f : Vec R J => f.coeff j) he⟩
  exact not_congr (multiple_iff_of_sub_multiple hm)

omit [DecidableEq J] in
theorem common_bad_iff (i : I) (x : X i) (j : J) :
    CommonBad M a a_in i j ↔ BadAt M a a_in i x j := by
  constructor
  · rintro ⟨y,hy⟩
    exact (bad_independent M a a_in i y x j).mp hy
  · exact fun hx => ⟨x,hx⟩

def Selected (i : I) (z : X i) : Prop :=
  ∃ j, CommonBad M a a_in i j ∧ (M.t.map (Vec.unit j)).coeff ⟨i,z⟩ ≠ 0

private def blockProject (i : I) (l : List (Sigma X)) : List (X i) :=
  l.filterMap (fun z => if h : z.1 = i then some (h ▸ z.2) else none)

omit [DecidableEq (Sigma X)] [DecidableEq R] [DecidableEq J] in
private theorem mem_blockProject {i : I} {l : List (Sigma X)} {z : X i}
    (hz : (⟨i,z⟩ : Sigma X) ∈ l) : z ∈ blockProject i l := by
  apply List.mem_filterMap.mpr
  exact ⟨⟨i,z⟩,hz,by simp⟩

theorem selected_finite (i : I) (nonempty : Nonempty (X i)) :
    ∃ l : List (X i), ∀ z, Selected M a a_in i z → z ∈ l := by
  obtain ⟨x⟩ := nonempty
  obtain ⟨l,hl⟩ := (M.s (tagged a a_in i x)).finite
  obtain ⟨l',hl'⟩ := M.t.finite_union_basis l
  refine ⟨blockProject i l',fun z hz => ?_⟩
  obtain ⟨j, hj, hnz⟩ := hz
  have h₀ : (M.s (tagged a a_in i x)).coeff j ≠ 0 := by
    intro he
    have hb := (common_bad_iff M a a_in i x j).mp hj
    exact hb ⟨0,by rw [he,Semiring.mul_zero]⟩
  exact mem_blockProject (hl' j (hl j h₀) ⟨i,z⟩ hnz)

variable [DecidablePred (Multiple a)]

private theorem tail_has_division (f : Vec R J) :
    let u := f.restrict (fun j => ¬ Multiple a (f.coeff j))
    ∃ v : Vec R J, (f.sub u) = v.scale a := by
  dsimp only
  have hd : ∀ j, Multiple a ((f.sub (f.restrict (fun j => ¬ Multiple a (f.coeff j)))).coeff j) := by
    intro j
    change ∃ r, f.coeff j - (if ¬ Multiple a (f.coeff j) then f.coeff j else 0) = a * r
    by_cases h : Multiple a (f.coeff j)
    · rw [ite_eq_right (show ¬ ¬ Multiple a (f.coeff j) from fun h' => h' h),sub_zero]
      exact h
    · refine ⟨0,by rw [ite_eq_left h,AddCommGroup.sub_self,Semiring.mul_zero]⟩
  obtain ⟨v,hv⟩ := Vec.finite_division a _ hd
  exact ⟨v,hv.symm⟩

/-- The nontrivial part of the retract construction. At all points outside
the permitted basis-support union a coefficient of the divided vector is
annihilated by a. At some point in the target block it is not; this is
forced by its block sum being 1 modulo the proper ideal. -/
theorem selected_nonempty
    (annInIdeal : ∀ b, a * b = 0 → L.mem b)
    (modRet : ∀ f : KernelVec (X := X) L,
      ∃ w : KernelVec (X := X) L, (M.t.map (M.s f)).sub f.val = w.val.scale a)
    (i : I) (nonempty : Nonempty (X i)) :
    ∃ z : X i, Selected M a a_in i z := by
  obtain ⟨x⟩ := nonempty
  let e : Vec R (Sigma X) := Vec.unit ⟨i,x⟩
  let f := M.s (tagged a a_in i x)
  let u := f.restrict (fun j => ¬ Multiple a (f.coeff j))
  obtain ⟨v,hv⟩ := tail_has_division (a := a) f
  have hfd : f = u.add (v.scale a) :=
    (Vec.sub_eq_iff.mp hv).trans (Vec.add_comm _ _)
  have hsplit : M.t.map f = (M.t.map u).add ((M.t.map v).scale a) := by
    rw [hfd, M.t.add, M.t.scale]
  obtain ⟨w,hw⟩ := modRet (tagged a a_in i x)
  have hretract : M.t.map f = (w.val.scale a).add (e.scale a) := Vec.sub_eq_iff.mp hw
  let z := (w.val.add e).sub (M.t.map v)
  have htu : M.t.map u = z.scale a := by
    have hu : (M.t.map f).sub ((M.t.map v).scale a) = M.t.map u := by
      rw [hsplit,Vec.add_sub_cancel]
    rw [← hu,hretract,← Vec.scale_add,← Vec.scale_sub]
  obtain ⟨b,hb⟩ := block_exists i w.val
  obtain ⟨c,hc⟩ := block_exists i (M.t.map v)
  have he : BlockSum i e 1 := by simpa [e] using block_unit i (⟨i,x⟩ : Sigma X)
  have hz : BlockSum i z ((b + 1) - c) := block_sub (block_add hb he) hc
  have hp : ¬ L.mem ((b + 1) - c) := by
    intro h
    have hh := L.add_mem h (M.t_kernel v i c hc)
    rw [AddCommGroup.sub_add_cancel,Semiring.add_comm b 1] at hh
    have h' := L.sub_mem hh (w.property i b hb)
    rw [AddCommGroup.add_sub_cancel] at h'
    exact L.not_one h'
  obtain ⟨l,_,_,hl⟩ := hz
  obtain ⟨p,_,hna⟩ := nonannihilated_coefficient L a annInIdeal (blockRestrict i z) l
    (fun h => hp (hl ▸ h))
  obtain ⟨j,y⟩ := p
  by_cases hij : j = i
  · subst j
    have hs : a * z.coeff ⟨i,y⟩ ≠ 0 := by simpa [blockRestrict] using hna
    have hu : (M.t.map u).coeff ⟨i,y⟩ ≠ 0 := by rw [htu]; exact hs
    obtain ⟨j,huj,himage⟩ := M.t.support_witness ⟨i,y⟩ u hu
    refine ⟨y,j,⟨x,?_⟩,himage⟩
    intro hgood
    change (if ¬ Multiple a (f.coeff j) then f.coeff j else 0) ≠ 0 at huj
    exact huj (ite_eq_right (fun h' => h' hgood))
  · exact False.elim (hna (by simp only [blockRestrict,ite_eq_right hij,Semiring.mul_zero]))

include a_in in
/-- A single explicitly defined multiple-choice relation. All support-list
and decomposition witnesses remain in their respective individual proofs. -/
theorem mod_retract_multiple_choice
    (annInIdeal : ∀ b, a * b = 0 → L.mem b)
    (modRet : ∀ f : KernelVec (X := X) L,
      ∃ w : KernelVec (X := X) L, (M.t.map (M.s f)).sub f.val = w.val.scale a)
    (H : ∀ i : I, Nonempty (X i)) :
    ∃ C : ∀ i, X i → Prop, ∀ i,
      (∃ l : List (X i), ∀ z, C i z → z ∈ l) ∧ ∃ z, C i z := by
  exact ⟨Selected M a a_in,fun i =>
    ⟨selected_finite M a a_in i (H i),selected_nonempty M a a_in annInIdeal modRet i (H i)⟩⟩

omit [DecidableEq J] [DecidablePred (Multiple a)] in
theorem exact_to_mod_retraction
    (exactRet : ∀ f : KernelVec (X := X) L, M.t.map (M.s f) = f.val) :
    ∀ f : KernelVec (X := X) L,
      ∃ w : KernelVec (X := X) L, (M.t.map (M.s f)).sub f.val = w.val.scale a := by
  intro f
  refine ⟨⟨Vec.zero,kernel_zero L⟩,?_⟩
  rw [exactRet,Vec.sub_self]
  exact (Vec.scale_zero a).symm

end Retraction

section Instances
variable {I : Type v} {X : I → Type w} [DecidableEq I] [DecidableEq (Sigma X)]
  [DecidableEq R] {J : Type x} [DecidableEq J]
variable (a : R) [DecidablePred (Multiple a)]

/-- §5, regular nonunit. Valid also when t ∘ s is only the identity mod aG. -/
theorem regular_retract_multiple_choice
    (nonunit : ¬ Multiple a 1)
    (regular : ∀ b c, a * b = a * c → b = c)
    (M : SplitMaps (X := X) (principal a nonunit) J)
    (modRet : ∀ f : KernelVec (X := X) (principal a nonunit),
      ∃ w : KernelVec (X := X) (principal a nonunit),
        (M.t.map (M.s f)).sub f.val = w.val.scale a)
    (H : ∀ i : I, Nonempty (X i)) :
    ∃ C : ∀ i, X i → Prop, ∀ i,
      (∃ l : List (X i), ∀ z, C i z → z ∈ l) ∧ ∃ z, C i z := by
  refine mod_retract_multiple_choice M a (multiple_self a) (fun b hb => ?_) modRet H
  have hz : b = 0 := regular b 0 (hb.trans (Semiring.mul_zero a).symm)
  rw [hz]
  exact multiple_zero a

/-- §5, the nonregular-ring variant. The proper ideal is aR + Ann(a).
Unlike the regular case, division in H need not be unique; only the
chosen predicate is canonical, and all the divisions are finite. -/
theorem nonregular_retract_multiple_choice
    (nonregular : ¬ Multiple (a * a) a)
    (M : SplitMaps (X := X) (annIdeal a nonregular) J)
    (exactRet : ∀ f : KernelVec (X := X) (annIdeal a nonregular), M.t.map (M.s f) = f.val)
    (H : ∀ i : I, Nonempty (X i)) :
    ∃ C : ∀ i, X i → Prop, ∀ i,
      (∃ l : List (X i), ∀ z, C i z → z ∈ l) ∧ ∃ z, C i z :=
  mod_retract_multiple_choice M a (annSum_contains_multiple (multiple_self a))
    (fun _ => annSum_contains_annihilator) (exact_to_mod_retraction M a exactRet) H

end Instances

end AbelianRingRetract

#print axioms AbelianRingRetract.Vec.finite_division
#print axioms AbelianRingRetract.bad_independent
#print axioms AbelianRingRetract.annSum_not_one
#print axioms AbelianRingRetract.regular_retract_multiple_choice
#print axioms AbelianRingRetract.nonregular_retract_multiple_choice
