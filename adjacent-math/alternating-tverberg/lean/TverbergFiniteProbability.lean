import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Independent finite-coordinate probability with real atom masses. -/
namespace AlternatingTverberg

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] {n : ℕ}

/-- Mass of a tuple under independent coordinates with the common atom masses `p`. -/
noncomputable def productWeight (p : α → ℝ) (x : Fin n → α) : ℝ := ∏ i, p (x i)

noncomputable def atomExpect (p : α → ℝ) (f : α → ℝ) : ℝ := ∑ t, p t * f t

noncomputable def productExpect (p : α → ℝ) (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ x, productWeight p x * f x

noncomputable def eventIndicator (Q : Prop) : ℝ := by
  classical
  exact if Q then 1 else 0

noncomputable def atomProb (p : α → ℝ) (P : α → Prop) : ℝ :=
  atomExpect p fun t => eventIndicator (P t)

noncomputable def productProb (p : α → ℝ) (Q : (Fin n → α) → Prop) : ℝ :=
  productExpect p fun x => eventIndicator (Q x)

omit [Fintype α] in
theorem productWeight_nonneg (p : α → ℝ) (hp : ∀ t, 0 ≤ p t) (x : Fin n → α) :
    0 ≤ productWeight p x :=
  Finset.prod_nonneg (fun i _ => hp (x i))

theorem productWeight_sum (p : α → ℝ) (hp : ∑ t, p t = 1) :
    (∑ x : Fin n → α, productWeight p x) = 1 := by
  unfold productWeight
  rw [← Fintype.prod_sum (fun _ : Fin n => p)]
  simp [hp]

theorem atomExpect_const (p : α → ℝ) (hp : ∑ t, p t = 1) (c : ℝ) :
    atomExpect p (fun _ => c) = c := by
  unfold atomExpect
  rw [← Finset.sum_mul, hp, one_mul]

theorem productExpect_const (p : α → ℝ) (hp : ∑ t, p t = 1) (c : ℝ) :
    productExpect (n:=n) p (fun _ => c) = c := by
  unfold productExpect
  rw [← Finset.sum_mul, productWeight_sum p hp, one_mul]

theorem productExpect_zero (p : α → ℝ) : productExpect (n:=n) p (fun _ => 0) = 0 := by
  simp [productExpect]

theorem atomExpect_mul_right (p : α → ℝ) (f : α → ℝ) (c : ℝ) :
    atomExpect p (fun t => f t * c) = atomExpect p f * c := by
  simp only [atomExpect, Finset.sum_mul, mul_assoc]

theorem productExpect_mul_left (p : α → ℝ) (f : (Fin n → α) → ℝ) (c : ℝ) :
    productExpect p (fun x => c * f x) = c * productExpect p f := by
  simp only [productExpect, Finset.mul_sum, mul_left_comm]

theorem productExpect_add (p : α → ℝ) (f g : (Fin n → α) → ℝ) :
    productExpect p (fun x => f x + g x) = productExpect p f + productExpect p g := by
  simp only [productExpect, mul_add, Finset.sum_add_distrib]

theorem productExpect_finset_sum {ι : Type*} (p : α → ℝ) (s : Finset ι)
    (f : ι → (Fin n → α) → ℝ) :
    productExpect p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, productExpect p (f i) := by
  unfold productExpect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

omit [Fintype α] in
/-- The mass of a slice is its coordinate mass times its independent complement. -/
theorem productWeight_insertNth (p : α → ℝ) (i : Fin (n + 1)) (t : α) (y : Fin n → α) :
    productWeight p (i.insertNth t y) = p t * productWeight p y := by
  unfold productWeight
  rw [Fin.prod_univ_succAbove _ i]
  simp

theorem productExpect_slice (p : α → ℝ) (i : Fin (n + 1))
    (f : (Fin (n + 1) → α) → ℝ) :
    productExpect p f = atomExpect p (fun t => productExpect p (fun y => f (i.insertNth t y))) := by
  unfold productExpect atomExpect
  rw [← (Fin.insertNthEquiv (fun _ => α) i).sum_comp (fun x => productWeight p x * f x),
    Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply, productWeight_insertNth, Finset.mul_sum, mul_assoc]

theorem productProb_slice (p : α → ℝ) (i : Fin (n + 1))
    (P : (Fin (n + 1) → α) → Prop) :
    productProb p P = atomExpect p (fun t => productProb p (fun y => P (i.insertNth t y))) :=
  productExpect_slice p i _

set_option maxHeartbeats 800000 in
theorem productProb_slice_mul (p : α → ℝ) (i : Fin (n + 1))
    (P : α → Prop) (Q : (Fin n → α) → Prop) :
    productProb p (fun x => P (x i) ∧ Q (i.removeNth x)) = atomProb p P * productProb p Q := by
  classical
  rw [productProb_slice p i, atomProb, ← atomExpect_mul_right]
  simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  apply congrArg (atomExpect p)
  funext t
  by_cases h : P t
  · simp [h, eventIndicator]
  · simp [h, eventIndicator, productProb, productExpect_zero]

theorem productExpect_coord (p : α → ℝ) (hp : ∑ t, p t = 1) (i : Fin n) (f : α → ℝ) :
    productExpect p (fun x => f (x i)) = atomExpect p f := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [productExpect_slice p i]
    simp only [Fin.insertNth_apply_same, productExpect_const p hp]

theorem productExpect_two_coords (p : α → ℝ) (hp : ∑ t, p t = 1) (i j : Fin n)
    (h : i ≠ j) (f g : α → ℝ) :
    productExpect p (fun x => f (x i) * g (x j)) = atomExpect p f * atomExpect p g := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq h.symm
    rw [productExpect_slice p i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      productExpect_mul_left, productExpect_coord p hp, atomExpect_mul_right]

theorem productExpect_sum_sq_of_centered (p : α → ℝ) (hp : ∑ t, p t = 1)
    (f : Fin n → α → ℝ) (center : ∀ i, atomExpect p (f i) = 0) :
    productExpect p (fun x => (∑ i, f i (x i)) ^ 2) =
      ∑ i, atomExpect p (fun t => (f i t)^2) := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum, productExpect_finset_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact productExpect_coord p hp i (fun t => f i t * f i t)
  · intro j _ hij
    rw [productExpect_two_coords p hp i j hij.symm, center i, zero_mul]

theorem eventIndicator_nonneg (Q : Prop) : 0 ≤ eventIndicator Q := by
  classical
  by_cases h : Q <;> simp [eventIndicator,h]

theorem productExpect_mono (p : α → ℝ) (hp : ∀ t, 0 ≤ p t)
    {f g : (Fin n → α) → ℝ} (h : ∀ x, f x ≤ g x) :
    productExpect p f ≤ productExpect p g :=
  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (productWeight_nonneg p hp x))

theorem productProb_nonneg (p : α → ℝ) (hp : ∀ t, 0 ≤ p t) (Q : (Fin n → α) → Prop) :
    0 ≤ productProb p Q := by
  unfold productProb productExpect
  exact Finset.sum_nonneg (fun x _ =>
    mul_nonneg (productWeight_nonneg p hp x) (eventIndicator_nonneg (Q x)))

theorem productProb_mono (p : α → ℝ) (hp : ∀ t, 0 ≤ p t)
    {P Q : (Fin n → α) → Prop} (h : ∀ x, P x → Q x) :
    productProb p P ≤ productProb p Q := by
  classical
  apply productExpect_mono p hp
  intro x
  by_cases hx : P x
  · simp [eventIndicator,hx,h x hx]
  · simpa [eventIndicator,hx] using eventIndicator_nonneg (Q x)

theorem productProb_compl (p : α → ℝ) (hp : ∑ t, p t = 1) (Q : (Fin n → α) → Prop) :
    productProb p (fun x => ¬ Q x) = 1 - productProb p Q := by
  classical
  have hid (x : Fin n → α) :
      eventIndicator (¬ Q x) + eventIndicator (Q x) = 1 := by
    by_cases h : Q x <;> simp [eventIndicator,h]
  have he := productExpect_add p (fun x => eventIndicator (¬Q x)) (fun x => eventIndicator (Q x))
  simp only [hid, productExpect_const p hp] at he
  change (1 : ℝ) = productProb p (fun x => ¬ Q x) + productProb p Q at he
  linarith

theorem productProb_union_le {ι : Type*} [Fintype ι] (p : α → ℝ) (hp : ∀ t, 0 ≤ p t)
    (Q : ι → (Fin n → α) → Prop) :
    productProb p (fun x => ∃ i, Q i x) ≤ ∑ i, productProb p (Q i) := by
  classical
  change productExpect p (fun x => eventIndicator (∃ i, Q i x)) ≤
    ∑ i, productExpect p (fun x => eventIndicator (Q i x))
  rw [← productExpect_finset_sum]
  apply productExpect_mono p hp
  intro x
  by_cases h : ∃ i, Q i x
  · obtain ⟨i, hi⟩ := h
    calc
      eventIndicator (∃ j, Q j x) = eventIndicator (Q i x) := by
        simp [eventIndicator,hi,show ∃ j, Q j x from ⟨i, hi⟩]
      _ ≤ ∑ j, eventIndicator (Q j x) :=
        Finset.single_le_sum (fun j _ => eventIndicator_nonneg (Q j x)) (Finset.mem_univ i)
  · simp only [eventIndicator, ite_eq_right h]
    exact Finset.sum_nonneg (fun j _ => eventIndicator_nonneg (Q j x))

theorem productProb_disjoint_sum {ι : Type*} [Fintype ι] (p : α → ℝ)
    (Q : ι → (Fin n → α) → Prop) (disj : ∀ x i j, i ≠ j → Q i x → ¬ Q j x) :
    productProb p (fun x => ∃ i, Q i x) = ∑ i, productProb p (Q i) := by
  classical
  change productExpect p (fun x => eventIndicator (∃ i, Q i x)) =
    ∑ i, productExpect p (fun x => eventIndicator (Q i x))
  rw [← productExpect_finset_sum]
  congr 1
  funext x
  by_cases h : ∃ i, Q i x
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [eventIndicator,hi,show ∃ j, Q j x from ⟨i,hi⟩]
    · intro j _ hj
      simp [eventIndicator,disj x i j hj.symm hi]
  · have hh : ∀ i, ¬ Q i x := fun i hi => h ⟨i,hi⟩
    simp [eventIndicator,hh]

theorem productProb_abs_ge_le (p : α → ℝ) (hp : ∀ t, 0 ≤ p t)
    (f : (Fin n → α) → ℝ) (a : ℝ) (ha : 0 < a) :
    productProb p (fun x => a ≤ |f x|) ≤ productExpect p (fun x => f x ^ 2) / a^2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos ha)).2
  rw [mul_comm, productProb, ← productExpect_mul_left]
  apply productExpect_mono p hp
  intro x
  by_cases h : a ≤ |f x|
  · simp only [eventIndicator, ite_eq_left h, mul_one]
    have hh : a^2 ≤ |f x|^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ha.le (abs_nonneg (f x)))]
    simpa only [sq_abs] using hh
  · simp [eventIndicator,h,sq_nonneg]

theorem atomExpect_map (p : α → ℝ) (e : α ≃ α) (pres : ∀ t, p (e t) = p t) (f : α → ℝ) :
    atomExpect p (fun t => f (e t)) = atomExpect p f := by
  exact Fintype.sum_equiv e _ _ (fun t => congrArg (· * f (e t)) (pres t).symm)

omit [Fintype α] in
theorem productWeight_map (p : α → ℝ) (e : α ≃ α) (pres : ∀ t, p (e t) = p t)
    (x : Fin n → α) : productWeight p (fun i => e (x i)) = productWeight p x := by
  exact Finset.prod_congr rfl (fun i _ => pres (x i))

theorem productExpect_map (p : α → ℝ) (e : α ≃ α) (pres : ∀ t, p (e t) = p t)
    (f : (Fin n → α) → ℝ) :
    productExpect p (fun x => f (fun i => e (x i))) = productExpect p f := by
  let E : (Fin n → α) ≃ (Fin n → α) := Equiv.piCongrRight (fun _ => e)
  exact Fintype.sum_equiv E _ _ (fun x =>
    congrArg (· * f (E x)) (productWeight_map p e pres x).symm)

theorem productProb_map (p : α → ℝ) (e : α ≃ α) (pres : ∀ t, p (e t) = p t)
    (Q : (Fin n → α) → Prop) :
    productProb p (fun x => Q (fun i => e (x i))) = productProb p Q := by
  unfold productProb
  exact productExpect_map p e pres (fun x => eventIndicator (Q x))

/-- On a symmetric event, any predicate hit by at least one member of each
flipped pair holds on at least half the event's mass. -/
theorem productProb_half_of_symmetry (p : α → ℝ) (hp : ∀ t, 0 ≤ p t)
    (e : α ≃ α) (pres : ∀ t, p (e t) = p t) (Q R : (Fin n → α) → Prop)
    (sym : ∀ x, Q (fun i => e (x i)) ↔ Q x)
    (hit : ∀ x, Q x → R x ∨ R (fun i => e (x i))) :
    productProb p Q ≤ 2 * productProb p (fun x => Q x ∧ R x) := by
  classical
  let S : (Fin n → α) → Prop := fun x => Q x ∧ R x
  have indicator_true {T : Prop} (hT : T) : eventIndicator T = 1 := by
    simp [eventIndicator,hT]
  have hpt (x : Fin n → α) :
      eventIndicator (Q x) ≤ eventIndicator (S x) + eventIndicator (S (fun i => e (x i))) := by
    by_cases h : Q x
    · rw [indicator_true h]
      have h' := (sym x).mpr h
      rcases hit x h with hr | hr
      · rw [indicator_true (show S x from ⟨h,hr⟩)]
        exact le_add_of_nonneg_right (eventIndicator_nonneg _)
      · rw [indicator_true (show S (fun i => e (x i)) from ⟨h',hr⟩)]
        exact le_add_of_nonneg_left (eventIndicator_nonneg _)
    · have h0 : eventIndicator (Q x) = 0 := by simp [eventIndicator,h]
      rw [h0]
      exact add_nonneg (eventIndicator_nonneg _) (eventIndicator_nonneg _)
  have he := productExpect_mono p hp hpt
  rw [productExpect_add] at he
  change productProb p Q ≤ productProb p S + productProb p (fun x => S (fun i => e (x i))) at he
  rw [productProb_map p e pres] at he
  simpa only [two_mul] using he

theorem atomExpect_mono (p : α → ℝ) (hp : ∀ t, 0 ≤ p t) {f g : α → ℝ}
    (h : ∀ t, f t ≤ g t) : atomExpect p f ≤ atomExpect p g :=
  Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (h t) (hp t))

theorem atomExpect_eq_zero_of_symmetry (p : α → ℝ) (e : α ≃ α)
    (pres : ∀ t, p (e t) = p t) (f : α → ℝ) (odd : ∀ t, f (e t) = -f t) :
    atomExpect p f = 0 := by
  have he := atomExpect_map p e pres f
  simp only [odd, atomExpect, mul_neg, Finset.sum_neg_distrib] at he
  change -atomExpect p f = atomExpect p f at he
  linarith

theorem productProb_coord (p : α → ℝ) (hp : ∑ t, p t = 1) (i : Fin n) (P : α → Prop) :
    productProb p (fun x => P (x i)) = atomProb p P := by
  unfold productProb atomProb
  exact productExpect_coord p hp i (fun t => eventIndicator (P t))

theorem productProb_slice_lower (p : α → ℝ) (hp : ∀ t, 0 ≤ p t)
    (i : Fin (n + 1)) (P : α → Prop) (Q : (Fin (n + 1) → α) → Prop) (c : ℝ)
    (lower : ∀ t, P t → c ≤ productProb p (fun y => Q (i.insertNth t y))) :
    c * atomProb p P ≤ productProb p Q := by
  classical
  rw [productProb_slice p i, mul_comm c, atomProb, ← atomExpect_mul_right]
  apply atomExpect_mono p hp
  intro t
  by_cases h : P t
  · simpa [eventIndicator,h] using lower t h
  · simp only [eventIndicator,ite_eq_right h,zero_mul]
    exact productProb_nonneg p hp _

#print axioms productProb_abs_ge_le
#print axioms productProb_half_of_symmetry

#print axioms productProb_slice_lower
#print axioms productExpect_slice
#print axioms productProb_slice_mul
#print axioms productExpect_sum_sq_of_centered

end AlternatingTverberg
