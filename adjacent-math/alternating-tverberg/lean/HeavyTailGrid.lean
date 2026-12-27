import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace AlternatingTverberg

open scoped BigOperators
noncomputable section

def invTail (t : ℝ) : ℝ := 1/(1+t)

def chain (t : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => [(t,invTail t)]
  | u::us => (t,invTail t-invTail u)::chain u us

theorem invTail_pos {t : ℝ} (ht : 0≤t) : 0<invTail t := by unfold invTail; positivity

theorem invTail_antitone {t u : ℝ} (ht : 0≤t) (htu : t≤u) : invTail u≤invTail t := by
  unfold invTail
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)

theorem chain_total (t : ℝ) (ts : List ℝ) :
    ((chain t ts).map Prod.snd).sum = invTail t := by
  induction ts generalizing t with
  | nil => simp [chain]
  | cons u us ih => simp only [chain,List.map_cons,List.sum_cons,ih]; ring

theorem chain_pos {t : ℝ} {ts : List ℝ} (ht : 0≤t)
    (hs : (t::ts).Pairwise (·≤·)) :
    ∀ e ∈ chain t ts, t≤e.1 ∧ 0≤e.2 := by
  induction ts generalizing t with
  | nil => intro e he; simp [chain] at he; subst e; exact ⟨le_rfl,(invTail_pos ht).le⟩
  | cons u us ih =>
    have hu := (List.pairwise_cons.mp hs).1 u List.mem_cons_self
    intro e he
    rcases List.mem_cons.mp he with rfl | hm
    · exact ⟨le_rfl,sub_nonneg.mpr (invTail_antitone ht hu)⟩
    · obtain ⟨h₁,h₂⟩ := ih (ht.trans hu) (List.pairwise_cons.mp hs).2 e hm
      exact ⟨hu.trans h₁,h₂⟩

theorem chain_tail_total {t T : ℝ} {ts : List ℝ} (ht : 0≤t)
    (hs : (t::ts).Pairwise (·≤·)) (hT : T≤t) :
    ((chain t ts).map (fun e => if T≤e.1 then e.2 else 0)).sum = invTail t := by
  rw [← chain_total t ts]
  congr 1
  apply List.map_congr_left
  intro e hm
  rw [ite_eq_left (hT.trans (chain_pos ht hs e hm).1)]

theorem chain_tail {t T : ℝ} {ts : List ℝ} (ht : 0≤t)
    (hs : (t::ts).Pairwise (·≤·)) (hT : T∈t::ts) :
    ((chain t ts).map (fun e => if T≤e.1 then e.2 else 0)).sum = invTail T := by
  induction ts generalizing t with
  | nil =>
    simp only [List.mem_singleton] at hT
    subst T
    exact chain_tail_total ht hs le_rfl
  | cons u us ih =>
    rcases List.mem_cons.mp hT with rfl | hT'
    · exact chain_tail_total ht hs le_rfl
    · have htT := (List.pairwise_cons.mp hs).1 T hT'
      rcases lt_or_eq_of_le htT with hlt | rfl
      · have htu := (List.pairwise_cons.mp hs).1 u List.mem_cons_self
        have H := ih (ht.trans htu) (List.pairwise_cons.mp hs).2 hT'
        simp only [chain,List.map_cons,List.sum_cons,ite_eq_right (not_le_of_gt hlt),zero_add]
        exact H
      · exact chain_tail_total ht hs le_rfl

theorem chain_moment_at_start {t : ℝ} {ts : List ℝ} (ht : 0≤t)
    (hs : (t::ts).Pairwise (·≤·)) :
    ((chain t ts).map (fun e => if e.1<t then e.2*e.1^2 else 0)).sum = 0 := by
  have he : (chain t ts).map (fun e => if e.1<t then e.2*e.1^2 else 0) =
      (chain t ts).map (fun _ => 0) := by
    apply List.map_congr_left
    intro e hm
    simp only [ite_eq_right (not_lt_of_ge (chain_pos ht hs e hm).1)]
  rw [he]
  simp

theorem interval_moment {t u : ℝ} (ht : 0≤t) (htu : t≤u) :
    (invTail t-invTail u)*t^2 ≤ u-t := by
  have h₁ : 0<1+t := by linarith
  have h₂ : 0<1+u := by linarith
  have he : invTail t-invTail u = (u-t)/((1+t)*(1+u)) := by
    unfold invTail
    field_simp; ring
  rw [he,div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos h₁ h₂)).mpr
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr htu)
  nlinarith [mul_nonneg ht (sub_nonneg.mpr htu)]

theorem chain_truncated_moment {t T : ℝ} {ts : List ℝ} (ht : 0≤t)
    (hs : (t::ts).Pairwise (·≤·)) (hT : T∈t::ts) :
    ((chain t ts).map (fun e => if e.1<T then e.2*e.1^2 else 0)).sum ≤ T-t := by
  induction ts generalizing t with
  | nil =>
    simp only [List.mem_singleton] at hT
    subst T
    rw [chain_moment_at_start ht hs,sub_self]
  | cons u us ih =>
    by_cases he : t=T
    · subst T
      rw [chain_moment_at_start ht hs,sub_self]
    · have hm : T∈u::us := (List.mem_cons.mp hT).resolve_left (Ne.symm he)
      have htT := (List.pairwise_cons.mp hs).1 T hm
      have htu := (List.pairwise_cons.mp hs).1 u List.mem_cons_self
      have H := ih (ht.trans htu) (List.pairwise_cons.mp hs).2 hm
      simp only [chain,List.map_cons,List.sum_cons,ite_eq_left (lt_of_le_of_ne htT he)]
      linarith [interval_moment ht htu]

def thresholdGrid (S : Finset ℝ) : List ℝ :=
  ((S.filter (fun a => 0<a)).image (fun a => 4/a)).sort

theorem thresholdGrid_pos {S : Finset ℝ} {T : ℝ} (h : T∈thresholdGrid S) : 0<T := by
  rw [← List.mem_toFinset] at h
  simp only [thresholdGrid,Finset.sort_toFinset] at h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
  exact div_pos (by norm_num) (Finset.mem_filter.mp ha).2

theorem thresholdGrid_order (S : Finset ℝ) : (0::thresholdGrid S).Pairwise (·≤·) :=
  List.pairwise_cons.mpr ⟨fun _ h => (thresholdGrid_pos h).le,Finset.pairwise_sort _ _⟩

theorem mem_thresholdGrid {S : Finset ℝ} {a : ℝ} (ha : a∈S) (hp : 0<a) :
    4/a ∈ thresholdGrid S := by
  rw [← List.mem_toFinset]
  simp only [thresholdGrid,Finset.sort_toFinset]
  exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,hp⟩,rfl⟩

abbrev GridState (S : Finset ℝ) := Bool × Fin (chain 0 (thresholdGrid S)).length

def gridAtom (S : Finset ℝ) (i : Fin (chain 0 (thresholdGrid S)).length) : ℝ × ℝ :=
  (chain 0 (thresholdGrid S)).get i

def gridMass (S : Finset ℝ) (x : GridState S) : ℝ := (gridAtom S x.2).2/2

def gridValue (S : Finset ℝ) (x : GridState S) : ℝ :=
  if x.1 then (gridAtom S x.2).1 else -(gridAtom S x.2).1

def gridFlip (S : Finset ℝ) : GridState S ≃ GridState S where
  toFun x := (!x.1,x.2)
  invFun x := (!x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem gridFlip_mass (S : Finset ℝ) (x : GridState S) :
    gridMass S (gridFlip S x) = gridMass S x := rfl

theorem gridFlip_value (S : Finset ℝ) (x : GridState S) :
    gridValue S (gridFlip S x) = -gridValue S x := by
  rcases x with ⟨b,i⟩
  cases b <;> simp [gridFlip,gridValue]

theorem gridAtom_nonneg (S : Finset ℝ) (i : Fin (chain 0 (thresholdGrid S)).length) :
    0≤(gridAtom S i).1 ∧ 0≤(gridAtom S i).2 :=
  chain_pos le_rfl (thresholdGrid_order S) _ (List.get_mem ..)

theorem gridMass_nonneg (S : Finset ℝ) (x : GridState S) : 0≤gridMass S x :=
  div_nonneg (gridAtom_nonneg S x.2).2 (by norm_num)

theorem atom_sum_map (S : Finset ℝ) (f : ℝ × ℝ → ℝ) :
    (∑ i, f (gridAtom S i)) = ((chain 0 (thresholdGrid S)).map f).sum := by
  unfold gridAtom
  generalize chain 0 (thresholdGrid S) = l
  induction l with
  | nil => simp
  | cons a l ih => simp [Fin.sum_univ_succ]

theorem gridMass_total (S : Finset ℝ) : ∑ x, gridMass S x = 1 := by
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool,gridMass]
  simp_rw [show ∀ x : ℝ, x/2+x/2 = x from fun _ => by ring]
  rw [atom_sum_map,chain_total]
  norm_num [invTail]

def trunc (a x : ℝ) : ℝ := if |a*x|<4 then a*x else 0

theorem trunc_neg (a x : ℝ) : trunc a (-x) = -trunc a x := by
  unfold trunc
  rw [mul_neg,abs_neg]
  split <;> simp

theorem grid_centered (S : Finset ℝ) (a : ℝ) :
    (∑ x, gridMass S x*trunc a (gridValue S x)) = 0 := by
  rw [Fintype.sum_prod_type_right]
  simp [gridMass,gridValue,trunc_neg]

theorem grid_abs (S : Finset ℝ) (a : ℝ) (x : GridState S) :
    |a*gridValue S x| = |a| *(gridAtom S x.2).1 := by
  have hp := (gridAtom_nonneg S x.2).1
  rcases x with ⟨b,i⟩
  cases b <;> simp [gridValue,abs_mul,abs_of_nonneg hp]

theorem grid_tail (S : Finset ℝ) (a : ℝ) (ha : |a|∈S) :
    (∑ x, gridMass S x*(if 4≤|a*gridValue S x| then 1 else 0)) = |a|/(4+|a|) := by
  by_cases h : a=0
  · subst a; simp
  have hp : 0 < |a| := abs_pos.mpr h
  have hh (t : ℝ) : 4≤|a| *t ↔ 4/|a|≤t := by rw [div_le_iff₀ hp,mul_comm]
  simp_rw [grid_abs,hh]
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool,gridMass]
  simp_rw [← add_mul,show ∀ x : ℝ, x/2+x/2 = x from fun _ => by ring]
  have he (e : ℝ×ℝ) : e.2*(if 4/|a|≤e.1 then 1 else 0) = if 4/|a|≤e.1 then e.2 else 0 := by
    split <;> simp
  simp_rw [he]
  rw [atom_sum_map S (fun e => if 4/|a|≤e.1 then e.2 else 0),chain_tail le_rfl (thresholdGrid_order S)
    (List.mem_cons_of_mem _ (mem_thresholdGrid ha hp))]
  unfold invTail
  field_simp; ring

theorem grid_truncated_second (S : Finset ℝ) (a : ℝ) (ha : |a|∈S) :
    (∑ x, gridMass S x*(trunc a (gridValue S x))^2) ≤ 4*|a| := by
  by_cases h : a=0
  · subst a; simp [trunc]
  have hp : 0 < |a| := abs_pos.mpr h
  have hh (t : ℝ) : |a| *t<4 ↔ t<4/|a| := by rw [lt_div_iff₀ hp,mul_comm]
  have hterm (x : GridState S) :
      (trunc a (gridValue S x))^2 =
        if (gridAtom S x.2).1 < 4/|a| then |a|^2*(gridAtom S x.2).1^2 else 0 := by
    unfold trunc
    simp only [grid_abs,hh]
    split
    · rw [← sq_abs (a*gridValue S x),grid_abs,mul_pow]
    · simp
  simp_rw [hterm]
  rw [Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool,gridMass]
  simp_rw [← add_mul,show ∀ x : ℝ, x/2+x/2 = x from fun _ => by ring]
  have he (e : ℝ×ℝ) : e.2*(if e.1<4/|a| then |a|^2*e.1^2 else 0) =
      |a|^2*(if e.1<4/|a| then e.2*e.1^2 else 0) := by
    split <;> ring
  simp_rw [he]
  rw [← Finset.mul_sum,atom_sum_map S (fun e => if e.1<4/|a| then e.2*e.1^2 else 0)]
  have H := chain_truncated_moment le_rfl (thresholdGrid_order S)
    (List.mem_cons_of_mem _ (mem_thresholdGrid ha hp))
  have ht := mul_le_mul_of_nonneg_left H (sq_nonneg |a|)
  apply ht.trans_eq
  field_simp; ring

end

end AlternatingTverberg

#print axioms AlternatingTverberg.grid_truncated_second

