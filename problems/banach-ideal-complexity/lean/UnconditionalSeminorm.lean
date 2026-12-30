import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
set_option autoImplicit false
namespace BanachIdeal
open Set Finset
open scoped BigOperators
abbrev C00 := ℕ →₀ ℝ

def BMember {E : Type*} [NormedAddCommGroup E] (x : ℕ → E) (A : Set ℕ) : Prop :=
  ∃ M : ℝ, ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → ‖∑ i ∈ F, x i‖ ≤ M

noncomputable def ind (F : Finset ℕ) : C00 := ∑ i ∈ F, Finsupp.single i 1

theorem ind_apply (F : Finset ℕ) (i : ℕ) : ind F i = if i ∈ F then 1 else 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [ind]
  | insert j F hj ih =>
    rw [ind,Finset.sum_insert hj,Finsupp.add_apply]
    change (Finsupp.single j (1 : ℝ)) i + ind F i = _
    rw [ih,Finsupp.single_apply]
    by_cases hji : j = i
    · subst j
      simp [hj]
    · simp [hji,Ne.symm hji]

def SMember (p : Seminorm ℝ C00) (A : Set ℕ) : Prop :=
  ∃ M : ℝ, ∀ F : Finset ℕ, (F : Set ℕ) ⊆ A → p (ind F) ≤ M

def CoordinateMonotone (p : Seminorm ℝ C00) : Prop :=
  ∀ a b : C00, (∀ i, |a i| ≤ |b i|) → p a ≤ p b

abbrev Coeff := {c : ℕ → ℝ // ∀ i, |c i| ≤ 1}

noncomputable def coeffOne : Coeff := ⟨fun _ => 1,by simp⟩

instance : Nonempty Coeff := ⟨coeffOne⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def coeffSem (x : ℕ → E) (c : Coeff) : Seminorm ℝ C00 :=
  (normSeminorm ℝ E).comp (Finsupp.linearCombination ℝ (fun i => c.val i • x i))

theorem coeffSem_apply (x : ℕ → E) (c : Coeff) (a : C00) :
    coeffSem x c a = ‖∑ i ∈ a.support, (a i * c.val i) • x i‖ := by
  simp [coeffSem, Finsupp.linearCombination_apply,Finsupp.sum,smul_smul]

theorem coeffSem_sum_support (x : ℕ → E) (c : Coeff) (a : C00)
    (F : Finset ℕ) (hF : a.support ⊆ F) :
    coeffSem x c a = ‖∑ i ∈ F, (a i * c.val i) • x i‖ := by
  rw [coeffSem_apply]
  congr 1
  apply Finset.sum_subset hF
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem coeffSem_bdd (x : ℕ → E) : BddAbove (Set.range (coeffSem x)) := by
  apply Seminorm.bddAbove_range_iff.mpr
  intro a
  refine ⟨∑ i ∈ a.support, |a i| * ‖x i‖,?_⟩
  rintro _ ⟨c,rfl⟩
  change coeffSem x c a ≤ _
  rw [coeffSem_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_mul]
  have hc := c.property i
  nlinarith [abs_nonneg (a i),norm_nonneg (x i),
    mul_nonneg (mul_nonneg (abs_nonneg (a i)) (sub_nonneg.mpr hc)) (norm_nonneg (x i))]

noncomputable def uSem (x : ℕ → E) : Seminorm ℝ C00 :=
  ⨆ c : Coeff, coeffSem x c

theorem uSem_apply (x : ℕ → E) (a : C00) :
    uSem x a = ⨆ c : Coeff, coeffSem x c a := Seminorm.iSup_apply (coeffSem_bdd x)

theorem coeffSem_le_uSem (x : ℕ → E) (c : Coeff) (a : C00) : coeffSem x c a ≤ uSem x a := by
  rw [uSem_apply]
  exact le_ciSup (Seminorm.bddAbove_range_iff.mp (coeffSem_bdd x) a) c

theorem uSem_mono (x : ℕ → E) : CoordinateMonotone (uSem x) := by
  classical
  intro a b hab
  rw [uSem_apply]
  apply ciSup_le
  intro c
  let d (i : ℕ) : ℝ := if b i = 0 then 0 else a i * c.val i / b i
  have hd (i : ℕ) : |d i| ≤ 1 := by
    by_cases hi : b i = 0
    · simp [d,hi]
    · rw [show d i = a i * c.val i / b i from by simp [d,hi],abs_div,abs_mul,
        div_le_iff₀ (abs_pos.mpr hi),one_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (c.property i)).trans (hab i)
  let D : Coeff := ⟨d,hd⟩
  have heq (i : ℕ) : a i * c.val i = b i * d i := by
    by_cases hi : b i = 0
    · have ha : a i = 0 := abs_eq_zero.mp (le_antisymm (by simpa [hi] using hab i) (abs_nonneg _))
      simp [hi,ha]
    · simp [d,hi,mul_div_cancel₀,mul_comm]
  have hSame : coeffSem x c a = coeffSem x D b := by
    rw [coeffSem_sum_support x c a (a.support ∪ b.support) Finset.subset_union_left,
      coeffSem_sum_support x D b (a.support ∪ b.support) Finset.subset_union_right]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [heq]
  rw [hSame]
  exact coeffSem_le_uSem x D b

theorem coeffSem_ind (x : ℕ → E) (c : Coeff) (F : Finset ℕ) :
    coeffSem x c (ind F) = ‖∑ i ∈ F, c.val i • x i‖ := by
  classical
  have hsup : (ind F).support ⊆ F := by
    intro i hi
    by_contra hh
    exact (Finsupp.mem_support_iff.mp hi) (by simp [ind_apply,hh])
  rw [coeffSem_sum_support x c _ F hsup]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [ind_apply,hi]

theorem norm_sum_le_uSem (x : ℕ → E) (F : Finset ℕ) :
    ‖∑ i ∈ F, x i‖ ≤ uSem x (ind F) := by
  simpa [coeffSem_ind, coeffOne] using coeffSem_le_uSem x coeffOne (ind F)

theorem abs_dual_sum_bound (x : ℕ → E) (F : Finset ℕ) (M : ℝ)
    (hM : ∀ G : Finset ℕ, G ⊆ F → ‖∑ i ∈ G, x i‖ ≤ M)
    (g : E →L[ℝ] ℝ) (hg : ‖g‖ ≤ 1) :
    ∑ i ∈ F, |g (x i)| ≤ 2*M := by
  classical
  let P := F.filter (fun i => 0 ≤ g (x i))
  let N := F.filter (fun i => ¬ 0 ≤ g (x i))
  have hp : ∑ i ∈ P, |g (x i)| = g (∑ i ∈ P, x i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i hi => abs_of_nonneg (Finset.mem_filter.mp hi).2)
  have hn : ∑ i ∈ N, |g (x i)| = -g (∑ i ∈ N, x i) := by
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i hi => abs_of_neg (lt_of_not_ge (Finset.mem_filter.mp hi).2))
  have hsum : (∑ i ∈ P, |g (x i)|) + ∑ i ∈ N, |g (x i)| = ∑ i ∈ F, |g (x i)| :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hp' : g (∑ i ∈ P, x i) ≤ M := by
    calc
      _ ≤ |g (∑ i ∈ P, x i)| := le_abs_self _
      _ ≤ ‖g‖ * ‖∑ i ∈ P, x i‖ := g.le_opNorm _
      _ ≤ ‖∑ i ∈ P, x i‖ := mul_le_of_le_one_left (norm_nonneg _) hg
      _ ≤ M := hM _ (Finset.filter_subset _ _)
  have hn' : -g (∑ i ∈ N, x i) ≤ M := by
    calc
      _ ≤ |g (∑ i ∈ N, x i)| := neg_le_abs _
      _ ≤ ‖g‖ * ‖∑ i ∈ N, x i‖ := g.le_opNorm _
      _ ≤ ‖∑ i ∈ N, x i‖ := mul_le_of_le_one_left (norm_nonneg _) hg
      _ ≤ M := hM _ (Finset.filter_subset _ _)
  linarith

theorem coeff_sum_bound (x : ℕ → E) (F : Finset ℕ) (M : ℝ)
    (hM : ∀ G : Finset ℕ, G ⊆ F → ‖∑ i ∈ G, x i‖ ≤ M) (c : Coeff) :
    coeffSem x c (ind F) ≤ 2*M := by
  rw [coeffSem_ind]
  obtain ⟨g,hg,heq⟩ := exists_dual_vector'' ℝ (∑ i ∈ F, c.val i • x i)
  change g (∑ i ∈ F, c.val i • x i) = ‖∑ i ∈ F, c.val i • x i‖ at heq
  rw [← heq, map_sum]
  calc
    _ ≤ ∑ i ∈ F, |g (x i)| := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,smul_eq_mul]
      calc
        _ ≤ |c.val i * g (x i)| := le_abs_self _
        _ = |c.val i| * |g (x i)| := abs_mul _ _
        _ ≤ |g (x i)| := mul_le_of_le_one_left (abs_nonneg _) (c.property i)
    _ ≤ 2*M := abs_dual_sum_bound x F M hM g hg

/-- The unconditionalized seminorm represents exactly the same B-ideal. -/
theorem uSem_iff_BMember (x : ℕ → E) (A : Set ℕ) :
    SMember (uSem x) A ↔ BMember x A := by
  constructor
  · rintro ⟨M,hM⟩
    exact ⟨M,fun F hF => (norm_sum_le_uSem x F).trans (hM F hF)⟩
  · rintro ⟨M,hM⟩
    refine ⟨2*M,fun F hF => ?_⟩
    rw [uSem_apply]
    exact ciSup_le (fun c => coeff_sum_bound x F M
      (fun G hG => hM G (fun i hi => hF (hG hi))) c)

end BanachIdeal

#print axioms BanachIdeal.uSem_mono
#print axioms BanachIdeal.uSem_iff_BMember
