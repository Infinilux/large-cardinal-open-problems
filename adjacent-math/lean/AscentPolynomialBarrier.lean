import Mathlib.Data.Nat.Factorial.Basic
import AscentDecayBarrier
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.LinearCombination

namespace SimultaneousPatterns

open Filter Real Polynomial
open scoped BigOperators

/-- P-recursiveness is allowed over the reals, so ruling this out also
rules out the usual rational polynomial-coefficient version. -/
def PRecursive (a : Nat → ℝ) : Prop :=
  ∃ k : Nat, ∃ p : Nat → Polynomial ℝ,
    (∃ i ≤ k, p i ≠ 0) ∧
      ∀ᶠ n : Nat in atTop, (∑ i ∈ Finset.range (k+1), (p i).eval (n:ℝ) * a (n+i)) = 0

noncomputable def risingPoly : Nat → Polynomial ℝ
  | 0 => 1
  | i+1 => risingPoly i * (X + Polynomial.C ((i:ℝ)+1))

theorem risingPoly_eval_factorial (n i : Nat) :
    (risingPoly i).eval (n:ℝ) * (Nat.factorial n:ℝ) = (Nat.factorial (n+i):ℝ) := by
  induction i with
  | zero => simp [risingPoly]
  | succ i ih =>
    rw [risingPoly, Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    rw [show n+(i+1) = (n+i)+1 by omega, Nat.factorial_succ]
    push_cast
    rw [← ih]
    ring

theorem risingPoly_ne_zero (i : Nat) : risingPoly i ≠ 0 := by
  intro h
  have H := risingPoly_eval_factorial 0 i
  rw [h,Polynomial.eval_zero,zero_mul,Nat.zero_add] at H
  exact (by positivity : (0:ℝ) < (Nat.factorial i:ℝ)).ne' H.symm

theorem precursive_div_factorial {a : Nat → ℝ} (h : PRecursive a) :
    PRecursive (fun n => a n/(Nat.factorial n:ℝ)) := by
  obtain ⟨k,p,⟨i,hi,hpi⟩,hr⟩ := h
  refine ⟨k,fun i => p i*risingPoly i,⟨i,hi,mul_ne_zero hpi (risingPoly_ne_zero i)⟩,?_⟩
  filter_upwards [hr] with n hn
  have hterm (i : Nat) : (p i * risingPoly i).eval (n:ℝ) *
      (a (n+i)/(Nat.factorial (n+i):ℝ)) = ((p i).eval (n:ℝ)*a (n+i))/(Nat.factorial n:ℝ) := by
    rw [Polynomial.eval_mul]
    field_simp
    have he := risingPoly_eval_factorial n i
    linear_combination (p i).eval (n:ℝ) * a (n+i) * he
  simp_rw [hterm]
  rw [← Finset.sum_div, hn, zero_div]

theorem choose_initial_max_degree (k : Nat) (p : Nat → Polynomial ℝ)
    (hp : ∃ i ≤ k, p i ≠ 0) :
    ∃ j ≤ k, p j ≠ 0 ∧
      (∀ i ≤ k, (p i).degree ≤ (p j).degree) ∧
      (∀ i < j, (p i).degree < (p j).degree) := by
  classical
  let S := (Finset.range (k+1)).image (fun i => (p i).degree)
  have hS : S.Nonempty := ⟨(p 0).degree,Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩
  let d := S.max' hS
  let J := (Finset.range (k+1)).filter (fun i => (p i).degree = d)
  have hJ : J.Nonempty := by
    obtain ⟨t,ht,he⟩ := Finset.mem_image.mp (Finset.max'_mem S hS)
    exact ⟨t,Finset.mem_filter.mpr ⟨ht,he⟩⟩
  let j := J.min' hJ
  have hj := Finset.mem_filter.mp (Finset.min'_mem J hJ)
  have hjk : j ≤ k := by have := Finset.mem_range.mp hj.1; omega
  have hmax : ∀ i ≤ k, (p i).degree ≤ (p j).degree := by
    intro i hi
    rw [hj.2]
    exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  refine ⟨j,hjk,?_,hmax,?_⟩
  · intro he
    obtain ⟨i,hi,hpi⟩ := hp
    have hm := hmax i hi
    rw [he,Polynomial.degree_zero] at hm
    exact hpi (Polynomial.degree_eq_bot.mp (le_bot_iff.mp hm))
  · intro i hi
    have hl := hmax i (by omega)
    apply lt_of_le_of_ne hl
    intro he
    have hmem : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),he.trans hj.2⟩
    exact (not_le_of_gt hi) (Finset.min'_le J _ hmem)

theorem eval_ratio_bound (p q : Polynomial ℝ) (h : p.degree ≤ q.degree) :
    ∃ c > (0:ℝ), ∀ᶠ n : Nat in atTop, |p.eval (n:ℝ)| ≤ c*|q.eval (n:ℝ)| := by
  have hh := (Polynomial.isBigO_atTop_of_degree_le p q h).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨c,hc,hb⟩ := hh.exists_pos
  exact ⟨c,hc,by simpa only [Function.comp_apply,Real.norm_eq_abs] using hb.bound⟩

theorem eval_ratio_bound_early (p q : Polynomial ℝ) (h : p.degree < q.degree) :
    ∃ c > (0:ℝ), ∀ᶠ n : Nat in atTop, (n:ℝ)*|p.eval (n:ℝ)| ≤ c*|q.eval (n:ℝ)| := by
  have hle : (p*X).degree ≤ q.degree := by
    by_cases hp : p = 0
    · simp [hp]
    · have hq : q ≠ 0 := Polynomial.ne_zero_of_degree_ge_degree h.le hp
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hp Polynomial.X_ne_zero),
        Polynomial.degree_eq_natDegree hq,Polynomial.natDegree_mul_X hp,Nat.cast_le]
      have hlt := Polynomial.natDegree_lt_natDegree hp h
      omega
  obtain ⟨c,hc,hb⟩ := eval_ratio_bound (p*X) q hle
  refine ⟨c,hc,hb.mono fun n hn => ?_⟩
  simpa only [Polynomial.eval_mul,Polynomial.eval_X,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n from Nat.cast_nonneg n),
    mul_comm (n:ℝ)] using hn

theorem not_PRecursive_of_decay_window
    (v : Nat → ℝ) (hpos : ∀ i, 0 < v i)
    (hsmall : ∀ A ≥ (1:ℝ), ∀ x > 0, ∀ᶠ i in atTop, v i*A^i ≤ x)
    (hlarge : ∀ ε > (0:ℝ), ∀ᶠ i : Nat in atTop,
      Real.exp (-ε * (i:ℝ) * Real.log i) ≤ v i) :
    ¬ PRecursive v := by
  classical
  rintro ⟨k,p,hp,hr⟩
  obtain ⟨j,hjk,hpj,hmax,hmin⟩ := choose_initial_max_degree k p hp
  let q := p j
  let R := Finset.range (k+1)
  have hpre (i : Nat) : ∃ c > (0:ℝ), ∀ᶠ n : Nat in atTop,
      if i < j then (n:ℝ)*|(p i).eval (n:ℝ)| ≤ c*|q.eval (n:ℝ)|
      else i≤k → |(p i).eval (n:ℝ)| ≤ c*|q.eval (n:ℝ)| := by
    by_cases hi : i < j
    · simpa only [hi,ite_true] using eval_ratio_bound_early (p i) q (hmin i hi)
    · by_cases hik : i ≤ k
      · simpa only [hi,ite_false,hik,true_implies] using eval_ratio_bound (p i) q (hmax i hik)
      · exact ⟨1,by norm_num,Eventually.of_forall (fun n => by simp [hi,hik])⟩
  choose K hK hbound using hpre
  let S := R.image K
  have hS : S.Nonempty := ⟨K 0,Finset.mem_image.mpr ⟨0,by simp [R],rfl⟩⟩
  let C := S.max' hS
  have hKC (i : Nat) (hi : i≤k) : K i ≤ C :=
    Finset.le_max' S _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  have hC : 0 < C := (hK 0).trans_le (hKC 0 (by omega))
  let c := fun (n i : Nat) => |(p i).eval (n:ℝ)|/|q.eval (n:ℝ)|
  apply no_ratio_recurrence v hpos hsmall hlarge
    k j hjk C hC c
  have hh := (R.eventually_all).2 (fun i _ => hbound i)
  have hq : ∀ᶠ n : Nat in atTop, q.eval (n:ℝ) ≠ 0 :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (Polynomial.eventually_atTop_not_isRoot hpj)
  filter_upwards [hr,hh,hq,eventually_ge_atTop (1:Nat)] with n hr hn hq hn1
  have hqn : 0 < |q.eval (n:ℝ)| := abs_pos.mpr hq
  have hnn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  refine ⟨fun i _ => by dsimp [c]; positivity,?_,?_,?_⟩
  · intro i hi
    have hik : i ≤ k := by omega
    have hh := hn i (Finset.mem_range.mpr (by omega))
    rw [ite_eq_left hi] at hh
    dsimp [c]
    apply (div_le_iff₀ hqn).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hnn).mpr
    have H := hh.trans (mul_le_mul_of_nonneg_right (hKC i hik) hqn.le)
    simpa only [mul_comm] using H
  · intro i hik hi
    have hh := hn i (Finset.mem_range.mpr (by omega))
    have h' : |(p i).eval (n:ℝ)| ≤ K i*|q.eval (n:ℝ)| := by
      simpa [show ¬i<j by omega,hik] using hh
    exact (div_le_iff₀ hqn).mpr (h'.trans (mul_le_mul_of_nonneg_right (hKC i hik) hqn.le))
  · let f := fun i => (p i).eval (n:ℝ)*v (n+i)
    let T := R.erase j
    have hmem : j ∈ R := Finset.mem_range.mpr (by omega)
    have he : (∑ i ∈ T, f i) = -f j := by
      have hsum := Finset.sum_erase_add R f hmem
      change (∑ i ∈ T, f i)+f j = ∑ i ∈ R, f i at hsum
      rw [show (∑ i ∈ R, f i) = 0 from hr] at hsum
      linarith
    have ht := Finset.abs_sum_le_sum_abs f T
    rw [he,abs_neg] at ht
    dsimp [f] at ht
    simp only [abs_mul,abs_of_pos (hpos _)] at ht
    have hz : v (n+j) ≤ (∑ i ∈ T, |(p i).eval (n:ℝ)| * v (n+i))/|q.eval (n:ℝ)| := by
      apply (le_div_iff₀ hqn).mpr
      simpa only [q,mul_comm (v (n+j))] using ht
    rw [Finset.sum_div] at hz
    simpa only [c,T,R,div_mul_eq_mul_div] using hz

end SimultaneousPatterns
