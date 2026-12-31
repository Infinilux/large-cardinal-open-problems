/- 整题形式化 evasive-fields 模块 3/5：每对多项式有限个坏参数、基数界，
单生成元扩张同时保持 K∩iℝ={0} 与实值不增（K(z)∩ℝ⊆K∩ℝ）。 -/
import MathlibEnv.KubaAvoidance
import Mathlib.Analysis.Complex.Cardinality

noncomputable section
open Polynomial Cardinal
namespace Kuba

def point (a b : ℝ) : ℂ := (a : ℂ) + (b : ℂ) * Complex.I

@[simp] theorem point_re (a b : ℝ) : (point a b).re = a := by simp [point, Complex.add_re, Complex.mul_re]
@[simp] theorem point_im (a b : ℝ) : (point a b).im = b := by simp [point, Complex.add_im, Complex.mul_im]
theorem affine_eval (a b : ℝ) (p : P) :
    (affine (a : ℂ) p).eval (b : ℂ) = p.eval (point a b) := by
  simp only [affine, point, eval_comp, eval_add, eval_mul, eval_C, eval_X]; ac_rfl
theorem starPoly_eval (b : ℝ) (p : P) :
    (starPoly p).eval (b : ℂ) = star (p.eval (b : ℂ)) := by
  simpa only [starPoly, Complex.star_def, Complex.conj_ofReal] using
    (eval_map_apply (f := starRingEnd ℂ) (p := p) (x := (b : ℂ)))

theorem cross_root_of_bad (a b : ℝ) (p q : P)
    (hq : q.eval (point a b) ≠ 0)
    (h : (p.eval (point a b) / q.eval (point a b)).re = 0) :
    (cross a p q).eval (b : ℂ) = 0 := by
  simp only [cross, eval_add, eval_mul, starPoly_eval, affine_eval]
  let x := p.eval (point a b)
  let y := q.eval (point a b)
  change (x / y).re = 0 at h
  change y ≠ 0 at hq
  rw [Complex.div_re, ← add_div, div_eq_zero_iff] at h
  have hy : Complex.normSq y ≠ 0 := by simpa using hq
  have hz := h.resolve_right hy
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> linarith

theorem crossR_root_of_bad (a b : ℝ) (p q : P)
    (hq : q.eval (point a b) ≠ 0)
    (h : (p.eval (point a b) / q.eval (point a b)).im = 0) :
    (crossR a p q).eval (b : ℂ) = 0 := by
  simp only [crossR, eval_sub, eval_mul, starPoly_eval, affine_eval]
  let x := p.eval (point a b)
  let y := q.eval (point a b)
  change (x / y).im = 0 at h
  change y ≠ 0 at hq
  rw [Complex.div_im, ← sub_div, div_eq_zero_iff] at h
  have hy : Complex.normSq y ≠ 0 := by simpa using hq
  have hz := h.resolve_right hy
  apply Complex.ext <;> simp [Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> linarith

def mapPoly (K : Subfield ℂ) (p : K[X]) : P := p.map K.subtype

theorem mapPoly_ne_zero (K : Subfield ℂ) {p : K[X]} (hp : p ≠ 0) : mapPoly K p ≠ 0 := by
  simpa [mapPoly] using hp

theorem mapPoly_inside (K : Subfield ℂ) (p : K[X]) : coeffInside K (mapPoly K p) := by
  intro n
  rw [mapPoly, coeff_map]
  exact (p.coeff n).property

abbrev NZ (K : Subfield ℂ) := {p : K[X] // p ≠ 0}

def bad (K : Subfield ℂ) (a : ℝ) (pq : NZ K × NZ K) : Set ℝ :=
  {b | (cross a (mapPoly K pq.1.val) (mapPoly K pq.2.val)).eval (b : ℂ) = 0}

theorem bad_finite (K : Subfield ℂ) (a : ℝ) (hK : Good K) (ha : Outside K a)
    (pq : NZ K × NZ K) : (bad K a pq).Finite := by
  exact (Polynomial.finite_setOfPred_isRoot (cross_ne_zero hK ha
    (mapPoly_ne_zero K pq.1.property) (mapPoly_ne_zero K pq.2.property)
    (mapPoly_inside K _) (mapPoly_inside K _))).preimage Complex.ofReal_injective.injOn

def badR (K : Subfield ℂ) (a : ℝ) (pq : NZ K × NZ K) : Set ℝ :=
  {b | crossR a (mapPoly K pq.1.val) (mapPoly K pq.2.val) ≠ 0 ∧
    (crossR a (mapPoly K pq.1.val) (mapPoly K pq.2.val)).eval (b : ℂ) = 0}

theorem badR_finite (K : Subfield ℂ) (a : ℝ) (pq : NZ K × NZ K) :
    (badR K a pq).Finite := by
  by_cases h0 : crossR a (mapPoly K pq.1.val) (mapPoly K pq.2.val) = 0
  · simp [badR, h0]
  · exact ((Polynomial.finite_setOfPred_isRoot h0).preimage
      Complex.ofReal_injective.injOn).subset (fun b hb => hb.2)

theorem exists_safe (K : Subfield ℂ) (a : ℝ) (hK : Good K) (ha : Outside K a) (hc : #K < 𝔠) :
    ∃ b : ℝ, b ≠ 0 ∧ ∀ pq, b ∉ bad K a pq ∧ b ∉ badR K a pq := by
  let c := max #K ℵ₀
  have hc' : c < 𝔠 := max_lt hc aleph0_lt_continuum
  have hω : ℵ₀ ≤ c := le_max_right _ _
  have hcard : #(NZ K × NZ K) ≤ c := by
    have h : #(NZ K) ≤ c := (mk_subtype_le _).trans cardinalMk_le_max
    rw [mk_prod, lift_id]
    exact (mul_le_mul' h h).trans_eq (mul_eq_self hω)
  have hbig : #(⋃ pq : NZ K × NZ K, bad K a pq ∪ badR K a pq) ≤ c := by
    apply (mk_iUnion_le _).trans
    apply (mul_le_mul' hcard _).trans_eq (mul_eq_self hω)
    apply ciSup_le'
    intro pq
    exact (le_aleph0_iff_set_countable.mpr
      ((bad_finite K a hK ha pq).union (badR_finite K a pq)).countable).trans hω
  have hs : #({0} ∪ ⋃ pq : NZ K × NZ K, bad K a pq ∪ badR K a pq : Set ℝ) ≤ c := by
    apply (mk_union_le _ _).trans
    apply (add_le_add (by simpa using (one_le_aleph0.trans hω)) hbig).trans_eq
    exact add_eq_self hω
  have ne : ({0} ∪ ⋃ pq : NZ K × NZ K, bad K a pq ∪ badR K a pq : Set ℝ) ≠ Set.univ := by
    intro heq
    rw [heq, mk_univ, mk_real] at hs
    exact hc'.not_ge hs
  rw [Set.ne_univ_iff_exists_notMem] at ne
  obtain ⟨b,hb⟩ := ne
  refine ⟨b, by simpa using (fun hx : b ∈ ({0} : Set ℝ) => hb (Or.inl hx)), fun pq => ⟨?_, ?_⟩⟩
  · exact fun hpq => hb (Or.inr (Set.mem_iUnion.mpr ⟨pq, Or.inl hpq⟩))
  · exact fun hpq => hb (Or.inr (Set.mem_iUnion.mpr ⟨pq, Or.inr hpq⟩))

theorem extend_good (K : Subfield ℂ) (a : ℝ) (hK : Good K) (ha : Outside K a) (hc : #K < 𝔠) :
    ∃ z : ℂ, z.re = a ∧ z.im ≠ 0 ∧ Good (IntermediateField.adjoin K {z}).toSubfield ∧
      ∀ w ∈ IntermediateField.adjoin K {z}, w.im = 0 → w ∈ K := by
  obtain ⟨b,hb,hs⟩ := exists_safe K a hK ha hc
  refine ⟨point a b, point_re _ _, by simpa using hb, ?_, ?_⟩
  intro w hw hr
  by_contra hneq
  obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff K w).mp hw
  have hp : p ≠ 0 := by intro heq; subst p; simp at he; exact hneq he
  have hq : q ≠ 0 := by intro heq; subst q; simp at he; exact hneq he
  have he' : w = (mapPoly K p).eval (point a b) / (mapPoly K q).eval (point a b) := by
    simpa [mapPoly, aeval_def, eval_map, Subfield.algebraMap_ofSubfield] using he
  have hqe : (mapPoly K q).eval (point a b) ≠ 0 := by
    intro hz
    rw [hz, div_zero] at he'
    exact hneq he'
  apply (hs (⟨p,hp⟩,⟨q,hq⟩)).1
  exact cross_root_of_bad a b _ _ hqe (he' ▸ hr)
  · -- 实值保持：w 为实数时或落入 badR，或商为 K 中常数
    intro w hw him
    by_cases hw0 : w = 0
    · rw [hw0]; exact K.zero_mem
    obtain ⟨p,q,he⟩ := (IntermediateField.mem_adjoin_simple_iff K w).mp hw
    have hp : p ≠ 0 := by intro heq; subst p; simp at he; exact hw0 he
    have hq : q ≠ 0 := by intro heq; subst q; simp at he; exact hw0 he
    have he' : w = (mapPoly K p).eval (point a b) / (mapPoly K q).eval (point a b) := by
      simpa [mapPoly, aeval_def, eval_map, Subfield.algebraMap_ofSubfield] using he
    have hqe : (mapPoly K q).eval (point a b) ≠ 0 := by
      intro hz
      rw [hz, div_zero] at he'
      exact hw0 he'
    by_cases hcross : crossR a (mapPoly K p) (mapPoly K q) = 0
    · obtain ⟨r,hrK,hpq⟩ := crossR_eq_zero_imp ha (mapPoly_ne_zero K hp)
        (mapPoly_ne_zero K hq) (mapPoly_inside K p) (mapPoly_inside K q) hcross
      rw [he', hpq, eval_mul, eval_C, mul_div_cancel_right₀ r hqe]
      exact hrK
    · exact absurd ⟨hcross, crossR_root_of_bad a b _ _ hqe (he' ▸ him)⟩
        (hs (⟨p,hp⟩,⟨q,hq⟩)).2
end Kuba
