import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Ring

namespace AlternatingTverberg

open scoped BigOperators

abbrev Point (d : Nat) := Fin d → ℝ

def homogenize (x : Point d) : Fin (d+1) → ℝ := Fin.cases 1 x

@[simp] theorem homogenize_zero (x : Point d) : homogenize x 0 = 1 := rfl
@[simp] theorem homogenize_succ (x : Point d) (j : Fin d) : homogenize x j.succ = x j := rfl

def colorPoints (x : I → Point d) (c : I → Fin r) (j : Fin r) : Set (Point d) :=
  x '' {i | c i = j}

def CommonPoint (x : I → Point d) (c : I → Fin r) : Prop :=
  ∃ y : Point d, ∀ j, y ∈ convexHull ℝ (colorPoints x c j)

def evalCoeff (a : Fin (d+1) → ℝ) (x : Point d) : ℝ :=
  ∑ j, a j * homogenize x j

def SeparatingCoefficients (x : I → Point d) (c : I → Fin r) : Prop :=
  ∃ a : Fin r → Fin (d+1) → ℝ,
    (∀ j, ∑ k, a k j = 0) ∧ (∀ i, 0 < evalCoeff (a (c i)) (x i))

abbrev LiftSpace (r h : Nat) := Fin r → Fin h → ℝ

/-- Sarkaria's centered simplex tensor lift in coordinates. -/
noncomputable def liftLinear (b : Fin r) : Point h →ₗ[ℝ] LiftSpace r h where
  toFun v j k := (if b=j then v k else 0) - (r : ℝ)⁻¹ * v k
  map_add' v w := by
    ext j k
    by_cases hb : b=j <;> simp [hb,Pi.add_apply] <;> ring
  map_smul' t v := by
    ext j k
    by_cases hb : b=j <;> simp [hb,Pi.smul_apply,smul_eq_mul] <;> ring

@[simp] theorem lift_eval (b : Fin r) (v : Point h) (j : Fin r) (k : Fin h) :
    liftLinear b v j k = (if b=j then v k else 0)-(r : ℝ)⁻¹*v k := rfl

noncomputable def liftedPoint (x : I → Point d) (c : I → Fin r) (i : I) : LiftSpace r (d+1) :=
  liftLinear (c i) (homogenize (x i))

theorem lift_sum_zero (hr : 0 < r) (v : Point h) :
    ∑ b : Fin r, liftLinear b v = 0 := by
  have hnr : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
  ext j k
  simp only [Finset.sum_apply, lift_eval, Pi.zero_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hnr, one_mul, sub_self]

/-- A barycentric zero in the lifted space yields a common convex-hull
point, even if the input list has repetitions. -/
theorem common_of_zero_mem_lift_hull (hr : 0 < r) (x : I → Point d) (c : I → Fin r)
    (hz : (0 : LiftSpace r (d+1)) ∈ convexHull ℝ (Set.range (liftedPoint x c))) :
    CommonPoint x c := by
  classical
  obtain ⟨J, hJ, w, z, hw, hws, hz, hzero⟩ := mem_convexHull_iff_exists_fintype.mp hz
  choose i hi using hz
  have hzeroLift : ∑ t, w t • liftedPoint x c (i t) = (0 : LiftSpace r (d+1)) := by
    simp only [hi]
    exact hzero
  let H : Point (d+1) := ∑ t, w t • homogenize (x (i t))
  have H0 : H 0 = 1 := by simpa [H,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using hws
  let y : Point d := fun k => H k.succ
  refine ⟨y, ?_⟩
  intro b
  let s := Finset.univ.filter fun t => c (i t) = b
  have eqCoord (k : Fin (d+1)) :
      (∑ t ∈ s, w t * homogenize (x (i t)) k) = (r : ℝ)⁻¹ * H k := by
    have he := congrArg (fun v : LiftSpace r (d+1) => v b k) hzeroLift
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,liftedPoint,lift_eval,Pi.zero_apply] at he
    rw [show (∑ t, w t * ((if c (i t)=b then homogenize (x (i t)) k else 0) -
        (r : ℝ)⁻¹ * homogenize (x (i t)) k)) =
          (∑ t ∈ s, w t * homogenize (x (i t)) k) - (r : ℝ)⁻¹ * H k from by
      simp only [mul_sub,Finset.sum_sub_distrib]
      congr 1
      · simp only [s,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro t _
        split <;> simp_all
      · simp only [H,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        ring] at he
    exact sub_eq_zero.mp he
  have mass : (∑ t ∈ s, w t) = (r : ℝ)⁻¹ := by
    simpa [H0] using eqCoord 0
  have hspos : 0 < ∑ t ∈ s, w t := by
    rw [mass]
    exact inv_pos.mpr (by exact_mod_cast hr)
  have hpoints (t : J) (ht : t ∈ s) : x (i t) ∈ colorPoints x c b :=
    ⟨i t, (Finset.mem_filter.mp ht).2, rfl⟩
  have hcenter := s.centerMass_mem_convexHull (w := w) (fun t _ => hw t) hspos hpoints
  have hy : s.centerMass w (fun t => x (i t)) = y := by
    ext k
    simp only [Finset.centerMass, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, y, mass]
    rw [show (∑ t ∈ s, w t * x (i t) k) = (r : ℝ)⁻¹ * H k.succ from by simpa using eqCoord k.succ]
    have hnr : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
    rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ hnr, one_mul]
  rwa [hy] at hcenter

private noncomputable def unitCoordinate (j : Fin h) : Point h :=
  fun k => if j=k then 1 else 0

private theorem coordinate_expansion (v : Point h) :
    ∑ j, v j • unitCoordinate j = v := by
  ext k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unitCoordinate]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Strict finite convex separation produces coefficients summing to zero
colorwise on every homogeneous coordinate. -/
theorem separating_coefficients_of_no_zero [Fintype I] (hr : 0 < r)
    (x : I → Point d) (c : I → Fin r)
    (hnon : (0 : LiftSpace r (d+1)) ∉ convexHull ℝ (Set.range (liftedPoint x c))) :
    SeparatingCoefficients x c := by
  let S := convexHull ℝ (Set.range (liftedPoint x c))
  have hc : Convex ℝ S := convex_convexHull ℝ _
  have hclosed : IsClosed S := (Set.finite_range _).isClosed_convexHull ℝ
  obtain ⟨L,u,h0,hu⟩ := geometric_hahn_banach_point_closed hc hclosed hnon
  let a := fun (b : Fin r) (j : Fin (d+1)) => L (liftLinear b (unitCoordinate j))
  refine ⟨a, ?_, ?_⟩
  · intro j
    simp only [a, ← map_sum, lift_sum_zero hr, map_zero]
  · intro i
    have hpos : 0 < L (liftedPoint x c i) := by
      exact lt_trans (by simpa using h0) (hu _ (subset_convexHull ℝ _ ⟨i,rfl⟩))
    have hh : evalCoeff (a (c i)) (x i) = L (liftedPoint x c i) := by
      unfold evalCoeff liftedPoint
      conv_rhs => rw [← coordinate_expansion (homogenize (x i))]
      simp [a,map_sum,smul_eq_mul,mul_comm]
    exact hh.symm ▸ hpos

theorem separating_coefficients_of_no_common [Fintype I] (hr : 0 < r)
    (x : I → Point d) (c : I → Fin r) (h : ¬ CommonPoint x c) :
    SeparatingCoefficients x c :=
  separating_coefficients_of_no_zero hr x c (fun hz => h (common_of_zero_mem_lift_hull hr x c hz))

private theorem eval_barycenter {J : Type*} [Fintype J] (w : J → ℝ) (z : J → Point d)
    (hs : ∑ t, w t = 1) (a : Fin (d+1) → ℝ) :
    evalCoeff a (∑ t, w t • z t) = ∑ t, w t * evalCoeff a (z t) := by
  have hh : homogenize (∑ t, w t • z t) = ∑ t, w t • homogenize (z t) := by
    ext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hs]
    · simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  unfold evalCoeff
  rw [hh]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext t
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem no_common_of_separating_coefficients (hr : 0 < r)
    (x : I → Point d) (c : I → Fin r) (h : SeparatingCoefficients x c) :
    ¬ CommonPoint x c := by
  rintro ⟨y,hy⟩
  obtain ⟨a,hs,hpos⟩ := h
  have hp (b : Fin r) : 0 < evalCoeff (a b) y := by
    obtain ⟨J, hJ, w, z, hw, hws, hz, hyz⟩ := mem_convexHull_iff_exists_fintype.mp (hy b)
    have hpz (t : J) : 0 < evalCoeff (a b) (z t) := by
      obtain ⟨i,hi,he⟩ := hz t
      change c i=b at hi
      rw [← he,← hi]
      exact hpos i
    have he : ∃ t : J, 0 < w t := by
      by_contra! hh
      have hz (t : J) : w t=0 := le_antisymm (hh t) (hw t)
      simp [hz] at hws
    obtain ⟨j,hj⟩ := he
    rw [← hyz,eval_barycenter w z hws]
    exact Finset.sum_pos' (fun t _ => mul_nonneg (hw t) (le_of_lt (hpz t)))
      ⟨j,Finset.mem_univ _,mul_pos hj (hpz j)⟩
  let : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hlt : 0 < ∑ b, evalCoeff (a b) y := Finset.sum_pos (fun b _ => hp b) Finset.univ_nonempty
  have hsum : ∑ b, evalCoeff (a b) y=0 := by
    unfold evalCoeff
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul,hs]
  rw [hsum] at hlt
  exact (lt_irrefl 0) hlt

/-- Exact Sarkaria equivalence for finite labeled point families. -/
theorem zero_mem_lift_hull_iff [Fintype I] (hr : 0 < r)
    (x : I → Point d) (c : I → Fin r) :
    ((0 : LiftSpace r (d+1)) ∈ convexHull ℝ (Set.range (liftedPoint x c))) ↔
      CommonPoint x c := by
  constructor
  · exact common_of_zero_mem_lift_hull hr x c
  · intro h
    by_contra h'
    exact no_common_of_separating_coefficients hr x c
      (separating_coefficients_of_no_zero hr x c h') h

/-- The full strict-separation alternative for finite colored point lists. -/
theorem finite_separation_iff [Fintype I] (hr : 0 < r)
    (x : I → Point d) (c : I → Fin r) :
    (¬ CommonPoint x c) ↔ SeparatingCoefficients x c :=
  ⟨separating_coefficients_of_no_common hr x c,no_common_of_separating_coefficients hr x c⟩

#print axioms finite_separation_iff
#print axioms zero_mem_lift_hull_iff

end AlternatingTverberg
