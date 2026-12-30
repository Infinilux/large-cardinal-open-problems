import TwistEquivalence

namespace Granular
attribute [local instance] Classical.propDecidable

noncomputable def rawLift {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (y : ModuleVec K (Bits (m+1))) : ModuleVec K (Bits (m+3)) :=
  fun s => if WeightValid (mixedConstraints m R) s ∧ (patA s ∨ patB s) then
    twist y (collapseBits s) else 0

noncomputable def ascend {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) (y : ModuleVec K (Bits (m+1))) : ModuleVec K (Bits (m+3)) :=
  (mixedCancellation m R hR).proj (rawLift m R y)

theorem rawLift_supported {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (y : ModuleVec K (Bits (m+1))) : Supported (WeightValid (mixedConstraints m R)) (rawLift m R y) := by
  intro s hs; simp [rawLift,hs]

theorem rawLift_grade {K : Type} [Coeff K] {m d : Nat} (R : List (Constraint (m+3)))
    {y : ModuleVec K (Bits (m+1))} (hy : Homogeneous d y) :
    Homogeneous (d+1) (rawLift m R y) := by
  intro s hs
  unfold rawLift twist
  split
  · rename_i hh
    have h := degree_expand (collapseBits s)
    rw [expand_collapse hh.2] at h
    rw [hy _ (by omega),sign_zero]
  · rfl

theorem rawLift_h_zero {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (y : ModuleVec K (Bits (m+1))) : mixedH m R (rawLift m R y)=vzero := by
  funext s
  unfold mixedH
  split
  · rename_i hs
    have hu : patU (setBit s (middleBit m) true) := by
      exact ⟨by rw [set_other _ (first_ne_middle m),hs.1.1],
        set_same _ _ _,by rw [set_other _ (third_ne_middle m),hs.1.2.2]⟩
    have hne : ¬(patA (setBit s (middleBit m) true) ∨ patB (setBit s (middleBit m) true)) := by
      rintro (h | h)
      · have he := hu.1.symm.trans h.1; contradiction
      · have he := hu.2.2.symm.trans h.2.2; contradiction
    simp [rawLift,hne,vzero]
  · rfl

theorem descend_ascend {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {y : ModuleVec K (Bits (m+1))}
    (hy : Supported (WeightValid (R.map collapseConstraint)) y) :
    descend (ascend m R hR y)=y := by
  funext s
  let u := expandBits s
  have hAB := expand_pattern s
  have hn : ¬patL u := by
    rcases hAB with hA | hB
    · intro h; have he := h.1.symm.trans hA.1; contradiction
    · intro h; have he := h.2.1.symm.trans hB.2.1; contradiction
  have hp : ascend m R hR y u=rawLift m R y u := by
    unfold ascend ContractPair.proj
    change Coeff.minus (Coeff.minus (rawLift m R y u)
      (cubeD _ (mixedH m R (rawLift m R y)) u)) (mixedH m R (cubeD _ (rawLift m R y)) u)=_
    rw [rawLift_h_zero]
    have hz : cubeD (WeightValid (mixedConstraints m R)) (vzero : ModuleVec K (Bits (m+3)))=vzero :=
      (cubeLinear _).mapZero
    rw [hz]
    simp [mixedH,hn,vzero,Coeff.minus_zero]
  change signAct (exteriorDegree s) (ascend m R hR y u)=y s
  rw [hp]
  by_cases h : WeightValid (R.map collapseConstraint) s
  · have he : WeightValid (mixedConstraints m R) u := (collapse_valid R hR s).mpr h
    have hcol : collapseBits u=s := collapse_expand s
    have huAB : patA u ∨ patB u := hAB
    simp only [rawLift,he,huAB,and_self,ite_true,hcol,twist,sign_invol]
  · have hn : ¬WeightValid (mixedConstraints m R) u := fun he => h ((collapse_valid R hR s).mp he)
    simp [rawLift,hn,sign_zero,hy s h]

theorem ascend_supported {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) (y : ModuleVec K (Bits (m+1))) :
    Supported (WeightValid (mixedConstraints m R)) (ascend m R hR y) :=
  project_supported m R hR (rawLift_supported m R y)

theorem ascend_reduced {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) (y : ModuleVec K (Bits (m+1))) :
    (mixedCancellation m R hR).Reduced (ascend m R hR y) :=
  (mixedCancellation m R hR).proj_reduced _

theorem ascend_degree {K : Type} [Coeff K] {m d : Nat} (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {y : ModuleVec K (Bits (m+1))} (hy : Homogeneous d y) :
    Homogeneous (d+1) (ascend m R hR y) :=
  project_homogeneous m R hR (rawLift_grade R hy)

theorem ascend_descend {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x : ModuleVec K (Bits (m+3))}
    (hx : (mixedCancellation m R hR).Reduced x)
    (hS : Supported (WeightValid (mixedConstraints m R)) x) : ascend m R hR (descend x)=x := by
  apply descend_injective m R hR (ascend_reduced m R hR _) hx
    (ascend_supported m R hR _) hS
  exact descend_ascend m R hR (descend_supported m R hR hS)

theorem ascend_commutes {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {y : ModuleVec K (Bits (m+1))}
    (hy : Supported (WeightValid (R.map collapseConstraint)) y) :
    cubeD (WeightValid (mixedConstraints m R)) (ascend m R hR y)=
      ascend m R hR (cubeD (WeightValid (R.map collapseConstraint)) y) := by
  apply descend_injective m R hR
  · exact (mixedCancellation m R hR).reduced_closed (ascend_reduced m R hR _)
  · exact ascend_reduced m R hR _
  · exact d_supported _ _
  · exact ascend_supported m R hR _
  · rw [descend_commutes m R hR (ascend_reduced m R hR _),
      descend_ascend m R hR hy,descend_ascend m R hR (d_supported _ _)]

def Vanishes {K : Type} [Coeff K] {n : Nat} (P : Bits n → Prop) (d : Nat) : Prop :=
  ∀ x : ModuleVec K (Bits n), Supported P x → Homogeneous d x → cubeD P x=vzero →
    ∃ z, Supported P z ∧ cubeD P z=x

theorem MapLin.mapAdd {K X Y : Type} [Coeff K] (f : MapLin K X Y) (x y : ModuleVec K X) :
    f (vadd x y)=vadd (f x) (f y) := by
  have he : vadd x y=vsub x (vsub vzero y) := by
    funext s; simp only [vadd,vsub,vzero,Coeff.minus,Coeff.zeroAdd,Coeff.negNeg]
  rw [he,f.mapSub,f.mapSub,f.mapZero]
  funext s; simp only [vadd,vsub,vzero,Coeff.minus,Coeff.zeroAdd,Coeff.negNeg]

theorem supported_add {K : Type} [Coeff K] {n : Nat} {P : Bits n → Prop}
    {a b : ModuleVec K (Bits n)} (ha : Supported P a) (hb : Supported P b) :
    Supported P (vadd a b) := by
  intro s hs; unfold vadd; rw [ha s hs,hb s hs,Coeff.zeroAdd]

theorem vsub_eq_add {K X : Type} [Coeff K] {a b c : ModuleVec K X} (h : vsub a b=c) :
    a=vadd c b := by
  funext s
  have hh := congrFun h s
  change Coeff.minus (a s) (b s)=c s at hh
  rw [vadd,←hh,Coeff.minus,Coeff.assoc,Coeff.comm (-b s),Coeff.addNeg,Coeff.add_zero]

-- The reduced complex is exactly the shorter cube, with one unit of
-- edge-degree shift, so vanishing in every specified degree transfers.
theorem shortened_vanishing_iff {K : Type} [Coeff K] (m d : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) :
    @Vanishes K _ (m+3) (WeightValid (mixedConstraints m R)) (d+1) ↔
      @Vanishes K _ (m+1) (WeightValid (R.map collapseConstraint)) d := by
  constructor
  · intro h y hy hg hc
    let C : ContractPair K (Bits (m+3)) (cubeDiff _ (weight_convex (mixedConstraints m R))) :=
      mixedCancellation m R hR
    have hcyc : cubeD (WeightValid (mixedConstraints m R)) (ascend m R hR y)=vzero := by
      rw [ascend_commutes m R hR hy,hc]
      apply descend_injective m R hR (ascend_reduced m R hR _) (show C.Reduced vzero from ⟨C.h.mapZero,by rw [show (cubeDiff (K := K) _ (weight_convex (mixedConstraints m R))).d vzero=vzero from (cubeLinear _).mapZero]; exact C.h.mapZero⟩)
      · exact ascend_supported m R hR _
      · intro s _; rfl
      · rw [descend_ascend m R hR (by intro s _; rfl),descend_zero]
    obtain ⟨z,hz,hd⟩ := h _ (ascend_supported m R hR y) (ascend_degree R hR hg) hcyc
    refine ⟨descend (C.proj z),descend_supported m R hR (project_supported m R hR hz),?_⟩
    rw [←descend_commutes m R hR (C.proj_reduced z)]
    have he : cubeD (WeightValid (mixedConstraints m R)) (C.proj z)=C.proj (cubeD _ z) :=
      C.commute z
    rw [he,hd,C.proj_fixed (ascend_reduced m R hR _),descend_ascend m R hR hy]
  · intro h x hx hg hc
    obtain ⟨y,hy,hyg,hyr,hyc,z,hz,hzg,hzy⟩ := graded_representative m R hR hx hg hc
    have hc' : cubeD (WeightValid (R.map collapseConstraint)) (descend y)=vzero := by
      rw [←descend_commutes m R hR hyr,hyc,descend_zero]
    obtain ⟨w,hw,hd⟩ := h (descend y) (descend_supported m R hR hy) (descend_degree hyg) hc'
    have hyD : cubeD (WeightValid (mixedConstraints m R)) (ascend m R hR w)=y := by
      rw [ascend_commutes m R hR hw,hd,ascend_descend m R hR hyr hy]
    refine ⟨vadd z (ascend m R hR w),supported_add hz (ascend_supported m R hR w),?_⟩
    change (cubeLinear _ : MapLin K (Bits (m+3)) (Bits (m+3))) (vadd z (ascend m R hR w))=x
    rw [MapLin.mapAdd]
    change vadd (cubeD _ z) (cubeD _ (ascend m R hR w))=x
    rw [hyD,←hzy]
    exact (vsub_eq_add (rfl : vsub x y=vsub x y)).symm

#print axioms shortened_vanishing_iff
end Granular
