import LocalTransition

namespace Granular
attribute [local instance] Classical.propDecidable

def exteriorDegree {m : Nat} (s : Bits (m+1)) : Nat :=
  onesOn s ((List.finRange m).map newExt)

theorem degree_split {m : Nat} (s : Bits (m+1)) :
    edgeDegree s=bitNat (s (smallZero m))+exteriorDegree s := by
  unfold edgeDegree exteriorDegree
  rw [new_range,onesOn]

theorem ext_zero_not_mem (m : Nat) :
    smallZero m∉(List.finRange m).map newExt := by
  intro h
  obtain ⟨i,hi,he⟩ := List.mem_map.mp h
  have h' := congrArg Fin.val he
  change i.val+1=0 at h'
  omega

theorem ext_clear_zero {m : Nat} (s : Bits (m+1)) :
    exteriorDegree (clear s (smallZero m))=exteriorDegree s :=
  ones_clear_missing s _ _ (ext_zero_not_mem m)

theorem ext_clear_ext {m : Nat} (s : Bits (m+1)) (i : Fin m) (hi : s (newExt i)=true) :
    exteriorDegree s=exteriorDegree (clear s (newExt i))+1 := by
  apply ones_clear_present
  · apply List.pairwise_map.mpr
    exact (List.nodup_finRange m).imp (fun h he => h (Fin.succ_inj.mp he))
  · exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
  · exact hi

theorem sign_invol {K : Type} [Coeff K] (n : Nat) (x : K) :
    signAct n (signAct n x)=x := by
  unfold signAct
  split
  · rfl
  · exact Coeff.negNeg _

theorem sign_comm {K : Type} [Coeff K] (a b : Nat) (x : K) :
    signAct a (signAct b x)=signAct b (signAct a x) := by
  rw [sign_compose,sign_compose,Nat.add_comm]

theorem sign_neg {K : Type} [Coeff K] (a : Nat) (x : K) :
    signAct a (-x)=-(signAct a x) := by
  unfold signAct; split <;> rfl

def twist {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+1))) :
    ModuleVec K (Bits (m+1)) := fun s => signAct (exteriorDegree s) (x s)

theorem twist_twist {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+1))) :
    twist (twist x)=x := by
  funext s; exact sign_invol _ _

theorem twist_sub {K : Type} [Coeff K] {m : Nat} (x y : ModuleVec K (Bits (m+1))) :
    twist (vsub x y)=vsub (twist x) (twist y) := by
  funext s; exact sign_sub _ _ _

theorem twist_zero {K : Type} [Coeff K] {m : Nat} :
    twist (vzero : ModuleVec K (Bits (m+1)))=vzero := by
  funext s; exact sign_zero _

theorem twist_term_zero {K : Type} [Coeff K] {m : Nat} (P : Bits (m+1) → Prop)
    (x : ModuleVec K (Bits (m+1))) (s : Bits (m+1)) :
    term P (twist x) s (smallZero m)=
      signAct (exteriorDegree s) (term P x s (smallZero m)) := by
  unfold term twist
  split
  · rw [ext_clear_zero,sign_comm]
  · rw [sign_zero]

theorem twist_term_ext {K : Type} [Coeff K] {m : Nat} (P : Bits (m+1) → Prop)
    (x : ModuleVec K (Bits (m+1))) (s : Bits (m+1)) (i : Fin m) :
    term P (twist x) s (newExt i)=
      -(signAct (exteriorDegree s) (term P x s (newExt i))) := by
  unfold term twist
  split
  · rename_i h
    rw [sign_comm,ext_clear_ext s i h.2.1,sign_flip,Coeff.negNeg]
  · rw [sign_zero,Coeff.negZero]

def descend {K : Type} [Coeff K] {m : Nat} (x : ModuleVec K (Bits (m+3))) :
    ModuleVec K (Bits (m+1)) := twist (pullReduced x)

theorem descend_sub {K : Type} [Coeff K] {m : Nat} (x y : ModuleVec K (Bits (m+3))) :
    descend (vsub x y)=vsub (descend x) (descend y) :=
  twist_sub _ _

theorem descend_zero {K : Type} [Coeff K] {m : Nat} :
    descend (vzero : ModuleVec K (Bits (m+3)))=vzero := twist_zero

theorem descend_commutes {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x : ModuleVec K (Bits (m+3))}
    (hx : (mixedCancellation m R hR).Reduced x) :
    descend (cubeD (WeightValid (mixedConstraints m R)) x)=
      cubeD (WeightValid (R.map collapseConstraint)) (descend x) := by
  funext s
  change signAct (exteriorDegree s) (pullReduced (cubeD _ x) s)=cubeD _ (twist (pullReduced x)) s
  rw [compressed_formula m R hR x s,first_term_reduced m R hR hx s,sign_sub,sign_sum]
  unfold cubeD
  rw [new_range,sumK,sumK_map,twist_term_zero]
  rw [sumK_congr (g := fun i => -(signAct (exteriorDegree s)
    (term (WeightValid (R.map collapseConstraint)) (pullReduced x) s (newExt i)))) _
    (fun i _ => twist_term_ext _ _ _ i),sumK_neg]
  rfl

theorem descend_supported {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x : ModuleVec K (Bits (m+3))}
    (hx : Supported (WeightValid (mixedConstraints m R)) x) :
    Supported (WeightValid (R.map collapseConstraint)) (descend x) := by
  intro s hs
  have hV : ¬WeightValid (mixedConstraints m R) (expandBits s) :=
    fun h => hs ((collapse_valid R hR s).mp h)
  unfold descend twist pullReduced
  rw [hx _ hV,sign_zero]

theorem descend_degree {K : Type} [Coeff K] {m d : Nat}
    {x : ModuleVec K (Bits (m+3))} (hx : Homogeneous (d+1) x) :
    Homogeneous d (descend x) := by
  intro s hs
  unfold descend twist pullReduced
  have hh := degree_expand s
  rw [hx _ (by omega),sign_zero]

theorem descend_injective {K : Type} [Coeff K] (m : Nat) (R : List (Constraint (m+3)))
    (hR : OutsideMiddle m R) {x y : ModuleVec K (Bits (m+3))}
    (hx : (mixedCancellation m R hR).Reduced x) (hy : (mixedCancellation m R hR).Reduced y)
    (hxS : Supported (WeightValid (mixedConstraints m R)) x)
    (hyS : Supported (WeightValid (mixedConstraints m R)) y)
    (he : descend x=descend y) : x=y := by
  apply reduced_AB_injective m R hR hx hy hxS hyS
  intro s hs
  have hh := congrFun (congrArg twist he) (collapseBits s)
  change twist (twist (pullReduced x)) (collapseBits s)=twist (twist (pullReduced y)) (collapseBits s) at hh
  rw [twist_twist,twist_twist] at hh
  simpa only [pullReduced,expand_collapse hs] using hh

#print axioms descend_commutes
end Granular
