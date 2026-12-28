import SortLogicAssignmentRenaming
import RankedTruthBisimulation

/-!
The image vocabulary may contain labels not in the pointwise image of
the old vocabulary. Actual assignments are related by restriction
along the injection of old labels, rather than an incorrect assertion
that their complete assignment sets are bijective.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M) (hE : Extensional M)

set_predicate SL_match_d / sl_match_m (F a a') in M using I :=
  ⟪∀ v v' z, Formula.satisfies_orderedPairMem_iff(v,v',F) →
    (Formula.satisfies_orderedPairMem_iff(v,z,a) ↔ Formula.satisfies_orderedPairMem_iff(v',z,a'))⟫

theoremₛ sl_matching_relation_exists_l (Z : M.Models ZF) {F As As'} :
    ∃ G, ∀ a a', M.PairMember I a a' G ↔ M.mem a As ∧ M.mem a' As' ∧ SL_match_d I F a a' := by
  obtainₛ B,hB := ⟪As × As'⟫ using I
  obtainₛ G,hG := ⟪q∈B | ∃ a a', OrderedPairConvention.Interpretation.satisfies_code_iff(q,a,a') ∧
    SL_match_d(F,a,a')⟫ using I
  refine ⟨G,fun a a' => ?_⟩
  constructor
  · rintro ⟨q,hq,hqG⟩
    obtain_dep ⟨hBq,b,b',hqb,h⟩ := (hG q).mp hqG
    obtain_dep ⟨x,hx,y,hy,hq'⟩ := (hB q).mp hBq
    obtain ⟨rfl,rfl⟩ := I.injective hq hqb
    obtain ⟨rfl,rfl⟩ := I.injective hq hq'
    exact ⟨hx,hy,h⟩
  · rintro ⟨ha,ha',h⟩
    obtain_dep ⟨q,hq⟩ := I.total a a'
    exact ⟨q,hq,(hG q).mpr ⟨(hB q).mpr ⟨a,ha,a',ha',hq⟩,a,a',hq,h⟩⟩

/-- Restrict any target assignment to its actual values on the old
labels, using native Separation of the old permission graph. -/
theoremₛ sl_restrict_assignment_l (Z : M.Models ZF) {P P' F a'}
    (hF : M.IsSetFunction I F)
    (hP : M.IsSetRelation I P) (ha' : SL_typed_assignment_d I P' a')
    (perm : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z P ↔ M.PairMember I v' z P')) :
    ∃ a, SL_typed_assignment_d I P a ∧ SL_match_d I F a a' := by
  obtainₛ a,ha := ⟪q∈P | ∃ v z v', OrderedPairConvention.Interpretation.satisfies_code_iff(q,v,z) ∧
    Formula.satisfies_orderedPairMem_iff(v,v',F) ∧ Formula.satisfies_orderedPairMem_iff(v',z,a')⟫ using I
  have read (v z : M.Domain) : M.PairMember I v z a ↔ ∃ v', M.PairMember I v v' F ∧ M.PairMember I v' z a' := by
    constructor
    · rintro ⟨q,hq,hqa⟩
      obtain_dep ⟨_,x,y,v',hq',hv,hy⟩ := (ha q).mp hqa
      obtain ⟨rfl,rfl⟩ := I.injective hq hq'
      exact ⟨v',hv,hy⟩
    · rintro ⟨v',hv,q,hq,hqa⟩
      have p' : M.PairMember I v' z P' := ⟨q,hq,ha'.2 q hqa⟩
      obtain_dep ⟨q',hq',hqP⟩ := (perm v v' z hv).mpr p'
      exact ⟨q',hq',(ha q').mpr ⟨hqP,v,z,v',hq',hv,q,hq,hqa⟩⟩
  have sub : M.MemberSubset a P := fun q hq => ((ha q).mp hq).1
  have fn : M.IsSetFunction I a := by
    refine ⟨fun q hq => hP q (sub q hq),fun v z w hz hw => ?_⟩
    obtain_dep ⟨v',hv,hz'⟩ := (read v z).mp hz
    obtain_dep ⟨u',hu,hw'⟩ := (read v w).mp hw
    have eq := hF.2 v u' v' hu hv
    subst u'
    exact ha'.1.2 v' z w hz' hw'
  refine ⟨a,⟨fn,sub⟩,fun v v' z hv => ?_⟩
  constructor
  · intro h
    obtain_dep ⟨u',hu,hz⟩ := (read v z).mp h
    exact (hF.2 v u' v' hu hv) ▸ hz
  · intro h
    exact (read v z).mpr ⟨v',hv,h⟩

/-- A matched ordinary parameter update can always be made on the
target by updating the corresponding variable and keeping every
extra (irrelevant) target label unchanged. -/
theoremₛ sl_match_update_forward_l (Z : M.Models ZF) {P P' F a a' b v v'}
    (hF : M.IsSetFunction I F) (inj : M.IsSetInjective I F)
    (hP' : M.IsSetRelation I P') (ha' : SL_typed_assignment_d I P' a')
    (ma : SL_match_d I F a a') (hv : M.PairMember I v v' F)
    (perm : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z P ↔ M.PairMember I v' z P'))
    (update : SL_update_d I P a b v) :
    ∃ b', SL_typed_assignment_d I P' b' ∧ SL_update_d I P' a' b' v' ∧ SL_match_d I F b b' := by
  obtain_dep ⟨_,_,z,hz,read⟩ := update
  have hz' := (perm v v' z hv).mp hz
  obtain_dep ⟨b',hb',read'⟩ := sl_update_exists I Z hP' ha' hz'
  refine ⟨b',hb',⟨ha',hb',z,hz',read'⟩,fun u u' y hu => ?_⟩
  have eq : u=v ↔ u'=v' :=
    ⟨fun h => hF.2 v u' v' (h ▸ hu) hv,fun h => inj u v v' (h ▸ hu) hv⟩
  rw [read,read',eq,ma u u' y hu]

theoremₛ sl_match_update_backward_l (Z : M.Models ZF) {P P' F a a' b' v v'}
    (hF : M.IsSetFunction I F) (inj : M.IsSetInjective I F)
    (hP : M.IsSetRelation I P) (ha : SL_typed_assignment_d I P a)
    (ma : SL_match_d I F a a') (hv : M.PairMember I v v' F)
    (perm : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z P ↔ M.PairMember I v' z P'))
    (update : SL_update_d I P' a' b' v') :
    ∃ b, SL_typed_assignment_d I P b ∧ SL_update_d I P a b v ∧ SL_match_d I F b b' := by
  obtain_dep ⟨_,_,z,hz',read'⟩ := update
  have hz := (perm v v' z hv).mpr hz'
  obtain_dep ⟨b,hb,read⟩ := sl_update_exists I Z hP ha hz
  refine ⟨b,hb,⟨ha,hb,z,hz,read⟩,fun u u' y hu => ?_⟩
  have eq : u=v ↔ u'=v' :=
    ⟨fun h => hF.2 v u' v' (h ▸ hu) hv,fun h => inj u v v' (h ▸ hu) hv⟩
  rw [read,read',eq,ma u u' y hu]
  exact or_congr Iff.rfl (and_congr (not_congr eq) Iff.rfl)

/-- Two-variable variants are exactly the result of two successive
updates to their specified values; this also handles the case v=w. -/
theoremₛ sl_variant2_as_updates_l (Z : M.Models ZF) {P a b v w x y}
    (hP : M.IsSetRelation I P) (h : SL_variant2_d I P a b v w x y) :
    ∃ d, SL_update_d I P a d v ∧ M.PairMember I v x d ∧
      SL_update_d I P d b w ∧ M.PairMember I w y b := by
  have ha := h.1
  have hb := h.2.1
  have hv := h.2.2.1
  have hw := h.2.2.2.1
  have px : M.PairMember I v x P := by
    obtain ⟨q,hq,hqb⟩ := hv
    exact ⟨q,hq,hb.2 q hqb⟩
  have py : M.PairMember I w y P := by
    obtain ⟨q,hq,hqb⟩ := hw
    exact ⟨q,hq,hb.2 q hqb⟩
  obtain_dep ⟨d,hd,read⟩ := sl_update_exists I Z hP ha px
  refine ⟨d,⟨ha,hd,x,px,read⟩,(read v x).mpr (Or.inl ⟨rfl,rfl⟩),⟨hd,hb,y,py,?_⟩,hw⟩
  intro u z
  by_cases eu : u=w
  · subst u
    exact ⟨fun hz => Or.inl ⟨rfl,hb.1.2 w z y hz hw⟩,
      fun hz => hz.elim (fun h => h.2.symm ▸ hw) (fun h => False.elim (h.1 rfl))⟩
  · have readB : M.PairMember I u z b ↔ M.PairMember I u z d := by
      by_cases e : u=v
      · subst u
        exact ⟨fun hz => (read v z).mpr (Or.inl ⟨rfl,hb.1.2 v z x hz hv⟩),
          fun hz => by
            rcases (read v z).mp hz with h|h
            · exact h.2.symm ▸ hv
            · exact False.elim (h.1 rfl)⟩
      · exact (h.2.2.2.2 u z e eu).trans ((read u z).trans
          ⟨fun h => h.elim (fun h => False.elim (e h.1)) And.right,fun h => Or.inr ⟨e,h⟩⟩).symm
    exact readB.trans ⟨fun h => Or.inr ⟨eu,h⟩,fun h => h.elim (fun h => False.elim (eu h.1)) And.right⟩

/-- Back-and-forth for the WF simultaneous variants follows from the
two actual ordinary updates, with the same two selected values. -/
theoremₛ sl_match_variant2_forward_l (Z : M.Models ZF) {P P' F a a' b v v' w w' x y}
    (hF : M.IsSetFunction I F) (inj : M.IsSetInjective I F)
    (hP : M.IsSetRelation I P) (hP' : M.IsSetRelation I P')
    (ha' : SL_typed_assignment_d I P' a')
    (ma : SL_match_d I F a a') (hv : M.PairMember I v v' F) (hw : M.PairMember I w w' F)
    (perm : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z P ↔ M.PairMember I v' z P'))
    (h : SL_variant2_d I P a b v w x y) :
    ∃ b', SL_typed_assignment_d I P' b' ∧ SL_variant2_d I P' a' b' v' w' x y ∧ SL_match_d I F b b' := by
  obtain_dep ⟨d,hd,_,hb,_⟩ := sl_variant2_as_updates_l I Z hP h
  obtain_dep ⟨d',hd',ud,md⟩ := sl_match_update_forward_l I Z hF inj hP' ha' ma hv perm hd
  obtain_dep ⟨b',hb',ub,mb⟩ := sl_match_update_forward_l I Z hF inj hP' hd' md hw perm hb
  refine ⟨b',hb',⟨ha',hb',(mb v v' x hv).mp h.2.2.1,
    (mb w w' y hw).mp h.2.2.2.1,?_⟩,mb⟩
  intro u z hnv hnw
  obtain_dep ⟨_,_,x',_,r1⟩ := ud
  obtain_dep ⟨_,_,y',_,r2⟩ := ub
  rw [r2,r1]
  exact ⟨fun h => h.elim (fun h => False.elim (hnw h.1))
    (fun h => h.2.elim (fun h => False.elim (hnv h.1)) And.right),
    fun h => Or.inr ⟨hnw,Or.inr ⟨hnv,h⟩⟩⟩

theoremₛ sl_match_variant2_backward_l (Z : M.Models ZF) {P P' F a a' b' v v' w w' x y}
    (hF : M.IsSetFunction I F) (inj : M.IsSetInjective I F)
    (hP : M.IsSetRelation I P) (hP' : M.IsSetRelation I P')
    (ha : SL_typed_assignment_d I P a)
    (ma : SL_match_d I F a a') (hv : M.PairMember I v v' F) (hw : M.PairMember I w w' F)
    (perm : ∀ v v' z, M.PairMember I v v' F →
      (M.PairMember I v z P ↔ M.PairMember I v' z P'))
    (h : SL_variant2_d I P' a' b' v' w' x y) :
    ∃ b, SL_typed_assignment_d I P b ∧ SL_variant2_d I P a b v w x y ∧ SL_match_d I F b b' := by
  obtain_dep ⟨d',hd',_,hb',_⟩ := sl_variant2_as_updates_l I Z hP' h
  obtain_dep ⟨d,hd,ud,md⟩ := sl_match_update_backward_l I Z hF inj hP ha ma hv perm hd'
  obtain_dep ⟨b,hb,ub,mb⟩ := sl_match_update_backward_l I Z hF inj hP hd md hw perm hb'
  refine ⟨b,hb,⟨ha,hb,(mb v v' x hv).mpr h.2.2.1,
    (mb w w' y hw).mpr h.2.2.2.1,?_⟩,mb⟩
  intro u z hnv hnw
  obtain_dep ⟨_,_,x',_,r1⟩ := ud
  obtain_dep ⟨_,_,y',_,r2⟩ := ub
  rw [r2,r1]
  exact ⟨fun h => h.elim (fun h => False.elim (hnw h.1))
    (fun h => h.2.elim (fun h => False.elim (hnv h.1)) And.right),
    fun h => Or.inr ⟨hnw,Or.inr ⟨hnv,h⟩⟩⟩

/-- Lift an arbitrary expanded source assignment to the image model,
preserving every previously assigned extra image label. The new
matched values are taken exactly from the source assignment. -/
theoremₛ sl_match_extension_forward_l (Z : M.Models ZF)
    {H P' Pnew Pnew' a a' b}
    (inj : M.IsSetInjective I H)
    (hP' : M.IsSetRelation I Pnew')
    (ha' : SL_typed_assignment_d I P' a')
    (hb : SL_typed_assignment_d I Pnew b)
    (ma : SL_match_d I H a a')
    (subOld : M.MemberSubset P' Pnew')
    (sub : M.MemberSubset a b)
    (perm : ∀ v v' z, M.PairMember I v v' H →
      (M.PairMember I v z Pnew ↔ M.PairMember I v' z Pnew')) :
    ∃ b', SL_typed_assignment_d I Pnew' b' ∧
      M.MemberSubset a' b' ∧ SL_match_d I H b b' := by
  obtainₛ b',hb' := ⟪q∈Pnew' | ∃ v' z, OrderedPairConvention.Interpretation.satisfies_code_iff(q,v',z) ∧
    ((∃ v, Formula.satisfies_orderedPairMem_iff(v,v',H) ∧ Formula.satisfies_orderedPairMem_iff(v,z,b)) ∨
      ((¬ ∃ v, Formula.satisfies_orderedPairMem_iff(v,v',H)) ∧
        Formula.satisfies_orderedPairMem_iff(v',z,a')))⟫ using I
  have read (v' z : M.Domain) : M.PairMember I v' z b' ↔
      (∃ v, M.PairMember I v v' H ∧ M.PairMember I v z b) ∨
      ((¬∃ v, M.PairMember I v v' H) ∧ M.PairMember I v' z a') := by
    constructor
    · rintro ⟨q,hq,hqb⟩
      obtain_dep ⟨_,u,w,hq',h⟩ := (hb' q).mp hqb
      obtain ⟨rfl,rfl⟩ := I.injective hq hq'
      exact h
    · intro h
      have hp : M.PairMember I v' z Pnew' := by
        rcases h with ⟨v,hv,q,hq,hqb⟩|⟨_,q,hq,hqa⟩
        · exact (perm v v' z hv).mp ⟨q,hq,hb.2 q hqb⟩
        · exact ⟨q,hq,subOld q (ha'.2 q hqa)⟩
      obtain_dep ⟨q,hq,hqP⟩ := hp
      exact ⟨q,hq,(hb' q).mpr ⟨hqP,v',z,hq,h⟩⟩
  have subP : M.MemberSubset b' Pnew' := fun q h => ((hb' q).mp h).1
  have fn : M.IsSetFunction I b' := by
    refine ⟨fun q h => hP' q (subP q h),fun v' z w hz hw => ?_⟩
    rcases (read v' z).mp hz with ⟨v,hv,hz⟩|⟨hn,hz⟩ <;>
      rcases (read v' w).mp hw with ⟨u,hu,hw⟩|⟨hm,hw⟩
    · have eq := inj u v v' hu hv
      subst u
      exact hb.1.2 v z w hz hw
    · exact False.elim (hm ⟨v,hv⟩)
    · exact False.elim (hn ⟨u,hu⟩)
    · exact ha'.1.2 v' z w hz hw
  refine ⟨b',⟨fn,subP⟩,?_,fun v v' z hv => ?_⟩
  · intro q hqa
    obtain_dep ⟨u,z,hq⟩ := ha'.1.1 q hqa
    have hz : M.PairMember I u z a' := ⟨q,hq,hqa⟩
    have h : M.PairMember I u z b' := by
      by_cases hm : ∃ v, M.PairMember I v u H
      · obtain_dep ⟨v,hv⟩ := hm
        obtain_dep ⟨q0,hq0,hqa0⟩ := (ma v u z hv).mpr hz
        exact (read u z).mpr (Or.inl ⟨v,hv,q0,hq0,sub q0 hqa0⟩)
      · exact (read u z).mpr (Or.inr ⟨hm,hz⟩)
    obtain_dep ⟨q',hq',hq'B⟩ := h
    exact (I.unique hq' hq) ▸ hq'B
  · constructor
    · intro hz
      exact (read v' z).mpr (Or.inl ⟨v,hv,hz⟩)
    · intro hz
      rcases (read v' z).mp hz with ⟨u,hu,hz⟩|⟨hn,_⟩
      · exact (inj u v v' hu hv) ▸ hz
      · exact False.elim (hn ⟨v,hv⟩)

/-- Restrict a genuine expanded image assignment and retain all old
source assignments. This is the reverse expansion witness. -/
theoremₛ sl_match_extension_backward_l (Z : M.Models ZF)
    {H P Pnew Pnew' a a' b'}
    (hH : M.IsSetFunction I H) (hP : M.IsSetRelation I Pnew)
    (ha : SL_typed_assignment_d I P a)
    (hb' : SL_typed_assignment_d I Pnew' b')
    (ma : SL_match_d I H a a')
    (sub : M.MemberSubset a' b')
    (cover : ∀ v z, M.PairMember I v z P → ∃ v', M.PairMember I v v' H)
    (perm : ∀ v v' z, M.PairMember I v v' H →
      (M.PairMember I v z Pnew ↔ M.PairMember I v' z Pnew')) :
    ∃ b, SL_typed_assignment_d I Pnew b ∧
      M.MemberSubset a b ∧ SL_match_d I H b b' := by
  obtain_dep ⟨b,hb,mb⟩ := sl_restrict_assignment_l I Z hH hP hb' perm
  refine ⟨b,hb,?_,mb⟩
  intro q hqa
  obtain_dep ⟨v,z,hq⟩ := ha.1.1 q hqa
  obtain_dep ⟨v',hv⟩ := cover v z ⟨q,hq,ha.2 q hqa⟩
  obtain_dep ⟨q',hq',hqa'⟩ := (ma v v' z hv).mp ⟨q,hq,hqa⟩
  obtain_dep ⟨q0,hq0,hqb⟩ := (mb v v' z hv).mpr ⟨q',hq',sub q' hqa'⟩
  exact (I.unique hq0 hq) ▸ hqb

#print axioms sl_matching_relation_exists_l
#print axioms sl_restrict_assignment_l
#print axioms sl_match_update_forward_l
#print axioms sl_match_update_backward_l
#print axioms sl_match_variant2_forward_l
#print axioms sl_match_variant2_backward_l
#print axioms sl_match_extension_forward_l
#print axioms sl_match_extension_backward_l
end YesMetaZFC.SetTheory.Internal
