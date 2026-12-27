import KYPriorEastonTransport

/-! Every element of the actual relative ultrapower collapse is
a literal set of the original proper transitive ground. The proof
uses the actual bounded raw representative pool and its internally
coded membership recursion. Repeated representatives are allowed. -/
namespace KYGroundModel.ActualPriorGroundCollapse

open Set
open GroundDischarge GroundRelationRecursion
open PriorGroundUltrapower (GroundWellOrdering reducedMem)
open UltrapowerSentence (NormalOn)
open KYFinalRank (ωSet)
open scoped Classical

universe u
variable {P : Type u} {C : CodedGround P} {M : GroundModelZF C}
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

set_option maxHeartbeats 480000 in
/-- Bound the values of an actual representative by a transitive
prior set B. The predecessor-closed raw pool of B-valued functions
has an internally coded recursion. Its values agree with the
genuine external collapse, including at multiply named classes. -/
theorem collapse_in_prior_ground (x : Ult K M U hU) :
    collapse (M:=M) AC hΩ hΩK hU x ∈ C.ground := by
  let c := collapse (M:=M) AC hΩ hΩK hU
  obtain ⟨f,hf⟩ := cls_surjective (M:=M) hU x
  let d : GroundType C := ⟨∅,empty_ground C M⟩
  obtain ⟨B,hB,hd,hfB⟩ := bound_range f d
  obtain ⟨E,R,G,hE,hR,hG,hWF⟩ :=
    ActualBoundedGroundUltrapower.actual_bounded_rank C M AC Ω K U B hΩ hΩK hU
  let Raw := {a : GroundType C // a.val ∈ E.val}
  let read (a : Raw) : FunCode K M := decodeGraph ((hE a.val).mp a.property)
  let represent (a : Raw) : Ult K M U hU := cls hU (read a)
  have cmp (a b : Raw) : Edge C R a.val b.val ↔
      reducedMem (M:=M) (measure M hU) (represent a) (represent b) := by
    have bridge := cls_mem_iff_LargeComparison hU (read a) (read b) a.val b.val
      (decodeGraph_read ((hE a.val).mp a.property))
      (decodeGraph_read ((hE b.val).mp b.property))
    exact (hR a.val b.val).trans
      ⟨fun hr => bridge.mpr hr.2.2,fun hr => ⟨a.property,b.property,bridge.mp hr⟩⟩
  have identify (a : Raw) : ∀ v : GroundType C, Edge C G a.val v →
      c (represent a) = v.val := by
    induction a using hWF.induction with
    | h a ih =>
      intro v hv
      ext z
      constructor
      · intro hz
        have hz' : z ∈ Set.range c := collapse_transitive AC hΩ hΩK hU hz ⟨represent a,rfl⟩
        obtain ⟨y,hy⟩ := hz'
        have hyMem : c y ∈ c (represent a) := by
          rw [hy]
          exact hz
        have hya : reducedMem (M:=M) (measure M hU) y (represent a) :=
          (collapse_mem AC hΩ hΩK hU y (represent a)).mp hyMem
        obtain ⟨b,hb,hby⟩ := predecessor_inBound hU y B d a.val hd hB
          ((hE a.val).mp a.property) hya
        let b' : Raw := ⟨b,(hE b).mpr hb⟩
        have eq : represent b' = y := hby
        have edge := (cmp b' a).mpr (eq.symm ▸ hya)
        obtain ⟨w,hw⟩ := hG.total b b'.property
        have ew : w.val = z := (ih b' edge w hw).symm.trans ((congrArg c eq).trans hy)
        exact ew ▸ (hG.step a.val v a.property hv w).mpr ⟨b,b'.property,edge,hw⟩
      · intro hz
        let z' : GroundType C := ⟨z,C.transitive hz v.property⟩
        obtain ⟨b,hb,edge,val⟩ := (hG.step a.val v a.property hv z').mp hz
        let b' : Raw := ⟨b,hb⟩
        have he := ih b' edge z' val
        change z'.val ∈ c (represent a)
        rw [← he]
        exact (collapse_mem AC hΩ hΩK hU (represent b') (represent a)).mpr ((cmp b' a).mp edge)
  obtain ⟨a,ha,he⟩ := all_inBound_cls hU f B d hd hfB
  let a' : Raw := ⟨a,(hE a).mpr ha⟩
  obtain ⟨v,hv⟩ := hG.total a a'.property
  have ex : represent a' = x := he.trans hf
  have ev : c x = v.val := ex ▸ identify a' v hv
  change c x ∈ C.ground
  rw [ev]
  exact v.property

theorem lifted_ground_subset_prior :
    (PriorEastonTransport.liftedGround M AC hΩ hΩK hU).ground ⊆ C.ground := by
  rintro _ ⟨x,rfl⟩
  exact collapse_in_prior_ground AC hΩ hΩK hU x

#print axioms collapse_in_prior_ground
#print axioms lifted_ground_subset_prior
end KYGroundModel.ActualPriorGroundCollapse
