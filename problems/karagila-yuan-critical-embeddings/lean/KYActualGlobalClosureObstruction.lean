import KYActualRowClosedObstruction
import KYActualSourceCriticalKernel
import KYRankImage

/-! Exact native global obstruction for a genuine class embedding with
a W-admitted set restriction. Class closure is invoked only on the
actual low-rank selected-row sequence. -/

namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Filter Set
open KaragilaYuan KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows ActionPresentation
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.CriticalSentenceParts
open KYGroundModel.RankImage KYFinalRank
open scoped FirstOrder Classical
universe u
variable {κ : Cardinal.{u}} {Q : Type u}

theorem actualSource_no_globally_closed_genuine_embedding
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U)
    (F : Set (GroundCondition κ)) (gF : OrdinaryGeneric (actualSource (κ := κ)) F)
    (T : CodedGround Q) (MT : GroundModelZF T)
    (e : GroundType (actualSourceMembershipCarrier F) → GroundType T)
    (elem : ∀ {n : ℕ} (φ : InternalLos.Formula n),
      ∀ env : Fin n → GroundType (actualSourceMembershipCarrier F),
        InternalLos.realize GroundMem φ env ↔ InternalLos.realize GroundMem φ (e ∘ env))
    (K d g : GroundType (actualSourceMembershipCarrier F))
    (hK : K.val=κ.ord.toZFSet)
    (hD : ∀ x : GroundType (actualSourceMembershipCarrier F),
      x.val∈d.val ↔ x.val.rank≤κ.ord)
    (hGraph : GraphFunction g.val d.val (e d).val)
    (hEdges : ∀ a : (d.val : Set ZFSet.{u}),
      ZFSet.pair a.val (e (admittedMember (actualSourceMembershipCarrier F) d a)).val∈g.val)
    (hFix : ∀ β<κ.ord, ZFSet.pair β.toZFSet β.toZFSet∈g.val)
    (hMove : ∃ y, y≠κ.ord.toZFSet ∧ ZFSet.pair κ.ord.toZFSet y∈g.val) :
    ¬ RelativeCountablyClosed (actualWSet (actualSource (κ := κ)) F) T.ground := by
  let S := actualSourceMembershipCarrier F
  have hθ : ((e d).val : Set ZFSet.{u}) = rankPart T.ground (e K).val.rank :=
    (image_rank_domain S T (actualSourceMembershipCarrier_model F gF) MT e elem K d
      (hK.symm ▸ ZFSet.isOrdinal_toZFSet _) (fun x => by simpa only [hK,Ordinal.rank_toZFSet] using hD x)).2
  obtain ⟨r,hr,her⟩ := image_set_restriction S T e elem d
  have hids (a : (d.val : Set ZFSet.{u})) (b : ((e d).val : Set ZFSet.{u}))
      (hb : ZFSet.pair a.val b.val∈g.val) : b=r a := by
    have hb' : ZFSet.pair a.val (r a).val∈g.val := (hr a).symm ▸ hEdges a
    exact Subtype.ext (hGraph.single _ _ _ hb hb')
  have hE := elementarySetGraph_of_function_and_fullAgreement hGraph
    (fullGraphAgreement_of_map r hids her)
  have hdom : (d.val : Set ZFSet.{u}) = rankPart S.ground κ.ord := by
    ext x
    constructor
    · intro hx
      exact ⟨S.transitive hx d.property,(hD ⟨x,S.transitive hx d.property⟩).mp hx⟩
    · exact fun ⟨hx,hr⟩ => (hD ⟨x,hx⟩).mpr hr
  rw [hdom,hθ] at hE
  exact actualSource_no_globalClosed_for_W_rankGraph U hκ hc nonnull normal F gF
    T.ground (fun _ _ ha hb => T.transitive ha hb) (e K).val.rank g.val g.property
    ⟨hE,hFix,hMove⟩

#print axioms actualSource_no_globally_closed_genuine_embedding

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
