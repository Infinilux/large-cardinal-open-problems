import KYActualPriorTailSlice
import KYPriorEastonPairedPresentation

/-! Use the exact native owned projection in the already reindexed
physical head × tail presentation. This does not rebuild the factor. -/
namespace KYGroundModel.ForcingTransfer.RelativeSeed
open KYGroundModel.GroundDischarge
open KYGroundModel.PriorEastonPresentation (retype)
open KYGroundModel.PriorEastonForcingCodes (Typed code)
open KYGroundModel.PriorEastonTransport (j actualHighPool)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.PriorTailSlice
open KYFinalRank (ωSet)
open scoped Classical
universe u v w
variable {D : Type u} {C : CodedGround D} {M : GroundModelZF C} {K Ω m : GroundType C}
variable (AC : GroundWellOrdering C)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn C K m)
variable (hK : K.val.IsOrdinal) (Q trace : GroundType C)
local notation "HIGH" => actualHighPool M AC hΩ hΩK hm hK Q
local notation "JP" => j M AC hΩ hΩK hm Q

variable {G : Type v} {L : Type w} [Group G] [Group L] [MulAction G (Typed Q.val)]

theorem prior_owned_projection_reindexed
    (e : Typed Q.val × Typed (HIGH).val ≃o Typed (JP).val)
    (hUnion : ∀ p t, code (e (p,t)) = code p ∪ code t)
    (tail : Set (Typed (HIGH).val))
    (traceExact : ∀ t : Typed (HIGH).val, code t ∈ trace.val ↔ t ∈ tail)
    [MulAction L (Typed Q.val × Typed (HIGH).val)]
    (A : Presentation (Typed Q.val) G)
    (B : Presentation (Typed Q.val × Typed (HIGH).val) L)
    (hA : A.carrier = C.ground) (encA : A.enc = code (Q:=Q.val))
    (encB : ∀ q, B.enc q = code q.1 ∪ code q.2) :
    ∃ projection : A.Object, PriorTailSlice.Functional projection.val ∧
      ∀ q p, ZFSet.pair (B.enc q) p ∈ projection.val ↔ q.2 ∈ tail ∧ p = A.enc q.1 := by
  obtain ⟨L₀,hL,hLe⟩ := actual_prior_owned_projection M AC hΩ hΩK hm hK Q trace e hUnion tail traceExact
  refine ⟨retype hA.symm L₀,hL,?_⟩
  intro q p
  change ZFSet.pair (B.enc q) p ∈ L₀.val ↔ q.2 ∈ tail ∧ p = A.enc q.1
  have hq : B.enc q = code (e q) := (encB q).trans (hUnion q.1 q.2).symm
  rw [hq,hLe,e.symm_apply_apply,encA]

#print axioms prior_owned_projection_reindexed
end KYGroundModel.ForcingTransfer.RelativeSeed
