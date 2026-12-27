import KYPriorOwnedAmenability
import KYPriorGlobalPositive

/-! Actual positive global ultrapower over a genuine prior-ground lift.
Neither the measured ordinal nor the forcing filter is assumed ambient. -/
namespace KYGroundModel.ForcingTransfer.RelativeSeed

open Set KYGroundModel.GroundDischarge KYGroundModel.BoundedUltrapower KYGroundModel.PriorTailSlice
open KYGroundModel.ActualPriorGroundCollapse KYGroundModel.Positive
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.WBaseClosure KYForcingNames
open UniformSupportChoice.ActualNameBridge (WCountablyComplete)
open KaragilaYuan.InternalLos
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)
open KYFinalRank
open scoped FirstOrder Classical

set_option quotPrecheck false
universe u v w
variable {P R : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}
variable {K Ω m : A.Object}
variable (AC : GroundWellOrdering A.codeGround)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn A.codeGround K m)

local notation "c" => collapse (M:=A.model) AC hΩ hΩK hm
local notation "j₀" => relativeJ (M:=A.model) AC hΩ hΩK hm
variable (targetCarrier : B.carrier = Set.range (collapse (M:=A.model) AC hΩ hΩK hm))
variable (params : ∀ i, (relativeJ (M:=A.model) AC hΩ hΩK hm (A.parameters i)).val = (B.parameters i).val)
local notation "T₀" => ofPriorCollapse AC hΩ hΩK hm targetCarrier params
variable (r₁ : R)
variable (factorCode : ∀ p, ((ofPriorCollapse AC hΩ hΩK hm targetCarrier params).map (A.condition p)).val = B.enc (p,r₁))
variable (F : Set P) (J : Set R) (hr : r₁ ∈ J)
variable (gF : OrdinaryGeneric A F) (gFJ : OrdinaryGeneric B (F ×ˢ J))
local notation "W" => actualWSet A F
local notation "e₀" => pairedLift (T₀) r₁ factorCode F J hr gF gFJ

set_option maxHeartbeats 900000 in
theorem prior_global_positive_from_owned_projection
    (p : P) (hp : p ∈ F) (hfix : ∀ g : G, g • p = p)
    (hfix' : ∀ g : L, g • (p,r₁) = (p,r₁)) (hK : K.val.IsOrdinal)
    (model : ZFSyntax.WModelOfZF (@Mem W))
    (ι : G →* L)
    (projection : A.Object) (projectionFunc : PriorTailSlice.Functional projection.val)
    (projectionExact : ∀ q p, ZFSet.pair (B.enc q) p ∈ projection.val ↔ q.2 ∈ J ∧ p = A.enc q.1)
    (groupCode : ∀ g : G, ((T₀).map (A.context.supports.groupCode g)) = B.context.supports.groupCode (ι g))
    (diagonalAction : ∀ g : G, ∀ a : P × R, ι g • a = (g • a.1,a.2))
    (targetIndex : ∀ n, (B.context.supports.indexCode n).val = natSet n)
    (supportIndex : ∀ n, (A.context.supports.indexCode n).val = natSet n)
    (hChain : Antitone A.chain) (hNorm : ∀ n, (A.chain n).Normal) :
    let K₀ := checkValue A F p hp hfix K
    ∃ U : W,
      (∀ a : W, a.val ∈ U.val ↔ a.val ⊆ K₀.val ∧ K₀.val ∈ (e₀ a).val) ∧
      ∃ N : Set ZFSet.{u}, TransitivePart N ∧
        ZFSyntax.WModelOfZF (fun a b : N => a.val ∈ b.val) ∧
        ∃ e : W ↪ₑ[memLanguage] N,
          (∀ x : W, x.val ∈ K₀.val → (e x).val = x.val) ∧
          ((e K₀).val.IsOrdinal ∧ K₀.val ∈ (e K₀).val ∧ (e K₀).val ≠ K₀.val) ∧
          (∀ d : W, ∃ target graph : W, target.val = (e d).val ∧
            ∀ z, z ∈ graph.val ↔ ∃ a : W, a.val ∈ d.val ∧ z = ZFSet.pair a.val (e a).val) ∧
          GlobalUltrapowerLineage (literalEnumerate K₀.val) K₀ U N e ∧
          ActualInternalUltrafilter K₀ U ∧ WCountablyComplete A.codeGround.arena A.chain F natSet U := by
  have hStage (n : ℕ) (g : G) (hg : g ∈ A.chain n) : ι g ∈ B.chain n :=
    (prior_literal_block_transport (ι:=ι) AC hΩ hΩK hm targetCarrier params supportIndex targetIndex hK
      groupCode n g).1 hg
  have am := prior_amenable_from_owned_projection (ι:=ι) AC hΩ hΩK hm targetCarrier params r₁
    factorCode F J hr gF gFJ projection projectionFunc projectionExact p hp hfix hChain
    groupCode diagonalAction hStage
  exact prior_global_positive_from_paired_lift AC hΩ hΩK hm targetCarrier params r₁ factorCode F J hr gF gFJ
    p hp hfix hfix' hK model am supportIndex hChain hNorm

#print axioms prior_global_positive_from_owned_projection
end KYGroundModel.ForcingTransfer.RelativeSeed
