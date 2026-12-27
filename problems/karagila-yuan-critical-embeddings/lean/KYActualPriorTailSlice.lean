import KYPriorFactorTailSlice
import KYActualPriorFactor
import KYPriorCollapseInPrior

namespace KYGroundModel.PriorTailSlice
open KYForcingNames GroundDischarge GroundHS GroundOrbit
open PriorEastonForcingCodes (Typed code code_mem code_injective code_surjective codeGround)
open PriorEastonTransport (liftedGround liftedZF j actualHighPool actual_prior_factor)
open ActualPriorGroundCollapse (lifted_ground_subset_prior)
open PriorGroundUltrapower (GroundWellOrdering)
open UltrapowerSentence (NormalOn)
open scoped Classical

set_option Elab.async false
set_option maxHeartbeats 3000000

universe u
variable {P : Type u} {C : CodedGround P} (M : GroundModelZF C)
variable {K Ω U : GroundType C}
variable (AC : GroundWellOrdering C) (hΩ : Ω.val = KYFinalRank.ωSet)
variable (hΩK : Ω.val ∈ K.val) (hU : NormalOn C K U)

local notation "V₁" => liftedGround M AC hΩ hΩK hU
local notation "J" => j M AC hΩ hΩK hU
local notation "T" => GroundType C

/-- The actual high pool and lifted condition pool are members of the
proper prior ground. The conditional projection is formed in that
ground, using the same exact literal factor. -/
theorem actual_prior_owned_projection (hK : K.val.IsOrdinal) (Q S : T)
    (e : Typed Q.val × Typed (actualHighPool M AC hΩ hΩK hU hK Q).val ≃o Typed (J Q).val)
    (hUnion : ∀ p t, code (e (p,t)) = code p ∪ code t)
    (H : Set (Typed (actualHighPool M AC hΩ hΩK hU hK Q).val))
    (hH : ∀ t : Typed (actualHighPool M AC hΩ hΩK hU hK Q).val, code t ∈ S.val ↔ t ∈ H) :
    ∃ L : T, Functional L.val ∧ ∀ q : Typed (J Q).val, ∀ p : ZFSet.{u},
      ZFSet.pair (code q) p ∈ L.val ↔ (e.symm q).2 ∈ H ∧ p = code (e.symm q).1 :=
  let hg := lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU
  let B : T := ⟨(actualHighPool M AC hΩ hΩK hU hK Q).val,
    hg (actualHighPool M AC hΩ hΩK hU hK Q).property⟩
  let E : T := ⟨(J Q).val,hg (J Q).property⟩
  exists_owned_projection C M Q B E S e.toEquiv hUnion H hH

/-- Exact proper-ground admission for a target root from the actual
relative ultrapower. The supplied union factor can be the very same
factor used for forcing transfer and the generic product. -/
theorem actual_prior_tail_slice (hK : K.val.IsOrdinal) (Q S : T)
    (e : Typed Q.val × Typed (actualHighPool M AC hΩ hΩK hU hK Q).val ≃o Typed (J Q).val)
    (hUnion : ∀ p t, code (e (p,t)) = code p ∪ code t)
    (H : Set (Typed (actualHighPool M AC hΩ hΩK hU hK Q).val))
    (hH : ∀ t : Typed (actualHighPool M AC hΩ hΩK hU hK Q).val, code t ∈ S.val ↔ t ∈ H)
    (a : GroundType V₁) {x : Name (Typed (J Q).val)}
    (ha : CanonicalDecoder.decode (code (Q:=(J Q).val)) code_injective a.val = some x) :
    ∃ s : GroundType (codeGround C Q),
      (codeGround C Q).decode s.val = some (conditional e.symm H x) ∧
      ∀ F : Set (Typed Q.val), Name.val F (conditional e.symm H x) =
        Name.val (e '' (F ×ˢ H)) x :=
  let hg := lifted_ground_subset_prior (M:=M) AC hΩ hΩK hU
  let B : T := ⟨(actualHighPool M AC hΩ hΩK hU hK Q).val,
    hg (actualHighPool M AC hΩ hΩK hU hK Q).property⟩
  let E : T := ⟨(J Q).val,hg (J Q).property⟩
  owned_factor_tail_slice C M Q B E S e.toEquiv hUnion H hH ⟨a.val,hg a.property⟩ ha

#print axioms actual_prior_owned_projection
#print axioms actual_prior_tail_slice
end KYGroundModel.PriorTailSlice

