import KYPriorRelativeSeedCore

set_option quotPrecheck false

/-! Identify the supplied presentation transport with the exact diagonal of
the actual, prior-internal ground ultrapower. K's literal seed and lower
ordinal fixation come from KYPriorLiteralSeed, not from ambient cardinality. -/
namespace KYGroundModel.ForcingTransfer.RelativeSeed

open Set
open GroundDischarge BoundedUltrapower
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYGroundModel.WBaseClosure KYForcingNames
open KaragilaYuan.InternalLos
open KaragilaYuan.GroundUltrapower.Actual.PosetPresentation (OrdinaryGeneric actualWSet)
open KYFinalRank (ωSet)
open scoped Classical

universe u v w
variable {P R : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}
variable {K Ω m : A.Object}
variable (AC : GroundWellOrdering A.codeGround)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn A.codeGround K m)

local notation "c" => collapse (M:=A.model) AC hΩ hΩK hm
local notation "PriorTarget" => Target (M:=A.model) AC hΩ hΩK hm
local notation "j₀" => relativeJ (M:=A.model) AC hΩ hΩK hm

private def toProductGround (targetCarrier : B.carrier = Set.range c) :
    PriorTarget ≃ B.Object where
  toFun a := ⟨a.val,by
    change a.val ∈ B.carrier
    rw [targetCarrier]
    exact a.property⟩
  invFun a := ⟨a.val,by
    rw [← targetCarrier]
    exact a.property⟩
  left_inv a := Subtype.ext rfl
  right_inv a := Subtype.ext rfl

/-- Exact source-relative analogue of Transport.ofGroundCollapse. Its only
remaining transport obligations are the actual target carrier and the
eleven literal forcing/group/action parameter code equalities. -/
noncomputable def ofPriorCollapse (targetCarrier : B.carrier = Set.range c)
    (params : ∀ i, (j₀ (A.parameters i)).val = (B.parameters i).val) : Transport A B where
  map x := toProductGround AC hΩ hΩK hm targetCarrier (j₀ x)
  elementary := by
    intro n φ ρ
    let ex : PriorTarget ≃ B.Object := toProductGround (B := B) AC hΩ hΩK hm targetCarrier
    have ex_val (x : PriorTarget) : (ex x).val = x.val := rfl
    have h := realize_of_bijective_mem_map
      (R := fun x y : PriorTarget => x.val∈y.val) (S := GroundMem (C:=B.codeGround))
      ex ex.bijective (fun x y => by simp only [GroundMem,ex_val]) φ (fun i => j₀ (ρ i))
    change realize GroundMem φ ρ ↔ realize GroundMem φ (fun i => ex (j₀ (ρ i)))
    exact (relativeJ_elementary (M:=A.model) AC hΩ hΩK hm φ ρ).symm.trans h.symm
  parameters i := Subtype.ext (params i)

@[simp] theorem ofPriorCollapse_value (targetCarrier : B.carrier = Set.range c)
    (params : ∀ i, (j₀ (A.parameters i)).val = (B.parameters i).val) (x : A.Object) :
    ((ofPriorCollapse AC hΩ hΩK hm targetCarrier params).map x).val = (j₀ x).val := rfl

section Core
variable (T : Transport A B) (r₁ : R)
variable (factorCode : ∀ p, (T.map (A.condition p)).val = B.enc (p,r₁))
variable (F : Set P) (J : Set R) (hr : r₁ ∈ J)
variable (gF : OrdinaryGeneric A F) (gFJ : OrdinaryGeneric B (F ×ˢ J))
local notation "W" => actualWSet A F
local notation "Y" => actualWSet B (F ×ˢ J)
local notation "e" => pairedLift T r₁ factorCode F J hr gF gFJ
local notation "N" => Ambient.targetOfZFSet (w_transitive B (F ×ˢ J))

noncomputable def pairedLiftCore (K₀ : W) (seed : Y) (hseed : seed.val ∈ (e K₀).val) :
    LiftCore K₀ N := by
  let closeY := w_transitive B (F ×ˢ J)
  let f := Ambient.targetOfZFSet_equiv closeY
  refine ⟨f ∘ e,?_,f seed,(Ambient.targetOfZFSet_mem closeY seed (e K₀)).2 hseed⟩
  intro n φ env
  exact (realize_of_bijective_mem_map f f.bijective (Ambient.targetOfZFSet_mem closeY) φ
    (fun i => e (env i))).trans (pairedLift_elementary T r₁ factorCode F J hr gF gFJ φ env)

theorem pairedLiftCore_value (K₀ : W) (seed : Y) (hseed : seed.val ∈ (e K₀).val) (a : W) :
    Ambient.toZFSet ((pairedLiftCore T r₁ factorCode F J hr gF gFJ K₀ seed hseed).j a).val =
      (e a).val :=
  Ambient.targetOfZFSet_value (w_transitive B (F ×ˢ J)) (e a)

theorem pairedLiftCore_seed (K₀ : W) (seed : Y) (hseed : seed.val ∈ (e K₀).val) :
    Ambient.toZFSet (pairedLiftCore T r₁ factorCode F J hr gF gFJ K₀ seed hseed).seed.val =
      seed.val :=
  Ambient.targetOfZFSet_value (w_transitive B (F ×ˢ J)) seed

end Core

section Prior
variable (targetCarrier : B.carrier = Set.range (collapse (M:=A.model) AC hΩ hΩK hm))
variable (params : ∀ i, (relativeJ (M:=A.model) AC hΩ hΩK hm (A.parameters i)).val = (B.parameters i).val)
local notation "T₀" => ofPriorCollapse AC hΩ hΩK hm targetCarrier params
variable (r₁ : R)
variable (factorCode : ∀ p, ((ofPriorCollapse AC hΩ hΩK hm targetCarrier params).map (A.condition p)).val = B.enc (p,r₁))
variable (F : Set P) (J : Set R) (hr : r₁ ∈ J)
variable (gF : OrdinaryGeneric A F) (gFJ : OrdinaryGeneric B (F ×ˢ J))
local notation "W" => actualWSet A F
local notation "Y" => actualWSet B (F ×ˢ J)
local notation "e₀" => pairedLift (T₀) r₁ factorCode F J hr gF gFJ
local notation "N" => Ambient.targetOfZFSet (w_transitive B (F ×ˢ J))

set_option maxHeartbeats 850000 in
/-- Given the actual paired presentations, ordinary relative generics and
amenability, recover the actual W measure, the exact lift/seed, and
fixation of every ordinal below the index. The ordinal need not be an
ambient uncountable cardinal. -/
theorem prior_derived_seed_set
    (p : P) (hp : p ∈ F) (hfix : ∀ g : G, g • p = p)
    (hfix' : ∀ g : L, g • (p,r₁) = (p,r₁)) (hK : K.val.IsOrdinal)
    (model : ZFSyntax.WModelOfZF (@Mem W))
    (am : Amenable (T₀) r₁ factorCode F J hr gF gFJ) :
    let K₀ := checkValue A F p hp hfix K
    ∃ Core : LiftCore K₀ N, ∃ measure : W,
      (∀ a : W, a.val ∈ measure.val ↔ a.val ⊆ K₀.val ∧ Ambient.Target.rel N Core.seed (Core.j a)) ∧
      (∀ a : W, Ambient.toZFSet (Core.j a).val = (e₀ a).val) ∧
      Ambient.toZFSet Core.seed.val = K₀.val ∧
      (∀ a : W, a.val ∈ K₀.val → Ambient.toZFSet (Core.j a).val = a.val) := by
  let K₀ := checkValue A F p hp hfix K
  have ht : K.val∈B.carrier :=
    targetCarrier.symm ▸ literal_index_in_target (M:=A.model) AC hΩ hΩK hm hK
  let seed := checkValue B (F ×ˢ J) (p,r₁) ⟨hp,hr⟩ hfix' (⟨K.val,ht⟩ : B.Object)
  have hs : seed.val ∈ (e₀ K₀).val :=
    pairedLift_seed_membership (T₀) r₁ factorCode F J hr gF gFJ p hp hfix hfix' K ht
      (literal_index_in_j_image (M:=A.model) AC hΩ hΩK hm hK)
  let Core := pairedLiftCore (T₀) r₁ factorCode F J hr gF gFJ K₀ seed hs
  have eVal (a : W) : Ambient.toZFSet (Core.j a).val = (e₀ a).val :=
    pairedLiftCore_value (T₀) r₁ factorCode F J hr gF gFJ K₀ seed hs a
  have seedVal : Ambient.toZFSet Core.seed.val = K₀.val :=
    pairedLiftCore_seed (T₀) r₁ factorCode F J hr gF gFJ K₀ seed hs
  obtain ⟨μ,hμ⟩ := pairedLift_seed_measure (T₀) r₁ factorCode F J hr gF gFJ am model K₀
  refine ⟨Core,μ,?_,eVal,seedVal,?_⟩
  · intro a
    have h := Ambient.mem_toZFSet_iff Core.seed.val (Core.j a).val
    rw [seedVal,eVal a] at h
    exact (hμ a).trans (Iff.rfl.and h)
  · intro a ha
    exact (eVal a).trans (pairedLift_fixes_below (T₀) r₁ factorCode F J hr gF gFJ p hp hfix K
      (fun b hb => relativeJ_fixes_below (M:=A.model) AC hΩ hΩK hm hK b hb) a ha)

end Prior

#print axioms ofPriorCollapse
#print axioms pairedLiftCore
#print axioms prior_derived_seed_set
end KYGroundModel.ForcingTransfer.RelativeSeed
