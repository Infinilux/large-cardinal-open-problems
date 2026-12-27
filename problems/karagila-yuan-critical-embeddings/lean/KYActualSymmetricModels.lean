import KYActualForcingProduct
import KYConcreteGroundModelComplete
import KYActualRowActionFactor
import KYMembershipLanguage

/-! Actual source and lifted-product symmetric ZF models and their
elementary embedding under ordinary genuine head/product genericity. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Cardinal Filter Set KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.GroundForcing
open KYGroundModel.ForcingTransfer KYForcingNames KYForcingNames.Atomic
open KaragilaYuan KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows LiftedFactorization RowActionTables RowActionFactor ActionPresentation
open scoped FirstOrder Classical

universe u v
section Generic
variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]

/-- Only ordinary dense-set meeting in the actual coded base is asked of
the filter; no arbitrary syntactic truth obligation is postulated. -/
structure OrdinaryGeneric (A : Presentation P G) (F : Set P) : Prop where
  nonempty : F.Nonempty
  up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F
  directed : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q
  meet : ∀ E ∈ GroundConditionSets A.codeGround A.enc,
    (∀ q : P, ∃ r ≤ q, r ∈ E) → ∃ q ∈ F, q ∈ E

theorem OrdinaryGeneric.truthGeneric {A : Presentation P G} {F : Set P} (g : OrdinaryGeneric A F) :
    GenericOver (FirstOrder.obligations A.Pool A.Pool) F :=
  genericOver_of_ground_globalMeeting A.enc A.injective A.carrier A.transitive A.model
    A.chain A.context F g.nonempty g.up g.directed g.meet

def actualWSet (A : Presentation P G) (F : Set P) : Set ZFSet.{u} :=
  {x | InW A.codeGround.arena (Generated A.chain) F x}

private def asValue (A : Presentation P G) (F : Set P) (x : actualWSet A F) :
    FirstOrder.values A.Pool F :=
  ⟨x.1,(congrArg (fun S : Set ZFSet.{u} ↦ x.1 ∈ S)
    (admittedHS_values A.codeGround.arena (Generated A.chain) F)).mpr x.2⟩

private def fromValue (A : Presentation P G) (F : Set P) (x : FirstOrder.values A.Pool F) :
    actualWSet A F :=
  ⟨x.1,(congrArg (fun S : Set ZFSet.{u} ↦ x.1 ∈ S)
    (admittedHS_values A.codeGround.arena (Generated A.chain) F)).mp x.2⟩

end Generic

variable {κ : Cardinal.{u}} (U : Ultrafilter κ.ord.ToType)
  (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
  (tails : ContainsTails U) (normal : PressingDown U)
  (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
  (i₀ : κ.ord.ToType)

local notation "Head" => GroundCondition κ
local notation "Tail" => TypedHigh U
local notation "src" => (actualSource (κ := κ))
local notation "tgt" => actualProduct U hκ hc tails normal nonnull i₀
local notation "fact" => typedFactor U hκ hc tails normal nonnull i₀

theorem source_top_fixed (g : Rows κ) : g • (sourceTop (κ := κ)) = sourceTop :=
  KYCohenNames.smul_top sourceWidth sourceCutoffPositive (g : FullRows κ)

theorem lifted_top_fixed (g : GroupGerm U) : g • liftedTop U = liftedTop U := by
  refine Germ.inductionOn g (fun f ↦ ?_)
  rw [liftedTop,Germ.const,← Germ.coe_smul']
  exact Germ.coe_eq.mpr (Eventually.of_forall (fun i ↦ source_top_fixed (f i)))

theorem product_action_is_order :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    ∀ (g : GroupGerm U) (p q : Head × Tail), g • p ≤ g • q ↔ p ≤ q := by
  let _ := productActualAction U hκ hc tails normal nonnull i₀
  intro g p q
  have h₁ := (fact).le_iff_le (x := g • p) (y := g • q)
  have h₂ := (fact).le_iff_le (x := p) (y := q)
  rw [pullbackAction_equivariant fact g p,pullbackAction_equivariant fact g q] at h₁
  exact h₁.symm.trans ((lifted_action_is_order U g (fact p) (fact q)).trans h₂)

theorem product_top_fixed :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    ∀ g : GroupGerm U, g • ((sourceTop (κ := κ)),typedHighTop U) = (sourceTop,typedHighTop U) := by
  let _ := productActualAction U hκ hc tails normal nonnull i₀
  intro g
  apply (fact).injective
  rw [pullbackAction_equivariant fact]
  rw [typedFactor_ground_top U hκ hc tails normal nonnull i₀]
  exact lifted_top_fixed U g

/-- Actual source W is a full ZF model as soon as the ordinary ground
filter is given. The real support algebra is checked, not an extra input. -/
theorem actualSource_W_modelOfZF (F : Set Head) (gF : OrdinaryGeneric src F) :
    let A := src
    ZFSyntax.WModelOfZF (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) := by
  obtain ⟨p,hp⟩ := gF.nonempty
  let A := src
  exact fully_concrete_W_modelOfZF A.enc A.injective A.carrier A.transitive A.model
    A.chain A.context F sourceTop (UniformSupportChoice.blockFix_antitone _ _)
    (fun n ↦ (inferInstance : (Blocks (κ := κ) n).Normal)) ground_action_is_order source_top_fixed
    (gF.up hp (sourceTop_greatest p)) gF.up gF.directed gF.meet

/-- Actual lifted product W is full ZF under its ordinary true
ground-genericity. No model or closure contract is supplied. -/
theorem actualProduct_W_modelOfZF (F : Set (Head × Tail))
    (gF : letI := productActualAction U hκ hc tails normal nonnull i₀; OrdinaryGeneric tgt F) :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    let B := tgt
    ZFSyntax.WModelOfZF (WMem (V := B.codeGround.arena) (S := Generated B.chain) (F := F)) := by
  let _ := productActualAction U hκ hc tails normal nonnull i₀
  let B := tgt
  obtain ⟨⟨p,t⟩,hp⟩ := gF.nonempty
  have htop : (sourceTop,typedHighTop U) ∈ F :=
    gF.up hp ⟨sourceTop_greatest p,typedHighTop_greatest U t⟩
  exact fully_concrete_W_modelOfZF B.enc B.injective B.carrier B.transitive B.model
    B.chain B.context F (sourceTop,typedHighTop U) (liftedBlocks_antitone U) (liftedBlocks_normal U)
    (product_action_is_order U hκ hc tails normal nonnull i₀)
    (product_top_fixed U hκ hc tails normal nonnull i₀) htop gF.up gF.directed gF.meet

/-- Actual matched head/product ordinary generics suffice for the exact
first-order elementary lift data; no abstract truth generic is supplied. -/
noncomputable def actualLiftData_of_ordinary (F : Set Head) (J : Set Tail)
    (gF : OrdinaryGeneric src F)
    (gFJ : letI := productActualAction U hκ hc tails normal nonnull i₀;
      OrdinaryGeneric tgt (F ×ˢ J)) :
    FirstOrder.LiftData (P := Head) (R := Tail) := by
  letI := productActualAction U hκ hc tails normal nonnull i₀
  have hTop : typedHighTop U ∈ J := by
    obtain ⟨⟨p,t⟩,hpt⟩ := gFJ.nonempty
    have h := gFJ.up hpt (show (p,t) ≤ (p,typedHighTop U) from ⟨le_rfl,typedHighTop_greatest U t⟩)
    exact h.2
  exact actualProductLiftData U hκ hc tails normal nonnull i₀ F J hTop gF.truthGeneric gFJ.truthGeneric

/-- Full Mathlib membership-language elementary embedding between the
actual evaluated source W and the actual evaluated lifted product W. -/
noncomputable def actual_W_elementary (F : Set Head) (J : Set Tail)
    (gF : OrdinaryGeneric src F)
    (gFJ : letI := productActualAction U hκ hc tails normal nonnull i₀;
      OrdinaryGeneric tgt (F ×ˢ J)) :
    letI := productActualAction U hκ hc tails normal nonnull i₀
    actualWSet src F ↪ₑ[KYFinalRank.memLanguage] actualWSet tgt (F ×ˢ J) := by
  letI := productActualAction U hκ hc tails normal nonnull i₀
  let A := src
  let B := tgt
  let L := actualLiftData_of_ordinary U hκ hc tails normal nonnull i₀ F J gF gFJ
  let f (x : actualWSet A F) : actualWSet B (F ×ˢ J) :=
    fromValue B (F ×ˢ J) (L.elementaryLift (asValue A F x))
  refine KYFinalRank.MembershipLanguage.elementaryEmbedding f ?_
  intro n φ ρ
  change InternalLos.realize (WMem (V := B.codeGround.arena) (S := Generated B.chain) (F := F ×ˢ J))
      φ (f ∘ ρ) ↔ InternalLos.realize (WMem (V := A.codeGround.arena) (S := Generated A.chain) (F := F)) φ ρ
  rw [← satW_translate B.codeGround.arena (Generated B.chain) (F ×ˢ J) φ (f ∘ ρ),
    ← satW_translate A.codeGround.arena (Generated A.chain) F φ ρ]
  have h := (L.elementaryLift_elementary (translateFormula φ) (fun i ↦ asValue A F (ρ i))).symm
  change FirstOrder.Sat (FirstOrder.values B.Pool (F ×ˢ J)) (translateFormula φ)
    (fun i ↦ (f (ρ i)).1) ↔ FirstOrder.Sat (FirstOrder.values A.Pool F)
      (translateFormula φ) (fun i ↦ (ρ i).1) at h
  rw [admittedHS_values B.codeGround.arena (Generated B.chain) (F ×ˢ J),
    admittedHS_values A.codeGround.arena (Generated A.chain) F] at h
  exact h

#print axioms actualSource_W_modelOfZF
#print axioms actualProduct_W_modelOfZF
#print axioms actualLiftData_of_ordinary
#print axioms actual_W_elementary

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
