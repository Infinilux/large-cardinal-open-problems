import KYActualGlobalUltrapowerNegative

/-! Bounded internal ultrapower restriction applied to the evaluated
symmetric model of any concrete proper prior-ground presentation.
The given ordinal bound is an admitted ordinal of that model, not
an external cardinal or an ambient forcing assumption. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Filter Cardinal Ordinal Set
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.CriticalSentenceParts
open KYGroundModel.BoundedUltrapower KYGroundModel.RankImage
open KYGroundModel.ForcingTransfer
set_option quotPrecheck false
open KaragilaYuan.InternalLos UniformSupportChoice.ActualNameBridge
open KYFinalRank KYForcingNames
open scoped FirstOrder Classical

universe u v
variable {P : Type u} {G : Type v} [Preorder P] [Group G] [MulAction G P]
    (A : Presentation P G) (F : Set P)
local notation "X" => actualWSet A F

/-- A genuine transitive collapse of an internal ultrapower has an
exact W-owned restriction on any d inside an admitted rank stage.
In particular this supplies the restriction at the literal measured
ordinal itself in the proper-ground negative argument. -/
theorem prior_internalUltrapower_restriction
    {I : Type u} (idx : I → ZFSet.{u}) (K μ : X)
    (idxExact : ∀ z, z ∈ K.val ↔ ∃ i, idx i = z)
    (O : WCodeOperations (A).codeGround.arena (A).chain F idx) (C : BaseClosure (groundData O) WMem)
    (U' : InternalU (groundData O))
    (same : ∀ a : X, a.val ∈ μ.val ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val)
    (c : InternalUltrapower C U' → ZFSet.{u}) (ci : Function.Injective c)
    (cMem : ∀ x y, c x ∈ c y ↔ ultraMem C U' x y)
    (cTrans : ∀ y z, z ∈ c y → ∃ x, c x = z)
    (hModel : ZFSyntax.WModelOfZF (@Mem X)) (hX : Tr X)
    (ρ : Ordinal.{u}) (hρ : ρ.toZFSet∈X)
    (empty d : X) (he : empty.val=∅) (hd : d.val.rank≤ρ) :
    ∃ image graph : X,
      image.val = c (classOf C U' (IFun.constant (groundData O) d)) ∧
      ∀ z, z ∈ graph.val ↔ ∃ a : X, a.val ∈ d.val ∧
        z = ZFSet.pair a.val (c (classOf C U' (IFun.constant (groundData O) a))) := by
  have wf : WellFounded (ultraMem C U') :=
    Subrelation.wf (fun {_ _} h => (cMem _ _).2 h) (InvImage.wf c ZFSet.mem_wf)
  have hex : Ambient.Extensional (ultraMem C U') := by
    intro x y hxy
    apply ci
    ext z
    constructor
    · intro hz
      obtain ⟨p,rfl⟩ := cTrans x z hz
      exact (cMem p y).2 ((hxy p).1 ((cMem p x).1 hz))
    · intro hz
      obtain ⟨p,rfl⟩ := cTrans y z hz
      exact (cMem p x).2 ((hxy p).2 ((cMem p y).1 hz))
  have recEq (x : InternalUltrapower C U') (z : ZFSet.{u}) :
      z ∈ c x ↔ ∃ y, ultraMem C U' y x ∧ c y = z := by
    constructor
    · intro hz
      obtain ⟨y,rfl⟩ := cTrans x z hz
      exact ⟨y,(cMem y x).1 hz,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact (cMem y x).2 hy
  obtain ⟨t,ht,hs⟩ := InternalHierarchy.rank_domain_of_modelOfZF (A).codeGround.arena (A).chain F hModel ρ hρ
  have dIn : d.val ∈ t.val := (hs d.val).2 ⟨d.property,hd.trans_lt (Order.lt_succ ρ)⟩
  have emptyIn : empty.val ∈ t.val := by
    apply (hs empty.val).2
    refine ⟨empty.property,?_⟩
    rw [he,ZFSet.rank_empty]
    exact zero_le.trans_lt (Order.lt_succ ρ)
  exact coded_restriction_from_set_recursion (pairs_of_zf hX hModel)
    (sep_of_zf hModel) (repl_of_zf hModel)
    (KYGroundModel.SetRecursion.boundedUltrapower_setRecursion X hX hModel)
    (products_of_zf hX hModel) (powers_of_zf hX hModel) K t empty μ d emptyIn ht dIn
    idxExact C U' same wf hex c recEq

#print axioms prior_internalUltrapower_restriction

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
