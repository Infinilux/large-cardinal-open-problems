import KYActualQ41Aux
import KYActualGlobalClosureObstruction
import KYCodedPositiveZF
import KYInternalHierarchy

/-! The global negative step does not assume that an internal
ultrapower's diagonal has an already supplied low-rank set graph.
Reconstruct that graph inside W using its bounded quotient recursion. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

open Filter Cardinal Ordinal Set
open KaragilaYuan.GroundUltrapower GroundConditions GroundRows
open KYGroundModel KYGroundModel.GroundDischarge KYGroundModel.CriticalSentenceParts
open KYGroundModel.BoundedUltrapower KYGroundModel.RankImage
open KaragilaYuan.InternalLos UniformSupportChoice.ActualNameBridge
open KYFinalRank
open scoped FirstOrder Classical

universe u
variable {κ : Cardinal.{u}} (F : Set (GroundCondition κ))
    (gF : OrdinaryGeneric (actualSource (κ := κ)) F)

local notation "A" => actualSource (κ := κ)
local notation "X" => actualWSet A F

include gF in
/-- For arbitrary internally admitted indexing and measure sets, any
actual transitive-collapse presentation of the corresponding quotient
has an exact W-admitted restriction on every W set. -/
theorem actualSource_internalUltrapower_restriction
    {I : Type u} (idx : I → ZFSet.{u}) (K μ : X)
    (idxExact : ∀ z, z ∈ K.val ↔ ∃ i, idx i = z)
    (O : WCodeOperations (A).codeGround.arena (A).chain F idx) (C : BaseClosure (groundData O) WMem)
    (U' : InternalU (groundData O))
    (same : ∀ a : X, a.val ∈ μ.val ↔ U'.Large (fun i => idx i ∈ a.val) ∧ a.val ⊆ K.val)
    (c : InternalUltrapower C U' → ZFSet.{u}) (ci : Function.Injective c)
    (cMem : ∀ x y, c x ∈ c y ↔ ultraMem C U' x y)
    (cTrans : ∀ y z, z ∈ c y → ∃ x, c x = z) (d : X) :
    ∃ image graph : X,
      image.val = c (classOf C U' (IFun.constant (groundData O) d)) ∧
      ∀ z, z ∈ graph.val ↔ ∃ a : X, a.val ∈ d.val ∧
        z = ZFSet.pair a.val (c (classOf C U' (IFun.constant (groundData O) a))) := by
  have hX : Tr X := actualSource_transitive F
  have hModel : ZFSyntax.WModelOfZF (@Mem X) := actualSource_W_modelOfZF F gF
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
  let empty := actualSourceCheckValue F gF ∅
  let ρ := d.val.rank
  let boundOrd := actualSourceCheckValue F gF ρ.toZFSet
  obtain ⟨t,ht,hs⟩ := InternalHierarchy.rank_domain_of_modelOfZF (A).codeGround.arena (A).chain F hModel ρ boundOrd.property
  have dIn : d.val ∈ t.val := (hs d.val).2 ⟨d.property,Order.lt_succ ρ⟩
  have emptyIn : empty.val ∈ t.val := by
    apply (hs empty.val).2
    refine ⟨empty.property,?_⟩
    change (∅ : ZFSet.{u}).rank < Order.succ ρ
    rw [ZFSet.rank_empty]
    exact zero_le.trans_lt (Order.lt_succ ρ)
  exact coded_restriction_from_set_recursion (pairs_of_zf hX hModel)
    (sep_of_zf hModel) (repl_of_zf hModel)
    (KYGroundModel.SetRecursion.boundedUltrapower_setRecursion X hX hModel)
    (products_of_zf hX hModel) (powers_of_zf hX hModel) K t empty μ d emptyIn ht dIn
    idxExact C U' same wf hex c recEq

section Negative
variable (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U)

include gF hκ hc nonnull normal in
/-- Global obstruction in the genuine Mathlib-embedding interface.
Here set amenability is explicit; the internal-ultrapower corollary
discharges it via bounded recursion, not via ambient choice. -/
theorem actualSource_no_globally_closed_mathlib_amenable
    (T : Set ZFSet.{u}) (hT : TransitivePart T) (e : X ↪ₑ[memLanguage] T)
    (amenable : ∀ d : X, ∃ g : X, ∀ z, z ∈ g.val ↔ ∃ x : X,
      x.val ∈ d.val ∧ z = ZFSet.pair x.val (e x).val)
    (fix : ∀ β<κ.ord, ∀ x : X, x.val = β.toZFSet → (e x).val = x.val)
    (moved : (e (actualIndex F gF)).val ≠ κ.ord.toZFSet) :
    ¬ RelativeCountablyClosed X T := by
  let S := actualSourceMembershipCarrier F
  let B := zfSets T (fun _ _ hxy hy => hT hxy hy)
  have elem {n : ℕ} (φ : Formula n) (env : Fin n → X) :
      realize PartMem φ env ↔ realize PartMem φ (e ∘ env) :=
    (mathlib_embedding_fullAgreement e φ env).symm
  have MT : GroundModelZF B := by
    intro φ hφ
    have hEnv : (e ∘ (emptyEnv : Fin 0 → X)) = (emptyEnv : Fin 0 → T) :=
      funext fun i => Fin.elim0 i
    change realize PartMem φ (emptyEnv : Fin 0 → T)
    rw [← hEnv]
    exact (elem φ emptyEnv).mp (actualSource_W_modelOfZF F gF φ hφ)
  let K := actualIndex F gF
  have hK : K.val = κ.ord.toZFSet := rfl
  obtain ⟨d,_,hD⟩ := InternalHierarchy.rank_domain_of_modelOfZF (A).codeGround.arena (A).chain F
    (actualSource_W_modelOfZF F gF) κ.ord K.property
  have hD' (x : X) : x.val ∈ d.val ↔ x.val.rank ≤ κ.ord :=
    (hD x.val).trans ((and_iff_right x.property).trans Order.lt_succ_iff)
  obtain ⟨g,hg⟩ := amenable d
  have hGraph : GraphFunction g.val d.val (e d).val := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      let z : X := ⟨x,S.transitive hx d.property⟩
      exact ⟨(e z).val,elementary_actual_mem e z d hx,(hg _).2 ⟨z,hx,rfl⟩⟩
    · intro p hp
      obtain ⟨x,hx,rfl⟩ := (hg p).1 hp
      exact ⟨x.val,hx,(e x).val,elementary_actual_mem e x d hx,rfl⟩
    · intro x y z hy hz
      obtain ⟨a,_,ha⟩ := (hg _).1 hy
      obtain ⟨b,_,hb⟩ := (hg _).1 hz
      obtain ⟨ha',haY⟩ := ZFSet.pair_inj.1 ha
      obtain ⟨hb',hbZ⟩ := ZFSet.pair_inj.1 hb
      have hEq : a = b := Subtype.ext (ha'.symm.trans hb')
      exact haY.trans ((congrArg (fun a => (e a).val) hEq).trans hbZ.symm)
  refine actualSource_no_globally_closed_genuine_embedding U hκ hc nonnull normal F gF
    B MT e (fun φ env => elem φ env) K d g hK hD' hGraph ?_ ?_ ?_
  · intro a
    exact (hg _).2 ⟨admittedMember S d a,a.property,rfl⟩
  · intro β hβ
    let a := actualSourceCheckValue F gF β.toZFSet
    have ha : a.val ∈ d.val := (hD' a).2 ((Ordinal.rank_toZFSet β).symm ▸ hβ.le)
    have hfix : (e a).val = β.toZFSet := fix β hβ a rfl
    exact (hg _).2 ⟨a,ha,congrArg (ZFSet.pair β.toZFSet) hfix.symm⟩
  · have ha : K.val ∈ d.val := (hD' K).2 ((Ordinal.rank_toZFSet κ.ord).symm ▸ le_rfl)
    exact ⟨(e K).val,moved,(hg _).2 ⟨K,ha,rfl⟩⟩

end Negative

#print axioms actualSource_internalUltrapower_restriction
#print axioms actualSource_no_globally_closed_mathlib_amenable
end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
