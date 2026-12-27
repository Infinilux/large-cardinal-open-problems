
import KYActualSourceNegative
import KYCriticalSentenceParts

/-! Semantic negative adapter for the exact closed rank-critical kernel.
The closure premise is literally "every W function from omega to N
lies in N". Full elementary agreement is on all finite-support
membership formulas, and never on any fixed finite list of formulas. -/
namespace KaragilaYuan.GroundUltrapower.Actual.PosetPresentation
open Cardinal Filter Set
open KaragilaYuan KaragilaYuan.GroundUltrapower
open GroundConditions GroundRows
open KYForcingNames KYGroundModel KYGroundModel.GroundForcing
open KYGroundModel.ForcingTransfer KYGroundModel.GroundDischarge
open KYGroundModel.CriticalSentenceParts
open KYFinalRank
open scoped FirstOrder Classical

universe u

/-- Full membership elementarity of matching tuples in the set graph.
There are arbitrarily many variables and arbitrarily complex formulas. -/
def FullGraphAgreement (D N g : ZFSet.{u}) : Prop :=
  ∀ {n : ℕ} (φ : InternalLos.Formula n)
    (xs : Fin n → (D : Set ZFSet.{u})) (ys : Fin n → (N : Set ZFSet.{u})),
    (∀ i, ZFSet.pair (xs i).val (ys i).val∈g) →
    (InternalLos.realize PartMem φ ys ↔ InternalLos.realize PartMem φ xs)

/-- Turn an actual checked Tarski comparison for an identified
function into agreement on every pair of graph-linked tuples. -/
theorem fullGraphAgreement_of_map {D N g : ZFSet.{u}}
    (f : ↥(D : Set ZFSet.{u}) → ↥(N : Set ZFSet.{u}))
    (identified : ∀ (x : (D : Set ZFSet.{u})) (y : (N : Set ZFSet.{u})),
      ZFSet.pair x.val y.val∈g → y=f x)
    (h : ∀ {n : ℕ} (φ : InternalLos.Formula n) (xs : Fin n → (D : Set ZFSet.{u})),
      InternalLos.realize PartMem φ (f ∘ xs) ↔ InternalLos.realize PartMem φ xs) :
    FullGraphAgreement D N g := by
  intro n φ xs ys hlinks
  have hy : ys=f ∘ xs := funext fun j => identified (xs j) (ys j) (hlinks j)
  rw [hy]
  exact h φ xs

theorem elementarySetGraph_of_function_and_fullAgreement {D N g : ZFSet.{u}}
    (h : GraphFunction g D N) (hag : FullGraphAgreement D N g) :
    ElementarySetGraph (D : Set ZFSet.{u}) (N : Set ZFSet.{u}) g where
  entries := by
    intro z hz
    obtain ⟨x,hx,y,hy,he⟩ := h.entries z hz
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,he⟩
  total := by
    intro x
    obtain ⟨y,hy,he⟩ := h.total x.val x.property
    exact ⟨⟨y,hy⟩,he⟩
  single x y v hxy hxv := Subtype.ext (h.single x.val y.val v.val hxy hxv)
  elementary := hag

theorem seqGraph_graphFunction {w N : ZFSet.{u}} {s : ℕ → ZFSet.{u}}
    (h : SeqGraph w s) (hN : ∀ i, s i∈N) :
    GraphFunction w ωSet N where
  total := by
    intro x hx
    obtain ⟨n,rfl⟩ := (mem_ωSet x).mp hx
    exact ⟨s n,hN n,(h _).mpr ⟨n,rfl⟩⟩
  entries := by
    intro z hz
    obtain ⟨n,rfl⟩ := (h z).mp hz
    exact ⟨natSet n,(mem_ωSet _).mpr ⟨n,rfl⟩,s n,hN n,rfl⟩
  single := by
    intro x y z hxy hxz
    obtain ⟨m,hm⟩ := (h _).mp hxy
    obtain ⟨n,hn⟩ := (h _).mp hxz
    obtain ⟨hxm,hym⟩ := ZFSet.pair_injective hm
    obtain ⟨hxn,hzn⟩ := ZFSet.pair_injective hn
    have eq : m=n := natSet_inj (hxm.symm.trans hxn)
    subst n
    exact hym.trans hzn.symm

theorem relativeCountablyClosed_of_internal_functionClosure
    {W : Set ZFSet.{u}} {N : ZFSet.{u}}
    (h : ∀ f∈W, GraphFunction f ωSet N → f∈N) :
    RelativeCountablyClosed W (N : Set ZFSet.{u}) :=
  fun hw hs hf => h _ hw (seqGraph_graphFunction hs hf)

variable {κ : Cardinal.{u}}
local notation "Head" => GroundCondition κ
local notation "src" => (actualSource (κ := κ))

/-- The actual source refutes the semantic clauses of the closed
graph kernel once its graph is fully elementary. -/
theorem actualSource_refutes_semantic_rankCriticalClosedKernel
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) (F : Set Head) (gF : OrdinaryGeneric src F) :
    let W := actualWSet src F
    ∀ D∈W, ∀ N∈W, ∀ g∈W,
      (∀ x∈W, x∈D ↔ x.rank≤κ.ord) → N.IsTransitive → GraphFunction g D N →
      (∀ x∈κ.ord.toZFSet, ZFSet.pair x x∈g) →
      (∃ η : ZFSet.{u}, η.IsOrdinal ∧ κ.ord.toZFSet∈η ∧ ZFSet.pair κ.ord.toZFSet η∈g) →
      (∀ f∈W, GraphFunction f ωSet N → f∈N) →
      FullGraphAgreement D N g → False := by
  intro W D hDW N hNW g hgW hD hN hgraph hfix hmove hclosed hagree
  let A := src
  have hW : TransitivePart W := evalW_trans A.codeGround.arena (Blocks (κ := κ)) F
  have hDom : (D : Set ZFSet.{u}) = rankPart W κ.ord := by
    ext x
    constructor
    · intro hx
      have hWx := hW hx hDW
      exact ⟨hWx,(hD x hWx).mp hx⟩
    · rintro ⟨hx,hr⟩
      exact (hD x hx).mpr hr
  have hElem := elementarySetGraph_of_function_and_fullAgreement hgraph hagree
  rw [hDom] at hElem
  have hcGraph : RankCriticalGraph W κ.ord (N : Set ZFSet.{u}) g := by
    refine ⟨hElem,fun β hβ => hfix _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ),?_⟩
    obtain ⟨η,_,hη,hpair⟩ := hmove
    exact ⟨η,fun h => ZFSet.mem_irrefl κ.ord.toZFSet (h ▸ hη),hpair⟩
  exact actualSource_no_W_coded_rankCritical_closed_embedding U hκ hc nonnull normal F gF
    ⟨N,hNW,g,hgW,hN,hcGraph,relativeCountablyClosed_of_internal_functionClosure hclosed⟩

/-- The pure membership carrier of the actual symmetric source. The
vacuous decoder is never used as a forcing decoder. -/
noncomputable def actualSourceMembershipCarrier (F : Set Head) : CodedGround Head where
  ground := actualWSet src F
  transitive hab hb := KYGroundModel.transitive hb hab
  condCode := conditionCode
  decode := fun _ => none
  decode_entries := by intro a n h; cases h

theorem actualSourceMembershipCarrier_model (F : Set Head) (gF : OrdinaryGeneric src F) :
    GroundModelZF (actualSourceMembershipCarrier F) :=
  actualSource_W_modelOfZF F gF

/-- Consume the realized existing kernel formula, not a weaker
restatement. The full semantic agreement can come from checked
Tarski satisfaction tables. -/
theorem actualSource_refutes_realized_rankCriticalClosedKernel
    (U : Ultrafilter κ.ord.ToType) (hκ : ℵ₀ < κ) (hc : CompleteBelow U κ)
    (nonnull : ∀ i : κ.ord.ToType, ({i} : Set κ.ord.ToType) ∉ (U : Filter κ.ord.ToType))
    (normal : PressingDown U) (F : Set Head) (gF : OrdinaryGeneric src F)
    {m : ℕ} (k D N g ω : Fin m) (ρ : Fin m → GroundType (actualSourceMembershipCarrier F))
    (hk : (ρ k).val=κ.ord.toZFSet) (hω : (ρ ω).val=ωSet)
    (hElem : FullGraphAgreement (ρ D).val (ρ N).val (ρ g).val) :
    ¬ InternalLos.realize GroundMem (rankCriticalClosedKernel k D N g ω) ρ := by
  intro h
  let C := actualSourceMembershipCarrier F
  obtain ⟨_,hD,hN,hg,hFix,hMove,hClosed⟩ :=
    (realize_rankCriticalClosedKernel C (actualSourceMembershipCarrier_model F gF) k D N g ω ρ).mp h
  apply actualSource_refutes_semantic_rankCriticalClosedKernel U hκ hc nonnull normal F gF
    (ρ D).val (ρ D).property (ρ N).val (ρ N).property (ρ g).val (ρ g).property _ hN hg _ _ _ hElem
  · intro x hx
    let y : GroundType C := ⟨x,hx⟩
    have h := hD y
    rw [hk,Ordinal.rank_toZFSet] at h
    exact h
  · intro x hx
    exact hFix x (hk.symm ▸ hx)
  · obtain ⟨η,hord,hmem,hpair⟩ := hMove
    exact ⟨η.val,hord,hk ▸ hmem,hk ▸ hpair⟩
  · intro f hf hfGraph
    exact hClosed ⟨f,hf⟩ (hω.symm ▸ hfGraph)

#print axioms actualSource_refutes_semantic_rankCriticalClosedKernel
#print axioms actualSource_refutes_realized_rankCriticalClosedKernel

end KaragilaYuan.GroundUltrapower.Actual.PosetPresentation

