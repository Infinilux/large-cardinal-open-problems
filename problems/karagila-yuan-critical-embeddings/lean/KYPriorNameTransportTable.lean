import KYPriorRelativeSeed
import KYPriorGroundUltrapowerAmenable

/-! The actual relative name transport has a source-owned literal image
table of all descendants of a bounded admitted name. This does not slice
the source-owned tail generic or assume the resulting graph name exists. -/
namespace KYGroundModel.ForcingTransfer.RelativeSeed
open Set GroundDischarge
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYForcingNames
open KaragilaYuan.InternalLos
open KYFinalRank (ωSet)
open scoped Classical
universe u v w
variable {P R : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}
variable {K Ω m : A.Object}
variable (AC : GroundWellOrdering A.codeGround)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn A.codeGround K m)

variable (targetCarrier : B.carrier = Set.range (collapse (M:=A.model) AC hΩ hΩK hm))
variable (params : ∀ i, (relativeJ (M:=A.model) AC hΩ hΩK hm (A.parameters i)).val = (B.parameters i).val)

local notation "T₀" => ofPriorCollapse AC hΩ hΩK hm targetCarrier params

include targetCarrier in
theorem prior_targetCarrier_subset : B.carrier ⊆ A.carrier := by
  intro z hz
  exact relativeCollapse_subset_prior (M:=A.model) AC hΩ hΩK hm (targetCarrier ▸ hz)

theorem prior_nameImage_table
    (root : A.Object) {τ : Name P}
    (hRoot : A.codeGround.decode root.val = some τ) :
    ∃ D table : A.Object, root.val ∈ D.val ∧
      (∀ a b : A.Object, ZFSet.pair a.val b.val ∈ table.val ↔
        a.val ∈ D.val ∧ b.val = ((T₀).map a).val) ∧
      (∀ σ ∈ Name.descendants τ, ∃ a b : A.Object,
        a.val ∈ D.val ∧ A.codeGround.decode a.val = some σ ∧
        ZFSet.pair a.val b.val ∈ table.val ∧
        B.codeGround.decode b.val = some ((T₀).nameImage σ)) := by
  obtain ⟨D,table,hD,hTable,hcodes⟩ := relativeJ_nameCode_table
    (M:=A.model) AC hΩ hΩK hm hRoot
  refine ⟨D,table,hD,hTable,?_⟩
  intro σ hσ
  obtain ⟨a,ha,hadec⟩ := hcodes σ hσ
  let b : A.Object := ⟨((T₀).map a).val,
    prior_targetCarrier_subset AC hΩ hΩK hm targetCarrier ((T₀).map a).property⟩
  exact ⟨a,b,ha,hadec,(hTable a b).2 ⟨ha,rfl⟩,(T₀).nameImage_decode a σ hadec⟩

#print axioms prior_targetCarrier_subset
#print axioms prior_nameImage_table

set_option maxHeartbeats 850000 in
/-- Stronger form with no junk domain entries: the table domain is
exactly the source codes eventually reached from the given name root. -/
theorem prior_exactNameCodeImageTable
    (root : A.Object) {τ : Name P}
    (hRoot : A.codeGround.decode root.val = some τ) :
    ∃ D table : A.Object,
      (∀ a : A.Object, a.val ∈ D.val ↔ GroundHS.CodeReach A.codeGround root.val a.val) ∧
      (∀ a b : A.Object, ZFSet.pair a.val b.val ∈ table.val ↔
        a.val ∈ D.val ∧ b.val = ((T₀).map a).val) ∧
      (∀ a : A.Object, a.val ∈ D.val → ∃ b : A.Object, ∃ x : Name P,
        A.codeGround.decode a.val = some x ∧ x ∈ Name.descendants τ ∧
        ZFSet.pair a.val b.val ∈ table.val ∧
        B.codeGround.decode b.val = some ((T₀).nameImage x)) := by
  let C := A.codeGround
  obtain ⟨bound,hBound⟩ := GroundRank.exists_least_ground_transitive C A.model root
  let Φ : Formula 3 := GroundHS.reachAt 1 0 2
  let env := vec2 root A.context.poset.conditions
  have hCut : (bound.val.sep (GroundHS.CodeReach C root.val)) ∈ C.ground := by
    apply sep_ground_of_definable C A.model bound.property
    refine ⟨2,Φ,env,?_⟩
    intro a _
    exact (GroundHS.realize_reachAt C A.model 1 0 2 (extend a env)
      A.context.poset.complete A.context.poset.exactCode).symm
  let D : A.Object := ⟨_,hCut⟩
  have hD (a : A.Object) : a.val ∈ D.val ↔ GroundHS.CodeReach C root.val a.val :=
    ZFSet.mem_sep.trans ⟨And.right,fun h =>
      ⟨GroundOrbit.reach_mem_transitive_bound C hBound.2.1 hBound.1 h,h⟩⟩
  obtain ⟨_,table,_,hTable⟩ := relativeJ_admitted_restriction
    (M:=A.model) AC hΩ hΩK hm D
  have exactTable (a b : A.Object) : ZFSet.pair a.val b.val ∈ table.val ↔
      a.val ∈ D.val ∧ b.val = ((T₀).map a).val := by
    rw [hTable]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 h
      have ex : a = x := Subtype.ext ha
      exact ⟨ex.symm ▸ hx,ex.symm ▸ hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨a,ha,congrArg (ZFSet.pair a.val) hb⟩
  refine ⟨D,table,hD,exactTable,?_⟩
  intro a ha
  have NJ : PowerNames.NoJunk C := CanonicalDecoder.codedGround_noJunk A.enc A.injective A.carrier A.transitive
  obtain ⟨x,hx,hx'⟩ := GroundHS.reach_decode C NJ hRoot ((hD a).1 ha)
  let b : A.Object := ⟨((T₀).map a).val,
    prior_targetCarrier_subset AC hΩ hΩK hm targetCarrier ((T₀).map a).property⟩
  exact ⟨b,x,hx,Relation.reflTransGen_swap.1 hx',(exactTable a b).2 ⟨ha,rfl⟩,
    (T₀).nameImage_decode a x hx⟩

#print axioms prior_exactNameCodeImageTable

end KYGroundModel.ForcingTransfer.RelativeSeed
