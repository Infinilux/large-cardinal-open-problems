import KYPriorNameTransportTable
import KYPriorEastonPairedPresentation

/-! The native prior model and the forcing presentation can carry different
condition-code types on the same membership carrier. Transport the actual
source-owned image table without redoing the underlying ultrapower. -/
namespace KYGroundModel.ForcingTransfer.RelativeSeed
open Set GroundDischarge GroundHS GroundOrbit
open KYGroundModel.ActualPriorGroundCollapse
open KYGroundModel.PriorEastonPresentation (retype)
open KYGroundModel.PriorGroundUltrapower (GroundWellOrdering)
open KYGroundModel.UltrapowerSentence (NormalOn)
open KYForcingNames
open KaragilaYuan.InternalLos
open KYFinalRank (ωSet)
open scoped Classical
universe u v w
variable {P R Q : Type u} {G : Type v} {L : Type w}
variable [Preorder P] [Preorder R] [Group G] [Group L] [MulAction G P] [MulAction L (P × R)]
variable {A : Presentation P G} {B : Presentation (P × R) L}
variable {C : CodedGround Q} {M : GroundModelZF C} {K Ω m : GroundType C}
variable (AC : GroundWellOrdering C)
variable (hΩ : Ω.val = ωSet) (hΩK : Ω.val ∈ K.val) (hm : NormalOn C K m)
variable (T : Transport A B) (hA : A.carrier = C.ground)
variable (hMap : ∀ a : A.Object,
  (T.map a).val = (relativeJ (M:=M) AC hΩ hΩK hm (retype hA a)).val)

local notation "j₀" => relativeJ (M:=M) AC hΩ hΩK hm

include AC hA in
/-- The native collapse and the forcing presentation share the source
membership carrier. This equality alone transports its well-order
principle to the actual source presentation without extra choice. -/
theorem wellOrdering_retype : GroundWellOrdering A.codeGround := by
  intro d
  let over (a : A.Object) : GroundType C := retype hA a
  let back (a : GroundType C) : A.Object := retype hA.symm a
  have same (x : A.Object) : back (over x) = x := Subtype.ext rfl
  obtain ⟨r,hr⟩ := AC (over d)
  refine ⟨back r,?_⟩
  intro a ha hn
  obtain ⟨x,hx,hu⟩ := hr (over a) ha (by
    obtain ⟨y,hy⟩ := hn
    exact ⟨over y,hy⟩)
  refine ⟨back x,⟨hx.1,?_⟩,?_⟩
  · intro y hy
    rcases hx.2 (over y) hy with he | he
    · exact Or.inl ((same y).symm.trans (congrArg back he))
    · exact Or.inr he
  · intro y hy
    have he : over y = x := hu (over y) ⟨hy.1,by
      intro z hz
      rcases hy.2 (back z) hz with he | he
      · exact Or.inl (Subtype.ext (congrArg (fun a : A.Object => a.val) he))
      · exact Or.inr he⟩
    exact (same y).symm.trans (congrArg back he)

include hMap in
set_option maxHeartbeats 900000 in
theorem prior_exactNameCodeImageTable_retyped
    (root : A.Object) {τ : Name P}
    (hRoot : A.codeGround.decode root.val = some τ) :
    ∃ D table : A.Object,
      (∀ a : A.Object, a.val ∈ D.val ↔ CodeReach A.codeGround root.val a.val) ∧
      (∀ a b : A.Object, ZFSet.pair a.val b.val ∈ table.val ↔
        a.val ∈ D.val ∧ b.val = (T.map a).val) ∧
      (∀ a : A.Object, a.val ∈ D.val → ∃ b : A.Object, ∃ x : Name P,
        A.codeGround.decode a.val = some x ∧ x ∈ Name.descendants τ ∧
        ZFSet.pair a.val b.val ∈ table.val ∧
        B.codeGround.decode b.val = some (T.nameImage x)) := by
  let C₀ := A.codeGround
  let over (a : A.Object) : GroundType C := retype hA a
  let back (a : GroundType C) : A.Object := retype hA.symm a
  obtain ⟨bound,hBound⟩ := GroundRank.exists_least_ground_transitive C₀ A.model root
  let Φ : Formula 3 := reachAt 1 0 2
  let env := vec2 root A.context.poset.conditions
  have hCut : (bound.val.sep (CodeReach C₀ root.val)) ∈ C₀.ground := by
    apply sep_ground_of_definable C₀ A.model bound.property
    refine ⟨2,Φ,env,?_⟩
    intro a _
    exact (realize_reachAt C₀ A.model 1 0 2 (extend a env)
      A.context.poset.complete A.context.poset.exactCode).symm
  let D : A.Object := ⟨_,hCut⟩
  have hD (a : A.Object) : a.val ∈ D.val ↔ CodeReach C₀ root.val a.val :=
    ZFSet.mem_sep.trans ⟨And.right,fun h =>
      ⟨reach_mem_transitive_bound C₀ hBound.2.1 hBound.1 h,h⟩⟩
  obtain ⟨_,table,_,hTable⟩ := relativeJ_admitted_restriction (M:=M) AC hΩ hΩK hm (over D)
  have exactTable (a b : A.Object) : ZFSet.pair a.val b.val ∈ (back table).val ↔
      a.val ∈ D.val ∧ b.val = (T.map a).val := by
    change ZFSet.pair a.val b.val ∈ table.val ↔ _
    rw [hTable]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨ha,hb⟩ := ZFSet.pair_inj.1 h
      have ex : over a = x := Subtype.ext ha
      exact ⟨ha.symm ▸ hx,(ex.symm ▸ hb).trans (hMap a).symm⟩
    · rintro ⟨ha,hb⟩
      exact ⟨over a,ha,congrArg (ZFSet.pair a.val) (hb.trans (hMap a))⟩
  refine ⟨D,back table,hD,exactTable,?_⟩
  intro a ha
  have NJ : PowerNames.NoJunk C₀ := CanonicalDecoder.codedGround_noJunk A.enc A.injective A.carrier A.transitive
  obtain ⟨x,hx,hx'⟩ := reach_decode C₀ NJ hRoot ((hD a).1 ha)
  have hb : (T.map a).val ∈ A.carrier := by
    rw [hA,hMap a]
    exact relativeJ_value_in_prior (M:=M) AC hΩ hΩK hm (over a)
  let b : A.Object := ⟨(T.map a).val,hb⟩
  exact ⟨b,x,hx,Relation.reflTransGen_swap.1 hx',(exactTable a b).2 ⟨ha,rfl⟩,
    T.nameImage_decode a x hx⟩

#print axioms wellOrdering_retype
#print axioms prior_exactNameCodeImageTable_retyped
end KYGroundModel.ForcingTransfer.RelativeSeed
