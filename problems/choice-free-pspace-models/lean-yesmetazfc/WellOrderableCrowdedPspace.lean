import CanonicalPspace
import YesMetaZFC.SetTheory.Topology.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.Countable
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace

/-! Tachtsis–Wajch Q11.5, well-orderable branch.
The topology, powersets, ordinals, cofinal sets and maps are all model-owned.
The proof builds the exact equivalence in arbitrary models of ZF. -/
namespace TachtsisWajch
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate WOpenComplement_d / woc_m (X A U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ X ∧ x ∉ A⟫

set_predicate WT1_d / wt1_m (X τ) in M :=
  ⟪∀ a ∈ X, ∃ U ∈ τ, ∀ x, x ∈ U ↔ x ∈ X ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,a)⟫

set_predicate WHausdorff_d / whausdorff_m (X τ) in M :=
  ⟪∀ a ∈ X, ∀ b ∈ X, ¬ Formula.satisfies_extensionalEq_iff_eq(a,b) →
    ∃ U ∈ τ, ∃ V ∈ τ, a ∈ U ∧ b ∈ V ∧ Avoids_d(U,V)⟫

set_predicate WZeroDim_d / wzerodim_m (X τ) in M :=
  ⟪∀ U ∈ τ, ∀ p ∈ U, ∃ V ∈ τ, p ∈ V ∧ V ⊆ U ∧ Topology.Tp_closed_d(X,τ,V)⟫

set_predicate WCrowded_d / wcrowded_m (X τ) in M :=
  ⟪(∃ x ∈ X, x ∈ X) ∧ ∀ U ∈ τ, ∀ x ∈ U, ∃ y ∈ U, ¬ Formula.satisfies_extensionalEq_iff_eq(y,x)⟫

set_predicate WPspace_d / wpspace_m (ω X τ) in M using I :=
  ⟪∀ F, Formula.satisfies_cardinalLessOrEqual_iff(F,ω) → F ⊆ τ →
    ∀ U, (∀ x, x ∈ U ↔ x ∈ X ∧ ∀ V ∈ F, x ∈ V) → U ∈ τ⟫

set_predicate WellOrderable_d / wellorderable_m (X) in M using I :=
  ⟪∃ α, Formula.satisfies_isOrdinal_iff(α) ∧ Formula.satisfies_cardinalLessOrEqual_iff(X,α)⟫

set_predicate BadClosed_d / badclosed_m (X τ α) in M using I :=
  ⟪∃ Y, Y ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,α) ∧ ¬ Topology.Tp_closed_d(X,τ,Y)⟫

set_predicate UncountableCofCard_d / uncountablecofcard_m (ω κ) in M using I :=
  ⟪Formula.satisfies_isInfiniteCardinal_iff(ω,κ) ∧ ∃ cf, Formula.satisfies_isCofinality_iff(cf,κ) ∧ ω ∈ cf⟫

set_predicate WOExistence_d / woexistence_m (ω) in M using I :=
  ⟪∃ X τ, WellOrderable_d(X) ∧ Descriptive.Top_basis_d(X,τ) ∧
     WHausdorff_d(X,τ) ∧ WZeroDim_d(X,τ) ∧ WCrowded_d(X,τ) ∧ WPspace_d(ω,X,τ)⟫

variable (Z : M.Models ZF)
include Z

theorem hausdorff_T1 {X τ : M.Domain}
    (hTop : Descriptive.Top_d X τ) (hH : WHausdorff_d X τ) : WT1_d X τ := by
  intro a ha
  obtainₛ F,hF := ⟪V ∈ τ | a ∉ V⟫
  obtain ⟨U,hU,hUτ⟩ := hTop.2.2.2.2 F (fun V hV => ((hF V).mp hV).1)
  refine ⟨U,hUτ,fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨V,hV,hxV⟩ := (hU x).mp hx
    exact ⟨hTop.1 V ((hF V).mp hV).1 x hxV,
      fun e => ((hF V).mp hV).2 (e ▸ hxV)⟩
  · rintro ⟨hx,hxa⟩
    obtain ⟨V,hV,W,hW,hxV,haW,disj⟩ := hH x hx a ha hxa
    exact (hU x).mpr ⟨V,(hF V).mpr ⟨hV,fun haV => disj a haV haW⟩,hxV⟩

theorem complement_unique {X A U V : M.Domain}
    (hU : WOpenComplement_d X A U) (hV : WOpenComplement_d X A V) : U = V :=
  Z.1.eq_of_same_members U V (fun x => (hU x).trans (hV x).symm)

theorem complement_exists {X A : M.Domain} : ∃ U, WOpenComplement_d X A U := by
  obtainₛ U,hU := ⟪x ∈ X | x ∉ A⟫
  exact ⟨U,hU⟩

/-- In a P-space a model-owned countable family of closed sets has closed union. -/
theorem countable_closed_union {ω X τ F U : M.Domain} (hω : M.IsOmega ω)
    (hps : WPspace_d I ω X τ) (countF : M.CardinalLessOrEqual I F ω)
    (hc : ∀ A, M.mem A F → Topology.Tp_closed_d X τ A) (hU : M.IsUnionOf U F) :
    Topology.Tp_closed_d X τ U := by
  obtainₛ G,hG,f,hf,reads := ⟪A ∈ F ↦ V | WOpenComplement_d(X,A,V)⟫ using I
  case total => exact fun _ _ => complement_exists Z
  case unique => exact fun _ _ _ _ => complement_unique Z
  have countG := count_image I Z hω countF hf
    (fun V hV => ((hG V).mp hV).imp fun A hA => ⟨hA.1,(reads A V).mpr hA⟩)
  have opG : M.MemberSubset G τ := by
    intro V hV
    obtain ⟨A,hA,hV⟩ := (hG V).mp hV
    obtain ⟨_,W,hWτ,hW⟩ := hc A hA
    exact complement_unique Z hW hV ▸ hWτ
  obtain ⟨V,hV⟩ := complement_exists Z (X := X) (A := U)
  have hVU : ∀ x, M.mem x V ↔ M.mem x X ∧ ∀ W, M.mem W G → M.mem x W := by
    intro x
    constructor
    · intro hx
      obtain ⟨hxX,hxU⟩ := (hV x).mp hx
      refine ⟨hxX,fun W hW => ?_⟩
      obtain ⟨A,hA,hW⟩ := (hG W).mp hW
      exact (hW x).mpr ⟨hxX,fun hxA => hxU ((hU x).mpr ⟨A,hA,hxA⟩)⟩
    · rintro ⟨hxX,hx⟩
      refine (hV x).mpr ⟨hxX,fun hxU => ?_⟩
      obtain ⟨A,hA,hxA⟩ := (hU x).mp hxU
      obtain ⟨W,hW,hread⟩ := hf.2.2 A hA
      exact ((((reads A W).mp hread).2 x).mp (hx W hW)).2 hxA
  exact ⟨fun x hx => by
    obtain ⟨A,hA,hxA⟩ := (hU x).mp hx
    exact (hc A hA).1 x hxA,
    V,hps G countG opG V hVU,hV⟩

theorem countable_subsets_closed {ω X τ Y : M.Domain} (hω : M.IsOmega ω)
    (ht1 : WT1_d X τ) (hps : WPspace_d I ω X τ)
    (sub : M.MemberSubset Y X) (countY : M.CardinalLessOrEqual I Y ω) :
    Topology.Tp_closed_d X τ Y := by
  obtainₛ F,hF,f,hf,reads := ⟪y ∈ Y ↦ A | ∀ x, x ∈ A ↔ x = y⟫ using I
  case total =>
    intro y _
    obtainₛ A,hA := ⟪{y}⟫
    exact ⟨A,hA⟩
  case unique => exact fun _ _ A B hA hB => Z.1.eq_of_same_members A B (fun x => (hA x).trans (hB x).symm)
  have countF := count_image I Z hω countY hf
    (fun A hA => ((hF A).mp hA).imp fun y hy => ⟨hy.1,(reads y A).mpr hy⟩)
  have closedF : ∀ A, M.mem A F → Topology.Tp_closed_d X τ A := by
    intro A hA
    obtain ⟨y,hy,hA⟩ := (hF A).mp hA
    obtain ⟨U,hUτ,hU⟩ := ht1 y (sub y hy)
    refine ⟨fun x hx => (hA x).mp hx ▸ sub y hy,U,hUτ,fun x => ?_⟩
    exact (hU x).trans (and_congr Iff.rfl (not_congr (hA x).symm))
  have unionY : M.IsUnionOf Y F := by
    intro x
    constructor
    · intro hx
      obtain ⟨A,hA,read⟩ := hf.2.2 x hx
      exact ⟨A,hA,(((reads x A).mp read).2 x).mpr rfl⟩
    · rintro ⟨A,hA,hx⟩
      obtain ⟨y,hy,hA⟩ := (hF A).mp hA
      exact ((hA x).mp hx) ▸ hy
  exact countable_closed_union I Z hω hps countF closedF unionY

/-- The least ordinal size of a nonclosed well-orderable subset, if any,
is an infinite initial ordinal of uncountable cofinality. -/
theorem nonclosed_implies_G {ω X τ Y α : M.Domain} (hω : M.IsOmega ω)
    (ht1 : WT1_d X τ) (hps : WPspace_d I ω X τ)
    (hα : M.IsOrdinal α) (sub : M.MemberSubset Y X)
    (inj : M.CardinalLessOrEqual I Y α) (hnc : ¬ Topology.Tp_closed_d X τ Y) :
    ∃ κ, UncountableCofCard_d I ω κ := by
  obtainₛ α',hα' := ⟪succₛ(α)⟫
  have ho := KP.successor_isOrdinal (ZF.modelsKP Z) hα hα'
  obtainₛ S,hS := ⟪β ∈ α' | BadClosed_d(X,τ,β)⟫ using I
  obtain ⟨κ,hκS,hmin⟩ := ho.least_eq_l Z.1 (fun β hβ => ((hS β).mp hβ).1)
    ⟨α,(hS α).mpr ⟨hα'.predecessor_mem,Y,sub,inj,hnc⟩⟩
  obtain ⟨hκ',W,hWsub,hWinj,hWnc⟩ := (hS κ).mp hκS
  have hκo := ho.mem hκ'
  have smaller : ∀ β, M.mem β κ → ¬ BadClosed_d I X τ β := by
    intro β hβ hbad
    have hβS := (hS β).mpr ⟨ho.transitive κ hκ' β hβ,hbad⟩
    rcases hmin β hβS with eq | hgt
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (eq ▸ hβ)
    · exact ho.wellOrder.linear.irrefl κ hκ' (ho.wellOrder.linear.trans κ hκ' β
        (ho.transitive κ hκ' β hβ) κ hκ' hgt hβ)
  have hκcard : M.IsCardinal I κ := ⟨hκo,fun β hβ heq => by
    obtain ⟨f,hf⟩ := heq.symm Z I
    obtain ⟨g,hg⟩ := hWinj
    exact smaller β hβ ⟨W,hWsub,ZF.exists_compositionInjection Z I hg hf.1,hWnc⟩⟩
  have hwκ : M.mem ω κ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hω.isOrdinal (ZF.modelsKP Z)) hκo with eq | hw | hk
    · exact (hWnc (countable_subsets_closed I Z hω ht1 hps hWsub (eq.symm ▸ hWinj))).elim
    · exact hw
    · obtainₛ f,hf := ⟪κ ↪ ω⟫ using I via ((hω.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset hk)
      obtain ⟨g,hg⟩ := hWinj
      exact (hWnc (countable_subsets_closed I Z hω ht1 hps hWsub (ZF.exists_compositionInjection Z I hg hf))).elim
  have infκ : M.IsInfiniteCardinal I ω κ := ⟨hκcard,ZF.exists_inclusionInjection Z I (hκo.transitive.memberSubset hwκ)⟩
  have limκ := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) infκ
  obtain ⟨cf,hcf⟩ := ZF.cofinality_exists_l I Z limκ
  refine ⟨κ,infκ,cf,hcf,?_⟩
  apply Classical.byContradiction
  intro hωcf
  have countcf : M.CardinalLessOrEqual I cf ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (hω.isOrdinal (ZF.modelsKP Z)) hcf.1.1 with eq | gt | lt
    · exact ZF.exists_inclusionInjection Z I (fun x hx => eq.symm ▸ hx)
    · exact (hωcf gt).elim
    · exact ZF.exists_inclusionInjection Z I ((hω.isOrdinal (ZF.modelsKP Z)).transitive.memberSubset lt)
  obtain ⟨F,hF⟩ := hcf.2.1
  obtain ⟨A,hA⟩ := ZF.exists_range_of_setFunction Z I hF.isSetFunctionFromTo.1 hF.isSetFunctionFromTo.2.1
  have hFA : M.IsSetFunctionFromTo I F cf A := ⟨hF.isSetFunctionFromTo.1,hF.isSetFunctionFromTo.2.1,
    fun i hi => by
      obtain ⟨v,_,hv⟩ := hF.isSetFunctionFromTo.2.2 i hi
      exact ⟨v,(hA v).mpr ⟨i,hv⟩,hv⟩⟩
  have countA := count_image I Z hω countcf hFA (fun v hv => ((hA v).mp hv).imp fun i hi => ⟨hFA.input_mem_of_pairMember hi,hi⟩)
  have cofA := hF.range_isCofinalSubset Z.1 hA
  obtain ⟨g,hg⟩ := hWinj
  obtainₛ G,hG,f,hf,reads := ⟪β ∈ A ↦ B | ∀ x, x ∈ B ↔ x ∈ W ∧ ∃ y ∈ β, Formula.satisfies_orderedPairMem_iff(x,y,g)⟫ using I
  case total =>
    intro β _
    obtainₛ B,hB := ⟪x ∈ W | ∃ y ∈ β, ⟨x,y⟩[_] ∈ g⟫ using I
    exact ⟨B,hB⟩
  case unique => exact fun _ _ B C hB hC => Z.1.eq_of_same_members B C (fun x => (hB x).trans (hC x).symm)
  have countG := count_image I Z hω countA hf
    (fun B hB => ((hG B).mp hB).imp fun β hβ => ⟨hβ.1,(reads β B).mpr hβ⟩)
  have closedG : ∀ B, M.mem B G → Topology.Tp_closed_d X τ B := by
    intro B hB
    obtain ⟨β,hβ,hB⟩ := (hG B).mp hB
    have hBsub : M.MemberSubset B X := fun x hx => hWsub x ((hB x).mp hx).1
    obtainₛ i,hi,read := ⟪x ∈ B ↦ y ∈ β | ⟨x,y⟩[_] ∈ g⟫ using I
    case total => exact fun x hx => (((hB x).mp hx).2).imp (fun y hy => hy.2)
    case bound =>
      intro x y hx hxy
      obtain ⟨v,hv,hxv⟩ := ((hB x).mp hx).2
      exact hg.1.1.2 x v y hxv hxy ▸ hv
    have iinj : M.IsSetInjectionFromTo I i B β := ⟨hi,fun x y v hx hy => hg.2 x y v ((read x v).mp hx).2 ((read y v).mp hy).2⟩
    apply Classical.byContradiction
    intro hBnc
    exact smaller β (cofA.2.1 β hβ) ⟨B,hBsub,⟨i,iinj⟩,hBnc⟩
  have unionW : M.IsUnionOf W G := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,hxy⟩ := hg.1.2.2 x hx
      obtain ⟨β,hβ,hyβ⟩ := (cofA.2.2 y).mp hy
      obtain ⟨B,hB,hread⟩ := hf.2.2 β hβ
      exact ⟨B,hB,(((reads β B).mp hread).2 x).mpr ⟨hx,y,hyβ,hxy⟩⟩
    · rintro ⟨B,hB,hx⟩
      obtain ⟨β,_,hB⟩ := (hG B).mp hB
      exact ((hB x).mp hx).1
  exact hWnc (countable_closed_union I Z hω hps countG closedG unionW)


omit Z in
theorem top_read {X τ : M.Domain} : Descriptive.Top_basis_d X τ ↔ Descriptive.Top_d X τ := by
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,fun U V hU hV => d U hU V hV,e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,fun U hU V hV => d U V hU hV,e⟩

theorem WO_Pspace_implies_G {ω : M.Domain} (hω : M.IsOmega ω)
    (h : WOExistence_d I ω) : ∃ κ, UncountableCofCard_d I ω κ := by
  obtain ⟨X,τ,hX,hTop,hH,_,hCr,hps⟩ := h
  obtain ⟨α,hα,hXinj⟩ := hX
  obtain ⟨a,ha,_⟩ := hCr.1
  obtainₛ Y,hY := ⟪x ∈ X | x ≠ a⟫
  have ht1 := hausdorff_T1 Z (top_read.mp hTop) hH
  have hYsub : M.MemberSubset Y X := fun x hx => ((hY x).mp hx).1
  obtainₛ f,hf := ⟪Y ↪ X⟫ using I via hYsub
  obtain ⟨g,hg⟩ := hXinj
  exact nonclosed_implies_G I Z hω ht1 hps hα hYsub
    (ZF.exists_compositionInjection Z I hf hg) (by
      intro hclosed
      obtain ⟨_,U,hUτ,hU⟩ := hclosed
      have haU := (hU a).mpr ⟨ha,fun haY => ((hY a).mp haY).2 rfl⟩
      obtain ⟨b,hb,hba⟩ := hCr.2 U hUτ a haU
      obtain ⟨hbX,hbY⟩ := (hU b).mp hb
      exact hbY ((hY b).mpr ⟨hbX,hba⟩))

/- Construct the converse directly on finite subsets of κ, with
initial-segment equality cylinders. κ need not be regular; cf(κ)>ω suffices. -/

set_predicate Agree_d / agree_m (α p q) in M :=
  ⟪∀ x ∈ α, x ∈ p ↔ x ∈ q⟫

set_predicate Cylinder_d / cylinder_m (X α p U) in M :=
  ⟪∀ q, q ∈ U ↔ q ∈ X ∧ Agree_d(α,p,q)⟫

set_predicate CylinderIncluded_d / cylinderincluded_m (X α p U) in M :=
  ⟪∀ q ∈ X, Agree_d(α,p,q) → q ∈ U⟫

set_predicate CylinderOpen_d / cylinderopen_m (κ X U) in M :=
  ⟪U ⊆ X ∧ ∀ p ∈ U, ∃ α ∈ κ, CylinderIncluded_d(X,α,p,U)⟫

set_predicate CylinderTopology_d / cylindertopology_m (κ X τ) in M :=
  ⟪∀ U, U ∈ τ ↔ CylinderOpen_d(κ,X,U)⟫

omit Z in
theorem agree_trans {α p q r : M.Domain} (h₁ : Agree_d α p q) (h₂ : Agree_d α q r) :
    Agree_d α p r := fun x hx => (h₁ x hx).trans (h₂ x hx)

omit Z in
theorem agree_mono {α β p q : M.Domain} (sub : M.MemberSubset α β) (h : Agree_d β p q) :
    Agree_d α p q := fun x hx => h x (sub x hx)

theorem cylinder_exists {X α p : M.Domain} : ∃ U, Cylinder_d X α p U := by
  obtainₛ U,hU := ⟪q ∈ X | Agree_d(α,p,q)⟫
  exact ⟨U,hU⟩

theorem cylinder_topology_exists {κ X : M.Domain} : ∃ τ, CylinderTopology_d κ X τ := by
  obtain ⟨P,hP⟩ := ZF.exists_powerSet Z X
  obtainₛ τ,hτ := ⟪U ∈ P | CylinderOpen_d(κ,X,U)⟫
  exact ⟨τ,fun U => ⟨fun hU => ((hτ U).mp hU).2,fun hU => (hτ U).mpr ⟨(hP U).mpr hU.1,hU⟩⟩⟩

theorem cylinder_topology_is_top {κ X τ : M.Domain} (hκ : M.IsOrdinal κ)
    (hne : ∃ α, M.mem α κ) (hτ : CylinderTopology_d κ X τ) :
    Descriptive.Top_d X τ := by
  obtain ⟨α,hα⟩ := hne
  refine ⟨fun U hU => ((hτ U).mp hU).1,(hτ X).mpr ⟨fun _ hx => hx,fun p _ => ⟨α,hα,fun _ hq _ => hq⟩⟩,?_,?_,?_⟩
  · obtain ⟨e,he⟩ := KP.exists_empty (ZF.modelsKP Z)
    exact ⟨e,he,(hτ e).mpr ⟨fun x hx => (he x hx).elim,fun x hx => (he x hx).elim⟩⟩
  · intro U V hU hV
    obtainₛ W,hW := ⟪x ∈ U | x ∈ V⟫
    have uo := (hτ U).mp hU
    have vo := (hτ V).mp hV
    refine ⟨W,hW,(hτ W).mpr ⟨fun x hx => uo.1 x ((hW x).mp hx).1,?_⟩⟩
    intro p hp
    obtain ⟨a,ha,au⟩ := uo.2 p ((hW p).mp hp).1
    obtain ⟨b,hb,bv⟩ := vo.2 p ((hW p).mp hp).2
    rcases hκ.compare_eq_l Z.1 ha hb with eq | hab | hba
    · subst b
      exact ⟨a,ha,fun q hq h => (hW q).mpr ⟨au q hq h,bv q hq h⟩⟩
    · exact ⟨b,hb,fun q hq h => (hW q).mpr ⟨au q hq
        (agree_mono ((hκ.mem hb).transitive.memberSubset hab) h),bv q hq h⟩⟩
    · exact ⟨a,ha,fun q hq h => (hW q).mpr ⟨au q hq h,
        bv q hq (agree_mono ((hκ.mem ha).transitive.memberSubset hba) h)⟩⟩
  · intro F hF
    obtain ⟨U,hU⟩ := KP.exists_union (ZF.modelsKP Z) F
    refine ⟨U,hU,(hτ U).mpr ⟨fun x hx => by
      obtain ⟨V,hV,hxV⟩ := (hU x).mp hx
      exact ((hτ V).mp (hF V hV)).1 x hxV,?_⟩⟩
    intro p hp
    obtain ⟨V,hV,hpV⟩ := (hU p).mp hp
    obtain ⟨a,ha,inc⟩ := ((hτ V).mp (hF V hV)).2 p hpV
    exact ⟨a,ha,fun q hq h => (hU q).mpr ⟨V,hV,inc q hq h⟩⟩

omit Z in
theorem cylinder_open {κ X τ α p U : M.Domain}
    (hτ : CylinderTopology_d κ X τ) (ha : M.mem α κ) (hU : Cylinder_d X α p U) : M.mem U τ :=
  (hτ U).mpr ⟨fun x hx => ((hU x).mp hx).1,
    fun q hq => ⟨α,ha,fun r hr agree => (hU r).mpr ⟨hr,agree_trans ((hU q).mp hq).2 agree⟩⟩⟩

theorem cylinder_closed {κ X τ α p U : M.Domain}
    (hτ : CylinderTopology_d κ X τ) (ha : M.mem α κ) (hU : Cylinder_d X α p U) :
    Topology.Tp_closed_d X τ U := by
  obtain ⟨V,hV⟩ := complement_exists Z (X := X) (A := U)
  refine ⟨fun x hx => ((hU x).mp hx).1,V,(hτ V).mpr ⟨fun x hx => ((hV x).mp hx).1,?_⟩,hV⟩
  intro q hq
  refine ⟨α,ha,fun r hr agree => (hV r).mpr ⟨hr,?_⟩⟩
  intro hrU
  exact ((hV q).mp hq).2 ((hU q).mpr ⟨((hV q).mp hq).1,
    agree_trans ((hU r).mp hrU).2 (fun x hx => (agree x hx).symm)⟩)

theorem cylinders_zero_dim {κ X τ : M.Domain} (hτ : CylinderTopology_d κ X τ) :
    WZeroDim_d X τ := by
  intro U hU p hp
  obtain ⟨α,ha,inc⟩ := ((hτ U).mp hU).2 p hp
  obtain ⟨V,hV⟩ := cylinder_exists Z (X := X) (α := α) (p := p)
  exact ⟨V,cylinder_open hτ ha hV,(hV p).mpr ⟨((hτ U).mp hU).1 p hp,fun _ _ => Iff.rfl⟩,
    fun q hq => inc q ((hV q).mp hq).1 ((hV q).mp hq).2,cylinder_closed Z hτ ha hV⟩

theorem cylinders_hausdorff {ω κ X τ : M.Domain} (limκ : M.IsLimitOrdinal κ)
    (hX : FiniteCarrier_d I ω κ X) (hτ : CylinderTopology_d κ X τ) :
    WHausdorff_d X τ := by
  intro p hp q hq hpq
  have hdiff : ∃ x, ¬ (M.mem x p ↔ M.mem x q) := by
    apply Classical.byContradiction
    intro h
    exact hpq (Z.1.eq_of_same_members p q (fun x => Classical.byContradiction (fun hx => h ⟨x,hx⟩)))
  obtain ⟨a,ha⟩ := hdiff
  have haκ : M.mem a κ := by
    by_cases hap : M.mem a p
    · exact ((hX p).mp hp).1 a hap
    · have haq : M.mem a q := Classical.byContradiction (fun hq => ha ⟨fun hp => (hap hp).elim,fun h => (hq h).elim⟩)
      exact ((hX q).mp hq).1 a haq
  obtain ⟨β,hβ,haβ⟩ := limκ.2.2 a haκ
  obtain ⟨U,hU⟩ := cylinder_exists Z (X := X) (α := β) (p := p)
  obtain ⟨V,hV⟩ := cylinder_exists Z (X := X) (α := β) (p := q)
  refine ⟨U,cylinder_open hτ hβ hU,V,cylinder_open hτ hβ hV,
    (hU p).mpr ⟨hp,fun _ _ => Iff.rfl⟩,(hV q).mpr ⟨hq,fun _ _ => Iff.rfl⟩,?_⟩
  intro r hrU hrV
  exact ha ((((hU r).mp hrU).2 a haβ).trans (((hV r).mp hrV).2 a haβ).symm)

theorem cylinders_crowded {ω κ X τ : M.Domain} (hω : M.IsOmega ω)
    (hX : FiniteCarrier_d I ω κ X) (hτ : CylinderTopology_d κ X τ) :
    WCrowded_d X τ := by
  obtain ⟨e,he⟩ := KP.exists_empty (ZF.modelsKP Z)
  have heX := (hX e).mpr ⟨fun x hx => (he x hx).elim,ZF.finite_empty_l I Z hω he⟩
  refine ⟨⟨e,heX,heX⟩,?_⟩
  intro U hU p hp
  obtain ⟨α,ha,inc⟩ := ((hτ U).mp hU).2 p hp
  obtain ⟨hpsub,hpfin⟩ := (hX p).mp (((hτ U).mp hU).1 p hp)
  have noSelf := KP.mem_irrefl_d (ZF.modelsKP Z) α
  by_cases hap : M.mem α p
  · obtainₛ q,hq := ⟪x ∈ p | x ≠ α⟫
    have hqsub : M.MemberSubset q p := fun x hx => ((hq x).mp hx).1
    have hqX := (hX q).mpr ⟨fun x hx => hpsub x (hqsub x hx),ZF.finite_subset_l I Z hpfin hqsub⟩
    refine ⟨q,inc q hqX (fun x hx => ⟨fun hxp => (hq x).mpr ⟨hxp,fun eq => noSelf (eq ▸ hx)⟩,hqsub x⟩),?_⟩
    intro eq
    exact ((hq α).mp (eq.symm ▸ hap)).2 rfl
  · obtainₛ q,hq := ⟪p ∪ {α}⟫
    have hqX := (hX q).mpr ⟨fun x hx => ((hq x).mp hx).elim (hpsub x) (fun eq => eq.symm ▸ ha),
      ZF.finite_insert_l I Z hω hpfin hq⟩
    refine ⟨q,inc q hqX (fun x hx => ⟨fun hxp => (hq x).mpr (Or.inl hxp),
      fun hxq => ((hq x).mp hxq).elim id (fun eq => (noSelf (eq ▸ hx)).elim)⟩),?_⟩
    intro eq
    exact hap (eq ▸ (hq α).mpr (Or.inr rfl))

set_predicate LeastCylinder_d / leastcylinder_m (κ X p U α) in M :=
  ⟪α ∈ κ ∧ CylinderIncluded_d(X,α,p,U) ∧ ∀ β ∈ α, ¬ CylinderIncluded_d(X,β,p,U)⟫

theorem least_cylinder_exists {κ X p U : M.Domain} (hκ : M.IsOrdinal κ)
    (hU : CylinderOpen_d κ X U) (hp : M.mem p U) : ∃ α, LeastCylinder_d κ X p U α := by
  obtain ⟨a,ha,inc⟩ := hU.2 p hp
  obtainₛ A,hA := ⟪α ∈ κ | CylinderIncluded_d(X,α,p,U)⟫
  obtain ⟨α,hα,hmin⟩ := hκ.least_eq_l Z.1 (fun b hb => ((hA b).mp hb).1) ⟨a,(hA a).mpr ⟨ha,inc⟩⟩
  obtain ⟨hακ,inc⟩ := (hA α).mp hα
  refine ⟨α,hακ,inc,fun β hβ hb => ?_⟩
  have hβκ := hκ.transitive α hακ β hβ
  rcases hmin β ((hA β).mpr ⟨hβκ,hb⟩) with eq | hgt
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) α (eq ▸ hβ)
  · exact hκ.wellOrder.linear.irrefl α hακ (hκ.wellOrder.linear.trans α hακ β hβκ α hακ hgt hβ)

theorem least_cylinder_unique {κ X p U α β : M.Domain} (hκ : M.IsOrdinal κ)
    (hα : LeastCylinder_d κ X p U α) (hβ : LeastCylinder_d κ X p U β) : α = β := by
  rcases hκ.compare_eq_l Z.1 hα.1 hβ.1 with eq | h | h
  · exact eq
  · exact (hβ.2.2 α h hα.2.1).elim
  · exact (hα.2.2 β h hβ.2.1).elim

theorem cylinders_pspace {ω κ X τ : M.Domain} (hω : M.IsOmega ω)
    (limκ : M.IsLimitOrdinal κ) (hκ : UncountableCofCard_d I ω κ)
    (hτ : CylinderTopology_d κ X τ) : WPspace_d I ω X τ := by
  intro F countF hF U hU
  apply (hτ U).mpr
  refine ⟨fun p hp => ((hU p).mp hp).1,?_⟩
  intro p hp
  obtain ⟨hpX,hpF⟩ := (hU p).mp hp
  obtainₛ A,hA,f,hf,reads := ⟪V ∈ F ↦ α | LeastCylinder_d(κ,X,p,V,α)⟫ using I
  case total => exact fun V hV => least_cylinder_exists Z limκ.1 ((hτ V).mp (hF V hV)) (hpF V hV)
  case unique => exact fun _ _ _ _ => least_cylinder_unique Z limκ.1
  have countA := count_image I Z hω countF hf
    (fun a ha => ((hA a).mp ha).imp fun V hV => ⟨hV.1,(reads V a).mpr hV⟩)
  have subA : M.MemberSubset A κ := fun a ha => ((hA a).mp ha).elim fun V hV => hV.2.1
  have boundA : M.IsBoundedSubsetOfOrdinal A κ := by
    rcases Structure.bounded_or_cofinalSubset Z limκ subA with hb | hc
    · exact hb
    · obtain ⟨_,cf,hcf,hωcf⟩ := hκ
      have hcfω := (ZF.cf_omega_countable_l I Z hω).mpr ⟨A,hc,countA⟩
      have eq := hcf.eq hcfω
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) ω (eq ▸ hωcf)).elim
  obtain ⟨a,ha,hbound⟩ := boundA.exists_bound
  refine ⟨a,ha,fun q hq agree => (hU q).mpr ⟨hq,?_⟩⟩
  intro V hV
  obtain ⟨β,hβ,hread⟩ := hf.2.2 V hV
  have b := ((reads V β).mp hread).2
  rcases hbound β hβ with eq | hb
  · exact b.2.1 q hq (eq.symm ▸ agree)
  · exact b.2.1 q hq (agree_mono ((limκ.1.mem ha).transitive.memberSubset hb) agree)

theorem G_implies_WO_Pspace {ω κ : M.Domain} (hω : M.IsOmega ω)
    (hκ : UncountableCofCard_d I ω κ) : WOExistence_d I ω := by
  have infκ := hκ.1
  have limκ := ZF.infiniteCardinal_isLimitOrdinal Z I hω (ZF.omega_cardinal_l I Z hω) infκ
  obtain ⟨X,hX,countX⟩ := ZF.finite_family_space_l I Z hω infκ (ZF.exists_inclusionInjection Z I (fun _ hx => hx))
  obtain ⟨τ,hτ⟩ := cylinder_topology_exists Z (κ := κ) (X := X)
  have hne : ∃ a, M.mem a κ := by
    obtain ⟨e,_,heω⟩ := hω.1.1
    obtain ⟨f,hf⟩ := infκ.2
    obtain ⟨a,ha,_⟩ := hf.1.2.2 e heω
    exact ⟨a,ha⟩
  exact ⟨X,τ,⟨κ,infκ.1.1,countX⟩,top_read.mpr (cylinder_topology_is_top Z limκ.1 hne hτ),
    cylinders_hausdorff I Z limκ hX hτ,cylinders_zero_dim Z hτ,cylinders_crowded I Z hω hX hτ,
    cylinders_pspace I Z hω limκ hκ hτ⟩

/-- Source Q11.5, WO branch: exact equivalence, not just a sufficient
large-cardinal or choice assumption. -/
theorem question_11_5_WO {ω : M.Domain} (hω : M.IsOmega ω) :
    WOExistence_d I ω ↔ ∃ κ, UncountableCofCard_d I ω κ :=
  ⟨WO_Pspace_implies_G I Z hω,fun ⟨_,hκ⟩ => G_implies_WO_Pspace I Z hω hκ⟩

/-- The impossibility in any model (including Gitik's model, by its
published property) where all infinite cardinals have countable cofinality. -/
theorem no_uncountable_cofinality_no_WO_space {ω : M.Domain} (hω : M.IsOmega ω)
    (h : ∀ κ, M.IsInfiniteCardinal I ω κ → M.IsCofinality I ω κ) : ¬ WOExistence_d I ω := by
  intro hex
  obtain ⟨κ,infκ,cf,hcf,hωcf⟩ := (question_11_5_WO I Z hω).mp hex
  have eq := hcf.eq (h κ infκ)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) ω (eq ▸ hωcf)

/-- Exact property of the already-published Gitik model, rather than
postulating that all infinite cofinalities are ω. Cofinality idempotence
is proved in the pinned native-ZF library. -/
theorem all_uncountable_cardinals_singular_no_WO_space {ω : M.Domain}
    (hω : M.IsOmega ω)
    (singular : ∀ κ, M.IsCardinal I κ → M.mem ω κ →
      ∃ μ, M.mem μ κ ∧ M.IsCofinality I μ κ) : ¬ WOExistence_d I ω := by
  intro hex
  obtain ⟨κ,_,cf,hcf,hωcf⟩ := (question_11_5_WO I Z hω).mp hex
  obtain ⟨μ,hμ,hcfμ⟩ := singular cf hcf.1 hωcf
  have eq := hcf.idempotent Z I hcfμ
  exact KP.mem_irrefl_d (ZF.modelsKP Z) cf (eq ▸ hμ)

end TachtsisWajch

#print axioms TachtsisWajch.nonclosed_implies_G
#print axioms TachtsisWajch.WO_Pspace_implies_G
#print axioms TachtsisWajch.G_implies_WO_Pspace
#print axioms TachtsisWajch.question_11_5_WO
#print axioms TachtsisWajch.no_uncountable_cofinality_no_WO_space

#print axioms TachtsisWajch.all_uncountable_cardinals_singular_no_WO_space
