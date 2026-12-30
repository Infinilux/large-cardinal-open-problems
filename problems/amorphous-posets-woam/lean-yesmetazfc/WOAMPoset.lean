import WOAMCountableUnion
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! Countability of finite-chain posets under WOAM. Every recursion,
range, cone and choice graph below is an actual set of the model. -/
namespace BanerjeeGopaulsingh
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
open HuMaoShen
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate MinimumRank_d / minimumrank_m (e B x) in M using I :=
  ⟪x∈B ∧ ∃ n, Formula.satisfies_orderedPairMem_iff(x,n,e) ∧
    ∀ y∈B, ∀ k, Formula.satisfies_orderedPairMem_iff(y,k,e) → k∉n⟫

theorem minimumRank_exists {A κ e B : M.Domain} (hκ : M.IsOrdinal κ)
    (he : M.IsSetInjectionFromTo I e A κ) (hBA : M.MemberSubset B A)
    (hne : ∃ x, M.mem x B) : ∃ x, MinimumRank_d Z e B x := by
  obtainₛ K,hK := ⟪k∈κ | ∃ x∈B, Formula.satisfies_orderedPairMem_iff(x,k,e)⟫ using I
  obtain ⟨x,hx⟩ := hne
  obtain ⟨k,hk,hxk⟩ := he.1.2.2 x (hBA x hx)
  obtain ⟨n,hn,hmin⟩ := hκ.least_eq_l Z.1 (fun k hk => ((hK k).mp hk).1)
    ⟨k,(hK k).mpr ⟨hk,x,hx,hxk⟩⟩
  obtain ⟨hnκ,y,hy,hyn⟩ := (hK n).mp hn
  refine ⟨y,hy,n,hyn,?_⟩
  intro z hz j hzj hjn
  have hjκ := he.1.output_mem_of_pairMember hzj
  rcases hmin j ((hK j).mpr ⟨hjκ,z,hz,hzj⟩) with eq|hnj
  · exact KP.mem_irrefl_d (ZF.modelsKP Z) n (eq.symm ▸ hjn)
  · exact hκ.wellOrder.linear.irrefl n hnκ (hκ.wellOrder.linear.trans n hnκ j hjκ n hnκ hnj hjn)

theorem minimumRank_unique {A κ e B x y : M.Domain} (hκ : M.IsOrdinal κ)
    (he : M.IsSetInjectionFromTo I e A κ) (hx : MinimumRank_d Z e B x)
    (hy : MinimumRank_d Z e B y) : x=y := by
  obtain ⟨hxB,n,hxn,hmin⟩ := hx
  obtain ⟨hyB,k,hyk,hmink⟩ := hy
  have hnκ := he.1.output_mem_of_pairMember hxn
  have hkκ := he.1.output_mem_of_pairMember hyk
  rcases hκ.compare_eq_l Z.1 hnκ hkκ with eq|h|h
  · exact he.2 x y n hxn (eq.symm ▸ hyk)
  · exact False.elim (hmink x hxB n hxn h)
  · exact False.elim (hmin y hyB k hyk h)

/-- An increasing internal ω-sequence in a strict partial order
has an internally infinite chain as its actual range. -/
theorem increasing_sequence_contradiction {ω A R t : M.Domain} (hw : M.IsOmega ω)
    (hR : StrictPoset_d Z A R) (ht : M.IsSetFunctionFromTo I t ω A)
    (hchain : ∀ C, Chain_d Z A R C → Finite_d I ω C)
    (step : ∀ i j x y, M.SuccessorOf j i → M.PairMember I i x t →
      M.PairMember I j y t → M.PairMember I x y R) : False := by
  have hωord := hw.isOrdinal (ZF.modelsKP Z)
  have all : ∀ j, M.mem j ω → ∀ i, M.mem i j → ∀ x y,
      M.PairMember I i x t → M.PairMember I j y t → M.PairMember I x y R := by
    apply hw.induction (fun j => ∀ i, M.mem i j → ∀ x y,
      M.PairMember I i x t → M.PairMember I j y t → M.PairMember I x y R)
    · obtainₛ S,hS := ⟪j∈ω | ∀ i∈j, ∀ x y, Formula.satisfies_orderedPairMem_iff(i,x,t) →
        Formula.satisfies_orderedPairMem_iff(j,y,t) → Formula.satisfies_orderedPairMem_iff(x,y,R)⟫ using I
      exact ⟨S,hS⟩
    · exact fun e he i hi => False.elim (he i hi)
    · intro n hn ih s hs i hi x y hx hy
      rcases (hs i).mp hi with hi|eq
      · obtain ⟨z,hz,hnz⟩ := ht.2.2 n hn
        exact hR.2.2.2 x z y (ih i hi x z hx hnz) (step n s z y hs hnz hy)
      · have ei := Z.1.eq_of_same_members i n eq
        subst i
        exact step n s x y hs hx hy
  obtain ⟨C,hC⟩ := ZF.exists_range_of_setFunction Z I ht.1 ht.2.1
  have hCA : M.MemberSubset C A := fun x hx => by
    obtain ⟨i,hix⟩ := (hC x).mp hx
    exact ht.output_mem_of_pairMember hix
  have hCC : Chain_d Z A R C := ⟨hCA,fun x hx y hy => by
    obtain ⟨i,hix⟩ := (hC x).mp hx
    obtain ⟨j,hjy⟩ := (hC y).mp hy
    have hi := ht.input_mem_of_pairMember hix
    have hj := ht.input_mem_of_pairMember hjy
    rcases hωord.compare_eq_l Z.1 hi hj with eq|h|h
    · exact Or.inl (ht.1.2 i x y hix (eq.symm ▸ hjy))
    · exact Or.inr (Or.inl (all j hj i h x y hix hjy))
    · exact Or.inr (Or.inr (all i hi j h y x hjy hix))⟩
  have htC : M.IsSetInjectionFromTo I t ω C := ⟨⟨ht.1,ht.2.1,fun i hi => by
    obtain ⟨x,_,hix⟩ := ht.2.2 i hi
    exact ⟨x,(hC x).mpr ⟨i,hix⟩,hix⟩⟩,fun i j x hix hjx => by
      have hi := ht.input_mem_of_pairMember hix
      have hj := ht.input_mem_of_pairMember hjx
      have hx := ht.output_mem_of_pairMember hix
      rcases hωord.compare_eq_l Z.1 hi hj with eq|h|h
      · exact eq
      · exact False.elim (hR.2.2.1 x hx (all j hj i h x x hix hjx))
      · exact False.elim (hR.2.2.1 x hx (all i hi j h x x hjx hix))⟩
  obtain ⟨n,hn,f,hf⟩ := hchain C hCC
  exact ZF.omega_not_le_finite_l I Z hw n hn (ZF.exists_compositionInjection Z I htC hf)

set_predicate NoPredecessor_d / nopredecessor_m (X R x) in M using I :=
  ⟪x∈X ∧ ∀ y∈X, ¬ Formula.satisfies_orderedPairMem_iff(y,x,R)⟫

/-- Every nonempty subset has a minimal element; otherwise the least
predecessor in a fixed well-order gives an internal descending ω-chain. -/
theorem wellorderable_poset_minimal {ω A R X κ e : M.Domain} (hw : M.IsOmega ω)
    (hR : StrictPoset_d Z A R) (hκ : M.IsOrdinal κ)
    (he : M.IsSetInjectionFromTo I e A κ)
    (hchain : ∀ C, Chain_d Z A R C → Finite_d I ω C)
    (hXA : M.MemberSubset X A) (hne : ∃ x, M.mem x X) :
    ∃ x, NoPredecessor_d Z X R x := by
  classical
  apply Classical.byContradiction
  intro no
  have ex x (hx : M.mem x X) : ∃ L y, Cone_d Z X R x L ∧ MinimumRank_d Z e L y := by
    obtain ⟨L,hL⟩ := cone_exists Z (A:=X) (R:=R) (x:=x)
    have hLne : ∃ y, M.mem y L := by
      apply Classical.byContradiction
      intro nL
      exact no ⟨x,hx,fun y hy ryx => nL ⟨y,(hL y).mpr ⟨hy,ryx⟩⟩⟩
    obtain ⟨y,hy⟩ := minimumRank_exists Z hκ he (fun z hz => hXA z ((hL z).mp hz).1) hLne
    exact ⟨L,y,hL,hy⟩
  obtainₛ f,hf,hfr := ⟪x∈X ↦ y∈X | ∃ L, Cone_d(X,R,x,L) ∧ MinimumRank_d(e,L,y)⟫ using I
  case total => exact fun x hx => by obtain ⟨L,y,hL,hy⟩ := ex x hx; exact ⟨y,L,hL,hy⟩
  case unique =>
    rintro x _ y z ⟨L,hL,hy⟩ ⟨L',hL',hz⟩
    have eq := cone_unique Z hL hL'
    subst L'
    exact minimumRank_unique Z hκ he hy hz
  case bound =>
    rintro x y _ ⟨L,hL,hy⟩
    exact ((hL y).mp hy.1).1
  obtain ⟨a,ha⟩ := hne
  obtain ⟨g,hg⟩ := orbit_exists Z hw hf ha
  obtain ⟨R',hR',rev⟩ := reverse_poset Z hR
  have gA : M.IsSetFunctionFromTo I g ω A := ⟨hg.1.1,hg.1.2.1,fun i hi => by
    obtain ⟨x,hx,hix⟩ := hg.1.2.2 i hi
    exact ⟨x,hXA x hx,hix⟩⟩
  apply increasing_sequence_contradiction Z hw hR' gA
  · intro C hC
    exact hchain C ⟨hC.1,fun x hx y hy => by
      rcases hC.2 x hx y hy with h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr ((rev x y).mp h))
      · exact Or.inr (Or.inl ((rev y x).mp h))⟩
  · intro i j x y hsucc hix hjy
    obtain ⟨_,L,hL,hy⟩ := (hfr x y).mp (hg.2.2 i j x y hsucc hix hjy)
    exact (rev x y).mpr ((hL y).mp hy.1).2


set_predicate StrictUpper_d / strictupper_m (X R x U) in M using I :=
  ⟪∀ y, y∈U ↔ y∈X ∧ Formula.satisfies_orderedPairMem_iff(x,y,R)⟫

set_predicate InclusiveUpper_d / inclusiveupper_m (X R x U) in M using Z.1,I :=
  ⟪∀ y, y∈U ↔ y∈X ∧ (Formula.satisfies_extensionalEq_iff_eq(y,x) ∨
    Formula.satisfies_orderedPairMem_iff(x,y,R))⟫

theorem strictUpper_exists {X R x : M.Domain} :
    ∃ U, StrictUpper_d Z X R x U := by
  obtainₛ U,hU := ⟪y∈X | Formula.satisfies_orderedPairMem_iff(x,y,R)⟫ using I
  exact ⟨U,hU⟩

theorem strictUpper_unique {X R x U V : M.Domain} (hU : StrictUpper_d Z X R x U)
    (hV : StrictUpper_d Z X R x V) : U=V :=
  Z.1.eq_of_same_members U V (fun y => (hU y).trans (hV y).symm)

set_predicate EqOrRel_d / eqorrel_m (R x y) in M using Z.1,I :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(y,x) ∨ Formula.satisfies_orderedPairMem_iff(x,y,R)⟫

set_predicate EqOrPred_d / eqorpred_m (R x z) in M using Z.1,I :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(z,x) ∨ Formula.satisfies_orderedPairMem_iff(z,x,R)⟫

theorem inclusiveUpper_exists {X R x : M.Domain} :
    ∃ U, InclusiveUpper_d Z X R x U := by
  obtainₛ U,hU := ⟪y∈X | EqOrRel_d(R,x,y)⟫ using I
  exact ⟨U,hU⟩

theorem inclusiveUpper_unique {X R x U V : M.Domain} (hU : InclusiveUpper_d Z X R x U)
    (hV : InclusiveUpper_d Z X R x V) : U=V :=
  Z.1.eq_of_same_members U V (fun y => (hU y).trans (hV y).symm)

/-- Every point lies above a minimal point in the subset, by applying
minimality to its own inclusive lower cone. -/
theorem point_above_minimal {ω A R X κ e x : M.Domain} (hw : M.IsOmega ω)
    (hR : StrictPoset_d Z A R) (hκ : M.IsOrdinal κ)
    (he : M.IsSetInjectionFromTo I e A κ)
    (hchain : ∀ C, Chain_d Z A R C → Finite_d I ω C)
    (hXA : M.MemberSubset X A) (hx : M.mem x X) :
    ∃ y, NoPredecessor_d Z X R y ∧ (x=y ∨ M.PairMember I y x R) := by
  obtainₛ L,hL := ⟪z∈X | EqOrPred_d(R,x,z)⟫ using I
  have hLA : M.MemberSubset L A := fun z hz => hXA z ((hL z).mp hz).1
  obtain ⟨y,hy,hymin⟩ := wellorderable_poset_minimal Z hw hR hκ he hchain hLA
    ⟨x,(hL x).mpr ⟨hx,Or.inl rfl⟩⟩
  obtain ⟨hyX,hyx⟩ := (hL y).mp hy
  refine ⟨y,⟨hyX,?_⟩,hyx.imp_left Eq.symm⟩
  intro z hz hzy
  apply hymin z
  · apply (hL z).mpr
    refine ⟨hz,Or.inr ?_⟩
    rcases hyx with eq|hyx
    · exact eq ▸ hzy
    · exact hR.2.2.2 z y x hzy hyx
  · exact hzy

/-- In an uncountable subset, some strict upper cone is uncountable.
The countable minimal antichain covers the subset by inclusive upper cones;
CUT then forces one cone uncountable. -/
theorem uncountable_strictUpper {ω A R X κ e : M.Domain} (hw : M.IsOmega ω)
    (hwoam : WOAM_d Z ω) (hR : StrictPoset_d Z A R) (hκ : M.IsOrdinal κ)
    (he : M.IsSetInjectionFromTo I e A κ)
    (hchain : ∀ C, Chain_d Z A R C → Finite_d I ω C)
    (hanti : ∀ C, Antichain_d Z A R C → M.CardinalLessOrEqual I C ω)
    (hXA : M.MemberSubset X A) (hX : ¬ M.CardinalLessOrEqual I X ω) :
    ∃ x U, M.mem x X ∧ StrictUpper_d Z X R x U ∧ ¬ M.CardinalLessOrEqual I U ω := by
  obtainₛ B,hB := ⟪x∈X | NoPredecessor_d(X,R,x)⟫ using I
  have hb : Antichain_d Z A R B := ⟨fun x hx => hXA x ((hB x).mp hx).1,fun x hx y hy hxy =>
    ((hB y).mp hy).2.2 x ((hB x).mp hx).1 hxy⟩
  have hBc := hanti B hb
  obtainₛ P,hP := ⟪𝒫(X)⟫
  obtainₛ F,hF := ⟪U∈P | ∃ x∈B, InclusiveUpper_d(X,R,x,U)⟫ using I
  obtainₛ f,hf,fr := ⟪x∈B ↦ U∈F | InclusiveUpper_d(X,R,x,U)⟫ using I
  case total => exact fun x _ => inclusiveUpper_exists Z (X:=X) (R:=R) (x:=x)
  case unique => exact fun _ _ _ _ h h' => inclusiveUpper_unique Z h h'
  case bound => exact fun x U hx h => (hF U).mpr ⟨(hP U).mpr (fun y hy => ((h y).mp hy).1),x,hx,h⟩
  have onto : M.IsSetSurjectiveOnto I f B F := fun U hU => by
    obtain ⟨_,x,hx,h⟩ := (hF U).mp hU
    exact ⟨x,hx,(fr x U).mpr ⟨hx,h⟩⟩
  have hFc := ZF.ordinal_image_bound_l I Z (hw.isOrdinal (ZF.modelsKP Z)) hBc hf onto
  have union : M.IsUnionOf X F := fun x => ⟨fun hx => by
    obtain ⟨y,hy,hxy⟩ := point_above_minimal Z hw hR hκ he hchain hXA hx
    have hyB := (hB y).mpr ⟨hy.1,hy⟩
    obtain ⟨U,hU,hyU⟩ := hf.2.2 y hyB
    exact ⟨U,hU,((fr y U).mp hyU).2 x |>.mpr ⟨hx,hxy⟩⟩,
    fun ⟨U,hU,hxU⟩ => (hP U).mp ((hF U).mp hU).1 x hxU⟩
  have hnotall : ∃ U, M.mem U F ∧ ¬ M.CardinalLessOrEqual I U ω := by
    apply Classical.byContradiction
    intro h
    exact hX (woam_countable_union Z hw hwoam hFc union (fun U hU =>
      Classical.byContradiction (fun h' => h ⟨U,hU,h'⟩)))
  obtain ⟨V,hV,hVc⟩ := hnotall
  obtain ⟨_,x,hxB,hVx⟩ := (hF V).mp hV
  have hx := ((hB x).mp hxB).1
  obtain ⟨U,hU⟩ := strictUpper_exists Z (X:=X) (R:=R) (x:=x)
  refine ⟨x,U,hx,hU,fun hUc => hVc (ZF.countable_insert_l I Z (a:=x) hw hUc ?_)⟩
  intro y
  constructor
  · intro hy
    obtain ⟨hyX,h⟩ := (hVx y).mp hy
    exact h.elim Or.inr (fun h => Or.inl ((hU y).mpr ⟨hyX,h⟩))
  · rintro (h|rfl)
    · exact (hVx y).mpr ⟨((hU y).mp h).1,Or.inr ((hU y).mp h).2⟩
    · exact (hVx y).mpr ⟨hx,Or.inl rfl⟩


set_predicate GoodUpper_d / goodupper_m (ω X R x) in M using Z,I :=
  ⟪x∈X ∧ ∃ U, strictupper_sat_l(X,R,x,U) ∧ ¬ Formula.satisfies_cardinalLessOrEqual_iff(U,ω)⟫

set_predicate GoodUpperSet_d / goodupperset_m (ω X R B) in M using Z,I :=
  ⟪∀ x, x∈B ↔ goodupper_sat_l(ω,X,R,x)⟫

/-- The fixed ordinal ranking makes the choice of a point with
uncountable upper cone deterministic, in the model. -/
theorem wellorderable_poset_countable {ω A R : M.Domain} (hw : M.IsOmega ω)
    (hwoam : WOAM_d Z ω) (hR : StrictPoset_d Z A R)
    (hA : WellOrderable_d Z A)
    (hchain : ∀ C, Chain_d Z A R C → Finite_d I ω C)
    (hanti : ∀ C, Antichain_d Z A R C → M.CardinalLessOrEqual I C ω) :
    M.CardinalLessOrEqual I A ω := by
  classical
  apply Classical.byContradiction
  intro hAc
  obtain ⟨κ,hκ,e,he⟩ := hA
  obtainₛ P,hP := ⟪𝒫(A)⟫
  obtainₛ V,hV := ⟪X∈P | ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,ω)⟫ using I
  have hAV : M.mem A V := (hV A).mpr ⟨(hP A).mpr (fun _ => id),hAc⟩
  have choice_exists X (hXV : M.mem X V) : ∃ B x,
      GoodUpperSet_d Z ω X R B ∧ MinimumRank_d Z e B x := by
    obtain ⟨hXP,hXc⟩ := (hV X).mp hXV
    have hXA := (hP X).mp hXP
    obtain ⟨x,U,hx,hU,hUc⟩ := uncountable_strictUpper Z hw hwoam hR hκ he hchain hanti hXA hXc
    obtainₛ B,hB := ⟪x∈X | GoodUpper_d(ω,X,R,x)⟫ using I
    have exactB : GoodUpperSet_d Z ω X R B := fun x => (hB x).trans
      ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
    obtain ⟨y,hy⟩ := minimumRank_exists Z hκ he
      (fun z hz => hXA z ((hB z).mp hz).1)
      ⟨x,(hB x).mpr ⟨hx,hx,U,hU,hUc⟩⟩
    exact ⟨B,y,exactB,hy⟩
  obtainₛ c,hc,cr := ⟪X∈V ↦ x∈A | ∃ B, GoodUpperSet_d(ω,X,R,B) ∧ MinimumRank_d(e,B,x)⟫ using I
  case total => exact fun X hX => by obtain ⟨B,x,hB,hx⟩ := choice_exists X hX; exact ⟨x,B,hB,hx⟩
  case unique =>
    rintro X _ x y ⟨B,hB,hx⟩ ⟨C,hC,hy⟩
    have eq := Z.1.eq_of_same_members B C (fun z => (hB z).trans (hC z).symm)
    subst C
    exact minimumRank_unique Z hκ he hx hy
  case bound =>
    rintro X x hX ⟨B,hB,hx⟩
    exact (hP X).mp ((hV X).mp hX).1 x ((hB x).mp hx.1).1
  have good X x (h : M.PairMember I X x c) : GoodUpper_d Z ω X R x := by
    obtain ⟨_,B,hB,hx⟩ := (cr X x).mp h
    exact (hB x).mp hx.1
  obtainₛ f,hf,fr := ⟪X∈V ↦ U∈V | ∃ x, Formula.satisfies_orderedPairMem_iff(X,x,c) ∧ StrictUpper_d(X,R,x,U)⟫ using I
  case total =>
    intro X hX
    obtain ⟨x,_,hXx⟩ := hc.2.2 X hX
    obtain ⟨_,U,hU,_⟩ := good X x hXx
    exact ⟨U,x,hXx,hU⟩
  case unique =>
    rintro X _ U U' ⟨x,hXx,hU⟩ ⟨y,hXy,hU'⟩
    have eq := hc.1.2 X x y hXx hXy
    subst y
    exact strictUpper_unique Z hU hU'
  case bound =>
    rintro X U hX ⟨x,hXx,hU⟩
    obtain ⟨_,U',hU',hUc⟩ := good X x hXx
    have eq := strictUpper_unique Z hU hU'
    subst U'
    exact (hV U).mpr ⟨(hP U).mpr (fun z hz => (hP X).mp ((hV X).mp hX).1 z ((hU z).mp hz).1),hUc⟩
  obtain ⟨s,hs⟩ := orbit_exists Z hw hf hAV
  obtain ⟨t,ht,tr⟩ := ZF.exists_compositionFunction Z I hs.1 hc
  apply increasing_sequence_contradiction Z hw hR ht hchain
  intro i j x y hsucc hix hjy
  obtain ⟨_,X,hiX,hXx⟩ := (tr i x).mp hix
  obtain ⟨_,U,hjU,hUy⟩ := (tr j y).mp hjy
  obtain ⟨_,z,hXz,hU⟩ := (fr X U).mp (hs.2.2 i j X U hsucc hiX hjU)
  have eq := hc.1.2 X z x hXz hXx
  subst z
  exact ((hU y).mp (good U y hUy).1).2

/-- Exact ZF answer to the stated WOAM implication. -/
theorem question6_3 {ω : M.Domain} (hw : M.IsOmega ω) (hwoam : WOAM_d Z ω) :
    CACCountable_d Z ω := by
  intro A R hR hchain hanti
  exact wellorderable_poset_countable Z hw hwoam hR
    (woam_poset_wellorderable Z hw hwoam hR hanti) hchain hanti


/-- Ordinal-injectability is equivalent to actual set-coded
well-orderability (in arbitrary models of ZF). -/
theorem wellorderable_iff_coded {A : M.Domain} :
    WellOrderable_d Z A ↔ ∃ R, M.IsSetRelationOn I R A ∧ M.IsSetCodedWellOrder I R A := by
  constructor
  · intro hA
    obtain ⟨κ,f,hκ,hf⟩ := wellorderable_enum Z hA
    -- Pull the ordinal order back through the actual bijection.
    obtain ⟨g,hg⟩ := ZF.exists_inverseBijection Z I hf
    obtainₛ C,hC := ⟪A × A⟫ using I
    obtainₛ E,hE := ⟪p∈C | ∃ x y k l, kpair_sat_l(p,x,y) ∧
      Formula.satisfies_orderedPairMem_iff(x,k,g) ∧ Formula.satisfies_orderedPairMem_iff(y,l,g) ∧ k∈l⟫ using I
    have read x y : M.PairMember I x y E ↔ M.mem x A ∧ M.mem y A ∧
        ∃ k l, M.PairMember I x k g ∧ M.PairMember I y l g ∧ M.mem k l := by
      constructor
      · rintro ⟨p,hp,he⟩
        obtain ⟨hCp,x',y',k,l,hp',hxk,hyl,hkl⟩ := (hE p).mp he
        obtain ⟨rfl,rfl⟩ := I.injective hp hp'
        exact ⟨hg.1.1.input_mem_of_pairMember hxk,hg.1.1.input_mem_of_pairMember hyl,k,l,hxk,hyl,hkl⟩
      · rintro ⟨hx,hy,k,l,hxk,hyl,hkl⟩
        obtain ⟨p,hp⟩ := I.total x y
        exact ⟨p,hp,(hE p).mpr ⟨(hC p).mpr ⟨x,hx,y,hy,hp⟩,x,y,k,l,hp,hxk,hyl,hkl⟩⟩
    have hER : M.IsSetRelationOn I E A := ⟨fun p hp => by
      obtain ⟨_,x,y,_,_,hp',_,_,_⟩ := (hE p).mp hp
      exact ⟨x,y,hp'⟩,fun x y h => ⟨((read x y).mp h).1,((read x y).mp h).2.1⟩⟩
    refine ⟨E,hER,⟨⟨hER.1,⟨⟨?_,?_⟩,?_⟩⟩,?_⟩⟩
    · intro x hx h
      obtain ⟨_,_,k,l,hxk,hxl,hkl⟩ := (read x x).mp h
      have eq := hg.1.1.1.2 x k l hxk hxl
      subst l
      exact hκ.wellOrder.linear.irrefl k (hg.1.1.output_mem_of_pairMember hxk) hkl
    · intro x hx y hy z hz hxy hyz
      obtain ⟨_,_,k,l,hxk,hyl,hkl⟩ := (read x y).mp hxy
      obtain ⟨_,_,l',m,hyl',hzm,hlm⟩ := (read y z).mp hyz
      have eq := hg.1.1.1.2 y l l' hyl hyl'
      subst l'
      exact (read x z).mpr ⟨hx,hz,k,m,hxk,hzm,hκ.wellOrder.linear.trans
        k (hg.1.1.output_mem_of_pairMember hxk) l (hg.1.1.output_mem_of_pairMember hyl)
        m (hg.1.1.output_mem_of_pairMember hzm) hkl hlm⟩
    · intro x hx y hy
      obtain ⟨k,hk,hxk⟩ := hg.1.1.2.2 x hx
      obtain ⟨l,hl,hyl⟩ := hg.1.1.2.2 y hy
      rcases hκ.compare_eq_l Z.1 hk hl with eq|h|h
      · have xy := hg.1.2 x y k hxk (eq.symm ▸ hyl)
        exact Or.inl (fun _ => by rw [xy])
      · exact Or.inr (Or.inl ((read x y).mpr ⟨hx,hy,k,l,hxk,hyl,h⟩))
      · exact Or.inr (Or.inr ((read y x).mpr ⟨hy,hx,l,k,hyl,hxk,h⟩))
    · intro S hSA hne
      classical
      obtain ⟨x,hx,n,hxn,hmin⟩ := minimumRank_exists Z hκ hg.1 hSA hne
      refine ⟨x,hx,?_⟩
      intro y hy
      obtain ⟨m,hm,hym⟩ := hg.1.1.2.2 y (hSA y hy)
      rcases hκ.compare_eq_l Z.1 (hg.1.1.output_mem_of_pairMember hxn) hm with eq|h|h
      · have xy := hg.1.2 x y n hxn (eq.symm ▸ hym)
        exact Or.inl (fun _ => by rw [xy])
      · exact Or.inr ((read x y).mpr ⟨hSA x hx,hSA y hy,n,m,hxn,hym,h⟩)
      · exact False.elim (hmin y hy m hym h)
  · rintro ⟨R,hR,hW⟩
    obtain ⟨κ,hT,_⟩ := ZF.wellOrderType_existsUnique Z I hW
    obtain ⟨f,hf⟩ := hT.equinumerous Z I hW
    exact ⟨κ,hT.isOrdinal Z I hW,f,hf.1⟩

/-- Non-strict presentation of partial orders, used interchangeably
with the strict one in the original question. -/
set_predicate ReflexivePoset_d / reflexiveposet_m (A R) in M using Z.1,I :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → x∈A ∧ y∈A) ∧
    (∀ x∈A, Formula.satisfies_orderedPairMem_iff(x,x,R)) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) →
      Formula.satisfies_orderedPairMem_iff(y,x,R) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ∀ x y z, Formula.satisfies_orderedPairMem_iff(x,y,R) →
      Formula.satisfies_orderedPairMem_iff(y,z,R) → Formula.satisfies_orderedPairMem_iff(x,z,R)⟫

set_predicate ReflexiveChain_d / reflexivechain_m (A R C) in M using I :=
  ⟪C⊆A ∧ ∀ x∈C, ∀ y∈C,
    Formula.satisfies_orderedPairMem_iff(x,y,R) ∨ Formula.satisfies_orderedPairMem_iff(y,x,R)⟫

set_predicate ReflexiveAntichain_d / reflexiveantichain_m (A R C) in M using Z.1,I :=
  ⟪C⊆A ∧ ∀ x∈C, ∀ y∈C, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) →
    ¬ Formula.satisfies_orderedPairMem_iff(x,y,R)⟫

set_predicate DifferentEdge_d / differentedge_m (R p) in M using Z.1,I :=
  ⟪∃ x y, kpair_sat_l(p,x,y) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ p∈R⟫

theorem question6_3_reflexive {ω A R : M.Domain} (hw : M.IsOmega ω)
    (hwoam : WOAM_d Z ω) (hR : ReflexivePoset_d Z A R)
    (hchain : ∀ C, ReflexiveChain_d Z A R C → Finite_d I ω C)
    (hanti : ∀ C, ReflexiveAntichain_d Z A R C → M.CardinalLessOrEqual I C ω) :
    M.CardinalLessOrEqual I A ω := by
  obtainₛ E,hE := ⟪p∈R | DifferentEdge_d(R,p)⟫ using I
  have read x y : M.PairMember I x y E ↔ x≠y ∧ M.PairMember I x y R := by
    constructor
    · rintro ⟨p,hp,he⟩
      obtain ⟨hpR,x',y',hp',hne,_⟩ := (hE p).mp he
      obtain ⟨rfl,rfl⟩ := I.injective hp hp'
      exact ⟨hne,p,hp,hpR⟩
    · rintro ⟨hne,p,hp,hpR⟩
      exact ⟨p,hp,(hE p).mpr ⟨hpR,x,y,hp,hne,hpR⟩⟩
  have hER : StrictPoset_d Z A E := ⟨fun p hp => hR.1 p ((hE p).mp hp).1,
    fun x y h => hR.2.1 x y ((read x y).mp h).2,
    fun x _ h => ((read x x).mp h).1 rfl,
    fun x y z hxy hyz => by
      obtain ⟨hne,hxy⟩ := (read x y).mp hxy
      obtain ⟨_,hyz⟩ := (read y z).mp hyz
      exact (read x z).mpr ⟨fun eq => hne (hR.2.2.2.1 x y hxy (eq.symm ▸ hyz)),
        hR.2.2.2.2 x y z hxy hyz⟩⟩
  apply question6_3 Z hw hwoam A E hER
  · intro C hC
    exact hchain C ⟨hC.1,fun x hx y hy => by
      rcases hC.2 x hx y hy with eq|h|h
      · exact Or.inl (eq ▸ hR.2.2.1 x (hC.1 x hx))
      · exact Or.inl ((read x y).mp h).2
      · exact Or.inr ((read y x).mp h).2⟩
  · intro C hC
    exact hanti C ⟨hC.1,fun x hx y hy hne h => hC.2 x hx y hy ((read x y).mpr ⟨hne,h⟩)⟩

set_predicate Q63_d / q63_m () bound in M using Z,I :=
  ⟪∀ ω, Formula.satisfies_isOmega_iff(ω) → woam_sat_l(ω) → caccountable_sat_l(ω)⟫

noncomputable def q63Sentence : Sentence := ⟨q63_m,q63_m_freeClosed⟩

omit Z
theorem q63_models (Z : M.Models ZF) : M.SatisfiesSentence q63Sentence := by
  intro free
  exact (q63_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω hw hwoam => question6_3 Z hw hwoam)

/-- The literature-derived answer is provable in first-order ZF. -/
theorem q63_derives_ZF : Derives ZF q63Sentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact q63_models hN

end BanerjeeGopaulsingh

#print axioms BanerjeeGopaulsingh.wellorderable_poset_countable
#print axioms BanerjeeGopaulsingh.question6_3
#print axioms BanerjeeGopaulsingh.q63_models
#print axioms BanerjeeGopaulsingh.q63_derives_ZF

#print axioms BanerjeeGopaulsingh.wellorderable_iff_coded
#print axioms BanerjeeGopaulsingh.question6_3_reflexive
