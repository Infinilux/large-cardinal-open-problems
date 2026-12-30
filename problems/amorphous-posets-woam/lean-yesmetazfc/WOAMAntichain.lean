import AmorphousProjectiveConverse

/-! Jeřábek's cofinite-antichain lemma and the OD-independent finite
carrier facts needed for the literature-derived Banerjee--Gopaulsingh Q6.3.
The set model is arbitrary ZF; all finite sizes are internal. -/
namespace BanerjeeGopaulsingh
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
open HuMaoShen
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate StrictPoset_d / strictposet_m (A R) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧
    (∀ x y, Formula.satisfies_orderedPairMem_iff(x,y,R) → x∈A ∧ y∈A) ∧
    (∀ x∈A, ¬ Formula.satisfies_orderedPairMem_iff(x,x,R)) ∧
    ∀ x y z, Formula.satisfies_orderedPairMem_iff(x,y,R) →
       Formula.satisfies_orderedPairMem_iff(y,z,R) → Formula.satisfies_orderedPairMem_iff(x,z,R)⟫

set_predicate Antichain_d / antichain_m (A R C) in M using I :=
  ⟪C⊆A ∧ ∀ x∈C, ∀ y∈C, ¬ Formula.satisfies_orderedPairMem_iff(x,y,R)⟫

set_predicate Chain_d / chain_m (A R C) in M using Z.1,I :=
  ⟪C⊆A ∧ ∀ x∈C, ∀ y∈C, Formula.satisfies_extensionalEq_iff_eq(x,y) ∨
    Formula.satisfies_orderedPairMem_iff(x,y,R) ∨ Formula.satisfies_orderedPairMem_iff(y,x,R)⟫

set_predicate Cone_d / cone_m (A R x L) in M using I :=
  ⟪∀ y, y∈L ↔ y∈A ∧ Formula.satisfies_orderedPairMem_iff(y,x,R)⟫

set_predicate ConeSize_d / conesize_m (A R x n) in M using Z,I :=
  ⟪∃ L f, cone_sat_l(A,R,x,L) ∧ Formula.satisfies_isBijectionFromTo_iff(f,n,L)⟫

set_predicate BoundedConeSize_d / boundedconesize_m (ω A R x n) in M using Z,I :=
  ⟪n∈ω ∧ conesize_sat_l(A,R,x,n)⟫

set_predicate LowerFinite_d / lowerfinite_m (ω A R x) in M using Z,I :=
  ⟪∃ L, cone_sat_l(A,R,x,L) ∧ Finite_d(ω,L)⟫

theorem cone_exists {A R x : M.Domain} : ∃ L, Cone_d Z A R x L := by
  obtainₛ L,hL := ⟪y∈A | Formula.satisfies_orderedPairMem_iff(y,x,R)⟫ using I
  exact ⟨L,hL⟩

theorem cone_unique {A R x L L' : M.Domain} (hL : Cone_d Z A R x L) (hL' : Cone_d Z A R x L') : L=L' :=
  Z.1.eq_of_same_members L L' (fun y => (hL y).trans (hL' y).symm)

theorem cone_size_unique {ω A R x n m : M.Domain} (hw : M.IsOmega ω)
    (hn : M.mem n ω) (hm : M.mem m ω) (hs : ConeSize_d Z A R x n) (hs' : ConeSize_d Z A R x m) : n=m := by
  obtain ⟨L,f,hL,hf⟩ := hs
  obtain ⟨L',g,hL',hg⟩ := hs'
  have e := cone_unique Z hL hL'
  subst L'
  obtain ⟨f',hf'⟩ := ZF.exists_inverseBijection Z I hf
  obtain ⟨g',hg'⟩ := ZF.exists_inverseBijection Z I hg
  rcases ordinal_nat_le Z hw hn hm (ZF.exists_compositionInjection Z I hf.1 hg'.1) with h|e
  · rcases ordinal_nat_le Z hw hm hn (ZF.exists_compositionInjection Z I hg.1 hf'.1) with h'|e
    · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) n
        ((hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.trans n hn m hm n hn h h'))
    · exact e.symm
  · exact e

theorem finite_countable {ω A : M.Domain} (hw : M.IsOmega ω) (hf : Finite_d I ω A) :
    M.CardinalLessOrEqual I A ω := by
  obtain ⟨n,hn,j,hj⟩ := hf
  obtain ⟨i,hi⟩ := ZF.exists_inclusionInjection Z I ((hw.isOrdinal (ZF.modelsKP Z)).transitive n hn)
  exact ZF.exists_compositionInjection Z I hj hi

/-- A countable subset of an amorphous set is internally finite:
the image of its injection into omega is finite, not just externally thin. -/
theorem amorphous_countable_finite {ω A U : M.Domain} (hw : M.IsOmega ω)
    (ha : Amorphous_d Z ω A) (hUA : M.MemberSubset U A) (hU : M.CardinalLessOrEqual I U ω) :
    Finite_d I ω U := by
  obtain ⟨f,hf⟩ := hU
  obtain ⟨V,hV⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
  have hVω : M.MemberSubset V ω := fun x hx => by
    obtain ⟨i,hix⟩ := (hV x).mp hx
    exact hf.1.output_mem_of_pairMember hix
  have hfv : M.IsSetFunctionFromTo I f U V := ⟨hf.1.1,hf.1.2.1,fun i hi => by
    obtain ⟨x,_,hix⟩ := hf.1.2.2 i hi
    exact ⟨x,(hV x).mpr ⟨i,hix⟩,hix⟩⟩
  have onto : M.IsSetSurjectiveOnto I f U V := fun x hx => by
    obtain ⟨i,hi⟩ := (hV x).mp hx
    exact ⟨i,hf.1.input_mem_of_pairMember hi,hi⟩
  have hVf := amorphous_ordinal_image_finite Z hw ha hUA (hw.isOrdinal (ZF.modelsKP Z)) hVω hfv onto
  obtain ⟨n,hn,j,hj⟩ := hVf
  exact ⟨n,hn,ZF.exists_compositionInjection Z I (show M.IsSetInjectionFromTo I f U V from ⟨hfv,hf.2⟩) hj⟩

theorem amorphous_cofinite_antichain_lower {ω A R X : M.Domain}
    (hw : M.IsOmega ω) (ha : Amorphous_d Z ω A) (hR : StrictPoset_d Z A R)
    (hXA : M.MemberSubset X A) (hXinf : ¬ Finite_d I ω X)
    (hlower : ∀ x, M.mem x X → LowerFinite_d Z ω A R x) :
    ∃ C, Antichain_d Z A R C ∧ ¬ Finite_d I ω C ∧
      ∃ D, (∀ x, M.mem x D ↔ M.mem x A ∧ ¬ M.mem x C) ∧ Finite_d I ω D := by
  have ex x (hx : M.mem x X) : ∃ n, M.mem n ω ∧ ConeSize_d Z A R x n := by
    obtain ⟨L,hL,hLf⟩ := hlower x hx
    obtain ⟨n,g,hn,hg⟩ := finite_enum Z hw hLf
    exact ⟨n,hn,L,g,hL,hg⟩
  obtainₛ f,hf,hread := ⟪x∈X ↦ n∈ω | BoundedConeSize_d(ω,A,R,x,n)⟫ using I
  case total => exact ex
  case unique =>
    intro x _ n m hn hm
    exact cone_size_unique Z hw hn.1 hm.1 hn.2 hm.2
  case bound => exact fun _ _ _ h => h.1
  obtain ⟨Y,hY⟩ := ZF.exists_range_of_setFunction Z I hf.1 hf.2.1
  have hYω : M.MemberSubset Y ω := fun n hn => by
    obtain ⟨x,hxn⟩ := (hY n).mp hn
    exact hf.output_mem_of_pairMember hxn
  have hfY : M.IsSetFunctionFromTo I f X Y := ⟨hf.1,hf.2.1,fun x hx => by
    obtain ⟨n,_,hxn⟩ := hf.2.2 x hx
    exact ⟨n,(hY n).mpr ⟨x,hxn⟩,hxn⟩⟩
  have onto : M.IsSetSurjectiveOnto I f X Y := fun n hn => by
    obtain ⟨x,hxn⟩ := (hY n).mp hn
    exact ⟨x,hf.input_mem_of_pairMember hxn,hxn⟩
  have hYf := amorphous_ordinal_image_finite Z hw ha hXA (hw.isOrdinal (ZF.modelsKP Z)) hYω hfY onto
  have exC : ∃ n C, M.mem n Y ∧ (∀ x, M.mem x C ↔ M.mem x X ∧ M.PairMember I x n f) ∧ ¬ Finite_d I ω C := by
    apply Classical.byContradiction
    intro no
    obtainₛ P,hP := ⟪𝒫(X)⟫
    obtainₛ F,hF := ⟪C∈P | ∃ n∈Y, ∀ x, x∈C ↔ x∈X ∧ Formula.satisfies_orderedPairMem_iff(x,n,f)⟫ using I
    obtainₛ g,hg,hgr := ⟪n∈Y ↦ C∈F | ∀ x, x∈C ↔ x∈X ∧ Formula.satisfies_orderedPairMem_iff(x,n,f)⟫ using I
    case total =>
      intro n hn
      obtainₛ C,hC := ⟪x∈X | Formula.satisfies_orderedPairMem_iff(x,n,f)⟫ using I
      exact ⟨C,hC⟩
    case unique => exact fun _ _ C C' h h' => Z.1.eq_of_same_members C C' (fun x => (h x).trans (h' x).symm)
    case bound => exact fun n C hn hc => (hF C).mpr ⟨(hP C).mpr (fun x hx => ((hc x).mp hx).1),n,hn,hc⟩
    have ontoF : M.IsSetSurjectiveOnto I g Y F := fun C hC => by
      obtain ⟨_,n,hn,hc⟩ := (hF C).mp hC
      exact ⟨n,hn,(hgr n C).mpr ⟨hn,hc⟩⟩
    have hFfin := ZF.finite_image_l I Z hw hYf hg ontoF
    obtainₛ W,hW := ⟪⋃F⟫
    have hWfin := ZF.finite_union_family_l I Z hw hFfin (fun C hC => by
      obtain ⟨_,n,hn,hc⟩ := (hF C).mp hC
      exact Classical.byContradiction (fun h => no ⟨n,C,hn,hc,h⟩)) hW
    have hXW : M.MemberSubset X W := by
      intro x hx
      obtain ⟨n,hn,hxn⟩ := hfY.2.2 x hx
      obtain ⟨C,hC,hnC⟩ := hg.2.2 n hn
      exact (hW x).mpr ⟨C,hC,(((hgr n C).mp hnC).2 x).mpr ⟨hx,hxn⟩⟩
    exact hXinf (ZF.finite_subset_l I Z hWfin hXW)
  obtain ⟨n,C,hn,hC,hCinf⟩ := exC
  have hCA : M.MemberSubset C A := fun x hx => hXA x ((hC x).mp hx).1
  have hanti : Antichain_d Z A R C := by
    refine ⟨hCA,?_⟩
    intro x hx y hy hxy
    obtain ⟨hxX,hxn⟩ := (hC x).mp hx
    obtain ⟨hyX,hyn⟩ := (hC y).mp hy
    obtain ⟨_,_,L,g,hL,hg⟩ := (hread x n).mp hxn
    obtain ⟨_,_,L',g',hL',hg'⟩ := (hread y n).mp hyn
    have sub : M.MemberSubset L L' := fun z hz => (hL' z).mpr ⟨((hL z).mp hz).1,
      hR.2.2.2 z x y ((hL z).mp hz).2 hxy⟩
    have hxL' := (hL' x).mpr ⟨hCA x hx,hxy⟩
    have hxL : ¬ M.mem x L := fun h => hR.2.2.1 x (hCA x hx) ((hL x).mp h).2
    exact KP.mem_irrefl_d (ZF.modelsKP Z) n
      (geom_proper_subset_lt Z hw (hYω n hn) (hYω n hn) hg hg' sub ⟨x,hxL',hxL⟩)
  exact ⟨C,hanti,hCinf,(finite_or_cofinite Z ha hCA).resolve_left hCinf⟩


theorem reverse_poset {A R : M.Domain} (hR : StrictPoset_d Z A R) :
    ∃ R', StrictPoset_d Z A R' ∧ ∀ x y, M.PairMember I x y R' ↔ M.PairMember I y x R := by
  obtainₛ P,hP := ⟪A × A⟫ using I
  obtainₛ R',hR' := ⟪p∈P | ∃ x y, kpair_sat_l(p,x,y) ∧ Formula.satisfies_orderedPairMem_iff(y,x,R)⟫ using I
  have read x y : M.PairMember I x y R' ↔ M.PairMember I y x R := by
    constructor
    · rintro ⟨p,hp,hr⟩
      obtain ⟨_,x',y',hp',hxy⟩ := (hR' p).mp hr
      obtain ⟨rfl,rfl⟩ := I.injective hp hp'
      exact hxy
    · intro h
      obtain ⟨p,hp⟩ := I.total x y
      have hyx := hR.2.1 y x h
      exact ⟨p,hp,(hR' p).mpr ⟨(hP p).mpr ⟨x,hyx.2,y,hyx.1,hp⟩,x,y,hp,h⟩⟩
  exact ⟨R',⟨fun p hp => by
    obtain ⟨_,x,y,hp,_⟩ := (hR' p).mp hp
    exact ⟨x,y,hp⟩,
    fun x y h => let hh := hR.2.1 y x ((read x y).mp h); ⟨hh.2,hh.1⟩,
    fun x hx h => hR.2.2.1 x hx ((read x x).mp h),
    fun x y z hxy hyz => (read x z).mpr (hR.2.2.2 z y x ((read y z).mp hyz) ((read x y).mp hxy))⟩,read⟩

/-- Every actual strict partial order on an amorphous set has a cofinite
antichain. This is the known Jeřábek lemma, not a new mathematical claim. -/
theorem amorphous_cofinite_antichain {ω A R : M.Domain} (hw : M.IsOmega ω)
    (ha : Amorphous_d Z ω A) (hR : StrictPoset_d Z A R) :
    ∃ C, Antichain_d Z A R C ∧ ¬ Finite_d I ω C ∧
      ∃ D, (∀ x, M.mem x D ↔ M.mem x A ∧ ¬ M.mem x C) ∧ Finite_d I ω D := by
  obtainₛ X,hX := ⟪x∈A | LowerFinite_d(ω,A,R,x)⟫ using I
  classical
  by_cases hXf : Finite_d I ω X
  · obtainₛ Y,hY := ⟪x∈A | x∉X⟫
    have hYinf : ¬ Finite_d I ω Y := fun hYf => ha.1 (union_finite Z hw hXf hYf (show UnionEq_d X Y A from fun x =>
      ⟨fun hx => if h : M.mem x X then Or.inl h else Or.inr ((hY x).mpr ⟨hx,h⟩),
       fun h => h.elim (fun hx => ((hX x).mp hx).1) (fun hx => ((hY x).mp hx).1)⟩))
    obtain ⟨R',hR',rev⟩ := reverse_poset Z hR
    have hYlower : ∀ x, M.mem x Y → LowerFinite_d Z ω A R' x := by
      intro x hx
      have hxA := ((hY x).mp hx).1
      obtain ⟨L,hL⟩ := cone_exists Z (A:=A) (R:=R) (x:=x)
      obtain ⟨U,hU⟩ := cone_exists Z (A:=A) (R:=R') (x:=x)
      have hLA : M.MemberSubset L A := fun y hy => ((hL y).mp hy).1
      have hUA : M.MemberSubset U A := fun y hy => ((hU y).mp hy).1
      have disj : ∀ y, M.mem y L → ¬ M.mem y U := fun y hy hy' =>
        hR.2.2.1 x hxA (hR.2.2.2 x y x ((rev y x).mp ((hU y).mp hy').2) ((hL y).mp hy).2)
      rcases ha.2 L U hLA hUA disj with hl|hu
      · exact False.elim (((hY x).mp hx).2 ((hX x).mpr ⟨hxA,L,hL,hl⟩))
      · exact ⟨U,hU,hu⟩
    obtain ⟨C,hC,hCinf,hco⟩ := amorphous_cofinite_antichain_lower Z hw ha hR' (fun x hx => ((hY x).mp hx).1) hYinf hYlower
    exact ⟨C,⟨hC.1,fun x hx y hy hxy => hC.2 y hy x hx ((rev y x).mpr hxy)⟩,hCinf,hco⟩
  · exact amorphous_cofinite_antichain_lower Z hw ha hR (fun x hx => ((hX x).mp hx).1) hXf
      (fun x hx => ((hX x).mp hx).2)

set_predicate WellOrderable_d / wellorderable_m (A) in M using I :=
  ⟪∃ κ, Formula.satisfies_isOrdinal_iff(κ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(A,κ)⟫

set_predicate WOAM_d / woam_m (ω) in M using Z,I :=
  ⟪∀ A, wellorderable_sat_l(A) ∨ ∃ B, B⊆A ∧ amorphous_sat_l(ω,B)⟫

set_predicate CACCountable_d / caccountable_m (ω) in M using Z,I :=
  ⟪∀ A R, strictposet_sat_l(A,R) →
    (∀ C, chain_sat_l(A,R,C) → Finite_d(ω,C)) →
    (∀ C, antichain_sat_l(A,R,C) → Formula.satisfies_cardinalLessOrEqual_iff(C,ω)) →
    Formula.satisfies_cardinalLessOrEqual_iff(A,ω)⟫

theorem wellorderable_enum {A : M.Domain} (ha : WellOrderable_d Z A) :
    ∃ κ f, M.IsOrdinal κ ∧ M.IsSetBijectionFromTo I f κ A := by
  obtain ⟨κ,hκ,i,hi⟩ := ha
  obtain ⟨R,hR⟩ := ZF.exists_range_of_setFunction Z I hi.1.1 hi.1.2.1
  have hRκ : M.MemberSubset R κ := fun x hx => by
    obtain ⟨a,hax⟩ := (hR x).mp hx
    exact hi.1.output_mem_of_pairMember hax
  have hib : M.IsSetBijectionFromTo I i A R := ⟨⟨⟨hi.1.1,hi.1.2.1,fun a ha => by
    obtain ⟨x,_,hax⟩ := hi.1.2.2 a ha
    exact ⟨x,(hR x).mpr ⟨a,hax⟩,hax⟩⟩,hi.2⟩,fun x hx => by
      obtain ⟨a,hax⟩ := (hR x).mp hx
      exact ⟨a,hi.1.input_mem_of_pairMember hax,hax⟩⟩
  obtain ⟨α,j,hα,hj⟩ := ord_subset_enum Z hκ hRκ
  obtain ⟨k,hk⟩ := ZF.exists_inverseBijection Z I hib
  obtain ⟨f,hf⟩ := ZF.exists_compositionBijection Z I hj hk
  exact ⟨α,f,hα,hf⟩

theorem poset_restrict {A R B : M.Domain} (hR : StrictPoset_d Z A R) (hBA : M.MemberSubset B A) :
    ∃ E, StrictPoset_d Z B E ∧ ∀ x y, M.PairMember I x y E ↔ M.mem x B ∧ M.mem y B ∧ M.PairMember I x y R := by
  obtainₛ P,hP := ⟪B × B⟫ using I
  obtainₛ E,hE := ⟪p∈P | p∈R⟫
  have read x y : M.PairMember I x y E ↔ M.mem x B ∧ M.mem y B ∧ M.PairMember I x y R := by
    constructor
    · rintro ⟨p,hp,hpe⟩
      obtain ⟨hPp,hpR⟩ := (hE p).mp hpe
      obtain ⟨x',hx',y',hy',hp'⟩ := (hP p).mp hPp
      obtain ⟨rfl,rfl⟩ := I.injective hp hp'
      exact ⟨hx',hy',p,hp,hpR⟩
    · rintro ⟨hx,hy,p,hp,hpR⟩
      exact ⟨p,hp,(hE p).mpr ⟨(hP p).mpr ⟨x,hx,y,hy,hp⟩,hpR⟩⟩
  exact ⟨E,⟨fun p hp => hR.1 p ((hE p).mp hp).2,
    fun x y h => ⟨((read x y).mp h).1,((read x y).mp h).2.1⟩,
    fun x hx h => hR.2.2.1 x (hBA x hx) ((read x x).mp h).2.2,
    fun x y z hxy hyz => (read x z).mpr ⟨((read x y).mp hxy).1,((read y z).mp hyz).2.1,
      hR.2.2.2 x y z ((read x y).mp hxy).2.2 ((read y z).mp hyz).2.2⟩⟩,read⟩

/-- Under WOAM, the countable-antichain assumption alone makes the
carrier of any partial order well-orderable. -/
theorem woam_poset_wellorderable {ω A R : M.Domain} (hw : M.IsOmega ω)
    (hwoam : WOAM_d Z ω) (hR : StrictPoset_d Z A R)
    (hanti : ∀ C, Antichain_d Z A R C → M.CardinalLessOrEqual I C ω) :
    WellOrderable_d Z A := by
  rcases hwoam A with h|⟨B,hBA,hB⟩
  · exact h
  · obtain ⟨E,hE,hread⟩ := poset_restrict Z hR hBA
    obtain ⟨C,hC,hCinf,_⟩ := amorphous_cofinite_antichain Z hw hB hE
    have hCA : M.MemberSubset C A := fun x hx => hBA x (hC.1 x hx)
    have hCR : Antichain_d Z A R C := ⟨hCA,fun x hx y hy hxy =>
      hC.2 x hx y hy ((hread x y).mpr ⟨hC.1 x hx,hC.1 y hy,hxy⟩)⟩
    exact False.elim (hCinf (amorphous_countable_finite Z hw hB hC.1 (hanti C hCR)))

#print axioms amorphous_cofinite_antichain
#print axioms woam_poset_wellorderable
end BanerjeeGopaulsingh
