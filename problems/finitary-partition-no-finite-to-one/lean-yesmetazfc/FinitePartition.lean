import YesMetaZFC.SetTheory.Card.FiniteFiber
import YesMetaZFC.SetTheory.CumulativeOmega
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Ord.Recursion
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Internal ZF proof of Shen's Q5.1(1) for an arbitrary model.
All partitions and maps are actual sets of that model. -/
namespace Shen
open YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

variable (hE : Extensional M)

set_predicate NT_d / nt_m (U) in M using hE :=
  ⟪∃ a ∈ U, ∃ b ∈ U, ¬ Formula.satisfies_extensionalEq_iff_eq(a,b)⟫
set_predicate Single_d / single_m (U a) in M using hE :=
  ⟪∀ x, x ∈ U ↔ Formula.satisfies_extensionalEq_iff_eq(x,a)⟫
set_predicate Two_d / two_m (U a b) in M using hE :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ ∀ x, x∈U ↔ Formula.satisfies_extensionalEq_iff_eq(x,a) ∨ Formula.satisfies_extensionalEq_iff_eq(x,b)⟫
set_predicate FPart_d / fpart_m (ω A P) in M using I,hE :=
  ⟪(∀ U ∈ P, U ⊆ A ∧ (∃ a ∈ U, Formula.satisfies_extensionalEq_iff_eq(a,a)) ∧ finite_sat_l(ω,U)) ∧
    (∀ a ∈ A, ∃ U ∈ P, a∈U) ∧
    (∀ U ∈ P, ∀ V ∈ P, ∀ a ∈ U, a∈V → Formula.satisfies_extensionalEq_iff_eq(U,V))⟫
set_predicate FinSub_d / finsub_m (ω A S) in M using I :=
  ⟪S ⊆ A ∧ finite_sat_l(ω,S)⟫
set_predicate FF_d / ff_m (ω X Y f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,X,Y) ∧
    ∀ y ∈ Y, ∀ C, (∀ x, x∈C ↔ x∈X ∧ Formula.satisfies_orderedPairMem_iff(x,y,f)) →
      finite_sat_l(ω,C)⟫
set_predicate DI_d / di_m (ω A) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(ω,A)⟫

theorem partition_space (Z : M.Models ZF) (ω A : M.Domain) :
    ∃ B, ∀ P, M.mem P B ↔ FPart_d I ω A P := by
  obtainₛ D,hD := ⟪𝒫(A)⟫
  obtainₛ E,hE := ⟪𝒫(D)⟫
  obtainₛ B,hB := ⟪P ∈ E | FPart_d(ω,A,P)⟫ using I
  exact ⟨B,fun P => (hB P).trans ⟨fun h => h.2,fun h =>
    ⟨(hE P).mpr (fun U hU => (hD U).mpr (h.1 U hU).1),h⟩⟩⟩

theorem finite_subset_space (Z : M.Models ZF) (ω A : M.Domain) :
    ∃ B, ∀ S, M.mem S B ↔ FinSub_d I ω A S := by
  obtainₛ D,hD := ⟪𝒫(A)⟫
  obtainₛ B,hB := ⟪S ∈ D | FinSub_d(ω,A,S)⟫ using I
  exact ⟨B,fun S => (hB S).trans ⟨fun h => h.2,fun h => ⟨(hD S).mpr h.1,h⟩⟩⟩

theorem singleton_finite (Z : M.Models ZF) {ω U a : M.Domain} (hw : M.IsOmega ω)
    (hs : Single_d U a) : Finite_d I ω U := by
  obtainₛ e,he := ⟪∅[M]⟫
  exact ZF.finite_insert_l I Z hw (ZF.finite_empty_l I Z hw he) (fun x => (hs x).trans
    (or_iff_right (he x)).symm)

theorem two_finite (Z : M.Models ZF) {ω U a b : M.Domain} (hw : M.IsOmega ω)
    (hs : Two_d U a b) : Finite_d I ω U := by
  obtainₛ e,he := ⟪{a}⟫
  exact ZF.finite_insert_l I Z hw (singleton_finite I Z hw he)
    (fun x => (hs.2 x).trans (or_congr (he x).symm Iff.rfl))

/-- Complete any disjoint collection of finite nonempty blocks with singletons. -/
set_predicate Complete_d / complete_m (A D P) in M using hE :=
  ⟪∀ U, U∈P ↔ U∈D ∨ (∃ a∈A, (∀ V∈D, a∉V) ∧ Single_d(U,a))⟫

theorem complete_exists (Z : M.Models ZF) {ω A D : M.Domain} (hw : M.IsOmega ω)
    (hD : ∀ U, M.mem U D → M.MemberSubset U A ∧ NT_d U ∧ Finite_d I ω U)
    (hd : ∀ U, M.mem U D → ∀ V, M.mem V D → ∀ a, M.mem a U → M.mem a V → U=V) :
    ∃ P, Complete_d A D P ∧ FPart_d I ω A P := by
  obtainₛ E,hE := ⟪𝒫(A)⟫
  obtainₛ P,hP := ⟪U ∈ E | U∈D ∨ (∃ a∈A, (∀ V∈D,a∉V) ∧ Single_d(U,a))⟫
  have hc : Complete_d A D P := by
    intro U
    refine (hP U).trans ⟨fun h => h.2,fun h => ⟨(hE U).mpr ?_,h⟩⟩
    rcases h with hU|⟨a,ha,_,hUa⟩
    · exact (hD U hU).1
    · intro x hx; exact ((hUa x).mp hx).symm ▸ ha
  refine ⟨P,hc,?_,?_,?_⟩
  · intro U hU
    rcases (hc U).mp hU with hU|⟨a,ha,_,hUa⟩
    · obtain ⟨hsub,⟨x,hx,y,hy,hne⟩,hf⟩ := hD U hU
      exact ⟨hsub,⟨x,hx,rfl⟩,hf⟩
    · exact ⟨fun x hx => ((hUa x).mp hx).symm ▸ ha,
        ⟨a,(hUa a).mpr rfl,rfl⟩,singleton_finite I Z hw hUa⟩
  · intro a ha
    classical
    by_cases h : ∃ U, M.mem U D ∧ M.mem a U
    · obtain ⟨U,hU,haU⟩ := h
      exact ⟨U,(hc U).mpr (Or.inl hU),haU⟩
    · obtainₛ U,hU := ⟪{a}⟫
      exact ⟨U,(hc U).mpr (Or.inr ⟨a,ha,fun V hV haV => h ⟨V,hV,haV⟩,hU⟩),(hU a).mpr rfl⟩
  · intro U hU V hV a haU haV
    rcases (hc U).mp hU with hU|⟨u,hu,huD,hUu⟩ <;>
      rcases (hc V).mp hV with hV|⟨v,hv,hvD,hVv⟩
    · exact hd U hU V hV a haU haV
    · exact False.elim (hvD U hU (((hVv a).mp haV) ▸ haU))
    · exact False.elim (huD V hV (((hUu a).mp haU) ▸ haV))
    · have e := ((hUu a).mp haU).symm.trans ((hVv a).mp haV)
      exact Z.1.eq_of_same_members U V (fun x => (hUu x).trans (e ▸ (hVv x).symm))

theorem completed_nt {A D P U : M.Domain} (hc : Complete_d A D P) (hn : NT_d U) :
    M.mem U P ↔ M.mem U D := by
  refine (hc U).trans ⟨?_,Or.inl⟩
  rintro (h | ⟨a,_,_,ha⟩)
  · exact h
  · obtain ⟨x,hx,y,hy,hn⟩ := hn
    exact False.elim (hn (((ha x).mp hx).trans ((ha y).mp hy).symm))

/-- Finite-to-one inverse image of a finite subset, all in ZF. -/
theorem finite_preimage (Z : M.Models ZF) {ω X Y f S T : M.Domain}
    (hw : M.IsOmega ω) (hf : FF_d I ω X Y f)
    (hS : Finite_d I ω S) (hSY : M.MemberSubset S Y)
    (hT : ∀ x, M.mem x T ↔ M.mem x X ∧ ∃ y, M.mem y S ∧ M.PairMember I x y f) :
    Finite_d I ω T := by
  obtainₛ D,hD,G,hG,hread := ⟪y ∈ S ↦ V | ∀ x, x∈V ↔ x∈X ∧ Formula.satisfies_orderedPairMem_iff(x,y,f)⟫ using I
  case total =>
    intro y _
    obtainₛ V,hV := ⟪x ∈ X | Formula.satisfies_orderedPairMem_iff(x,y,f)⟫ using I
    exact ⟨V,hV⟩
  case unique =>
    intro y _ V W hV hW
    exact Z.1.eq_of_same_members V W (fun x => (hV x).trans (hW x).symm)
  have hDfin := ZF.finite_image_l I Z hw hS hG (fun V hV => by
    obtain ⟨y,hy,hV⟩ := (hD V).mp hV
    exact ⟨y,hy,(hread y V).mpr ⟨hy,hV⟩⟩)
  apply ZF.finite_union_family_l I Z hw hDfin
  · intro V hV
    obtain ⟨y,hy,hV⟩ := (hD V).mp hV
    exact hf.2 y (hSY y hy) V hV
  · intro x
    refine (hT x).trans ⟨?_,?_⟩
    · rintro ⟨hx,y,hy,hxy⟩
      obtain ⟨V,hV,hyV⟩ := hG.2.2 y hy
      exact ⟨V,hV,((hread y V).mp hyV).2 x |>.mpr ⟨hx,hxy⟩⟩
    · rintro ⟨V,hV,hxV⟩
      obtain ⟨y,hy,hV⟩ := (hD V).mp hV
      obtain ⟨hx,hxy⟩ := (hV x).mp hxV
      exact ⟨hx,y,hy,hxy⟩


theorem finite_range (Z : M.Models ZF) {ω n A H R : M.Domain}
    (hw : M.IsOmega ω) (hn : M.mem n ω)
    (hH : M.IsSetFunctionFromTo I H n A) (hR : M.IsRangeOf I R H) :
    Finite_d I ω R := by
  have hnfin : Finite_d I ω n := ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have hf : M.IsSetFunctionFromTo I H n R := ⟨hH.1,hH.2.1,fun i hi => by
    obtain ⟨x,_,hix⟩ := hH.2.2 i hi
    exact ⟨x,(hR x).mpr ⟨i,hix⟩,hix⟩⟩
  exact ZF.finite_image_l I Z hw hnfin hf (fun x hx => by
    obtain ⟨i,hix⟩ := (hR x).mp hx
    exact ⟨i,hH.input_mem_of_pairMember hix,hix⟩)

theorem omega_not_finite (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ Finite_d I ω ω := by
  rintro ⟨n,hn,h⟩
  exact ZF.omega_not_le_finite_l I Z hw n hn h

set_predicate Fresh_d / fresh_m (g H n) in M using I :=
  ⟪∃ a, Formula.satisfies_orderedPairMem_iff(n,a,g) ∧
      ∀ i, ¬ Formula.satisfies_orderedPairMem_iff(i,a,H)⟫
set_predicate Greedy_d / greedy_m (ω g H a) in M using I :=
  ⟪∃ n∈ω, Formula.satisfies_orderedPairMem_iff(n,a,g) ∧
    (∀ i, ¬ Formula.satisfies_orderedPairMem_iff(i,a,H)) ∧
    ∀ k∈n, ¬ Fresh_d(g,H,k)⟫

theorem greedy_exists_unique (Z : M.Models ZF) {ω A g H : M.Domain}
    (hw : M.IsOmega ω) (hf : FF_d I ω ω A g)
    (hH : M.IsSequenceInBelow I H ω A) :
    ∃ a, M.mem a A ∧ Greedy_d I ω g H a ∧ ∀ b, Greedy_d I ω g H b → b=a := by
  obtain ⟨_,n,hn,_,hH⟩ := hH
  obtain ⟨R,hR⟩ := ZF.exists_range_of_setFunction Z I hH.1 hH.2.1
  have hrfin := finite_range I Z hw hn hH hR
  have hrA : M.MemberSubset R A := fun a ha => by
    obtain ⟨i,hia⟩ := (hR a).mp ha
    exact hH.output_mem_of_pairMember hia
  have hex : ∃ n, M.mem n ω ∧ Fresh_d I g H n := by
    apply Classical.byContradiction
    intro no
    have hp : ∀ x, M.mem x ω ↔ M.mem x ω ∧ ∃ y, M.mem y R ∧ M.PairMember I x y g := by
      intro x
      refine ⟨?_,And.left⟩
      intro hx
      obtain ⟨y,hy,hxy⟩ := hf.1.2.2 x hx
      have hyr : M.mem y R := by
        apply Classical.byContradiction
        intro h
        exact no ⟨x,hx,y,hxy,fun i hiy => h ((hR y).mpr ⟨i,hiy⟩)⟩
      exact ⟨hx,y,hyr,hxy⟩
    exact omega_not_finite I Z hw (finite_preimage I Z hw hf hrfin hrA hp)
  obtainₛ D,hD := ⟪n∈ω | Fresh_d(g,H,n)⟫ using I
  obtain ⟨n,hn,hfresh⟩ := hex
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨k,hk,hmin⟩ := ho.least_eq_l Z.1 (fun x hx => ((hD x).mp hx).1)
    ⟨n,(hD n).mpr ⟨hn,hfresh⟩⟩
  obtain ⟨hkw,a,hka,hfresh⟩ := (hD k).mp hk
  have least l (hl : M.mem l k) : ¬ Fresh_d I g H l := by
    intro hf'
    have hlw := ho.transitive k hkw l hl
    rcases hmin l ((hD l).mpr ⟨hlw,hf'⟩) with e|hkl
    · subst l; exact ho.wellOrder.linear.irrefl k hkw hl
    · exact ho.wellOrder.linear.irrefl k hkw (ho.wellOrder.linear.trans k hkw l hlw k hkw hkl hl)
  refine ⟨a,hf.1.output_mem_of_pairMember hka,⟨k,hkw,hka,hfresh,least⟩,?_⟩
  rintro b ⟨l,hl,hlb,hlfresh,hmin'⟩
  rcases ho.compare_eq_l Z.1 hl hkw with e|hlk|hkl
  · subst l; exact hf.1.1.2 k b a hlb hka
  · exact False.elim (least l hlk ⟨b,hlb,hlfresh⟩)
  · exact False.elim (hmin' k hkl ⟨a,hka,hfresh⟩)

set_predicate GreedyRow_d / greedyrow_m (ω A g S) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(S,ω,A) ∧
    ∀ i∈ω, ∀ a, Formula.satisfies_orderedPairMem_iff(i,a,S) →
       ∃ H, Formula.satisfies_isRestriction_iff(H,S,i) ∧ Greedy_d(ω,g,H,a)⟫

/-- A finite-fibre map from omega yields a unique canonical injective row.
No selections from its fibres enter the construction. -/
theorem greedy_row_exists_unique (Z : M.Models ZF) {ω A g : M.Domain}
    (hw : M.IsOmega ω) (hf : FF_d I ω ω A g) :
    ∃ S, GreedyRow_d I ω A g S ∧ M.IsSetInjectionFromTo I S ω A ∧
      (∀ a, (∃ i, M.PairMember I i a S) → ∃ n, M.PairMember I n a g) ∧
      ∀ T, GreedyRow_d I ω A g T → T=S := by
  let φ : BinarySchema 2 := { code := closedₛ (greedy_m (𝒞:=𝒞) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push g
  have sat H a : φ.denote ρ H a ↔ Greedy_d I ω g H a := readₛ greedy_sat_l I ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) ω A := by
    intro H hH
    obtain ⟨a,ha,hg,huniq⟩ := greedy_exists_unique I Z hw hf hH
    exact ⟨a,(sat H a).mpr hg,fun b hb => huniq b ((sat H b).mp hb)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) ω A := by
    intro H a _ ha
    obtain ⟨n,hn,hna,_⟩ := (sat H a).mp ha
    exact hf.1.output_mem_of_pairMember hna
  obtain ⟨S,hS,huniq⟩ := ZF.recursiveSequenceIn_existsUnique Z I ρ φ
    (hw.isOrdinal (ZF.modelsKP Z)) op maps
  have hs : GreedyRow_d I ω A g S := ⟨hS.1.2,fun i hi a hia => by
    obtain ⟨H,hH,hg⟩ := hS.2 i hi a hia
    exact ⟨H,hH,(sat H a).mp hg⟩⟩
  refine ⟨S,hs,⟨hs.1,?_⟩,?_,?_⟩
  · intro i j a hia hja
    have hi := hs.1.input_mem_of_pairMember hia
    have hj := hs.1.input_mem_of_pairMember hja
    rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hi hj with e|hij|hji
    · exact e
    · obtain ⟨H,hH,n,hn,hna,hno,_⟩ := hs.2 j hj a hja
      exact False.elim (hno i ((hH.2 i a).mpr ⟨hij,hia⟩))
    · obtain ⟨H,hH,n,hn,hna,hno,_⟩ := hs.2 i hi a hia
      exact False.elim (hno j ((hH.2 j a).mpr ⟨hji,hja⟩))
  · rintro a ⟨i,hia⟩
    obtain ⟨H,hH,n,hn,hna,_⟩ := hs.2 i (hs.1.input_mem_of_pairMember hia) a hia
    exact ⟨n,hna⟩
  · intro T ht
    exact huniq T ⟨⟨hw.isOrdinal (ZF.modelsKP Z),ht.1⟩,fun i hi a hia => by
      obtain ⟨H,hH,hg⟩ := ht.2 i hi a hia
      exact ⟨H,hH,(sat H a).mpr hg⟩⟩


theorem finite_injection (Z : M.Models ZF) {ω X Y e : M.Domain}
    (he : M.IsSetInjectionFromTo I e X Y) (hf : Finite_d I ω Y) :
    Finite_d I ω X := by
  obtain ⟨n,hn,j,hj⟩ := hf
  exact ⟨n,hn,ZF.exists_compositionInjection Z I he hj⟩

set_predicate Comp_d / comp_m (e f g) in M using I :=
  ⟪∀ a b, Formula.satisfies_orderedPairMem_iff(a,b,g) ↔
    ∃ c, Formula.satisfies_orderedPairMem_iff(a,c,e) ∧ Formula.satisfies_orderedPairMem_iff(c,b,f)⟫

theorem finite_to_one_comp_inj (Z : M.Models ZF) {ω X Y W e f : M.Domain}
    (hE : M.IsSetInjectionFromTo I e W X) (hf : FF_d I ω X Y f) :
    ∃ g, FF_d I ω W Y g ∧ Comp_d I e f g := by
  obtainₛ g,hg,hr := ⟪a ∈ W ↦ b ∈ Y | ∃ c, Formula.satisfies_orderedPairMem_iff(a,c,e) ∧ Formula.satisfies_orderedPairMem_iff(c,b,f)⟫ using I
  case total =>
    intro a ha
    obtain ⟨c,hc,hac⟩ := hE.1.2.2 a ha
    obtain ⟨b,hb,hcb⟩ := hf.1.2.2 c hc
    exact ⟨b,c,hac,hcb⟩
  case unique =>
    intro a _ b d hb hd
    obtain ⟨c,hac,hcb⟩ := hb
    obtain ⟨c',hac',hc'd⟩ := hd
    have eq := hE.1.1.2 a c c' hac hac'
    subst c'
    exact hf.1.1.2 c b d hcb hc'd
  case bound =>
    rintro a b _ ⟨c,_,hcb⟩
    exact hf.1.output_mem_of_pairMember hcb
  have hcomp : Comp_d I e f g := by
    intro a b
    refine (hr a b).trans ⟨And.right,?_⟩
    rintro ⟨c,hac,hcb⟩
    exact ⟨hE.1.input_mem_of_pairMember hac,c,hac,hcb⟩
  refine ⟨g,⟨hg,?_⟩,hcomp⟩
  intro b hb C hC
  obtainₛ D,hD := ⟪c ∈ X | Formula.satisfies_orderedPairMem_iff(c,b,f)⟫ using I
  have hdf := hf.2 b hb D hD
  have hcW : M.MemberSubset C W := fun x hx => ((hC x).mp hx).1
  obtain ⟨j,hj⟩ := ZF.exists_restriction Z I e C
  have jfn := hj.isSetFunctionFromTo hE.1 hcW
  have jfn' : M.IsSetFunctionFromTo I j C D := ⟨jfn.1,jfn.2.1,fun a ha => by
    obtain ⟨c,hac,hcb⟩ := (hcomp a b).mp ((hC a).mp ha).2
    exact ⟨c,(hD c).mpr ⟨hE.1.output_mem_of_pairMember hac,hcb⟩,(hj.2 a c).mpr ⟨ha,hac⟩⟩⟩
  exact finite_injection I Z ⟨jfn',fun a a' c e₁ e₂ => hE.2 a a' c
    ((hj.2 a c).mp e₁).2 ((hj.2 a' c).mp e₂).2⟩ hdf

theorem di_transfer (Z : M.Models ZF) {ω X Y f : M.Domain}
    (hw : M.IsOmega ω) (hf : FF_d I ω X Y f) (hd : DI_d I ω X) :
    DI_d I ω Y := by
  obtain ⟨e,he⟩ := hd
  obtain ⟨g,hg,_⟩ := finite_to_one_comp_inj I Z he hf
  obtain ⟨S,_,hS,_⟩ := greedy_row_exists_unique I Z hw hg
  exact ⟨S,hS⟩


set_predicate Slot_d / slot_m (π n k t i) in M using I :=
  ⟪∃ p d q, OrderedPairConvention.Interpretation.satisfies_code_iff(p,n,k) ∧ Formula.satisfies_orderedPairMem_iff(p,d,π) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(q,d,t) ∧ Formula.satisfies_orderedPairMem_iff(q,i,π)⟫

theorem slot_exists {ω W π n k t : M.Domain}
    (hW : M.IsCartesianProduct I W ω ω) (hf : M.IsSetInjectionFromTo I π W ω)
    (hn : M.mem n ω) (hk : M.mem k ω) (ht : M.mem t ω) :
    ∃ i, M.mem i ω ∧ Slot_d I π n k t i := by
  obtain ⟨p,hp⟩ := I.total n k
  obtain ⟨d,hd,hpd⟩ := hf.1.2.2 p ((hW p).mpr ⟨n,hn,k,hk,hp⟩)
  obtain ⟨q,hq⟩ := I.total d t
  obtain ⟨i,hi,hqi⟩ := hf.1.2.2 q ((hW q).mpr ⟨d,hd,t,ht,hq⟩)
  exact ⟨i,hi,p,d,q,hp,hpd,hq,hqi⟩

theorem slot_unique {ω W π n k t i j : M.Domain}
    (hf : M.IsSetInjectionFromTo I π W ω)
    (hi : Slot_d I π n k t i) (hj : Slot_d I π n k t j) : i=j := by
  obtain ⟨p,d,q,hp,hpd,hq,hqi⟩ := hi
  obtain ⟨p',d',q',hp',hp'd',hq',hq'j⟩ := hj
  have e := I.unique hp hp'
  subst p'
  have e := hf.1.1.2 p d d' hpd hp'd'
  subst d'
  have e := I.unique hq hq'
  subst q'
  exact hf.1.1.2 q i j hqi hq'j

theorem slot_injective {ω W π n k t n' k' t' i : M.Domain}
    (hf : M.IsSetInjectionFromTo I π W ω)
    (hi : Slot_d I π n k t i) (hj : Slot_d I π n' k' t' i) :
    n=n' ∧ k=k' ∧ t=t' := by
  obtain ⟨p,d,q,hp,hpd,hq,hqi⟩ := hi
  obtain ⟨p',d',q',hp',hp'd',hq',hq'i⟩ := hj
  have e := hf.2 q q' i hqi hq'i
  subst q'
  obtain ⟨ed,et⟩ := I.injective hq hq'
  subst d'
  have e := hf.2 p p' d hpd hp'd'
  subst p'
  obtain ⟨en,ek⟩ := I.injective hp hp'
  exact ⟨en,ek,et⟩


set_predicate Rows_d / rows_m (ω A R) in M using I,hE :=
  ⟪(∀ r∈R, Formula.satisfies_isInjectionFromTo_iff(r,ω,A)) ∧
    ∀ r∈R, ∀ s∈R, ∀ i j a, Formula.satisfies_orderedPairMem_iff(i,a,r) →
      Formula.satisfies_orderedPairMem_iff(j,a,s) → Formula.satisfies_extensionalEq_iff_eq(r,s)⟫

set_predicate Block_d / block_m (π r n k t u U) in M using I,hE :=
  ⟪∃ i j a b, Slot_d(π,n,k,t,i) ∧ Slot_d(π,n,k,u,j) ∧
    Formula.satisfies_orderedPairMem_iff(i,a,r) ∧ Formula.satisfies_orderedPairMem_iff(j,b,r) ∧
    Two_d(U,a,b)⟫

theorem block_exists (Z : M.Models ZF) {ω A W π r n k t u : M.Domain}
    (hW : M.IsCartesianProduct I W ω ω) (hf : M.IsSetInjectionFromTo I π W ω)
    (hr : M.IsSetInjectionFromTo I r ω A)
    (hn : M.mem n ω) (hk : M.mem k ω) (ht : M.mem t ω) (hu : M.mem u ω)
    (hne : t≠u) : ∃ U, Block_d I π r n k t u U := by
  obtain ⟨i,hi,hslot⟩ := slot_exists I hW hf hn hk ht
  obtain ⟨j,hj,hslot'⟩ := slot_exists I hW hf hn hk hu
  obtain ⟨a,ha,hia⟩ := hr.1.2.2 i hi
  obtain ⟨b,hb,hjb⟩ := hr.1.2.2 j hj
  have hne' : a≠b := by
    intro e
    subst b
    have e := hr.2 i j a hia hjb
    subst j
    exact hne (slot_injective I hf hslot hslot').2.2
  obtainₛ U,hU := ⟪{a,b}⟫
  exact ⟨U,i,j,a,b,hslot,hslot',hia,hjb,hne',hU⟩

theorem block_unique (Z : M.Models ZF) {ω A W π r n k t u U V : M.Domain}
    (hf : M.IsSetInjectionFromTo I π W ω) (hr : M.IsSetInjectionFromTo I r ω A)
    (hU : Block_d I π r n k t u U) (hV : Block_d I π r n k t u V) :
    U=V := by
  obtain ⟨i,j,a,b,hi,hj,hia,hjb,ha⟩ := hU
  obtain ⟨l,m,c,d,hl,hm,hlc,hmd,hc⟩ := hV
  have e := slot_unique I hf hi hl
  subst l
  have e := slot_unique I hf hj hm
  subst m
  have e := hr.1.1.2 i a c hia hlc
  subst c
  have e := hr.1.1.2 j b d hjb hmd
  subst d
  exact Z.1.eq_of_same_members U V (fun x => (ha.2 x).trans (hc.2 x).symm)

theorem block_fields (Z : M.Models ZF) {ω A π r n k t u U : M.Domain}
    (hw : M.IsOmega ω) (hr : M.IsSetInjectionFromTo I r ω A)
    (hU : Block_d I π r n k t u U) :
    M.MemberSubset U A ∧ NT_d U ∧ Finite_d I ω U := by
  obtain ⟨i,j,a,b,_,_,hia,hjb,ha⟩ := hU
  refine ⟨?_,⟨a,(ha.2 a).mpr (Or.inl rfl),b,(ha.2 b).mpr (Or.inr rfl),ha.1⟩,
    two_finite I Z hw ha⟩
  intro x hx
  rcases (ha.2 x).mp hx with rfl|rfl
  · exact hr.1.output_mem_of_pairMember hia
  · exact hr.1.output_mem_of_pairMember hjb

/-- Intersecting blocks use the same row, old element and slot, and have
a common endpoint tag. -/
theorem block_overlap {ω A R W π r r' n n' k k' t u t' u' U V x : M.Domain}
    (hf : M.IsSetInjectionFromTo I π W ω) (hR : Rows_d I ω A R)
    (hr : M.mem r R) (hr' : M.mem r' R)
    (hU : Block_d I π r n k t u U) (hV : Block_d I π r' n' k' t' u' V)
    (hx : M.mem x U) (hy : M.mem x V) :
    r=r' ∧ n=n' ∧ k=k' ∧ (t=t' ∨ t=u' ∨ u=t' ∨ u=u') := by
  obtain ⟨i,j,a,b,hi,hj,hia,hjb,ha⟩ := hU
  obtain ⟨l,m,c,d,hl,hm,hlc,hmd,hc⟩ := hV
  have common {i l s s' : M.Domain}
      (hi : Slot_d I π n k s i) (hl : Slot_d I π n' k' s' l)
      (hia : M.PairMember I i x r) (hlc : M.PairMember I l x r') :
      r=r' ∧ n=n' ∧ k=k' ∧ s=s' := by
    have e := hR.2 r hr r' hr' i l x hia hlc
    have eql := (hR.1 r hr).2 i l x hia (e.symm ▸ hlc)
    subst l
    exact ⟨e,slot_injective I hf hi hl⟩
  rcases (ha.2 x).mp hx with ex|ex <;> rcases (hc.2 x).mp hy with ey|ey
  · obtain ⟨er,en,ek,et⟩ := common hi hl (ex.symm ▸ hia) (ey.symm ▸ hlc)
    exact ⟨er,en,ek,Or.inl et⟩
  · obtain ⟨er,en,ek,et⟩ := common hi hm (ex.symm ▸ hia) (ey.symm ▸ hmd)
    exact ⟨er,en,ek,Or.inr (Or.inl et)⟩
  · obtain ⟨er,en,ek,et⟩ := common hj hl (ex.symm ▸ hjb) (ey.symm ▸ hlc)
    exact ⟨er,en,ek,Or.inr (Or.inr (Or.inl et))⟩
  · obtain ⟨er,en,ek,et⟩ := common hj hm (ex.symm ▸ hjb) (ey.symm ▸ hmd)
    exact ⟨er,en,ek,Or.inr (Or.inr (Or.inr et))⟩


set_predicate Pattern_d / pattern_m (ω π r n t u P k) in M using I,hE :=
  ⟪(∃ U, Block_d(π,r,n,k,t,u,U) ∧ U∈P) ∧
    ∀ l∈ω, ∀ V, Block_d(π,r,n,l,t,u,V) → V∈P →
      Formula.satisfies_extensionalEq_iff_eq(l,k)⟫

theorem pattern_unique {ω π r n t u P k l : M.Domain}
    (hk : M.mem k ω) (h₁ : Pattern_d I ω π r n t u P k)
    (h₂ : Pattern_d I ω π r n t u P l) : k=l := by
  obtain ⟨U,hU,hUP⟩ := h₁.1
  exact h₂.2 k hk U hU hUP

set_predicate Forbidden_d / forbidden_m (ω π r n t u f k) in M using I :=
  ⟪∃ a P, Formula.satisfies_orderedPairMem_iff(n,a,r) ∧
    Formula.satisfies_orderedPairMem_iff(P,a,f) ∧ Pattern_d(ω,π,r,n,t,u,P,k)⟫

set_predicate Allowed_d / allowed_m (ω π r n t u f k) in M using I :=
  ⟪k∈ω ∧ ¬ Forbidden_d(ω,π,r,n,t,u,f,k) ∧
    ∀ l∈k, Forbidden_d(ω,π,r,n,t,u,f,l)⟫

/-- Only finitely many singleton patterns on the private bits can occur in a
fixed finite fibre of f. The least missing pattern is therefore canonical. -/
theorem allowed_exists_unique (Z : M.Models ZF) {ω A B f π r n t u : M.Domain}
    (hw : M.IsOmega ω) (hf : FF_d I ω B A f)
    (hr : M.IsSetInjectionFromTo I r ω A) (hn : M.mem n ω) :
    ∃ k, Allowed_d I ω π r n t u f k ∧ ∀ l, Allowed_d I ω π r n t u f l → l=k := by
  obtain ⟨a,ha,hna⟩ := hr.1.2.2 n hn
  obtainₛ F,hF := ⟪P∈B | Formula.satisfies_orderedPairMem_iff(P,a,f)⟫ using I
  have hFfin := hf.2 a ha F hF
  obtainₛ D,hD := ⟪P∈F | ∃ k∈ω, Pattern_d(ω,π,r,n,t,u,P,k)⟫ using I
  have hDfin : Finite_d I ω D := ZF.finite_subset_l I Z hFfin (fun P hP => ((hD P).mp hP).1)
  obtainₛ K,hK := ⟪k∈ω | Forbidden_d(ω,π,r,n,t,u,f,k)⟫ using I
  obtainₛ G,hG,hread := ⟪P ∈ D ↦ k ∈ K | k∈ω ∧ Pattern_d(ω,π,r,n,t,u,P,k)⟫ using I
  case unique => exact fun P _ k l hk hl => pattern_unique I hk.1 hk.2 hl.2
  case bound =>
    intro P k hP hk
    exact (hK k).mpr ⟨hk.1,a,P,hna,((hF P).mp ((hD P).mp hP).1).2,hk.2⟩
  have honto : M.IsSetSurjectiveOnto I G D K := by
    intro k hk
    obtain ⟨hkw,b,P,hnb,hPb,hpat⟩ := (hK k).mp hk
    have e := hr.1.1.2 n b a hnb hna
    subst b
    have hd : M.mem P D := (hD P).mpr ⟨(hF P).mpr ⟨hf.1.input_mem_of_pairMember hPb,hPb⟩,k,hkw,hpat⟩
    exact ⟨P,hd,(hread P k).mpr ⟨hd,hkw,hpat⟩⟩
  have hkfin := ZF.finite_image_l I Z hw hDfin hG honto
  have hex : ∃ k, M.mem k ω ∧ ¬ Forbidden_d I ω π r n t u f k := by
    apply Classical.byContradiction
    intro no
    have hsub : M.MemberSubset ω K := by
      intro k hk
      apply (hK k).mpr
      exact ⟨hk,Classical.byContradiction (fun h => no ⟨k,hk,h⟩)⟩
    exact omega_not_finite I Z hw (ZF.finite_subset_l I Z hkfin hsub)
  obtainₛ C,hC := ⟪k∈ω | ¬ Forbidden_d(ω,π,r,n,t,u,f,k)⟫ using I
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨k,hk,hmin⟩ := ho.least_eq_l Z.1 (fun l hl => ((hC l).mp hl).1)
    (hex.imp fun l hl => (hC l).mpr hl)
  obtain ⟨hkw,hnot⟩ := (hC k).mp hk
  have hleast l (hl : M.mem l k) : Forbidden_d I ω π r n t u f l := by
    apply Classical.byContradiction
    intro no
    have hlw := ho.transitive k hkw l hl
    rcases hmin l ((hC l).mpr ⟨hlw,no⟩) with e|hkl
    · subst l; exact ho.wellOrder.linear.irrefl k hkw hl
    · exact ho.wellOrder.linear.irrefl k hkw (ho.wellOrder.linear.trans k hkw l hlw k hkw hkl hl)
  refine ⟨k,⟨hkw,hnot,hleast⟩,?_⟩
  rintro l ⟨hl,hno',hmin'⟩
  rcases ho.compare_eq_l Z.1 hl hkw with e|hlk|hkl
  · exact e
  · exact False.elim (hno' (hleast l hlk))
  · exact False.elim (hnot (hmin' k hkl))


set_predicate Chosen_d / chosen_m (ω R π f e z t u v w m U) in M using I :=
  ⟪(∃ r∈R, ∃ n∈ω, ∃ k, Allowed_d(ω,π,r,n,t,u,f,k) ∧ Block_d(π,r,n,k,t,u,U)) ∨
    Block_d(π,e,z,m,v,w,U)⟫
set_predicate NewPart_d / newpart_m (ω A R π f e z t u v w m P) in M using I :=
  ⟪∃ D, (∀ U, U∈D ↔ Chosen_d(ω,R,π,f,e,z,t,u,v,w,m,U)) ∧ Complete_d(A,D,P)⟫

theorem newpart_unique (Z : M.Models ZF) {ω A R π f e z t u v w m P Q : M.Domain}
    (hp : NewPart_d I ω A R π f e z t u v w m P)
    (hq : NewPart_d I ω A R π f e z t u v w m Q) : P=Q := by
  obtain ⟨D,hD,hp⟩ := hp
  obtain ⟨E,hE,hq⟩ := hq
  have he := Z.1.eq_of_same_members D E (fun U => (hD U).trans (hE U).symm)
  subst E
  exact Z.1.eq_of_same_members P Q (fun U => (hp U).trans (hq U).symm)

structure Slots (ω z t u v w : M.Domain) : Prop where
  hz : M.mem z ω
  ht : M.mem t ω
  hu : M.mem u ω
  hv : M.mem v ω
  hw : M.mem w ω
  htu : t≠u
  hvw : v≠w
  htv : t≠v
  htw : t≠w
  huv : u≠v
  huw : u≠w

theorem mixed_disjoint {ω A R W π r r' n n' k k' t u v w U V x z : M.Domain}
    (hf : M.IsSetInjectionFromTo I π W ω) (hR : Rows_d I ω A R)
    (hs : Slots ω z t u v w)
    (hr : M.mem r R) (hr' : M.mem r' R)
    (hU : Block_d I π r n k t u U) (hV : Block_d I π r' n' k' v w V)
    (hx : M.mem x U) (hy : M.mem x V) : False := by
  obtain ⟨_,_,_,e⟩ := block_overlap I hf hR hr hr' hU hV hx hy
  exact e.elim hs.htv (fun e => e.elim hs.htw (fun e => e.elim hs.huv hs.huw))

theorem newpart_exists (Z : M.Models ZF) {ω A R W π f e z t u v w m : M.Domain}
    (hw : M.IsOmega ω) (hπ : M.IsSetInjectionFromTo I π W ω)
    (hR : Rows_d I ω A R) (he : M.mem e R)
    (hs : Slots ω z t u v w) :
    ∃ P, NewPart_d I ω A R π f e z t u v w m P ∧ FPart_d I ω A P := by
  have fields U (hU : Chosen_d I ω R π f e z t u v w m U) :
      M.MemberSubset U A ∧ NT_d U ∧ Finite_d I ω U := by
    rcases hU with ⟨r,hr,n,hn,k,hk,hU⟩|hU
    · exact block_fields I Z hw (hR.1 r hr) hU
    · exact block_fields I Z hw (hR.1 e he) hU
  obtainₛ T,hT := ⟪𝒫(A)⟫
  obtainₛ D,hD := ⟪U∈T | Chosen_d(ω,R,π,f,e,z,t,u,v,w,m,U)⟫ using I
  have hd U : M.mem U D ↔ Chosen_d I ω R π f e z t u v w m U :=
    (hD U).trans ⟨And.right,fun h => ⟨(hT U).mpr (fields U h).1,h⟩⟩
  obtain ⟨P,hp,hf⟩ := complete_exists I Z hw (fun U hU => fields U ((hd U).mp hU)) (by
    intro U hU V hV x hx hy
    rcases (hd U).mp hU with ⟨r,hr,n,hn,k,hk,hU⟩|hU <;>
      rcases (hd V).mp hV with ⟨r',hr',n',hn',k',hk',hV⟩|hV
    · obtain ⟨er,en,ek,_⟩ := block_overlap I hπ hR hr hr' hU hV hx hy
      subst r'; subst n'; subst k'
      exact block_unique I Z hπ (hR.1 r hr) hU hV
    · exact False.elim (mixed_disjoint I hπ hR hs hr he hU hV hx hy)
    · exact False.elim (mixed_disjoint I hπ hR hs hr' he hV hU hy hx)
    · exact block_unique I Z hπ (hR.1 e he) hU hV)
  exact ⟨P,⟨D,hd,hp⟩,hf⟩

theorem newpart_pattern (Z : M.Models ZF) {ω A B R W π f e z t u v w m P r n k : M.Domain}
    (hw : M.IsOmega ω) (hW : M.IsCartesianProduct I W ω ω)
    (hπ : M.IsSetInjectionFromTo I π W ω) (hR : Rows_d I ω A R) (he : M.mem e R)
    (hs : Slots ω z t u v w) (hf : FF_d I ω B A f)
    (hp : NewPart_d I ω A R π f e z t u v w m P)
    (hr : M.mem r R) (hn : M.mem n ω) (hk : Allowed_d I ω π r n t u f k) :
    Pattern_d I ω π r n t u P k := by
  obtain ⟨D,hD,hC⟩ := hp
  obtain ⟨U,hU⟩ := block_exists I Z hW hπ (hR.1 r hr) hn hk.1 hs.ht hs.hu hs.htu
  have hUD : M.mem U D := (hD U).mpr (Or.inl ⟨r,hr,n,hn,k,hk,hU⟩)
  refine ⟨⟨U,hU,(hC U).mpr (Or.inl hUD)⟩,?_⟩
  intro l hl V hV hVP
  have hnt := (block_fields I Z hw (hR.1 r hr) hV).2.1
  obtain ⟨x,hx,_,_,_⟩ := hnt
  rcases (hD V).mp ((completed_nt hC (block_fields I Z hw (hR.1 r hr) hV).2.1).mp hVP) with
    ⟨r',hr',n',hn',k',hk',hV'⟩|hV'
  · obtain ⟨er,en,el,_⟩ := block_overlap I hπ hR hr hr' hV hV' hx hx
    subst r'; subst n'; subst l
    obtain ⟨k₀,_,huniq⟩ := allowed_exists_unique I Z hw hf (hR.1 r hr) hn
      (π:=π) (t:=t) (u:=u)
    exact (huniq k' hk').trans (huniq k hk).symm
  · exact False.elim (mixed_disjoint I hπ hR hs hr he hV hV' hx hx)

theorem newpart_avoids (Z : M.Models ZF) {ω A B R W π f e z t u v w m P r n a : M.Domain}
    (hw : M.IsOmega ω) (hW : M.IsCartesianProduct I W ω ω)
    (hπ : M.IsSetInjectionFromTo I π W ω) (hR : Rows_d I ω A R) (he : M.mem e R)
    (hs : Slots ω z t u v w) (hf : FF_d I ω B A f)
    (hp : NewPart_d I ω A R π f e z t u v w m P)
    (hr : M.mem r R) (hna : M.PairMember I n a r) :
    ¬ M.PairMember I P a f := by
  intro hPa
  have hn := (hR.1 r hr).1.input_mem_of_pairMember hna
  obtain ⟨k,hk,_⟩ := allowed_exists_unique I Z hw hf (hR.1 r hr) hn
    (π:=π) (t:=t) (u:=u)
  exact hk.2.1 ⟨a,P,hna,hPa,newpart_pattern I Z hw hW hπ hR he hs hf hp hr hn hk⟩

theorem newpart_distinct (Z : M.Models ZF) {ω A R W π f e z t u v w m n P : M.Domain}
    (hw : M.IsOmega ω) (hW : M.IsCartesianProduct I W ω ω)
    (hπ : M.IsSetInjectionFromTo I π W ω) (hR : Rows_d I ω A R) (he : M.mem e R)
    (hs : Slots ω z t u v w) (hm : M.mem m ω)
    (hp : NewPart_d I ω A R π f e z t u v w m P)
    (hq : NewPart_d I ω A R π f e z t u v w n P) : m=n := by
  obtain ⟨D,hD,hcp⟩ := hp
  obtain ⟨E,hE,hcq⟩ := hq
  obtain ⟨U,hU⟩ := block_exists I Z hW hπ (hR.1 e he) hs.hz hm hs.hv hs.hw hs.hvw
  have hUP : M.mem U P := (hcp U).mpr (Or.inl ((hD U).mpr (Or.inr hU)))
  have hnt := (block_fields I Z hw (hR.1 e he) hU).2.1
  obtain ⟨x,hx,_,_,_⟩ := hnt
  rcases (hE U).mp ((completed_nt hcq (block_fields I Z hw (hR.1 e he) hU).2.1).mp hUP) with
    ⟨r,hr,l,hl,k,hk,hU'⟩|hU'
  · exact False.elim (mixed_disjoint I hπ hR hs hr he hU' hU hx hx)
  · exact (block_overlap I hπ hR he he hU hU' hx hx).2.2.1


set_predicate NextRow_d / nextrow_m (ω A B R π f e z t u v w S) in M using I :=
  ⟪∃ E g, Formula.satisfies_isInjectionFromTo_iff(E,ω,B) ∧
    (∀ m∈ω, ∀ P, Formula.satisfies_orderedPairMem_iff(m,P,E) →
      NewPart_d(ω,A,R,π,f,e,z,t,u,v,w,m,P)) ∧
    FF_d(ω,ω,A,g) ∧ Comp_d(E,f,g) ∧ GreedyRow_d(ω,A,g,S)⟫

theorem nextrow_exists_unique (Z : M.Models ZF) {ω A B R W π f e z t u v w : M.Domain}
    (hw : M.IsOmega ω) (hB : ∀ P, M.mem P B ↔ FPart_d I ω A P)
    (hW : M.IsCartesianProduct I W ω ω)
    (hπ : M.IsSetInjectionFromTo I π W ω) (hR : Rows_d I ω A R) (he : M.mem e R)
    (hs : Slots ω z t u v w) (hf : FF_d I ω B A f) :
    ∃ S, NextRow_d I ω A B R π f e z t u v w S ∧
      M.IsSetInjectionFromTo I S ω A ∧
      (∀ r, M.mem r R → ∀ i j a, M.PairMember I i a S → ¬ M.PairMember I j a r) ∧
      ∀ T, NextRow_d I ω A B R π f e z t u v w T → T=S := by
  obtainₛ E,hE,hread := ⟪m ∈ ω ↦ P ∈ B | NewPart_d(ω,A,R,π,f,e,z,t,u,v,w,m,P)⟫ using I
  case total =>
    intro m _
    obtain ⟨P,hP,_⟩ := newpart_exists I Z hw hπ hR he hs (m:=m)
    exact ⟨P,hP⟩
  case unique =>
    exact fun m _ P Q hp hq => newpart_unique I Z hp hq
  case bound =>
    intro m P _ hp
    obtain ⟨Q,hQ,hQpart⟩ := newpart_exists I Z hw hπ hR he hs (m:=m)
    exact (newpart_unique I Z hp hQ).symm ▸ (hB Q).mpr hQpart
  have hEinj : M.IsSetInjectionFromTo I E ω B := ⟨hE,fun m n P hmp hnp =>
    newpart_distinct I Z hw hW hπ hR he hs (hE.input_mem_of_pairMember hmp)
      ((hread m P).mp hmp).2 ((hread n P).mp hnp).2⟩
  obtain ⟨g,hg,hcomp⟩ := finite_to_one_comp_inj I Z hEinj hf
  obtain ⟨S,hS,hSinj,hrange,huniq⟩ := greedy_row_exists_unique I Z hw hg
  refine ⟨S,⟨E,g,hEinj,fun m _ P hmp => ((hread m P).mp hmp).2,hg,hcomp,hS⟩,hSinj,?_,?_⟩
  · intro r hr i j a hia hja
    obtain ⟨m,hma⟩ := hrange a ⟨i,hia⟩
    obtain ⟨P,hmP,hPa⟩ := (hcomp m a).mp hma
    exact newpart_avoids I Z hw hW hπ hR he hs hf ((hread m P).mp hmP).2 hr hja hPa
  · rintro T ⟨F,q,hF,hFread,hq,hqcomp,hT⟩
    have eqE : F=E := by
      apply hF.1.1.1.eq_of_pairMember_iff Z.1 hE.1.1
      intro m P
      constructor
      · intro hmp
        exact (hread m P).mpr ⟨hF.1.input_mem_of_pairMember hmp,
          hFread m (hF.1.input_mem_of_pairMember hmp) P hmp⟩
      · intro hmp
        obtain ⟨Q,hQ,hmQ⟩ := hF.1.2.2 m (hE.input_mem_of_pairMember hmp)
        exact (newpart_unique I Z (hFread m (hE.input_mem_of_pairMember hmp) Q hmQ)
          ((hread m P).mp hmp).2) ▸ hmQ
    subst F
    have eqq : q=g := hq.1.1.1.eq_of_pairMember_iff Z.1 hg.1.1.1
      (fun i a => (hqcomp i a).trans (hcomp i a).symm)
    subst q
    exact huniq T hT


theorem row_space (Z : M.Models ZF) (ω A : M.Domain) :
    ∃ T, ∀ r, M.mem r T ↔ M.IsSetInjectionFromTo I r ω A := by
  obtainₛ D,hD := ⟪ω × A⟫ using I
  obtainₛ E,hE := ⟪𝒫(D)⟫
  obtainₛ T,hT := ⟪r∈E | Formula.satisfies_isInjectionFromTo_iff(r,ω,A)⟫ using I
  refine ⟨T,fun r => (hT r).trans ⟨And.right,fun hr => ⟨(hE r).mpr ?_,hr⟩⟩⟩
  intro p hp
  obtain ⟨i,a,hpcode⟩ := hr.1.1.1 p hp
  have hia : M.PairMember I i a r := ⟨p,hpcode,hp⟩
  exact (hD p).mpr ⟨i,hr.1.input_mem_of_pairMember hia,a,hr.1.output_mem_of_pairMember hia,hpcode⟩

set_predicate HistoryRows_d / historyrows_m (e H R) in M using I,hE :=
  ⟪∀ r, r∈R ↔ Formula.satisfies_extensionalEq_iff_eq(r,e) ∨ ∃ i, Formula.satisfies_orderedPairMem_iff(i,r,H)⟫

theorem history_rows_exists (Z : M.Models ZF) {α T e H : M.Domain}
    (hH : M.IsSetFunctionFromTo I H α T) :
    ∃ R, HistoryRows_d I e H R := by
  obtain ⟨D,hD⟩ := ZF.exists_range_of_setFunction Z I hH.1 hH.2.1
  obtain ⟨R,hR⟩ := KP.exists_insert (ZF.modelsKP Z) D e
  exact ⟨R,fun r => (hR r).trans ((or_congr (hD r) Iff.rfl).trans or_comm)⟩

set_predicate RunStep_d / runstep_m (ω A B π f e z t u v w H S) in M using I,hE :=
  ⟪∃ R, HistoryRows_d(e,H,R) ∧
    ((Rows_d(ω,A,R) ∧ NextRow_d(ω,A,B,R,π,f,e,z,t,u,v,w,S)) ∨
      (¬ Rows_d(ω,A,R) ∧ Formula.satisfies_extensionalEq_iff_eq(S,e)))⟫

theorem runstep_exists_unique (Z : M.Models ZF) {ω A B T W π f e z t u v w H γ : M.Domain}
    (hw : M.IsOmega ω) (hB : ∀ P, M.mem P B ↔ FPart_d I ω A P)
    (hT : ∀ r, M.mem r T ↔ M.IsSetInjectionFromTo I r ω A)
    (hW : M.IsCartesianProduct I W ω ω)
    (hπ : M.IsSetInjectionFromTo I π W ω) (he : M.IsSetInjectionFromTo I e ω A)
    (hs : Slots ω z t u v w) (hf : FF_d I ω B A f)
    (hH : M.IsSetFunctionFromTo I H γ T) :
    ∃ S, M.mem S T ∧ RunStep_d I ω A B π f e z t u v w H S ∧
      ∀ S', RunStep_d I ω A B π f e z t u v w H S' → S'=S := by
  obtain ⟨R,hR⟩ := history_rows_exists I Z hH (e:=e)
  classical
  by_cases good : Rows_d I ω A R
  · obtain ⟨S,hS,hSinj,hdis,huniq⟩ := nextrow_exists_unique I Z hw hB hW hπ good ((hR e).mpr (Or.inl rfl)) hs hf
    refine ⟨S,(hT S).mpr hSinj,⟨R,hR,Or.inl ⟨good,hS⟩⟩,?_⟩
    rintro S' ⟨R',hR',hcase⟩
    have eqR := Z.1.eq_of_same_members R' R (fun r => (hR' r).trans (hR r).symm)
    subst R'
    rcases hcase with ⟨_,hS'⟩|⟨no,_⟩
    · exact huniq S' hS'
    · exact False.elim (no good)
  · refine ⟨e,(hT e).mpr he,⟨R,hR,Or.inr ⟨good,rfl⟩⟩,?_⟩
    rintro S' ⟨R',hR',hcase⟩
    have eqR := Z.1.eq_of_same_members R' R (fun r => (hR' r).trans (hR r).symm)
    subst R'
    rcases hcase with ⟨good',_⟩|⟨_,ee⟩
    · exact False.elim (good good')
    · exact ee

theorem run (Z : M.Models ZF) {ω A B T W π f e z t u v w κ : M.Domain}
    (hw : M.IsOmega ω) (hB : ∀ P, M.mem P B ↔ FPart_d I ω A P)
    (hT : ∀ r, M.mem r T ↔ M.IsSetInjectionFromTo I r ω A)
    (hW : M.IsCartesianProduct I W ω ω)
    (hπ : M.IsSetInjectionFromTo I π W ω) (he : M.IsSetInjectionFromTo I e ω A)
    (hs : Slots ω z t u v w) (hf : FF_d I ω B A f) (hκ : M.IsOrdinal κ) :
    ∃ H, M.IsSetFunctionFromTo I H κ T ∧
      ∀ j, M.mem j κ → ∀ r, M.PairMember I j r H →
        ∃ S, M.IsRestrictionOf I S H j ∧ RunStep_d I ω A B π f e z t u v w S r := by
  let φ : BinarySchema 11 := { code := closedₛ (runstep_m (𝒞:=𝒞)
    (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8) (.bound 7)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ := ((((((((((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push A).push B).push π).push f).push e).push z).push t).push u).push v).push w
  have sat H S : φ.denote ρ H S ↔ RunStep_d I ω A B π f e z t u v w H S := readₛ runstep_sat_l I Z.1 ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) κ T := by
    intro H hH
    obtain ⟨_,γ,hγ,_,hH⟩ := hH
    obtain ⟨S,hS,hstep,huniq⟩ := runstep_exists_unique I Z hw hB hT hW hπ he hs hf hH
    exact ⟨S,(sat H S).mpr hstep,fun Q hQ => huniq Q ((sat H Q).mp hQ)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) κ T := by
    intro H S hH hS
    obtain ⟨_,γ,hγ,_,hH⟩ := hH
    obtain ⟨Q,hQ,hstep,huniq⟩ := runstep_exists_unique I Z hw hB hT hW hπ he hs hf hH
    exact (huniq S ((sat H S).mp hS)).symm ▸ hQ
  obtain ⟨H,hH⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ hκ hκ (Or.inl rfl) op maps
  exact ⟨H,hH.1.2,fun j hj r hjr => by
    obtain ⟨S,hS,hstep⟩ := hH.2 j hj r hjr
    exact ⟨S,hS,(sat S r).mp hstep⟩⟩

/-- Every nonseed row returned by the recursion is disjoint from the seed and
from all earlier rows. -/
theorem nonseed_disjoint (Z : M.Models ZF) {ω A B T W π f e z t u v w κ H j r : M.Domain}
    (hw : M.IsOmega ω) (hB : ∀ P, M.mem P B ↔ FPart_d I ω A P)
    (hW : M.IsCartesianProduct I W ω ω)
    (hπ : M.IsSetInjectionFromTo I π W ω)
    (hs : Slots ω z t u v w) (hf : FF_d I ω B A f)
    (hH : M.IsSetFunctionFromTo I H κ T)
    (hstep : ∀ j, M.mem j κ → ∀ r, M.PairMember I j r H →
      ∃ S, M.IsRestrictionOf I S H j ∧ RunStep_d I ω A B π f e z t u v w S r)
    (hjr : M.PairMember I j r H) (hne : r≠e) :
    (∀ i l a, M.PairMember I i a r → ¬ M.PairMember I l a e) ∧
      ∀ j', M.mem j' j → ∀ r', M.PairMember I j' r' H →
        ∀ i l a, M.PairMember I i a r → ¬ M.PairMember I l a r' := by
  obtain ⟨S,hS,R,hR,hcase⟩ := hstep j (hH.input_mem_of_pairMember hjr) r hjr
  rcases hcase with ⟨good,hnext⟩|⟨_,e⟩
  · obtain ⟨Q,_,_,hdis,huniq⟩ := nextrow_exists_unique I Z hw hB hW hπ good ((hR e).mpr (Or.inl rfl)) hs hf
    have eq := huniq r hnext
    subst r
    exact ⟨hdis e ((hR e).mpr (Or.inl rfl)),fun j' hj' r' hj'r' =>
      hdis r' ((hR r').mpr (Or.inr ⟨j',(hS.2 j' r').mpr ⟨hj',hj'r'⟩⟩))⟩
  · exact False.elim (hne e)


theorem run_no_seed (Z : M.Models ZF) {ω A B T W π f e z t u v w κ H : M.Domain}
    (hw : M.IsOmega ω) (hB : ∀ P, M.mem P B ↔ FPart_d I ω A P)
    (hT : ∀ r, M.mem r T ↔ M.IsSetInjectionFromTo I r ω A)
    (hW : M.IsCartesianProduct I W ω ω)
    (hπ : M.IsSetInjectionFromTo I π W ω) (he : M.IsSetInjectionFromTo I e ω A)
    (hs : Slots ω z t u v w) (hf : FF_d I ω B A f) (hκ : M.IsOrdinal κ)
    (hH : M.IsSetFunctionFromTo I H κ T)
    (hstep : ∀ j, M.mem j κ → ∀ r, M.PairMember I j r H →
      ∃ S, M.IsRestrictionOf I S H j ∧ RunStep_d I ω A B π f e z t u v w S r) :
    ∀ j, ¬ M.PairMember I j e H := by
  intro i hie
  obtainₛ D,hD := ⟪j∈κ | Formula.satisfies_orderedPairMem_iff(j,e,H)⟫ using I
  obtain ⟨j,hj,hmin⟩ := hκ.least_eq_l Z.1 (fun j hj => ((hD j).mp hj).1)
    ⟨i,(hD i).mpr ⟨hH.input_mem_of_pairMember hie,hie⟩⟩
  obtain ⟨hjκ,hje⟩ := (hD j).mp hj
  have hnot l (hl : M.mem l j) : ¬ M.PairMember I l e H := by
    intro hle
    have hlκ := hκ.transitive j hjκ l hl
    rcases hmin l ((hD l).mpr ⟨hlκ,hle⟩) with eq|hjl
    · subst l; exact hκ.wellOrder.linear.irrefl j hjκ hl
    · exact hκ.wellOrder.linear.irrefl j hjκ (hκ.wellOrder.linear.trans j hjκ l hlκ j hjκ hjl hl)
  obtain ⟨S,hS,R,hR,hcase⟩ := hstep j hjκ e hje
  have prefrow r (hr : M.mem r R) : r=e ∨ ∃ l, M.mem l j ∧ M.PairMember I l r H ∧ r≠e := by
    rcases (hR r).mp hr with eq|⟨l,hlr⟩
    · exact Or.inl eq
    · obtain ⟨hl,hlr⟩ := (hS.2 l r).mp hlr
      exact Or.inr ⟨l,hl,hlr,fun eq => hnot l hl (eq ▸ hlr)⟩
  have good : Rows_d I ω A R := by
    refine ⟨?_,?_⟩
    · intro r hr
      rcases prefrow r hr with eq|⟨l,hl,hlr,_⟩
      · exact eq.symm ▸ he
      · exact (hT r).mp (hH.output_mem_of_pairMember hlr)
    · intro r hr r' hr' k k' a hka hk'a
      rcases prefrow r hr with eq|⟨l,hl,hlr,hn⟩ <;> rcases prefrow r' hr' with eq'|⟨l',hl',hl'r',hn'⟩
      · exact eq.trans eq'.symm
      · subst r
        exact False.elim ((nonseed_disjoint I Z hw hB hW hπ hs hf hH hstep hl'r' hn').1 k' k a hk'a hka)
      · subst r'
        exact False.elim ((nonseed_disjoint I Z hw hB hW hπ hs hf hH hstep hlr hn).1 k k' a hka hk'a)
      · rcases (hκ.mem hjκ).compare_eq_l Z.1 hl hl' with eq|hll'|hl'l
        · subst l'
          exact hH.1.2 l r r' hlr hl'r'
        · exact False.elim ((nonseed_disjoint I Z hw hB hW hπ hs hf hH hstep hl'r' hn').2 l hll' r hlr k' k a hk'a hka)
        · exact False.elim ((nonseed_disjoint I Z hw hB hW hπ hs hf hH hstep hlr hn).2 l' hl'l r' hl'r' k k' a hka hk'a)
  rcases hcase with ⟨_,hnext⟩|⟨no,_⟩
  · obtain ⟨Q,_,_,hdis,huniq⟩ := nextrow_exists_unique I Z hw hB hW hπ good ((hR e).mpr (Or.inl rfl)) hs hf
    have eq := huniq e hnext
    obtain ⟨a,ha,hza⟩ := he.1.2.2 z hs.hz
    exact hdis e ((hR e).mpr (Or.inl rfl)) z z a (eq ▸ hza) hza
  · exact no good

theorem slots_exist (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ z t u v w, Slots ω z t u v w := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨u,hu,huw⟩ := hw.1.2 z hzw
  obtain ⟨v,hv,hvw⟩ := hw.1.2 u huw
  obtain ⟨w,hsw,hww⟩ := hw.1.2 v hvw
  have hOrd := hw.isOrdinal (ZF.modelsKP Z)
  have zu := hu.predecessor_mem
  have uv := hv.predecessor_mem
  have vw := hsw.predecessor_mem
  have zv := hOrd.wellOrder.linear.trans z hzw u huw v hvw zu uv
  have uw := hOrd.wellOrder.linear.trans u huw v hvw w hww uv vw
  have zw := hOrd.wellOrder.linear.trans z hzw u huw w hww zu uw
  refine ⟨z,z,u,v,w,hzw,hzw,huw,hvw,hww,?_,?_,?_,?_,?_,?_⟩
  · intro eq; exact hz z (eq.symm ▸ zu)
  · intro eq; exact hOrd.wellOrder.linear.irrefl v hvw (eq.symm ▸ vw)
  · intro eq; exact hz z (eq.symm ▸ zv)
  · intro eq; exact hz z (eq.symm ▸ zw)
  · intro eq; exact hOrd.wellOrder.linear.irrefl u huw (eq.symm ▸ uv)
  · intro eq; exact hOrd.wellOrder.linear.irrefl u huw (eq.symm ▸ uw)

/-- Direct ZF proof of the required Dedekind-infinite target case, without
assuming Shen's general result about arbitrary finite-sequence targets. -/
theorem not_DI_of_partition_ff (Z : M.Models ZF) {ω A B f : M.Domain}
    (hw : M.IsOmega ω) (hB : ∀ P, M.mem P B ↔ FPart_d I ω A P)
    (hf : FF_d I ω B A f) : ¬ DI_d I ω A := by
  rintro ⟨e,he⟩
  obtain ⟨z,t,u,v,w,hs⟩ := slots_exist Z hw
  obtainₛ W,hW := ⟪ω × ω⟫ using I
  have hww := ZF.exists_inclusionInjection Z I (source:=ω) (target:=ω) (fun _ h => h)
  obtain ⟨π,hπ⟩ := ZF.infinite_product_l I Z hw ⟨ZF.omega_cardinal_l I Z hw,hww⟩ hww hww hW
  obtain ⟨T,hT⟩ := row_space I Z ω A
  obtain ⟨κ,hκ⟩ := ZF.exists_hartogsNumber Z I A
  obtain ⟨H,hH,hstep⟩ := run I Z hw hB hT hW hπ he hs hf hκ.1
  have no := run_no_seed I Z hw hB hT hW hπ he hs hf hκ.1 hH hstep
  obtainₛ J,hJ,hread := ⟪j∈κ ↦ a∈A | ∃ r, Formula.satisfies_orderedPairMem_iff(j,r,H) ∧ Formula.satisfies_orderedPairMem_iff(z,a,r)⟫ using I
  case total =>
    intro j hj
    obtain ⟨r,hr,hjr⟩ := hH.2.2 j hj
    obtain ⟨a,ha,hza⟩ := ((hT r).mp hr).1.2.2 z hs.hz
    exact ⟨a,r,hjr,hza⟩
  case unique =>
    rintro j _ a b ⟨r,hjr,hza⟩ ⟨r',hjr',hzb⟩
    have eq := hH.1.2 j r r' hjr hjr'
    subst r'
    exact ((hT r).mp (hH.output_mem_of_pairMember hjr)).1.1.2 z a b hza hzb
  case bound =>
    rintro j a _ ⟨r,hjr,hza⟩
    exact ((hT r).mp (hH.output_mem_of_pairMember hjr)).1.output_mem_of_pairMember hza
  have hi : M.IsSetInjectionFromTo I J κ A := by
    refine ⟨hJ,?_⟩
    intro i j a hia hja
    obtain ⟨hi,r,hir,hza⟩ := (hread i a).mp hia
    obtain ⟨hj,s,hjs,hzas⟩ := (hread j a).mp hja
    rcases hκ.1.compare_eq_l Z.1 hi hj with eq|hij|hji
    · exact eq
    · exact False.elim ((nonseed_disjoint I Z hw hB hW hπ hs hf hH hstep hjs
      (fun eq => no j (eq ▸ hjs))).2 i hij r hir z z a hzas hza)
    · exact False.elim ((nonseed_disjoint I Z hw hB hW hπ hs hf hH hstep hir
      (fun eq => no i (eq ▸ hir))).2 j hji s hjs z z a hza hzas)
  exact KP.mem_irrefl_d (ZF.modelsKP Z) κ ((hκ.2 κ hκ.1).mpr ⟨J,hi⟩)


set_predicate NTSub_d / ntsub_m (ω A S) in M using I :=
  ⟪FinSub_d(ω,A,S) ∧ NT_d(S)⟫

theorem nt_subset_space (Z : M.Models ZF) (ω A : M.Domain) :
    ∃ X, ∀ S, M.mem S X ↔ NTSub_d I ω A S := by
  obtain ⟨Y,hY⟩ := finite_subset_space I Z ω A
  obtainₛ X,hX := ⟪S∈Y | NT_d(S)⟫
  exact ⟨X,fun S => (hX S).trans (and_congr (hY S) Iff.rfl)⟩

set_predicate OnePart_d / onepart_m (A S P) in M :=
  ⟪∃ D, Single_d(D,S) ∧ Complete_d(A,D,P)⟫

theorem onepart_exists (Z : M.Models ZF) {ω A S : M.Domain}
    (hw : M.IsOmega ω) (hS : NTSub_d I ω A S) :
    ∃ P, OnePart_d A S P ∧ FPart_d I ω A P := by
  obtainₛ D,hD := ⟪{S}⟫
  obtain ⟨P,hP,hpart⟩ := complete_exists I Z hw
    (fun U hU => by
      have eq := (hD U).mp hU
      subst U
      exact ⟨hS.1.1,hS.2,hS.1.2⟩)
    (fun U hU V hV _ _ _ => ((hD U).mp hU).trans ((hD V).mp hV).symm)
  exact ⟨P,⟨D,hD,hP⟩,hpart⟩

theorem onepart_unique (Z : M.Models ZF) {A S P Q : M.Domain}
    (hp : OnePart_d A S P) (hq : OnePart_d A S Q) : P=Q := by
  obtain ⟨D,hD,hp⟩ := hp
  obtain ⟨E,hE,hq⟩ := hq
  have eq := Z.1.eq_of_same_members D E (fun x => (hD x).trans (hE x).symm)
  subst E
  exact Z.1.eq_of_same_members P Q (fun x => (hp x).trans (hq x).symm)

theorem onepart_injective {A S T P : M.Domain} (hs : NT_d S)
    (hp : OnePart_d A S P) (hq : OnePart_d A T P) : S=T := by
  obtain ⟨D,hD,hp⟩ := hp
  obtain ⟨E,hE,hq⟩ := hq
  exact (hE S).mp ((completed_nt hq hs).mp ((completed_nt hp hs).mpr ((hD S).mpr rfl)))

theorem nt_sub_ff (Z : M.Models ZF) {ω A B X f : M.Domain}
    (hw : M.IsOmega ω) (hB : ∀ P, M.mem P B ↔ FPart_d I ω A P)
    (hX : ∀ S, M.mem S X ↔ NTSub_d I ω A S) (hf : FF_d I ω B A f) :
    ∃ h, FF_d I ω X A h := by
  obtainₛ E,hE,hr := ⟪S∈X ↦ P∈B | OnePart_d(A,S,P)⟫ using I
  case total =>
    intro S hS
    obtain ⟨P,hP,_⟩ := onepart_exists I Z hw ((hX S).mp hS)
    exact ⟨P,hP⟩
  case unique => exact fun _ _ _ _ => onepart_unique Z
  case bound =>
    intro S P hS hp
    obtain ⟨Q,hQ,hpart⟩ := onepart_exists I Z hw ((hX S).mp hS)
    exact (onepart_unique Z hp hQ).symm ▸ (hB Q).mpr hpart
  have hi : M.IsSetInjectionFromTo I E X B := ⟨hE,fun S T P hSP hTP =>
    onepart_injective ((hX S).mp (hE.input_mem_of_pairMember hSP)).2
      ((hr S P).mp hSP).2 ((hr T P).mp hTP).2⟩
  obtain ⟨h,hh,_⟩ := finite_to_one_comp_inj I Z hi hf
  exact ⟨h,hh⟩


set_predicate CloseStep_d / closestep_m (X h C D) in M using I :=
  ⟪∀ a, a∈D ↔ a∈C ∨ (∃ U∈X, U⊆C ∧ Formula.satisfies_orderedPairMem_iff(U,a,h)) ∨
    (∃ U∈X, ∃ b∈C, Formula.satisfies_orderedPairMem_iff(U,b,h) ∧ a∈U)⟫

set_predicate Closed_d / closed_m (A X h C) in M using I :=
  ⟪C⊆A ∧ ∀ U∈X, ∀ a, Formula.satisfies_orderedPairMem_iff(U,a,h) → (U⊆C ↔ a∈C)⟫

set_predicate Closure_d / closure_m (ω A X h S C) in M using I :=
  ⟪finite_sat_l(ω,C) ∧ Closed_d(A,X,h,C) ∧ S⊆C ∧
    ∀ D, Closed_d(A,X,h,D) → S⊆D → C⊆D⟫

theorem close_step_exists (Z : M.Models ZF) {ω A X h C : M.Domain}
    (hw : M.IsOmega ω) (hX : ∀ S, M.mem S X ↔ NTSub_d I ω A S)
    (hf : FF_d I ω X A h) (hc : FinSub_d I ω A C) :
    ∃ D, FinSub_d I ω A D ∧ CloseStep_d I X h C D := by
  obtainₛ P,hP := ⟪𝒫(C)⟫
  have hPfin := ZF.finite_power_l Z I hw hc.2 hP
  obtainₛ E,hE := ⟪U∈X | U⊆C⟫
  have hEfin := ZF.finite_subset_l I Z hPfin (Y:=E) (fun U hU => (hP U).mpr ((hE U).mp hU).2)
  obtainₛ F,hF := ⟪a∈A | ∃ U∈E, Formula.satisfies_orderedPairMem_iff(U,a,h)⟫ using I
  obtainₛ G,hG,hread := ⟪U∈E ↦ a∈F | Formula.satisfies_orderedPairMem_iff(U,a,h)⟫ using I
  case total =>
    intro U hU
    obtain ⟨a,ha,hUa⟩ := hf.1.2.2 U ((hE U).mp hU).1
    exact ⟨a,hUa⟩
  case unique => exact fun U _ a b ha hb => hf.1.1.2 U a b ha hb
  case bound =>
    intro U a hU hUa
    exact (hF a).mpr ⟨hf.1.output_mem_of_pairMember hUa,U,hU,hUa⟩
  have hFfin := ZF.finite_image_l I Z hw hEfin hG (fun a ha => by
    obtain ⟨_,U,hU,hUa⟩ := (hF a).mp ha
    exact ⟨U,hU,(hread U a).mpr ⟨hU,hUa⟩⟩)
  obtainₛ Q,hQ := ⟪U∈X | ∃ b∈C, Formula.satisfies_orderedPairMem_iff(U,b,h)⟫ using I
  have hQfin := finite_preimage I Z hw hf hc.2 hc.1 hQ
  obtainₛ V,hV := ⟪⋃Q⟫
  have hVfin := ZF.finite_union_family_l I Z hw hQfin
    (fun U hU => ((hX U).mp ((hQ U).mp hU).1).1.2) hV
  obtainₛ W,hW := ⟪C ∪ F⟫
  obtainₛ D,hD := ⟪W ∪ V⟫
  have hDfin := ZF.finite_union_l I Z hw (ZF.finite_union_l I Z hw hc.2 hFfin hW) hVfin hD
  have hds : CloseStep_d I X h C D := by
    intro a
    refine (hD a).trans ⟨?_,?_⟩
    · rintro (ha|ha)
      · rcases (hW a).mp ha with hca|hfa
        · exact Or.inl hca
        · obtain ⟨_,U,hU,hUa⟩ := (hF a).mp hfa
          obtain ⟨hUX,hUC⟩ := (hE U).mp hU
          exact Or.inr (Or.inl ⟨U,hUX,hUC,hUa⟩)
      · obtain ⟨U,hU,haU⟩ := (hV a).mp ha
        obtain ⟨hUX,b,hb,hUb⟩ := (hQ U).mp hU
        exact Or.inr (Or.inr ⟨U,hUX,b,hb,hUb,haU⟩)
    · rintro (ha | ⟨U,hUX,hUC,hUa⟩ | ⟨U,hUX,b,hb,hUb,haU⟩)
      · exact Or.inl ((hW a).mpr (Or.inl ha))
      · exact Or.inl ((hW a).mpr (Or.inr ((hF a).mpr ⟨hf.1.output_mem_of_pairMember hUa,U,(hE U).mpr ⟨hUX,hUC⟩,hUa⟩)))
      · exact Or.inr ((hV a).mpr ⟨U,(hQ U).mpr ⟨hUX,b,hb,hUb⟩,haU⟩)
  refine ⟨D,⟨?_,hDfin⟩,hds⟩
  intro a ha
  rcases (hds a).mp ha with hca|⟨U,hU,_,hUa⟩|⟨U,hU,b,hb,hUb,haU⟩
  · exact hc.1 a hca
  · exact hf.1.output_mem_of_pairMember hUa
  · exact ((hX U).mp hU).1.1 a haU

theorem close_step_sub {X h C D : M.Domain} (hs : CloseStep_d I X h C D) :
    M.MemberSubset C D := fun a ha => (hs a).mpr (Or.inl ha)

theorem closed_of_fixed {A X h C : M.Domain} (hs : CloseStep_d I X h C C)
    (hc : M.MemberSubset C A) : Closed_d I A X h C := by
  refine ⟨hc,fun U hU a hUa => ⟨?_,?_⟩⟩
  · intro sub
    exact (hs a).mpr (Or.inr (Or.inl ⟨U,hU,sub,hUa⟩))
  · intro ha b hb
    exact (hs b).mpr (Or.inr (Or.inr ⟨U,hU,a,ha,hUa,hb⟩))

theorem close_step_below_closed {A X h C D E : M.Domain} (hs : CloseStep_d I X h C D)
    (he : Closed_d I A X h E) (hCE : M.MemberSubset C E) : M.MemberSubset D E := by
  intro a ha
  rcases (hs a).mp ha with hca|⟨U,hU,hUC,hUa⟩|⟨U,hU,b,hb,hUb,haU⟩
  · exact hCE a hca
  · exact (he.2 U hU a hUa).mp (fun x hx => hCE x (hUC x hx))
  · exact ((he.2 U hU b hUb).mpr (hCE b hb)) a haU


set_predicate CloseRunStep_d / closerunstep_m (ω X h S H D) in M using I,hE :=
  ⟪∃ n∈ω, Formula.satisfies_isDomain_iff(n,H) ∧
    (((∀ a, a∉n) ∧ Formula.satisfies_extensionalEq_iff_eq(D,S)) ∨
      ∃ j∈ω, Formula.satisfies_isSuccessor_iff(n,j) ∧
        ∃ C, Formula.satisfies_orderedPairMem_iff(j,C,H) ∧ CloseStep_d(X,h,C,D))⟫

theorem closerunstep_exists_unique (Z : M.Models ZF) {ω A X Y h S H : M.Domain}
    (hw : M.IsOmega ω) (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hf : FF_d I ω X A h) (hs : FinSub_d I ω A S)
    (hH : M.IsSequenceInBelow I H ω Y) :
    ∃ D, M.mem D Y ∧ CloseRunStep_d I ω X h S H D ∧
      ∀ E, CloseRunStep_d I ω X h S H E → E=D := by
  obtain ⟨_,n,hn,_,hH⟩ := hH
  classical
  by_cases hne : ∃ a, M.mem a n
  · obtain ⟨j,hj,hnj⟩ := hw.exists_predecessor_of_mem_of_nonempty Z hn hne
    obtain ⟨C,hC,hjC⟩ := hH.2.2 j hnj.predecessor_mem
    obtain ⟨D,hD,hstep⟩ := close_step_exists I Z hw hX hf ((hY C).mp hC)
    refine ⟨D,(hY D).mpr hD,⟨n,hn,hH.2.1,Or.inr ⟨j,hj,hnj,C,hjC,hstep⟩⟩,?_⟩
    rintro E ⟨m,hm,hdom,hcase⟩
    have he := hdom.eq Z.1 hH.2.1
    subst m
    rcases hcase with ⟨no,_⟩|⟨k,hk,hnk,C',hkC',hstep'⟩
    · exact False.elim (no j hnj.predecessor_mem)
    · have e := hnj.predecessor_eq Z.1 (hw.members_areOrdinals (ZF.modelsKP Z) j hj) hnk
      subst k
      have e := hH.1.2 j C' C hkC' hjC
      subst C'
      exact Z.1.eq_of_same_members E D (fun a => (hstep' a).trans (hstep a).symm)
  · have hz : ∀ a, ¬ M.mem a n := fun a ha => hne ⟨a,ha⟩
    refine ⟨S,(hY S).mpr hs,⟨n,hn,hH.2.1,Or.inl ⟨hz,rfl⟩⟩,?_⟩
    rintro E ⟨m,hm,hdom,hcase⟩
    have e := hdom.eq Z.1 hH.2.1
    subst m
    rcases hcase with ⟨_,e⟩|⟨j,hj,hnj,_⟩
    · exact e
    · exact False.elim (hz j hnj.predecessor_mem)

theorem close_run (Z : M.Models ZF) {ω A X Y h S : M.Domain}
    (hw : M.IsOmega ω) (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hf : FF_d I ω X A h) (hs : FinSub_d I ω A S) :
    ∃ H, M.IsSetFunctionFromTo I H ω Y ∧
      (∀ z, (∀ a, ¬ M.mem a z) → M.PairMember I z S H) ∧
      ∀ j n C D, M.mem j ω → M.mem n ω → M.SuccessorOf n j →
        M.PairMember I j C H → M.PairMember I n D H → CloseStep_d I X h C D := by
  let φ : BinarySchema 4 := { code := closedₛ (closerunstep_m (𝒞:=𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  let ρ := (((⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push X).push h).push S
  have sat H D : φ.denote ρ H D ↔ CloseRunStep_d I ω X h S H D := readₛ closerunstep_sat_l I Z.1 ..
  have op : M.IsClassFunctionOnSequencesInBelow I (φ.denote ρ) ω Y := by
    intro H hH
    obtain ⟨D,hD,hstep,huniq⟩ := closerunstep_exists_unique I Z hw hX hY hf hs hH
    exact ⟨D,(sat H D).mpr hstep,fun E he => huniq E ((sat H E).mp he)⟩
  have maps : M.MapsSequencesInBelowInto I (φ.denote ρ) ω Y := by
    intro H D hH hd
    obtain ⟨E,hE,hstep,huniq⟩ := closerunstep_exists_unique I Z hw hX hY hf hs hH
    exact (huniq D ((sat H D).mp hd)).symm ▸ hE
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨H,hH,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ ho ho (Or.inl rfl) op maps
  refine ⟨H,hH.2,?_,?_⟩
  · intro z hz
    have hzw := hw.empty_mem_l Z.1 hz
    obtain ⟨D,hD,hzD⟩ := hH.2.2.2 z hzw
    obtain ⟨P,hP,hstep⟩ := run z hzw D hzD
    obtain ⟨n,hn,hdom,hcase⟩ := (sat P D).mp hstep
    have hP' := hP.isSetFunctionFromTo hH.2 (ho.transitive z hzw)
    have e := hdom.eq Z.1 hP'.2.1
    subst n
    rcases hcase with ⟨_,e⟩|⟨j,hj,hs,_⟩
    · exact e ▸ hzD
    · exact False.elim (hz j hs.predecessor_mem)
  · intro j n C D hj hn hs hjC hnD
    obtain ⟨P,hP,hstep⟩ := run n hn D hnD
    obtain ⟨m,hm,hdom,hcase⟩ := (sat P D).mp hstep
    have hP' := hP.isSetFunctionFromTo hH.2 (ho.transitive n hn)
    have e := hdom.eq Z.1 hP'.2.1
    subst m
    rcases hcase with ⟨hz,_⟩|⟨k,hk,hs',V,hkV,hstep'⟩
    · exact False.elim (hz j hs.predecessor_mem)
    · have e := hs.predecessor_eq Z.1 (ho.mem hj) hs'
      subst k
      have e := hH.2.1.2 j V C ((hP.2 j V).mp hkV).2 hjC
      subst V
      exact hstep'

set_predicate Mono_d / mono_m (H j) in M using I :=
  ⟪∀ i∈j, ∀ C D, Formula.satisfies_orderedPairMem_iff(i,C,H) →
    Formula.satisfies_orderedPairMem_iff(j,D,H) → C⊆D⟫

theorem close_run_mono (Z : M.Models ZF) {ω X Y h H : M.Domain}
    (hw : M.IsOmega ω) (hH : M.IsSetFunctionFromTo I H ω Y)
    (run : ∀ j n C D, M.mem j ω → M.mem n ω → M.SuccessorOf n j →
      M.PairMember I j C H → M.PairMember I n D H → CloseStep_d I X h C D) :
    ∀ i j C D, M.mem j ω → M.mem i j →
      M.PairMember I i C H → M.PairMember I j D H → M.MemberSubset C D := by
  have hm : ∀ j, M.mem j ω → Mono_d I H j := by
    apply hw.induction
    · obtainₛ T,hT := ⟪j∈ω | Mono_d(H,j)⟫ using I
      exact ⟨T,hT⟩
    · intro z hz i hi
      exact False.elim (hz i hi)
    · intro n hn ih s hs
      obtain ⟨s',hs',hs'w⟩ := hw.1.2 n hn
      have e := hs.eq Z.1 hs'
      have hsw := e.symm ▸ hs'w
      obtain ⟨V,hV,hnV⟩ := hH.2.2 n hn
      intro i hi C D hiC hsD
      have sub := close_step_sub I (run n s V D hn hsw hs hnV hsD)
      rcases (hs i).mp hi with hin|e
      · exact fun a ha => sub a (ih i hin C V hiC hnV a ha)
      · have eq := Z.1.eq_of_same_members i n e
        subst i
        have eq := hH.1.2 n C V hiC hnV
        subst C
        exact sub
  exact fun i j C D hj hi hiC hjD => hm j hj i hi C D hiC hjD

theorem succ_before (Z : M.Models ZF) {ω i j s : M.Domain} (hw : M.IsOmega ω)
    (hi : M.mem i ω) (hj : M.mem j ω) (hs : M.mem s ω)
    (hij : M.mem i j) (hsi : M.SuccessorOf s i) :
    s=j ∨ M.mem s j := by
  let o := hw.isOrdinal (ZF.modelsKP Z)
  rcases o.compare_eq_l Z.1 hs hj with e|h|h
  · exact Or.inl e
  · exact Or.inr h
  · rcases (hsi j).mp h with hji|e
    · exact False.elim (o.wellOrder.linear.irrefl i hi (o.wellOrder.linear.trans i hi j hj i hi hij hji))
    · have eq := Z.1.eq_of_same_members j i e
      subst j
      exact False.elim (o.wellOrder.linear.irrefl i hi hij)


set_predicate Below_d / below_m (H E n) in M using I :=
  ⟪∀ C, Formula.satisfies_orderedPairMem_iff(n,C,H) → C⊆E⟫

theorem closure_exists (Z : M.Models ZF) {ω A X Y h S : M.Domain}
    (hw : M.IsOmega ω) (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hf : FF_d I ω X A h) (hno : ¬ DI_d I ω A)
    (hs : FinSub_d I ω A S) (hne : ∃ a, M.mem a S) :
    ∃ C, Closure_d I ω A X h S C := by
  obtain ⟨z,hz,hzw⟩ := hw.1.1
  obtain ⟨a₀,ha₀⟩ := hne
  obtain ⟨H,hH,hzero,run⟩ := close_run I Z hw hX hY hf hs
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  have mono := close_run_mono I Z hw hH run
  have start_sub n C (hn : M.mem n ω) (hnC : M.PairMember I n C H) :
      M.MemberSubset S C := by
    rcases ho.compare_eq_l Z.1 hzw hn with e|hzn|hnz
    · subst n
      have eq := hH.1.2 z S C (hzero z hz) hnC
      subst C
      exact fun a ha => ha
    · exact mono z n S C hn hzn (hzero z hz) hnC
    · exact False.elim (hz n hnz)
  have stable : ∃ j n C, M.mem j ω ∧ M.mem n ω ∧ M.SuccessorOf n j ∧
      M.PairMember I j C H ∧ M.PairMember I n C H := by
    apply Classical.byContradiction
    intro no
    have next_ne j n C D (hj : M.mem j ω) (hn : M.mem n ω)
        (hs : M.SuccessorOf n j) (hjC : M.PairMember I j C H)
        (hnD : M.PairMember I n D H) : C≠D := by
      intro eq
      exact no ⟨j,n,C,hj,hn,hs,hjC,eq.symm ▸ hnD⟩
    have inj : M.IsSetInjective I H := by
      intro i j C hiC hjC
      have hi := hH.input_mem_of_pairMember hiC
      have hj := hH.input_mem_of_pairMember hjC
      have no_lt l m (hl : M.mem l ω) (hm : M.mem m ω)
          (hlm : M.mem l m) (hlC : M.PairMember I l C H) (hmC : M.PairMember I m C H) : False := by
        obtain ⟨k,hk,hkw⟩ := hw.1.2 l hl
        obtain ⟨D,hD,hkD⟩ := hH.2.2 k hkw
        have ne := next_ne l k C D hl hkw hk hlC hkD
        rcases succ_before Z hw hl hm hkw hlm hk with e|hkm
        · subst m
          exact ne (hH.1.2 k C D hmC hkD)
        · have sub := mono k m D C hm hkm hkD hmC
          have sub' := close_step_sub I (run l k C D hl hkw hk hlC hkD)
          exact ne (Z.1.eq_of_same_members C D (fun a => ⟨sub' a,sub a⟩))
      rcases ho.compare_eq_l Z.1 hi hj with e|hij|hji
      · exact e
      · exact False.elim (no_lt i j hi hj hij hiC hjC)
      · exact False.elim (no_lt j i hj hi hji hjC hiC)
    obtainₛ J,hJ,hread := ⟪j∈ω ↦ D∈X | ∃ n∈ω, Formula.satisfies_isSuccessor_iff(n,j) ∧ Formula.satisfies_orderedPairMem_iff(n,D,H)⟫ using I
    case total =>
      intro j hj
      obtain ⟨n,hn,hnw⟩ := hw.1.2 j hj
      obtain ⟨D,hD,hnD⟩ := hH.2.2 n hnw
      exact ⟨D,n,hnw,hn,hnD⟩
    case unique =>
      rintro j _ C D ⟨n,hn,hnj,hnC⟩ ⟨m,hm,hmj,hmD⟩
      have e := hnj.eq Z.1 hmj
      subst m
      exact hH.1.2 n C D hnC hmD
    case bound =>
      rintro j D hj ⟨n,hn,hnj,hnD⟩
      obtain ⟨C,hC,hjC⟩ := hH.2.2 j hj
      have sub := close_step_sub I (run j n C D hj hn hnj hjC hnD)
      have ne := next_ne j n C D hj hn hnj hjC hnD
      have hex : ∃ b, M.mem b D ∧ ¬ M.mem b C := by
        apply Classical.byContradiction
        intro no
        exact ne (Z.1.eq_of_same_members C D (fun b => ⟨sub b,fun hb => Classical.byContradiction (fun h => no ⟨b,hb,h⟩)⟩))
      obtain ⟨b,hb,hbC⟩ := hex
      have haC := start_sub j C hj hjC a₀ ha₀
      exact (hX D).mpr ⟨(hY D).mp (hH.output_mem_of_pairMember hnD),
        a₀,sub a₀ haC,b,hb,fun e => hbC (e ▸ haC)⟩
    have hJinj : M.IsSetInjectionFromTo I J ω X := by
      refine ⟨hJ,?_⟩
      intro i j D hiD hjD
      obtain ⟨hi,n,hn,hs,hnD⟩ := (hread i D).mp hiD
      obtain ⟨hj,m,hm,hs',hmD⟩ := (hread j D).mp hjD
      have e := inj n m D hnD hmD
      subst m
      exact hs.predecessor_eq Z.1 (ho.mem hi) hs'
    exact hno (di_transfer I Z hw hf ⟨J,hJinj⟩)
  obtain ⟨j,n,C,hj,hn,hsucc,hjC,hnC⟩ := stable
  have hc := (hY C).mp (hH.output_mem_of_pairMember hjC)
  have hcl := closed_of_fixed I (run j n C C hj hn hsucc hjC hnC) hc.1
  refine ⟨C,hc.2,hcl,start_sub j C hj hjC,?_⟩
  intro E he hSE
  have below : ∀ k, M.mem k ω → Below_d I H E k := by
    apply hw.induction
    · obtainₛ K,hK := ⟪k∈ω | Below_d(H,E,k)⟫ using I
      exact ⟨K,hK⟩
    · intro e he V heV
      have eq := hH.1.2 e V S heV (hzero e he)
      subst V
      exact hSE
    · intro k hk ih l hl
      obtain ⟨l',hl',hl'w⟩ := hw.1.2 k hk
      have eq := hl.eq Z.1 hl'
      have hlw := eq.symm ▸ hl'w
      obtain ⟨V,hV,hkV⟩ := hH.2.2 k hk
      intro W hlW
      exact close_step_below_closed I (run k l V W hk hlw hl hkV hlW) he (ih V hkV)
  exact below j hj C hjC

theorem closure_unique (Z : M.Models ZF) {ω A X h S C D : M.Domain}
    (hc : Closure_d I ω A X h S C) (hd : Closure_d I ω A X h S D) : C=D :=
  Z.1.eq_of_same_members C D (fun a => ⟨hc.2.2.2 D hd.2.1 hd.2.2.1 a,
    hd.2.2.2 C hc.2.1 hc.2.2.1 a⟩)


set_predicate PointClosure_d / pointclosure_m (ω A X h a C) in M using I :=
  ⟪∃ S, Single_d(S,a) ∧ Closure_d(ω,A,X,h,S,C)⟫

set_predicate PairSet_d / pairset_m (S a b) in M using hE :=
  ⟪∀ x, x∈S ↔ Formula.satisfies_extensionalEq_iff_eq(x,a) ∨ Formula.satisfies_extensionalEq_iff_eq(x,b)⟫

set_predicate PairClosure_d / pairclosure_m (ω A X h s a C) in M using I :=
  ⟪∃ S, PairSet_d(S,s,a) ∧ Closure_d(ω,A,X,h,S,C)⟫

theorem pointclosure_exists (Z : M.Models ZF) {ω A X Y h a : M.Domain}
    (hw : M.IsOmega ω) (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hf : FF_d I ω X A h) (hno : ¬ DI_d I ω A) (ha : M.mem a A) :
    ∃ C, PointClosure_d I ω A X h a C ∧ FinSub_d I ω A C := by
  obtainₛ S,hS := ⟪{a}⟫
  obtain ⟨C,hC⟩ := closure_exists I Z hw hX hY hf hno
    ⟨fun x hx => ((hS x).mp hx).symm ▸ ha,singleton_finite I Z hw hS⟩ ⟨a,(hS a).mpr rfl⟩
  exact ⟨C,⟨S,hS,hC⟩,hC.2.1.1,hC.1⟩

theorem pointclosure_unique (Z : M.Models ZF) {ω A X h a C D : M.Domain}
    (hc : PointClosure_d I ω A X h a C) (hd : PointClosure_d I ω A X h a D) :
    C=D := by
  obtain ⟨S,hS,hC⟩ := hc
  obtain ⟨T,hT,hD⟩ := hd
  have e := Z.1.eq_of_same_members S T (fun x => (hS x).trans (hT x).symm)
  subst T
  exact closure_unique I Z hC hD

theorem pairclosure_exists (Z : M.Models ZF) {ω A X Y h s a : M.Domain}
    (hw : M.IsOmega ω) (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hf : FF_d I ω X A h) (hno : ¬ DI_d I ω A) (hs : M.mem s A) (ha : M.mem a A) :
    ∃ C, PairClosure_d I ω A X h s a C ∧ FinSub_d I ω A C := by
  obtainₛ S,hS := ⟪{s,a}⟫
  obtainₛ T,hT := ⟪{s}⟫
  have hsfin := ZF.finite_insert_l I Z hw (singleton_finite I Z hw hT)
    (fun x => (hS x).trans (or_congr (hT x).symm Iff.rfl))
  obtain ⟨C,hC⟩ := closure_exists I Z hw hX hY hf hno
    ⟨fun x hx => ((hS x).mp hx).elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ ha),hsfin⟩
    ⟨s,(hS s).mpr (Or.inl rfl)⟩
  exact ⟨C,⟨S,hS,hC⟩,hC.2.1.1,hC.1⟩

theorem pairclosure_unique (Z : M.Models ZF) {ω A X h s a C D : M.Domain}
    (hc : PairClosure_d I ω A X h s a C) (hd : PairClosure_d I ω A X h s a D) :
    C=D := by
  obtain ⟨S,hS,hC⟩ := hc
  obtain ⟨T,hT,hD⟩ := hd
  have e := Z.1.eq_of_same_members S T (fun x => (hS x).trans (hT x).symm)
  subst T
  exact closure_unique I Z hC hD

theorem pointclosure_graph (Z : M.Models ZF) {ω A X Y h : M.Domain}
    (hw : M.IsOmega ω) (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hf : FF_d I ω X A h) (hno : ¬ DI_d I ω A) :
    ∃ c, M.IsSetFunctionFromTo I c A Y ∧ ∀ a C, M.PairMember I a C c →
      PointClosure_d I ω A X h a C := by
  obtainₛ c,hc,hread := ⟪a∈A ↦ C∈Y | PointClosure_d(ω,A,X,h,a,C)⟫ using I
  case total =>
    intro a ha
    obtain ⟨C,hC,_⟩ := pointclosure_exists I Z hw hX hY hf hno ha
    exact ⟨C,hC⟩
  case unique => exact fun _ _ _ _ => pointclosure_unique I Z
  case bound =>
    rintro a C _ ⟨S,hS,hC⟩
    exact (hY C).mpr ⟨hC.2.1.1,hC.1⟩
  exact ⟨c,hc,fun a C h => ((hread a C).mp h).2⟩

theorem pairclosure_graph (Z : M.Models ZF) {ω A X Y h s : M.Domain}
    (hw : M.IsOmega ω) (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hf : FF_d I ω X A h) (hno : ¬ DI_d I ω A) (hs : M.mem s A) :
    ∃ c, M.IsSetFunctionFromTo I c A Y ∧ ∀ a C, M.PairMember I a C c →
      PairClosure_d I ω A X h s a C := by
  obtainₛ c,hc,hread := ⟪a∈A ↦ C∈Y | PairClosure_d(ω,A,X,h,s,a,C)⟫ using I
  case total =>
    intro a ha
    obtain ⟨C,hC,_⟩ := pairclosure_exists I Z hw hX hY hf hno hs ha
    exact ⟨C,hC⟩
  case unique => exact fun _ _ _ _ => pairclosure_unique I Z
  case bound =>
    rintro a C _ ⟨S,hS,hC⟩
    exact (hY C).mpr ⟨hC.2.1.1,hC.1⟩
  exact ⟨c,hc,fun a C h => ((hread a C).mp h).2⟩

set_predicate Size_d / size_m (ω C n) in M using I :=
  ⟪n∈ω ∧ Formula.satisfies_cardinalLessOrEqual_iff(C,n) ∧
    ∀ m∈n, ¬ Formula.satisfies_cardinalLessOrEqual_iff(C,m)⟫

theorem size_exists_unique (Z : M.Models ZF) {ω C : M.Domain}
    (hw : M.IsOmega ω) (hc : Finite_d I ω C) :
    ∃ n, Size_d I ω C n ∧ ∀ m, Size_d I ω C m → m=n := by
  obtainₛ D,hD := ⟪n∈ω | Formula.satisfies_cardinalLessOrEqual_iff(C,n)⟫ using I
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  obtain ⟨n,hn,hmin⟩ := ho.least_eq_l Z.1 (fun n hn => ((hD n).mp hn).1)
    (hc.imp fun n hn => (hD n).mpr hn)
  obtain ⟨hnw,hCn⟩ := (hD n).mp hn
  have least m (hm : M.mem m n) : ¬ M.CardinalLessOrEqual I C m := by
    intro h
    have hmw := ho.transitive n hnw m hm
    rcases hmin m ((hD m).mpr ⟨hmw,h⟩) with e|hnm
    · subst m
      exact ho.wellOrder.linear.irrefl n hnw hm
    · exact ho.wellOrder.linear.irrefl n hnw (ho.wellOrder.linear.trans n hnw m hmw n hnw hnm hm)
  refine ⟨n,⟨hnw,hCn,least⟩,?_⟩
  rintro m ⟨hmw,hCm,hmmin⟩
  rcases ho.compare_eq_l Z.1 hmw hnw with e|hmn|hnm
  · exact e
  · exact False.elim (least m hmn hCm)
  · exact False.elim (hmmin n hnm hCn)

theorem size_graph (Z : M.Models ZF) {ω A Y c : M.Domain}
    (hw : M.IsOmega ω) (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hc : M.IsSetFunctionFromTo I c A Y) :
    ∃ p, M.IsSetFunctionFromTo I p A ω ∧
      ∀ a n C, M.PairMember I a n p → M.PairMember I a C c →
        Size_d I ω C n := by
  obtainₛ p,hp,hread := ⟪a∈A ↦ n∈ω | ∃ C, Formula.satisfies_orderedPairMem_iff(a,C,c) ∧ Size_d(ω,C,n)⟫ using I
  case total =>
    intro a ha
    obtain ⟨C,hC,haC⟩ := hc.2.2 a ha
    obtain ⟨n,hn,_⟩ := size_exists_unique I Z hw ((hY C).mp hC).2
    exact ⟨n,C,haC,hn⟩
  case unique =>
    rintro a _ n m ⟨C,haC,hn⟩ ⟨D,haD,hm⟩
    have e := hc.1.2 a C D haC haD
    subst D
    obtain ⟨l,_,huniq⟩ := size_exists_unique I Z hw ((hY C).mp (hc.output_mem_of_pairMember haC)).2
    exact (huniq n hn).trans (huniq m hm).symm
  case bound => exact fun _ _ _ ⟨C,_,hn⟩ => hn.1
  refine ⟨p,hp,?_⟩
  intro a n C han haC
  obtain ⟨_,D,haD,hn⟩ := (hread a n).mp han
  have e := hc.1.2 a D C haD haC
  exact e ▸ hn


theorem finite_ordinal_embeds (Z : M.Models ZF) {ω A : M.Domain}
    (hw : M.IsOmega ω) (hinf : ¬ Finite_d I ω A) :
    ∀ n, M.mem n ω → M.CardinalLessOrEqual I n A := by
  apply hw.induction
  · obtainₛ D,hD := ⟪n∈ω | Formula.satisfies_cardinalLessOrEqual_iff(n,A)⟫ using I
    exact ⟨D,hD⟩
  · intro n hn
    exact ZF.exists_inclusionInjection Z I (fun x hx => False.elim (hn x hx))
  · intro n hn ih s hs
    obtain ⟨f,hf⟩ := ih
    obtain ⟨R,hR⟩ := ZF.exists_range_of_setFunction Z I hf.1.1 hf.1.2.1
    have hrfin := finite_range I Z hw hn hf.1 hR
    have hex : ∃ a, M.mem a A ∧ ¬ M.mem a R := by
      apply Classical.byContradiction
      intro no
      exact hinf (ZF.finite_subset_l I Z hrfin (Y:=A) (fun x hx => Classical.byContradiction (fun h => no ⟨x,hx,h⟩)))
    obtain ⟨a,ha,har⟩ := hex
    obtainₛ g,hg,hread := ⟪i∈s ↦ x∈A | Formula.satisfies_orderedPairMem_iff(i,x,f) ∨ (i=n ∧ x=a)⟫ using I
    case total =>
      intro i hi
      rcases (hs i).mp hi with hin|eq
      · obtain ⟨x,hx,hix⟩ := hf.1.2.2 i hin
        exact ⟨x,Or.inl hix⟩
      · exact ⟨a,Or.inr ⟨Z.1.eq_of_same_members i n eq,rfl⟩⟩
    case unique =>
      intro i _ x y hx hy
      rcases hx with hx|⟨ein,exa⟩ <;> rcases hy with hy|⟨ein',eya⟩
      · exact hf.1.1.2 i x y hx hy
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) n (ein' ▸ hf.1.input_mem_of_pairMember hx))
      · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) n (ein ▸ hf.1.input_mem_of_pairMember hy))
      · exact exa.trans eya.symm
    case bound =>
      intro i x _ hx
      exact hx.elim hf.1.output_mem_of_pairMember (fun h => h.2.symm ▸ ha)
    refine ⟨g,hg,?_⟩
    intro i j x hix hjx
    obtain ⟨hi,hix⟩ := (hread i x).mp hix
    obtain ⟨hj,hjx⟩ := (hread j x).mp hjx
    rcases hix with hix|⟨ein,exa⟩ <;> rcases hjx with hjx|⟨ejn,exa'⟩
    · exact hf.2 i j x hix hjx
    · exact False.elim (har ((hR a).mpr ⟨i,exa' ▸ hix⟩))
    · exact False.elim (har ((hR a).mpr ⟨j,exa ▸ hjx⟩))
    · exact ein.trans ejn.symm

theorem infinite_pair (Z : M.Models ZF) {ω A : M.Domain}
    (hw : M.IsOmega ω) (hinf : ¬ Finite_d I ω A) :
    ∃ a b S, M.mem a A ∧ M.mem b A ∧ Two_d S a b ∧ NTSub_d I ω A S := by
  have hex : ∃ a, M.mem a A := by
    apply Classical.byContradiction
    intro no
    exact hinf (ZF.finite_empty_l I Z hw (fun a ha => no ⟨a,ha⟩))
  obtain ⟨a,ha⟩ := hex
  have hex' : ∃ b, M.mem b A ∧ a≠b := by
    apply Classical.byContradiction
    intro no
    obtainₛ S,hS := ⟪{a}⟫
    have hsub : M.MemberSubset A S := by
      intro b hb
      exact (hS b).mpr (Classical.byContradiction (fun h => no ⟨b,hb,fun e => h e.symm⟩))
    exact hinf (ZF.finite_subset_l I Z (singleton_finite I Z hw hS) hsub)
  obtain ⟨b,hb,hne⟩ := hex'
  obtainₛ S,hS := ⟪{a,b}⟫
  have ht : Two_d S a b := ⟨hne,hS⟩
  exact ⟨a,b,S,ha,hb,ht,⟨⟨fun x hx => ((hS x).mp hx).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb),
    two_finite I Z hw ht⟩,a,(hS a).mpr (Or.inl rfl),b,(hS b).mpr (Or.inr rfl),hne⟩⟩

theorem size_unbounded (Z : M.Models ZF) {ω A X Y h c p : M.Domain}
    (hw : M.IsOmega ω) (hinf : ¬ Finite_d I ω A)
    (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hf : FF_d I ω X A h) (hc : M.IsSetFunctionFromTo I c A Y)
    (hclosure : ∀ a C, M.PairMember I a C c → PointClosure_d I ω A X h a C)
    (hp : M.IsSetFunctionFromTo I p A ω)
    (hsize : ∀ a n C, M.PairMember I a n p → M.PairMember I a C c → Size_d I ω C n) :
    ∀ n, M.mem n ω → ∃ a m, M.mem a A ∧ M.PairMember I a m p ∧ M.mem n m := by
  intro n hn
  obtain ⟨s,hs,hsw⟩ := hw.1.2 n hn
  obtain ⟨F,hF⟩ := finite_ordinal_embeds I Z hw hinf s hsw
  obtain ⟨D,hD⟩ := ZF.exists_range_of_setFunction Z I hF.1.1 hF.1.2.1
  have hDfin := finite_range I Z hw hsw hF.1 hD
  have hDA : M.MemberSubset D A := by
    intro a ha
    obtain ⟨i,hia⟩ := (hD a).mp ha
    exact hF.1.output_mem_of_pairMember hia
  obtain ⟨b,d,V,hb,hd,hpair,hV⟩ := infinite_pair I Z hw hinf
  obtainₛ U,hU := ⟪D ∪ V⟫
  have hUD : M.MemberSubset D U := fun a ha => (hU a).mpr (Or.inl ha)
  have hUgood : NTSub_d I ω A U := by
    refine ⟨⟨fun a ha => ((hU a).mp ha).elim (hDA a) (hV.1.1 a),
      ZF.finite_union_l I Z hw hDfin hV.1.2 hU⟩,?_⟩
    obtain ⟨x,hx,y,hy,hne⟩ := hV.2
    exact ⟨x,(hU x).mpr (Or.inr hx),y,(hU y).mpr (Or.inr hy),hne⟩
  obtain ⟨a,ha,hUa⟩ := hf.1.2.2 U ((hX U).mpr hUgood)
  obtain ⟨C,hC,haC⟩ := hc.2.2 a ha
  obtain ⟨m,hm,ham⟩ := hp.2.2 a ha
  obtain ⟨S,hS,hcl⟩ := hclosure a C haC
  have haC' := hcl.2.2.1 a ((hS a).mpr rfl)
  have hUC : M.MemberSubset U C := (hcl.2.1.2 U ((hX U).mpr hUgood) a hUa).mpr haC'
  have hDsub : M.MemberSubset D C := fun x hx => hUC x (hUD x hx)
  have fs : M.IsSetInjectionFromTo I F s D := ⟨⟨hF.1.1,hF.1.2.1,fun i hi => by
    obtain ⟨x,_,hix⟩ := hF.1.2.2 i hi
    exact ⟨x,(hD x).mpr ⟨i,hix⟩,hix⟩⟩,hF.2⟩
  obtain ⟨G,hG⟩ := ZF.exists_inclusionInjection Z I hDsub
  obtain ⟨j,hj⟩ := ZF.exists_compositionInjection Z I fs hG
  obtain ⟨k,hk⟩ := (hsize a m C ham haC).2.1
  obtain ⟨l,hl⟩ := ZF.exists_compositionInjection Z I hj hk
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  have hnm : M.mem n m := by
    rcases ho.compare_eq_l Z.1 hn hm with e|hnm|hmn
    · subst m
      exact False.elim (ZF.finite_ordinal_not_le_l I Z hw s hsw n hs.predecessor_mem ⟨l,hl⟩)
    · exact hnm
    · obtain ⟨q,hq⟩ := ZF.exists_inclusionInjection Z I ((ho.mem hn).transitive m hmn)
      exact False.elim (ZF.finite_ordinal_not_le_l I Z hw s hsw n hs.predecessor_mem
        (ZF.exists_compositionInjection Z I hl hq))
  exact ⟨a,m,ha,ham,hnm⟩

set_predicate NatBound_d / natbound_m (ω D) in M :=
  ⟪D⊆ω → ∃ n∈ω, D⊆n⟫

theorem finite_nat_bound (Z : M.Models ZF) {ω D : M.Domain}
    (hw : M.IsOmega ω) (hD : Finite_d I ω D) (hsub : M.MemberSubset D ω) :
    ∃ n, M.mem n ω ∧ M.MemberSubset D n := by
  let φ : UnarySchema 1 := { code := closedₛ natbound_m (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  have sat C : φ.denote ρ C ↔ NatBound_d ω C := readₛ natbound_sat_l ..
  apply (sat D).mp (ZF.finite_ind_l I Z hw φ ρ ?_ ?_ D hD) hsub
  · intro e he
    apply (sat e).mpr
    intro _
    obtain ⟨z,hz,hzw⟩ := hw.1.1
    exact ⟨z,hzw,fun x hx => False.elim (he x hx)⟩
  · intro C a E _ ih hE
    apply (sat E).mpr
    intro hEw
    obtain ⟨n,hn,hCn⟩ := (sat C).mp ih (fun x hx => hEw x ((hE x).mpr (Or.inl hx)))
    have ha := hEw a ((hE a).mpr (Or.inr rfl))
    have ho := hw.isOrdinal (ZF.modelsKP Z)
    rcases ho.compare_eq_l Z.1 ha hn with e|han|hna
    · subst a
      obtain ⟨s,hs,hsw⟩ := hw.1.2 n hn
      exact ⟨s,hsw,fun x hx => ((hE x).mp hx).elim (fun h => (hs x).mpr (Or.inl (hCn x h))) (fun e => e.symm ▸ hs.predecessor_mem)⟩
    · exact ⟨n,hn,fun x hx => ((hE x).mp hx).elim (hCn x) (fun e => e.symm ▸ han)⟩
    · obtain ⟨s,hs,hsw⟩ := hw.1.2 a ha
      exact ⟨s,hsw,fun x hx => ((hE x).mp hx).elim
        (fun h => (hs x).mpr (Or.inl ((ho.mem ha).transitive n hna x (hCn x h))))
        (fun e => e.symm ▸ hs.predecessor_mem)⟩

theorem finite_map_bound (Z : M.Models ZF) {ω A p U : M.Domain}
    (hw : M.IsOmega ω) (hp : M.IsSetFunctionFromTo I p A ω)
    (hU : FinSub_d I ω A U) :
    ∃ n, M.mem n ω ∧ ∀ a m, M.mem a U → M.PairMember I a m p → M.mem m n := by
  obtain ⟨F,hF⟩ := ZF.exists_restriction Z I p U
  have ff := hF.isSetFunctionFromTo hp hU.1
  obtain ⟨D,hD⟩ := ZF.exists_range_of_setFunction Z I ff.1 ff.2.1
  have fD : M.IsSetFunctionFromTo I F U D := ⟨ff.1,ff.2.1,fun a ha => by
    obtain ⟨m,_,ham⟩ := ff.2.2 a ha
    exact ⟨m,(hD m).mpr ⟨a,ham⟩,ham⟩⟩
  have dfin := ZF.finite_image_l I Z hw hU.2 fD (fun m hm => by
    obtain ⟨a,ham⟩ := (hD m).mp hm
    exact ⟨a,ff.input_mem_of_pairMember ham,ham⟩)
  obtain ⟨n,hn,hsub⟩ := finite_nat_bound I Z hw dfin (fun m hm => by
    obtain ⟨a,ham⟩ := (hD m).mp hm
    exact ff.output_mem_of_pairMember ham)
  exact ⟨n,hn,fun a m ha ham => hsub m ((hD m).mpr ⟨a,(hF.2 a m).mpr ⟨ha,ham⟩⟩)⟩


set_predicate FiberClass_d / fiberclass_m (A c U) in M using I :=
  ⟪∃ C, (∃ a∈A, Formula.satisfies_orderedPairMem_iff(a,C,c)) ∧
    ∀ a, a∈U ↔ a∈A ∧ Formula.satisfies_orderedPairMem_iff(a,C,c)⟫

/-- The classes defined by equality of finite pair closures are an actual
finitary partition. -/
theorem closure_partition (Z : M.Models ZF) {ω A X Y h s c : M.Domain}
    (hc : M.IsSetFunctionFromTo I c A Y)
    (hread : ∀ a C, M.PairMember I a C c → PairClosure_d I ω A X h s a C) :
    ∃ P, (∀ U, M.mem U P ↔ FiberClass_d I A c U) ∧ FPart_d I ω A P := by
  obtainₛ D,hD := ⟪𝒫(A)⟫
  obtainₛ P,hP := ⟪U∈D | FiberClass_d(A,c,U)⟫ using I
  have hp U : M.mem U P ↔ FiberClass_d I A c U :=
    (hP U).trans ⟨And.right,fun h => ⟨(hD U).mpr (fun a ha => by
      obtain ⟨C,_,hC⟩ := h
      exact ((hC a).mp ha).1),h⟩⟩
  refine ⟨P,hp,?_,?_,?_⟩
  · intro U hU
    obtain ⟨C,⟨a,ha,haC⟩,hC⟩ := (hp U).mp hU
    obtain ⟨S,hS,hcl⟩ := hread a C haC
    have sub : M.MemberSubset U C := by
      intro b hb
      obtain ⟨_,hbC⟩ := (hC b).mp hb
      obtain ⟨T,hT,hcl'⟩ := hread b C hbC
      exact hcl'.2.2.1 b ((hT b).mpr (Or.inr rfl))
    exact ⟨fun x hx => ((hC x).mp hx).1,⟨a,(hC a).mpr ⟨ha,haC⟩,rfl⟩,
      ZF.finite_subset_l I Z hcl.1 sub⟩
  · intro a ha
    obtain ⟨C,hC,haC⟩ := hc.2.2 a ha
    obtainₛ U,hU := ⟪b∈A | Formula.satisfies_orderedPairMem_iff(b,C,c)⟫ using I
    exact ⟨U,(hp U).mpr ⟨C,⟨a,ha,haC⟩,hU⟩,(hU a).mpr ⟨ha,haC⟩⟩
  · intro U hU V hV a haU haV
    obtain ⟨C,_,hC⟩ := (hp U).mp hU
    obtain ⟨D,_,hD⟩ := (hp V).mp hV
    have e := hc.1.2 a C D ((hC a).mp haU).2 ((hD a).mp haV).2
    subst D
    exact Z.1.eq_of_same_members U V (fun x => (hC x).trans (hD x).symm)

set_predicate LargeBlock_d / largeblock_m (p P n U) in M using I :=
  ⟪U∈P ∧ NT_d(U) ∧ ∃ a∈U, ∃ m, Formula.satisfies_orderedPairMem_iff(a,m,p) ∧ m∉n⟫
set_predicate TailPart_d / tailpart_m (A p P n Q) in M using I :=
  ⟪∃ D, (∀ U, U∈D ↔ LargeBlock_d(p,P,n,U)) ∧ Complete_d(A,D,Q)⟫

theorem tailpart_exists (Z : M.Models ZF) {ω A p P n : M.Domain}
    (hw : M.IsOmega ω) (hP : FPart_d I ω A P) :
    ∃ Q, TailPart_d I A p P n Q ∧ FPart_d I ω A Q := by
  obtainₛ D,hD := ⟪U∈P | LargeBlock_d(p,P,n,U)⟫ using I
  have hd U : M.mem U D ↔ LargeBlock_d I p P n U :=
    (hD U).trans ⟨And.right,fun h => ⟨h.1,h⟩⟩
  obtain ⟨Q,hQ,hpart⟩ := complete_exists I Z hw (fun U hu => by
    obtain ⟨hUP,hn,_⟩ := (hd U).mp hu
    exact ⟨(hP.1 U hUP).1,hn,(hP.1 U hUP).2.2⟩)
    (fun U hu V hv a haU haV => hP.2.2 U ((hd U).mp hu).1 V ((hd V).mp hv).1 a haU haV)
  exact ⟨Q,⟨D,hd,hQ⟩,hpart⟩

theorem tailpart_unique (Z : M.Models ZF) {A p P n U V : M.Domain}
    (hu : TailPart_d I A p P n U) (hv : TailPart_d I A p P n V) : U=V := by
  obtain ⟨D,hD,hU⟩ := hu
  obtain ⟨E,hE,hV⟩ := hv
  have e := Z.1.eq_of_same_members D E (fun x => (hD x).trans (hE x).symm)
  subst E
  exact Z.1.eq_of_same_members U V (fun x => (hU x).trans (hV x).symm)

theorem tailpart_nt {A p P n Q U : M.Domain} (hQ : TailPart_d I A p P n Q)
    (hnt : NT_d U) : M.mem U Q ↔ LargeBlock_d I p P n U := by
  obtain ⟨D,hD,hQ⟩ := hQ
  exact (completed_nt hQ hnt).trans (hD U)

/-- In the presence of f, every internal finitary partition has its
nonsingleton blocks bounded under every actual function p:A→omega.
This directly supplies the fragment of Shen's earlier theorem needed here. -/
theorem nonsingletons_bounded (Z : M.Models ZF) {ω A B f p P : M.Domain}
    (hw : M.IsOmega ω) (hf : FF_d I ω B A f)
    (hB : ∀ Q, M.mem Q B ↔ FPart_d I ω A Q) (hno : ¬ DI_d I ω A)
    (hp : M.IsSetFunctionFromTo I p A ω) (hP : FPart_d I ω A P) :
    ∃ n, M.mem n ω ∧ ∀ U, M.mem U P → NT_d U →
      ∀ a m, M.mem a U → M.PairMember I a m p → M.mem m n := by
  apply Classical.byContradiction
  intro no
  have hex n (hn : M.mem n ω) : ∃ U, LargeBlock_d I p P n U := by
    apply Classical.byContradiction
    intro noU
    exact no ⟨n,hn,fun U hU hnt a m ha ham => Classical.byContradiction
      (fun h => noU ⟨U,hU,hnt,a,ha,m,ham,h⟩)⟩
  obtainₛ F,hF,hread := ⟪n∈ω ↦ Q∈B | TailPart_d(A,p,P,n,Q)⟫ using I
  case total =>
    intro n _
    obtain ⟨Q,hQ,_⟩ := tailpart_exists I Z hw hP (n:=n)
    exact ⟨Q,hQ⟩
  case unique => exact fun _ _ _ _ => tailpart_unique I Z
  case bound =>
    intro n Q _ hQ
    obtain ⟨U,hU,hUpart⟩ := tailpart_exists I Z hw hP (n:=n)
    exact (tailpart_unique I Z hQ hU).symm ▸ (hB U).mpr hUpart
  have hff : FF_d I ω ω B F := by
    refine ⟨hF,?_⟩
    intro Q hQ C hC
    classical
    by_cases hne : ∃ n, M.mem n C
    · obtain ⟨n,hn⟩ := hne
      obtain ⟨hnw,hnQ⟩ := (hC n).mp hn
      obtain ⟨U,hU⟩ := hex n hnw
      have hnpart := ((hread n Q).mp hnQ).2
      have hnt := hU.2.1
      have hUQ := (tailpart_nt I hnpart hnt).mpr hU
      have hUfin : FinSub_d I ω A U := ⟨(hP.1 U hU.1).1,(hP.1 U hU.1).2.2⟩
      obtain ⟨N,hN,hbound⟩ := finite_map_bound I Z hw hp hUfin
      have hsub : M.MemberSubset C N := by
        intro j hj
        obtain ⟨hjw,hjQ⟩ := (hC j).mp hj
        obtain ⟨_,_,a,ha,m,ham,hnm⟩ := (tailpart_nt I ((hread j Q).mp hjQ).2 hnt).mp hUQ
        have hmN := hbound a m ha ham
        rcases (hw.isOrdinal (ZF.modelsKP Z)).compare_eq_l Z.1 hjw hN with e|hjN|hNj
        · exact False.elim (hnm (e.symm ▸ hmN))
        · exact hjN
        · exact False.elim (hnm (((hw.isOrdinal (ZF.modelsKP Z)).mem hjw).transitive N hNj m hmN))
      exact ZF.finite_subset_l I Z ⟨N,hN,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ hsub
    · exact ZF.finite_empty_l I Z hw (fun n hn => hne ⟨n,hn⟩)
  obtain ⟨S,_,hS,_⟩ := greedy_row_exists_unique I Z hw hff
  exact hno (di_transfer I Z hw hf ⟨S,hS⟩)


set_predicate Eventually_d / eventually_m (A p c s n) in M using I :=
  ⟪∀ a∈A, ∀ m, Formula.satisfies_orderedPairMem_iff(a,m,p) → m∉n →
    ∀ C, Formula.satisfies_orderedPairMem_iff(a,C,c) → s∈C⟫

/-- For each fixed s, all sufficiently high size labels a have s in the
least finite closure of {a}. This is the actual structural step of the
unrestricted finite-to-one obstruction. -/
theorem eventually_in_point_closure (Z : M.Models ZF) {ω A B X Y f h p c s : M.Domain}
    (hw : M.IsOmega ω) (hB : ∀ Q, M.mem Q B ↔ FPart_d I ω A Q)
    (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hf : FF_d I ω B A f) (hh : FF_d I ω X A h) (hno : ¬ DI_d I ω A)
    (hp : M.IsSetFunctionFromTo I p A ω)
    (hclosure : ∀ a C, M.PairMember I a C c → PointClosure_d I ω A X h a C)
    (hs : M.mem s A) :
    ∃ n, M.mem n ω ∧ Eventually_d I A p c s n := by
  obtain ⟨g,hg,hread⟩ := pairclosure_graph I Z hw hX hY hh hno hs
  obtain ⟨P,hP,hpart⟩ := closure_partition I Z hg hread
  obtain ⟨n,hn,hbound⟩ := nonsingletons_bounded I Z hw hf hB hno hp hpart
  obtain ⟨k,hk,hsk⟩ := hp.2.2 s hs
  have ho := hw.isOrdinal (ZF.modelsKP Z)
  have hex : ∃ N, M.mem N ω ∧ M.mem k N ∧ M.MemberSubset n N := by
    rcases ho.compare_eq_l Z.1 hk hn with e|hkn|hnk
    · subst k
      obtain ⟨N,hN,hNw⟩ := hw.1.2 n hn
      exact ⟨N,hNw,hN.predecessor_mem,fun x hx => (hN x).mpr (Or.inl hx)⟩
    · exact ⟨n,hn,hkn,fun x hx => hx⟩
    · obtain ⟨N,hN,hNw⟩ := hw.1.2 k hk
      exact ⟨N,hNw,hN.predecessor_mem,fun x hx => (hN x).mpr (Or.inl ((ho.mem hk).transitive n hnk x hx))⟩
  obtain ⟨N,hN,hkN,hnN⟩ := hex
  refine ⟨N,hN,?_⟩
  intro a ha m ham hlarge L haL
  have hne : s≠a := by
    intro e
    subst a
    exact hlarge ((hp.1.2 s k m hsk ham) ▸ hkN)
  obtainₛ U,hU := ⟪{s,a}⟫
  have ht : Two_d U s a := ⟨hne,hU⟩
  have hgood : NTSub_d I ω A U := ⟨⟨fun x hx => ((hU x).mp hx).elim (fun e => e.symm ▸ hs) (fun e => e.symm ▸ ha),
    two_finite I Z hw ht⟩,s,(hU s).mpr (Or.inl rfl),a,(hU a).mpr (Or.inr rfl),hne⟩
  have hUX := (hX U).mpr hgood
  obtain ⟨b,hb,hUb⟩ := hh.1.2.2 U hUX
  obtain ⟨C,hC,haC⟩ := hg.2.2 a ha
  obtain ⟨D,hD,hbD⟩ := hg.2.2 b hb
  obtain ⟨S,hS,hcl⟩ := hread a C haC
  obtain ⟨T,hT,hcl'⟩ := hread b D hbD
  have e := Z.1.eq_of_same_members S U (fun x => (hS x).trans (hU x).symm)
  subst S
  have hbC := (hcl.2.1.2 U hUX b hUb).mp hcl.2.2.1
  have hsC := hcl.2.2.1 s ((hU s).mpr (Or.inl rfl))
  have hTC : M.MemberSubset T C := fun x hx => ((hT x).mp hx).elim (fun e => e.symm ▸ hsC) (fun e => e.symm ▸ hbC)
  have hDC := hcl'.2.2.2 C hcl.2.1 hTC
  have hbD' := hcl'.2.2.1 b ((hT b).mpr (Or.inr rfl))
  have hUD := (hcl'.2.1.2 U hUX b hUb).mpr hbD'
  have hCD := hcl.2.2.2 D hcl'.2.1 hUD
  have eqC := Z.1.eq_of_same_members C D (fun x => ⟨hCD x,hDC x⟩)
  subst D
  obtain ⟨V,hVP,haV⟩ := hpart.2.1 a ha
  obtain ⟨E,_,hE⟩ := (hP V).mp hVP
  have e := hg.1.2 a E C ((hE a).mp haV).2 haC
  subst E
  have hbV := (hE b).mpr ⟨hb,hbD⟩
  have eq : b=a := by
    apply Classical.byContradiction
    intro ne
    exact hlarge (hnN m (hbound V hVP ⟨b,hbV,a,haV,ne⟩ a m haV ham))
  subst b
  obtain ⟨S,hS,hclL⟩ := hclosure a L haL
  have haL' := hclL.2.2.1 a ((hS a).mpr rfl)
  exact ((hclL.2.1.2 U hUX a hUb).mpr haL') s ((hU s).mpr (Or.inl rfl))

set_predicate FinalSet_d / finalset_m (A p c V n E) in M using I :=
  ⟪∀ s, s∈E ↔ s∈V ∨ (s∈A ∧ Eventually_d(A,p,c,s,n))⟫

theorem finalset_exists (Z : M.Models ZF) {ω A Y p c V n : M.Domain}
    (hw : M.IsOmega ω) (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hc : M.IsSetFunctionFromTo I c A Y)
    (hV : NTSub_d I ω A V)
    (hub : ∀ n, M.mem n ω → ∃ a m, M.mem a A ∧ M.PairMember I a m p ∧ M.mem n m)
    (hn : M.mem n ω) :
    ∃ E, FinalSet_d I A p c V n E ∧ NTSub_d I ω A E := by
  obtainₛ D,hD := ⟪s∈A | Eventually_d(A,p,c,s,n)⟫ using I
  obtainₛ E,hE := ⟪V ∪ D⟫
  have hEread : FinalSet_d I A p c V n E := fun s => (hE s).trans (or_congr Iff.rfl (hD s))
  obtain ⟨a,m,ha,ham,hnm⟩ := hub n hn
  obtain ⟨C,hC,haC⟩ := hc.2.2 a ha
  have hsub : M.MemberSubset D C := fun s hs => ((hD s).mp hs).2 a ha m ham
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) n
      ((hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.trans n hn m
        ((hw.isOrdinal (ZF.modelsKP Z)).transitive n hn m h) n hn hnm h)) C haC
  have hDfin := ZF.finite_subset_l I Z ((hY C).mp hC).2 hsub
  have hEfin := ZF.finite_union_l I Z hw hV.1.2 hDfin hE
  obtain ⟨x,hx,y,hy,hne⟩ := hV.2
  exact ⟨E,hEread,⟨⟨fun s hs => ((hE s).mp hs).elim (hV.1.1 s) (fun h => ((hD s).mp h).1),hEfin⟩,
    x,(hE x).mpr (Or.inl hx),y,(hE y).mpr (Or.inl hy),hne⟩⟩

theorem finalset_unique (Z : M.Models ZF) {A p c V n E D : M.Domain}
    (he : FinalSet_d I A p c V n E) (hd : FinalSet_d I A p c V n D) : E=D :=
  Z.1.eq_of_same_members E D (fun x => (he x).trans (hd x).symm)

theorem eventually_mono {A p c s n N : M.Domain}
    (h : Eventually_d I A p c s n) (hsub : M.MemberSubset n N) :
    Eventually_d I A p c s N := by
  intro a ha m ham hm C haC
  exact h a ha m ham (fun h => hm (hsub m h)) C haC

theorem final_contradiction (Z : M.Models ZF) {ω A X Y h p c : M.Domain}
    (hw : M.IsOmega ω) (hinf : ¬ Finite_d I ω A) (hno : ¬ DI_d I ω A)
    (hX : ∀ U, M.mem U X ↔ NTSub_d I ω A U)
    (hY : ∀ U, M.mem U Y ↔ FinSub_d I ω A U)
    (hh : FF_d I ω X A h) (hc : M.IsSetFunctionFromTo I c A Y)
    (hub : ∀ n, M.mem n ω → ∃ a m, M.mem a A ∧ M.PairMember I a m p ∧ M.mem n m)
    (hev : ∀ s, M.mem s A → ∃ n, M.mem n ω ∧ Eventually_d I A p c s n) : False := by
  obtain ⟨a,b,V,ha,hb,hpair,hV⟩ := infinite_pair I Z hw hinf
  obtainₛ F,hF,hread := ⟪n∈ω ↦ E∈X | FinalSet_d(A,p,c,V,n,E)⟫ using I
  case total =>
    intro n hn
    obtain ⟨E,hE,_⟩ := finalset_exists I Z hw hY hc hV hub hn
    exact ⟨E,hE⟩
  case unique => exact fun _ _ _ _ => finalset_unique I Z
  case bound =>
    intro n E hn he
    obtain ⟨D,hd,hD⟩ := finalset_exists I Z hw hY hc hV hub hn
    exact (finalset_unique I Z he hd).symm ▸ (hX D).mpr hD
  have hff : FF_d I ω ω X F := by
    refine ⟨hF,?_⟩
    intro E hE C hC
    have hEfin := ((hX E).mp hE).1.2
    have hex : ∃ s, M.mem s A ∧ ¬ M.mem s E := by
      apply Classical.byContradiction
      intro no
      exact hinf (ZF.finite_subset_l I Z hEfin (Y:=A) (fun s hs => Classical.byContradiction (fun h => no ⟨s,hs,h⟩)))
    obtain ⟨s,hs,hnot⟩ := hex
    obtain ⟨n,hn,hns⟩ := hev s hs
    have sub : M.MemberSubset C n := by
      intro j hj
      obtain ⟨hjw,hjE⟩ := (hC j).mp hj
      have hr := ((hread j E).mp hjE).2
      have ho := hw.isOrdinal (ZF.modelsKP Z)
      rcases ho.compare_eq_l Z.1 hjw hn with e|hjn|hnj
      · subst j
        exact False.elim (hnot ((hr s).mpr (Or.inr ⟨hs,hns⟩)))
      · exact hjn
      · exact False.elim (hnot ((hr s).mpr (Or.inr ⟨hs,eventually_mono I hns ((ho.mem hjw).transitive n hnj)⟩)))
    exact ZF.finite_subset_l I Z ⟨n,hn,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ sub
  obtain ⟨J,_,hJ,_⟩ := greedy_row_exists_unique I Z hw hff
  exact hno (di_transfer I Z hw hh ⟨J,hJ⟩)

/-- Shen, Question 5.1(1), also Hu–Shen, Question 5.1.
Every model of ZF satisfies the negative answer for every infinite set.
B is the actual set of all finitary partitions of A. No internal choice
axiom, external standardness or uniform fibre-size bound is used. -/
theorem Shen_Q5_1 (Z : M.Models ZF) {ω A B : M.Domain}
    (hw : M.IsOmega ω) (hinf : ¬ Finite_d I ω A)
    (hB : ∀ U, M.mem U B ↔ FPart_d I ω A U) :
    ¬ ∃ f, FF_d I ω B A f := by
  rintro ⟨f,hf⟩
  have hno := not_DI_of_partition_ff I Z hw hB hf
  obtain ⟨X,hX⟩ := nt_subset_space I Z ω A
  obtain ⟨Y,hY⟩ := finite_subset_space I Z ω A
  obtain ⟨h,hh⟩ := nt_sub_ff I Z hw hB hX hf
  obtain ⟨c,hc,hclosure⟩ := pointclosure_graph I Z hw hX hY hh hno
  obtain ⟨p,hp,hsize⟩ := size_graph I Z hw hY hc
  have hub := size_unbounded I Z hw hinf hX hh hc hclosure hp hsize
  exact final_contradiction I Z hw hinf hno hX hY hh hc hub
    (fun s hs => eventually_in_point_closure I Z hw hB hX hY hf hh hno hp hclosure hs)

theorem Shen_Q5_1_actual (Z : M.Models ZF) :
    ¬ ∃ ω A B f, M.IsOmega ω ∧ ¬ Finite_d I ω A ∧
      (∀ U, M.mem U B ↔ FPart_d I ω A U) ∧ FF_d I ω B A f := by
  rintro ⟨ω,A,B,f,hw,hinf,hB,hf⟩
  exact Shen_Q5_1 I Z hw hinf hB ⟨f,hf⟩

#print axioms not_DI_of_partition_ff
#print axioms closure_exists
#print axioms size_unbounded
#print axioms nonsingletons_bounded
#print axioms eventually_in_point_closure
#print axioms final_contradiction
#print axioms Shen_Q5_1
#print axioms Shen_Q5_1_actual

end Shen
