import PairChoiceProduct
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

namespace BanerjeeQ62
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate Colouring_d / colouring_m (A R K f) in M using Z.1,I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f,A,K) ∧
    ∀ x y c d, Formula.satisfies_orderedPairMem_iff(x,y,R) →
      Formula.satisfies_orderedPairMem_iff(x,c,f) →
      Formula.satisfies_orderedPairMem_iff(y,d,f) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(c,d)⟫

set_predicate Colourable_d / colourable_m (A R K) in M using Z,I :=
  ⟪∃ f, colouring_sat_l(A,R,K,f)⟫

set_predicate Chromatic_d / chromatic_m (A R K) in M using Z,I :=
  ⟪colourable_sat_l(A,R,K) ∧ ∀ j∈K, ¬ colourable_sat_l(A,R,j)⟫

set_predicate NotFinitelyColourable_d / notfinitelycolourable_m (ω A R) in M using Z,I :=
  ⟪∀ j∈ω, ¬ colourable_sat_l(A,R,j)⟫

theorem colourable_of_subset {A R J K : M.Domain}
    (hJ : M.MemberSubset J K) (h : Colourable_d Z A R J) : Colourable_d Z A R K := by
  obtain ⟨f,hf,hsep⟩ := h
  exact ⟨f,⟨hf.1,hf.2.1,fun x hx => by
    obtain ⟨c,hc,hxc⟩ := hf.2.2 x hx
    exact ⟨c,hJ c hc,hxc⟩⟩,hsep⟩

set_predicate BinaryValue_d / binaryvalue_m (C zero one x c) in M using Z.1 :=
  ⟪(x∈C ∧ Formula.satisfies_extensionalEq_iff_eq(c,zero)) ∨
    (x∉C ∧ Formula.satisfies_extensionalEq_iff_eq(c,one))⟫

theorem two_members {zero one two : M.Domain} (h0 : ∀ x, ¬ M.mem x zero)
    (h1 : M.SuccessorOf one zero) (h2 : M.SuccessorOf two one) :
    ∀ c, M.mem c two ↔ c=zero ∨ c=one := by
  intro c
  constructor
  · intro hc
    rcases (h2 c).mp hc with hc|eq
    · rcases (h1 c).mp hc with h|eq
      · exact False.elim (h0 c h)
      · exact Or.inl (Z.1.eq_of_same_members c zero eq)
    · exact Or.inr (Z.1.eq_of_same_members c one eq)
  · rintro (eq|eq)
    · subst c
      exact (h2 zero).mpr (Or.inl h1.predecessor_mem)
    · subst c
      exact h2.predecessor_mem

omit Z in
theorem zero_ne_one {zero one : M.Domain} (h0 : ∀ x, ¬ M.mem x zero)
    (h1 : M.SuccessorOf one zero) : zero≠one := by
  intro e
  exact h0 zero (e.symm ▸ h1.predecessor_mem)

theorem bipartite_iff_twoColourable {A R zero one two : M.Domain}
    (hR : Graph_d Z A R) (h0 : ∀ x, ¬ M.mem x zero)
    (h1 : M.SuccessorOf one zero) (h2 : M.SuccessorOf two one) :
    Bipartite_d Z A R ↔ Colourable_d Z A R two := by
  have hmem := two_members Z h0 h1 h2
  have hne := zero_ne_one h0 h1
  constructor
  · rintro ⟨C,hC,hcross⟩
    obtainₛ f,hf,fr := ⟪x∈A ↦ c∈two | BinaryValue_d(C,zero,one,x,c)⟫ using I
    case total =>
      intro x _
      classical
      by_cases h : M.mem x C
      · exact ⟨zero,Or.inl ⟨h,rfl⟩⟩
      · exact ⟨one,Or.inr ⟨h,rfl⟩⟩
    case unique =>
      intro x _ c d hc hd
      rcases hc with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases hd with ⟨h',rfl⟩|⟨h',rfl⟩
      · rfl
      · exact False.elim (h' h)
      · exact False.elim (h h')
      · rfl
    case bound =>
      rintro x c _ (⟨_,eq⟩|⟨_,eq⟩)
      · subst c
        exact (hmem zero).mpr (Or.inl rfl)
      · subst c
        exact (hmem one).mpr (Or.inr rfl)
    refine ⟨f,hf,?_⟩
    intro x y c d hxy hxc hyd
    rcases ((fr x c).mp hxc).2 with ⟨hx,rfl⟩|⟨hx,rfl⟩ <;>
      rcases ((fr y d).mp hyd).2 with ⟨hy,rfl⟩|⟨hy,rfl⟩
    · exact fun _ => (hcross x y hxy).mp hx hy
    · exact hne
    · exact Ne.symm hne
    · exact fun _ => hx ((hcross x y hxy).mpr hy)
  · rintro ⟨f,hf,hsep⟩
    obtainₛ C,hC := ⟪x∈A | Formula.satisfies_orderedPairMem_iff(x,zero,f)⟫ using I
    refine ⟨C,fun x hx => ((hC x).mp hx).1,?_⟩
    intro x y hxy
    obtain ⟨hxA,hyA⟩ := hR.2.1 x y hxy
    constructor
    · intro hx hy
      exact hsep x y zero zero hxy ((hC x).mp hx).2 ((hC y).mp hy).2 rfl
    · intro hy
      obtain ⟨c,hc,hxc⟩ := hf.2.2 x hxA
      obtain ⟨d,hd,hyd⟩ := hf.2.2 y hyA
      rcases (hmem d).mp hd with eq|eq
      · subst d
        exact False.elim (hy ((hC y).mpr ⟨hyA,hyd⟩))
      · subst d
        rcases (hmem c).mp hc with eq|eq
        · subst c
          exact (hC x).mpr ⟨hxA,hxc⟩
        · subst c
          exact False.elim (hsep x y one one hxy hxc hyd rfl)

theorem project_colourable {A R B S P T K : M.Domain}
    (hP : GraphProduct_d Z A R B S P T) (hA : Colourable_d Z A R K) :
    Colourable_d Z P T K := by
  obtain ⟨f,hf,hsep⟩ := hA
  obtainₛ g,hg,gr := ⟪p∈P ↦ c∈K | ∃ x y, kpair_sat_l(p,x,y) ∧
    Formula.satisfies_orderedPairMem_iff(x,c,f)⟫ using I
  case total =>
    intro p hp
    obtain ⟨x,hx,y,_,hxy⟩ := (hP.1 p).mp hp
    obtain ⟨c,_,hxc⟩ := hf.2.2 x hx
    exact ⟨c,x,y,hxy,hxc⟩
  case unique =>
    rintro p _ c d ⟨x,y,hxy,hxc⟩ ⟨x',y',hxy',hxd⟩
    obtain ⟨rfl,_⟩ := I.injective hxy hxy'
    exact hf.1.2 x c d hxc hxd
  case bound =>
    rintro p c _ ⟨x,y,hxy,hxc⟩
    exact hf.output_mem_of_pairMember hxc
  refine ⟨g,hg,?_⟩
  intro p q c d hpq hpc hqd
  obtain ⟨_,_,x,y,x',y',hp,hq,hxx',hyy'⟩ := (hP.2.2 p q).mp hpq
  obtain ⟨_,u,v,hp',huc⟩ := (gr p c).mp hpc
  obtain ⟨_,u',v',hq',hu'd⟩ := (gr q d).mp hqd
  obtain ⟨rfl,_⟩ := I.injective hp hp'
  obtain ⟨rfl,_⟩ := I.injective hq hq'
  exact hsep x x' c d hxx' huc hu'd

/-- Exact three-colour conclusion. The finite-color hypothesis on the
second factor is the stronger no-finite-coloring formulation. -/
theorem pairChoice_chromatic_three {ω zero one two three A R B S P T : M.Domain}
    (hw : M.IsOmega ω) (hac : PairChoice_d Z)
    (h0 : ∀ x, ¬ M.mem x zero) (_hz : M.mem zero ω)
    (h1 : M.SuccessorOf one zero) (_ho : M.mem one ω)
    (h2 : M.SuccessorOf two one) (ht : M.mem two ω)
    (h3 : M.SuccessorOf three two)
    (hR : Graph_d Z A R) (hS : Graph_d Z B S)
    (hP : GraphProduct_d Z A R B S P T)
    (hA : Chromatic_d Z A R three) (hB : NotFinitelyColourable_d Z ω B S) :
    Chromatic_d Z P T three := by
  refine ⟨project_colourable Z hP hA.1,?_⟩
  intro j hj hjc
  have hj2 : M.MemberSubset j two := by
    intro k hk
    rcases (h3 j).mp hj with h|eq
    · exact (hw.members_areOrdinals (ZF.modelsKP Z) two ht).transitive j h k hk
    · exact (eq k).mp hk
  have hP2 := colourable_of_subset Z hj2 hjc
  have hPB := (bipartite_iff_twoColourable Z (product_graph Z hR hS hP) h0 h1 h2).mpr hP2
  rcases pairChoice_bipartite_product Z hac hR hS hP hPB with h|h
  · exact hA.2 two h3.predecessor_mem ((bipartite_iff_twoColourable Z hR h0 h1 h2).mp h)
  · exact hB two ht ((bipartite_iff_twoColourable Z hS h0 h1 h2).mp h)

set_predicate ThreeOrd_d / threeord_m (ω zero one two three) in M :=
  ⟪Formula.satisfies_isEmpty_iff(zero) ∧ zero∈ω ∧
    Formula.satisfies_isSuccessor_iff(one,zero) ∧ one∈ω ∧
    Formula.satisfies_isSuccessor_iff(two,one) ∧ two∈ω ∧
    Formula.satisfies_isSuccessor_iff(three,two) ∧ three∈ω⟫

omit Z in
theorem threeOrd_exists {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ zero one two three, ThreeOrd_d ω zero one two three := by
  obtain ⟨z,hz,hzω⟩ := hw.1.1
  obtain ⟨o,ho,hoω⟩ := hw.1.2 z hzω
  obtain ⟨t,ht,htω⟩ := hw.1.2 o hoω
  obtain ⟨r,hr,hrω⟩ := hw.1.2 t htω
  exact ⟨z,o,t,r,hz,hzω,ho,hoω,ht,htω,hr,hrω⟩

set_predicate Q3_d / q3_m (ω) in M using Z,I :=
  ⟪∀ zero one two three, ThreeOrd_d(ω,zero,one,two,three) →
    ∀ A R B S P T, graph_sat_l(A,R) → graph_sat_l(B,S) →
      graphproduct_sat_l(A,R,B,S,P,T) →
      chromatic_sat_l(A,R,three) → notfinitelycolourable_sat_l(ω,B,S) →
      chromatic_sat_l(P,T,three)⟫

theorem question6_2_direction {ω : M.Domain} (hw : M.IsOmega ω) (hac : PairChoice_d Z) :
    Q3_d Z ω := by
  intro zero one two three hN A R B S P T hR hS hP hA hB
  exact pairChoice_chromatic_three Z hw hac hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1
    hN.2.2.2.2.1 hN.2.2.2.2.2.1 hN.2.2.2.2.2.2.1 hR hS hP hA hB

/-- The explicitly requested model of ZF cannot exist. -/
theorem no_AC2_countermodel_Q3 {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ (PairChoice_d Z ∧ ¬ Q3_d Z ω) :=
  fun h => h.2 (question6_2_direction Z hw h.1)

set_predicate Q62Direction_d / q62direction_m () bound in M using Z,I :=
  ⟪pairchoice_sat_l() → ∀ ω, Formula.satisfies_isOmega_iff(ω) → q3_sat_l(ω)⟫

noncomputable def q62DirectionSentence : Sentence := ⟨q62direction_m,q62direction_m_freeClosed⟩

omit Z
theorem q62direction_models (Z : M.Models ZF) : M.SatisfiesSentence q62DirectionSentence := by
  intro free
  exact (q62direction_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun hac ω hw => question6_2_direction Z hw hac)

theorem q62direction_derives_ZF : Derives ZF q62DirectionSentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact q62direction_models hN

#print axioms bipartite_iff_twoColourable
#print axioms pairChoice_chromatic_three
#print axioms question6_2_direction
#print axioms no_AC2_countermodel_Q3
#print axioms q62direction_derives_ZF
end BanerjeeQ62
