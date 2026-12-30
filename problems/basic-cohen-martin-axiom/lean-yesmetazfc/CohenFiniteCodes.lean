import YesMetaZFC.SetTheory.PartialFunction
import YesMetaZFC.SetTheory.Card.FiniteFamilySpace
import YesMetaZFC.SetTheory.Combinatorics.FiniteError
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! Native-ZF codes for the finite partial colorings of an arbitrary set
of reals. A countable family of finite-prefix tests extends every finite
coloring, without a choice from an infinite family. -/
namespace BasicCohenNative
open YesMetaZFC.SetTheory InnerModel Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate Prefix_d / prefix_m (a n s) in M :=
  ⟪∀ k, k∈s ↔ k∈a ∧ k∈n⟫
set_predicate Diff_d / diff_m (a b k) in M :=
  ⟪(k∈a ∧ k∉b) ∨ (k∈b ∧ k∉a)⟫
set_predicate LeastDiff_d / leastdiff_m (ω a b k) in M using Z :=
  ⟪k∈ω ∧ ((Formula.satisfies_extensionalEq_iff_eq(a,b) ∧ Formula.satisfies_isEmpty_iff(k)) ∨
    (Diff_d(a,b,k) ∧ ∀ j∈k, ¬ Diff_d(a,b,j)))⟫

theorem leastDiff_exists {ω a b : M.Domain} (hw : M.IsOmega ω)
    (ha : M.MemberSubset a ω) (hb : M.MemberSubset b ω) :
    ∃ k, LeastDiff_d ω a b k := by
  classical
  by_cases e : a=b
  · obtain ⟨k,hk,hkω⟩ := hw.1.1
    exact ⟨k,hkω,Or.inl ⟨e,hk⟩⟩
  · obtainₛ D,hD := ⟪k∈ω | Diff_d(a,b,k)⟫
    have nonempty : ∃ k, M.mem k D := by
      apply Classical.byContradiction
      intro no
      apply e
      apply Z.1.eq_of_same_members
      intro k
      constructor
      · intro hk
        by_cases hb' : M.mem k b
        · exact hb'
        · exact (no ⟨k,(hD k).mpr ⟨ha k hk,Or.inl ⟨hk,hb'⟩⟩⟩).elim
      · intro hk
        by_cases ha' : M.mem k a
        · exact ha'
        · exact (no ⟨k,(hD k).mpr ⟨hb k hk,Or.inr ⟨hk,ha'⟩⟩⟩).elim
    obtain ⟨k,hk,min⟩ := (hw.isOrdinal K).least_eq_l Z.1 (fun k hk => ((hD k).mp hk).1) nonempty
    refine ⟨k,((hD k).mp hk).1,Or.inr ⟨((hD k).mp hk).2,?_⟩⟩
    intro j hj hdiff
    have hjω := (hw.isOrdinal K).transitive k ((hD k).mp hk).1 j hj
    rcases min j ((hD j).mpr ⟨hjω,hdiff⟩) with e|h
    · exact KP.mem_irrefl_d K k (e ▸ hj)
    · exact KP.mem_irrefl_d K j ((hw.members_areOrdinals K j hjω).transitive k h j hj)

theorem leastDiff_unique {ω a b k l : M.Domain} (hw : M.IsOmega ω)
    (hk : LeastDiff_d ω a b k) (hl : LeastDiff_d ω a b l) : k=l := by
  rcases hk.2 with ⟨e,he⟩|⟨hd,hmin⟩ <;> rcases hl.2 with ⟨e',he'⟩|⟨hd',hmin'⟩
  · exact Z.1.eq_of_same_members k l (fun x => iff_of_false (he x) (he' x))
  · subst b
    exact (hd'.elim (fun h => h.2 h.1) (fun h => h.2 h.1)).elim
  · subst b
    exact (hd.elim (fun h => h.2 h.1) (fun h => h.2 h.1)).elim
  · rcases (hw.isOrdinal K).compare_eq_l Z.1 hk.1 hl.1 with e|h|h
    · exact e
    · exact (hmin' k h hd).elim
    · exact (hmin l h hd').elim

set_predicate PairDiff_d / pairdiff_m (ω p k) in M using I :=
  ⟪∃ a b, kpair_sat_l(p,a,b) ∧ LeastDiff_d(ω,a,b,k)⟫

/-- A single finite prefix length separates all distinct elements of
any internally finite family of subsets of omega. -/
theorem finite_prefix_separates {ω D : M.Domain} (hw : M.IsOmega ω)
    (fin : Finite_d I ω D) (sub : ∀ a, M.mem a D → M.MemberSubset a ω) :
    ∃ n, M.mem n ω ∧ ∀ a, M.mem a D → ∀ b, M.mem b D →
      (∀ k, M.mem k n → (M.mem k a ↔ M.mem k b)) → a=b := by
  obtainₛ P,hP := ⟪D × D⟫ using I
  have pf := ZF.finite_product_l I Z hw fin fin hP
  obtainₛ f,hf,read := ⟪p∈P ↦ k∈ω | PairDiff_d(ω,p,k)⟫ using I
  case total =>
    intro p hp
    obtain ⟨a,ha,b,hb,hcode⟩ := (hP p).mp hp
    obtain ⟨k,hk⟩ := leastDiff_exists Z hw (sub a ha) (sub b hb)
    exact ⟨k,a,b,hcode,hk⟩
  case unique =>
    intro p _ k l hk hl
    obtain ⟨a,b,hab,hk⟩ := hk
    obtain ⟨a',b',hab',hl⟩ := hl
    obtain ⟨rfl,rfl⟩ := I.injective hab hab'
    exact leastDiff_unique Z hw hk hl
  case bound =>
    rintro p k _ ⟨a,b,_,hk⟩
    exact hk.1
  obtainₛ R,hR := ⟪ranₛ(f)⟫
  have fR : M.IsSetFunctionFromTo I f P R := ⟨hf.1,hf.2.1,fun p hp => (hf.2.2 p hp).imp
    fun k hk => ⟨(hR k).mpr ⟨p,hk.2⟩,hk.2⟩⟩
  have finR := ZF.finite_image_l I Z hw pf fR (fun k hk => ((hR k).mp hk).imp fun p hp =>
    ⟨hf.input_mem_of_pairMember hp,hp⟩)
  obtain ⟨n,hn,bound⟩ := (fe_fin_iff_bound_l I Z hw
    (fun k hk => ((hR k).mp hk).elim fun p hp => hf.output_mem_of_pairMember hp)).mp finR
  refine ⟨n,hn,fun a ha b hb hsame => ?_⟩
  obtain ⟨p,hp⟩ := I.total a b
  obtain ⟨k,hk,hpk⟩ := hf.2.2 p ((hP p).mpr ⟨a,ha,b,hb,hp⟩)
  obtain ⟨_,a',b',hp',hl⟩ := (read p k).mp hpk
  obtain ⟨rfl,rfl⟩ := I.injective hp hp'
  rcases hl.2 with ⟨e,_⟩|⟨hd,_⟩
  · exact e
  · have e := hsame k (bound k ((hR k).mpr ⟨p,hpk⟩))
    exact (hd.elim (fun h => h.2 (e.mp h.1)) (fun h => h.2 (e.mpr h.1))).elim

/-- Finite domain of the actual finite graph. -/
theorem finite_domain {ω A C p : M.Domain} (hw : M.IsOmega ω)
    (hp : Fn_d I ω A C p) :
    ∃ D, Finite_d I ω D ∧ (∀ a, M.mem a D ↔ ∃ k, M.PairMember I a k p) := by
  obtainₛ D,hD,f,hf,read := ⟪d∈p ↦ a | ∃ k, kpair_sat_l(d,a,k)⟫ using I
  case total =>
    intro d hd
    obtain ⟨a,k,hak⟩ := hp.1.1.1 d hd
    exact ⟨a,k,hak⟩
  case unique =>
    rintro d _ a b ⟨k,hk⟩ ⟨l,hl⟩
    exact (I.injective hk hl).1
  have fi := ZF.finite_image_l I Z hw hp.2 hf (fun a ha => by
    obtain ⟨d,hd,k,hak⟩ := (hD a).mp ha
    exact ⟨d,hd,(read d a).mpr ⟨hd,k,hak⟩⟩)
  exact ⟨D,fi,fun a => (hD a).trans ⟨fun ⟨d,hd,k,hak⟩ => ⟨k,d,hak,hd⟩,
    fun ⟨k,d,hak,hd⟩ => ⟨d,hd,k,hak⟩⟩⟩

set_predicate FinSub_d / finsub_m (ω A s) in M using I :=
  ⟪s⊆A ∧ Finite_d(ω,s)⟫
set_predicate extendsTest_d / extendsTest_m (p n T one) in M using Z,I :=
  ⟪∀ a k, Formula.satisfies_orderedPairMem_iff(a,k,p) →
      (Formula.satisfies_extensionalEq_iff_eq(k,one) ↔ ∃ s∈T, Prefix_d(a,n,s))⟫

theorem finite_coloring_test {ω A two zero one F G p : M.Domain} (hw : M.IsOmega ω)
    (hA : ∀ a, M.mem a A → M.MemberSubset a ω) (hp : Fn_d I ω A two p)
    (hF : ∀ s, M.mem s F ↔ FinSub_d Z ω ω s)
    (hG : ∀ T, M.mem T G ↔ FinSub_d Z ω F T)
    (hTwo : ∀ k, M.mem k two ↔ k=zero ∨ k=one)
    (ne : zero≠one) :
    ∃ n, M.mem n ω ∧ ∃ T, M.mem T G ∧ extendsTest_d Z p n T one := by
  obtain ⟨D,finD,hD⟩ := finite_domain Z hw hp
  have dA : M.MemberSubset D A := fun a ha => ((hD a).mp ha).elim fun k hk => (hp.1.2 a k hk).1
  obtain ⟨n,hn,sep⟩ := finite_prefix_separates Z hw finD (fun a ha => hA a (dA a ha))
  obtainₛ D₁,hD₁ := ⟪a∈D | Formula.satisfies_orderedPairMem_iff(a,one,p)⟫ using I
  have fD₁ := ZF.finite_subset_l I Z finD (fun a ha => ((hD₁ a).mp ha).1)
  obtainₛ T,hT,f,hf,read := ⟪a∈D₁ ↦ s | Prefix_d(a,n,s)⟫ using I
  case total =>
    intro a ha
    obtainₛ s,hs := ⟪k∈a | k∈n⟫
    exact ⟨s,hs⟩
  case unique =>
    intro a _ s t hs ht
    exact Z.1.eq_of_same_members s t (fun k => (hs k).trans (ht k).symm)
  have finT := ZF.finite_image_l I Z hw fD₁ hf (fun s hs => by
    obtain ⟨a,ha,hs⟩ := (hT s).mp hs
    exact ⟨a,ha,(read a s).mpr ⟨ha,hs⟩⟩)
  have tF : M.MemberSubset T F := by
    intro s hs
    obtain ⟨a,ha,hsa⟩ := (hT s).mp hs
    have subn : M.MemberSubset s n := fun k hk => ((hsa k).mp hk).2
    exact (hF s).mpr ⟨fun k hk => (hw.isOrdinal K).transitive n hn k (subn k hk),
      ⟨n,hn,ZF.exists_inclusionInjection Z I subn⟩⟩
  refine ⟨n,hn,T,(hG T).mpr ⟨tF,finT⟩,fun a k hak => ?_⟩
  have haD := (hD a).mpr ⟨k,hak⟩
  constructor
  · rintro rfl
    obtain ⟨s,hs,has⟩ := hf.2.2 a ((hD₁ a).mpr ⟨haD,hak⟩)
    exact ⟨s,hs,((read a s).mp has).2⟩
  · rintro ⟨s,hs,hsa⟩
    obtain ⟨b,hb,hsb⟩ := (hT s).mp hs
    have eq := sep a haD b ((hD₁ b).mp hb).1 (fun k hk =>
      ⟨fun hka => ((hsb k).mp ((hsa k).mpr ⟨hka,hk⟩)).1,
       fun hkb => ((hsa k).mp ((hsb k).mpr ⟨hkb,hk⟩)).1⟩)
    exact hp.1.1.2 a k one hak (eq.symm ▸ ((hD₁ b).mp hb).2)

theorem countable_test_space {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ F G C, (∀ s, M.mem s F ↔ FinSub_d Z ω ω s) ∧
      (∀ T, M.mem T G ↔ FinSub_d Z ω F T) ∧ M.IsCartesianProduct I C ω G ∧
      M.CardinalLessOrEqual I F ω ∧ M.CardinalLessOrEqual I G ω ∧ M.CardinalLessOrEqual I C ω := by
  have self : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have inf : M.IsInfiniteCardinal I ω ω := ⟨ZF.omega_cardinal_l I Z hw,self⟩
  obtain ⟨F,hF,bF⟩ := ZF.finite_family_space_l I Z hw inf self
  obtain ⟨G,hG,bG⟩ := ZF.finite_family_space_l I Z hw inf bF
  obtainₛ C,hC := ⟪ω × G⟫ using I
  exact ⟨F,G,C,hF,hG,hC,bF,bG,ZF.countable_product_l I Z hw self bG hC⟩

end BasicCohenNative
