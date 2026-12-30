import CohenFiniteCodes
import YesMetaZFC.SetTheory.Card.FiniteFiber

namespace BasicCohenNative
open YesMetaZFC.SetTheory InnerModel Definitional.Project Combinatorics
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
include Z

set_predicate CodeGood_d / codegood_m (C e p one i) in M using Z,I :=
  ⟪∃ t∈C, Formula.satisfies_orderedPairMem_iff(t,i,e) ∧
      ∃ n T, kpair_sat_l(t,n,T) ∧ extendsTest_d(p,n,T,one)⟫
set_predicate LeastCode_d / leastcode_m (ω C e p one i) in M using Z,I :=
  ⟪i∈ω ∧ CodeGood_d(C,e,p,one,i) ∧ ∀ j∈i, ¬ CodeGood_d(C,e,p,one,j)⟫

/-- Actual natural-number code for each finite coloring, such that
two conditions with equal codes extend the same total coloring. -/
theorem poset_code {ω A two zero one P : M.Domain} (hw : M.IsOmega ω)
    (hA : ∀ a, M.mem a A → M.MemberSubset a ω)
    (hP : ∀ p, M.mem p P ↔ Fn_d I ω A two p)
    (hTwo : ∀ k, M.mem k two ↔ k=zero ∨ k=one) (hne : zero≠one) :
    ∃ code, M.IsSetFunctionFromTo I code P ω ∧
      ∀ p q i, M.PairMember I p i code → M.PairMember I q i code → Agree_d I p q := by
  obtain ⟨F,G,C,hF,hG,hC,bF,bG,bC⟩ := countable_test_space Z hw
  obtain ⟨e,he⟩ := bC
  have good (p : M.Domain) (hp : M.mem p P) : ∃ i, M.mem i ω ∧ CodeGood_d Z C e p one i := by
    obtain ⟨n,hn,T,hT,htest⟩ := finite_coloring_test Z hw hA ((hP p).mp hp) hF hG hTwo hne
    obtain ⟨t,ht⟩ := I.total n T
    have htC := (hC t).mpr ⟨n,hn,T,hT,ht⟩
    obtain ⟨i,hi,hti⟩ := he.1.2.2 t htC
    exact ⟨i,hi,t,htC,hti,n,T,ht,htest⟩
  obtainₛ code,hcode,read := ⟪p∈P ↦ i∈ω | LeastCode_d(ω,C,e,p,one,i)⟫ using I
  case total =>
    intro p hp
    obtainₛ D,hD := ⟪i∈ω | CodeGood_d(C,e,p,one,i)⟫ using I
    obtain ⟨i,hi,hg⟩ := good p hp
    obtain ⟨j,hj,hmin⟩ := (hw.isOrdinal K).least_eq_l Z.1 (fun k hk => ((hD k).mp hk).1)
      ⟨i,(hD i).mpr ⟨hi,hg⟩⟩
    refine ⟨j,((hD j).mp hj).1,((hD j).mp hj).2,?_⟩
    intro k hk hg
    have hkw := (hw.isOrdinal K).transitive j ((hD j).mp hj).1 k hk
    rcases hmin k ((hD k).mpr ⟨hkw,hg⟩) with e|h
    · exact KP.mem_irrefl_d K j (e ▸ hk)
    · exact KP.mem_irrefl_d K k ((hw.members_areOrdinals K k hkw).transitive j h k hk)
  case unique =>
    intro p _ i j hi hj
    rcases (hw.isOrdinal K).compare_eq_l Z.1 hi.1 hj.1 with e|h|h
    · exact e
    · exact (hj.2.2 i h hi.2.1).elim
    · exact (hi.2.2 j h hj.2.1).elim
  case bound => exact fun _ _ _ h => h.1
  refine ⟨code,hcode,fun p q i hp hq a k l hak hal => ?_⟩
  obtain ⟨t,ht,hti,n,T,htcode,htest⟩ := ((read p i).mp hp).2.2.1
  obtain ⟨t',ht',ht'i,n',T',htcode',htest'⟩ := ((read q i).mp hq).2.2.1
  have e' := he.2 t t' i hti ht'i
  obtain ⟨rfl,rfl⟩ := I.injective htcode (e'.symm ▸ htcode')
  have hpP := hcode.input_mem_of_pairMember hp
  have hqP := hcode.input_mem_of_pairMember hq
  have hk := ((hP p).mp hpP).1.2 a k hak
  have hl := ((hP q).mp hqP).1.2 a l hal
  have both := (htest a k hak).trans (htest' a l hal).symm
  rcases (hTwo k).mp hk.2 with rfl|rfl <;> rcases (hTwo l).mp hl.2 with rfl|rfl
  · rfl
  · exact (hne (both.mpr rfl)).elim
  · exact (hne (both.mp rfl)).elim
  · rfl

set_predicate ReverseInclusion_d / reverseinc_m (P R) in M using Z,I :=
  ⟪Formula.satisfies_isRelation_iff(R) ∧ ∀ p q, Formula.satisfies_orderedPairMem_iff(p,q,R) ↔
      p∈P ∧ q∈P ∧ q⊆p⟫
set_predicate PartialOrder_d / partialorder_m (P R) in M using Z,I :=
  ⟪(∀ p∈P, Formula.satisfies_orderedPairMem_iff(p,p,R)) ∧
    (∀ p q, Formula.satisfies_orderedPairMem_iff(p,q,R) → p∈P ∧ q∈P) ∧
    (∀ p q r, Formula.satisfies_orderedPairMem_iff(p,q,R) →
      Formula.satisfies_orderedPairMem_iff(q,r,R) → Formula.satisfies_orderedPairMem_iff(p,r,R)) ∧
    (∀ p q, Formula.satisfies_orderedPairMem_iff(p,q,R) →
      Formula.satisfies_orderedPairMem_iff(q,p,R) → Formula.satisfies_extensionalEq_iff_eq(p,q))⟫
set_predicate Compat_d / compat_m (P R p q) in M using I :=
  ⟪∃ r∈P, Formula.satisfies_orderedPairMem_iff(r,p,R) ∧ Formula.satisfies_orderedPairMem_iff(r,q,R)⟫
set_predicate Antichain_d / antichain_m (P R S) in M using Z,I :=
  ⟪S⊆P ∧ ∀ p∈S, ∀ q∈S, Compat_d(P,R,p,q) → Formula.satisfies_extensionalEq_iff_eq(p,q)⟫
set_predicate CCC_d / ccc_m (ω P R) in M using Z,I :=
  ⟪∀ S, Antichain_d(P,R,S) → Formula.satisfies_cardinalLessOrEqual_iff(S,ω)⟫
set_predicate CountableCentered_d / countablecentered_m (ω P R code) in M using Z,I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(code,P,ω) ∧
    ∀ S, S⊆P → Finite_d(ω,S) → ∀ i∈ω,
    (∀ p∈S, Formula.satisfies_orderedPairMem_iff(p,i,code)) →
      ∃ q∈P, ∀ p∈S, Formula.satisfies_orderedPairMem_iff(q,p,R)⟫

theorem reverse_exists (P : M.Domain) : ∃ R, ReverseInclusion_d Z P R ∧ PartialOrder_d Z P R := by
  obtainₛ Q,hQ := ⟪P × P⟫ using I
  obtainₛ R,hR := ⟪s∈Q | ∃ p q, kpair_sat_l(s,p,q) ∧ p∈P ∧ q∈P ∧ q⊆p⟫ using I
  have read p q : M.PairMember I p q R ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset q p := by
    constructor
    · rintro ⟨s,hpq,hs⟩
      obtain ⟨_,p',q',hcode,hp,hq,hsub⟩ := (hR s).mp hs
      obtain ⟨rfl,rfl⟩ := I.injective hpq hcode
      exact ⟨hp,hq,hsub⟩
    · rintro ⟨hp,hq,hsub⟩
      obtain ⟨s,hs⟩ := I.total p q
      exact ⟨s,hs,(hR s).mpr ⟨(hQ s).mpr ⟨p,hp,q,hq,hs⟩,p,q,hs,hp,hq,hsub⟩⟩
  refine ⟨R,⟨fun s hs => by obtain ⟨_,p,q,hcode,_,_,_⟩ := (hR s).mp hs; exact ⟨p,q,hcode⟩,read⟩,?_⟩
  exact ⟨fun p hp => (read p p).mpr ⟨hp,hp,fun _ h => h⟩,
    fun p q h => ⟨((read p q).mp h).1,((read p q).mp h).2.1⟩,
    fun p q r hp hq => (read p r).mpr ⟨((read p q).mp hp).1,((read q r).mp hq).2.1,
      fun x hx => ((read p q).mp hp).2.2 x (((read q r).mp hq).2.2 x hx)⟩,
    fun p q hp hq => Z.1.eq_of_same_members p q (fun x => ⟨((read q p).mp hq).2.2 x,((read p q).mp hp).2.2 x⟩)⟩

theorem poset_CCC_centered {ω A two zero one P R : M.Domain} (hw : M.IsOmega ω)
    (hA : ∀ a, M.mem a A → M.MemberSubset a ω)
    (hP : ∀ p, M.mem p P ↔ Fn_d I ω A two p)
    (hTwo : ∀ k, M.mem k two ↔ k=zero ∨ k=one) (ne : zero≠one)
    (hR : ReverseInclusion_d Z P R) :
    CCC_d Z ω P R ∧ ∃ code, CountableCentered_d Z ω P R code := by
  obtain ⟨code,hcode,agree⟩ := poset_code Z hw hA hP hTwo ne
  refine ⟨?_,⟨code,hcode,?_⟩⟩
  · intro S hs
    obtainₛ f,hf := ⟪code ↾ S⟫ using I
    have ff := hf.isSetFunctionFromTo hcode hs.1
    refine ⟨f,ff,fun p q i hp hq => ?_⟩
    have hp' := (hf.2 p i).mp hp
    have hq' := (hf.2 q i).mp hq
    have hpP := (hP p).mp (hs.1 p hp'.1)
    have hqP := (hP q).mp (hs.1 q hq'.1)
    obtain ⟨r,hr,hpr,hqr⟩ := ZF.fn_union_l I Z hw hpP hqP (agree p q i hp'.2 hq'.2)
    exact hs.2 p hp'.1 q hq'.1 ⟨r,(hP r).mpr hr,(hR.2 r p).mpr ⟨(hP r).mpr hr,hs.1 p hp'.1,hpr⟩,
      (hR.2 r q).mpr ⟨(hP r).mpr hr,hs.1 q hq'.1,hqr⟩⟩
  · intro S hS hfin i hi hsame
    obtainₛ U,hU := ⟪⋃S⟫
    have hfinU : Finite_d I ω U := ZF.finite_union_family_l I Z hw hfin (fun p hp => ((hP p).mp (hS p hp)).2) hU
    have parts (x k : M.Domain) : M.PairMember I x k U ↔ ∃ p, M.mem p S ∧ M.PairMember I x k p := by
      constructor
      · rintro ⟨a,hak,ha⟩
        obtain ⟨p,hp,hap⟩ := (hU a).mp ha
        exact ⟨p,hp,a,hak,hap⟩
      · rintro ⟨p,hp,a,hak,hap⟩
        exact ⟨a,hak,(hU a).mpr ⟨p,hp,hap⟩⟩
    have Ufn : Fn_d I ω A two U := by
      refine ⟨⟨⟨?_,?_⟩,?_⟩,hfinU⟩
      · intro a ha
        obtain ⟨p,hp,hap⟩ := (hU a).mp ha
        exact ((hP p).mp (hS p hp)).1.1.1 a hap
      · intro a k l hak hal
        obtain ⟨p,hp,hak⟩ := (parts a k).mp hak
        obtain ⟨q,hq,hal⟩ := (parts a l).mp hal
        exact agree p q i (hsame p hp) (hsame q hq) a k l hak hal
      · intro a k hak
        obtain ⟨p,hp,hak⟩ := (parts a k).mp hak
        exact ((hP p).mp (hS p hp)).1.2 a k hak
    exact ⟨U,(hP U).mpr Ufn,fun p hp => (hR.2 U p).mpr ⟨(hP U).mpr Ufn,hS p hp,
      fun a ha => (hU a).mpr ⟨p,hp,ha⟩⟩⟩

end BasicCohenNative
