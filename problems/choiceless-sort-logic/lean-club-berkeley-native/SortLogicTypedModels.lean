import SortLogicAssignments
import RankedRelationalTruth

/-!
Actual native ZF typed relations and assignment spaces, with arbitrary
non-disjoint model sorts. Tuples are internal finite function graphs.
A relation variable ranges over every subset of the relevant typed tuple
space. The latter is constructed by Separation in the ambient model,
without any choice of tuple elements.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {C : OrderedPairConvention}
variable (I : C.Interpretation M) (hE : Extensional M)

set_predicate SL_tuple_d / sl_tuple_m (D c t) in M using I, hE :=
  ⟪Formula.satisfies_isFunction_iff(t) ∧
    (∀ i, ((∃ s, Formula.satisfies_orderedPairMem_iff(i,s,c)) ↔
      (∃ z, Formula.satisfies_orderedPairMem_iff(i,z,t)))) ∧
    ∀ i s z, Formula.satisfies_orderedPairMem_iff(i,s,c) →
      Formula.satisfies_orderedPairMem_iff(i,z,t) →
      ∃ B, Formula.satisfies_orderedPairMem_iff(s,B,D) ∧ z∈B⟫

set_predicate SL_value_d / sl_value_m (D VInd VRel v z) in M using I, hE :=
  ⟪(∃ s B, Formula.satisfies_orderedPairMem_iff(v,s,VInd) ∧
      Formula.satisfies_orderedPairMem_iff(s,B,D) ∧ z∈B) ∨
    (∃ c, Formula.satisfies_orderedPairMem_iff(v,c,VRel) ∧
      ∀ t∈z, SL_tuple_d(D,c,t))⟫

/-- A well-typed tuple from a finite sort configuration is bounded by the
cartesian product of the native omega and the union of all sort domains. -/
theoremₛ sl_tuple_bound_l (Z : M.Models ZF) {ω S D DomSets A Prod c t n}
    (hω : M.IsOmega ω)
    (hD : M.IsSetFunctionFromTo I D S DomSets)
    (hA : M.IsUnionOf A DomSets)
    (hProd : M.IsCartesianProduct I Prod ω A)
    (hc : M.IsSetFunctionFromTo I c n S) (hn : M.mem n ω)
    (ht : SL_tuple_d I D c t) :
    M.MemberSubset t Prod := by
  intro q hq
  obtain_dep ⟨i,z,hcode⟩ := ht.1.1 q hq
  have hiz : M.PairMember I i z t := ⟨q,hcode,hq⟩
  obtain_dep ⟨s,his⟩ := (ht.2.1 i).mpr ⟨z,hiz⟩
  have hi := hc.input_mem_of_pairMember his
  obtain_dep ⟨B,hB,hz⟩ := ht.2.2 i s z his hiz
  exact (hProd q).mpr ⟨i,hω.isOrdinal (ZF.modelsKP Z) |>.transitive n hn i hi,
    z,(hA z).mpr ⟨B,hD.output_mem_of_pairMember hB,hz⟩,hcode⟩

/-- The exact set of typed tuples exists for every internal finite arity,
even when the sorts are infinite or overlap. -/
theoremₛ sl_tuple_space_exists_l (Z : M.Models ZF) {ω S D DomSets c n}
    (hω : M.IsOmega ω) (hD : M.IsSetFunctionFromTo I D S DomSets)
    (hc : M.IsSetFunctionFromTo I c n S) (hn : M.mem n ω) :
    ∃ T, ∀ t, M.mem t T ↔ SL_tuple_d I D c t := by
  obtainₛ A,hA := ⟪⋃DomSets⟫
  obtainₛ Prod,hProd := ⟪ω × A⟫ using I
  obtainₛ P,hP := ⟪𝒫(Prod)⟫
  obtainₛ T,hT := ⟪t∈P | SL_tuple_d(D,c,t)⟫ using I
  exact ⟨T,fun t => (hT t).trans ⟨And.right,fun ht =>
    ⟨(hP t).mpr (sl_tuple_bound_l I Z hω hD hA hProd hc hn ht),ht⟩⟩⟩

/-- Actual permitted values for every variable are exactly its sort domain
or the full powerset of its typed tuple space. The graph is a real set,
constructed by one Separation from a uniform bound. -/
theoremₛ sl_permitted_values_exists_l (Z : M.Models ZF)
    {ω S D DomSets Vi Vr Vind Vrel Conf}
    (hω : M.IsOmega ω) (hD : M.IsSetFunctionFromTo I D S DomSets)
    (hi : M.IsSetFunctionFromTo I Vind Vi S)
    (hr : M.IsSetFunctionFromTo I Vrel Vr Conf)
    (hConf : ∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) :
    ∃ P, M.IsSetRelation I P ∧ ∀ v z, M.PairMember I v z P ↔ SL_value_d I D Vind Vrel v z := by
  obtainₛ A,hA := ⟪⋃DomSets⟫
  obtainₛ Prod,hProd := ⟪ω × A⟫ using I
  obtainₛ T,hT := ⟪𝒫(Prod)⟫
  obtainₛ R,hR := ⟪𝒫(T)⟫
  obtainₛ V,hV := ⟪Vi ∪ Vr⟫
  obtainₛ B,hB := ⟪A ∪ R⟫
  obtainₛ All,hAll := ⟪V × B⟫ using I
  obtainₛ P,hP := ⟪q∈All | ∃ v z, OrderedPairConvention.Interpretation.satisfies_code_iff(q,v,z) ∧
     SL_value_d(D,Vind,Vrel,v,z)⟫ using I
  refine ⟨P,fun q hq => ?_,fun v z => ?_⟩
  · obtain_dep ⟨_,v,z,hq',_⟩ := (hP q).mp hq
    exact ⟨v,z,hq'⟩
  constructor
  · rintro ⟨q,hq,hqP⟩
    obtain_dep ⟨_,v',z',hq',hv⟩ := (hP q).mp hqP
    obtain ⟨rfl,rfl⟩ := I.injective hq hq'
    exact hv
  · intro hv
    have hbound : M.mem v V ∧ M.mem z B := by
      rcases hv with ⟨s,b,hvs,hsb,hzb⟩|⟨c,hvc,hz⟩
      · exact ⟨(hV v).mpr (Or.inl (hi.input_mem_of_pairMember hvs)),
          (hB z).mpr (Or.inl ((hA z).mpr ⟨b,hD.output_mem_of_pairMember hsb,hzb⟩))⟩
      · obtain_dep ⟨n,hn,hc⟩ := hConf c (hr.output_mem_of_pairMember hvc)
        exact ⟨(hV v).mpr (Or.inr (hr.input_mem_of_pairMember hvc)),
          (hB z).mpr (Or.inr ((hR z).mpr fun t ht =>
            (hT t).mpr (sl_tuple_bound_l I Z hω hD hA hProd hc hn (hz t ht))))⟩
    obtain_dep ⟨q,hq⟩ := I.total v z
    exact ⟨q,hq,(hP q).mpr ⟨(hAll q).mpr ⟨v,hbound.1,z,hbound.2,hq⟩,v,z,hq,hv⟩⟩

/-- A relation variable has precisely all subsets, not just definable or
finite relations; this identifies the permission graph with the original
full sort-logic semantics. -/
theoremₛ sl_relation_full_range_l (Z : M.Models ZF) {ω S D DomSets Vind Vrel v c n P}
    (hω : M.IsOmega ω) (hD : M.IsSetFunctionFromTo I D S DomSets)
    (hc : M.IsSetFunctionFromTo I c n S) (hn : M.mem n ω)
    (hr : M.IsSetFunction I Vrel) (hvc : M.PairMember I v c Vrel)
    (disjoint : ∀ s, ¬ M.PairMember I v s Vind)
    (perm : ∀ v z, M.PairMember I v z P ↔ SL_value_d I D Vind Vrel v z) :
    ∃ T Pow, M.IsPowerSetOf Pow T ∧
      (∀ t, M.mem t T ↔ SL_tuple_d I D c t) ∧
      ∀ z, M.PairMember I v z P ↔ M.mem z Pow := by
  obtain_dep ⟨T,hT⟩ := sl_tuple_space_exists_l I Z hω hD hc hn
  obtainₛ Pow,hPow := ⟪𝒫(T)⟫
  refine ⟨T,Pow,hPow,hT,fun z => ?_⟩
  rw [perm,hPow]
  constructor
  · rintro (⟨s,b,hvs,_,_⟩|⟨c',hv',ht⟩)
    · exact False.elim (disjoint s hvs)
    · have eq := hr.2 v c' c hv' hvc
      subst c'
      exact fun t h => (hT t).mpr (ht t h)
  · intro hz
    exact Or.inr ⟨c,hvc,fun t ht => (hT t).mp (hz t ht)⟩

#print axioms sl_tuple_space_exists_l
#print axioms sl_permitted_values_exists_l
#print axioms sl_relation_full_range_l
end YesMetaZFC.SetTheory.Internal
