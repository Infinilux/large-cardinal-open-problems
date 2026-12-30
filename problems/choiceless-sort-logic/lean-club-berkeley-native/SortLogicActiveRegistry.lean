import SortLogicStateCompiler

/-!
A global registry records the configuration of each variable symbol.
For the current set of available sorts the active registry contains
exactly the variables whose configurations are fully available. This
prevents even the empty relation from being assigned in a nonexistent
sort. New-sort expansion uses the same global registry and recomputes
these exact active restrictions.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_active_rel_d / sl_active_rel_m (D c) in M using I :=
  ⟪∀ i s, Formula.satisfies_orderedPairMem_iff(i,s,c) →
    ∃ B, Formula.satisfies_orderedPairMem_iff(s,B,D)⟫

set_predicate SL_active_registry_d / sl_active_registry_m (D AllInd AllRel Vind Vrel) in M using I, Z :=
  ⟪(∀ v s, Formula.satisfies_orderedPairMem_iff(v,s,Vind) ↔
      Formula.satisfies_orderedPairMem_iff(v,s,AllInd) ∧
      ∃ B, Formula.satisfies_orderedPairMem_iff(s,B,D)) ∧
    (∀ v c, Formula.satisfies_orderedPairMem_iff(v,c,Vrel) ↔
      Formula.satisfies_orderedPairMem_iff(v,c,AllRel) ∧ SL_active_rel_d(D,c))⟫

/-- The two active maps are actual restrictions of the global maps.
Every relation configuration in their image is a genuine finite
function graph into the currently available sort labels. -/
theoremₛ sl_active_registry_exists_l
    {ω D S DomSets AllInd AllRel AllVi AllVr AllSorts AllConf}
    (_hω : M.IsOmega ω)
    (hD : M.IsSetFunctionFromTo I D S DomSets)
    (hI : M.IsSetFunctionFromTo I AllInd AllVi AllSorts)
    (hR : M.IsSetFunctionFromTo I AllRel AllVr AllConf)
    (hConf : ∀ c, M.mem c AllConf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n AllSorts) :
    ∃ Vind Vrel Vi Vr Conf,
      SL_active_registry_d Z D AllInd AllRel Vind Vrel ∧
      M.IsSetFunctionFromTo I Vind Vi S ∧ M.IsSetFunctionFromTo I Vrel Vr Conf ∧
      (∀ c, M.mem c Conf → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo I c n S) := by
  obtainₛ Vi,hVi := ⟪v∈AllVi | ∃ s B, rd_entry0_sat_l(v,s,AllInd) ∧ rd_entry0_sat_l(s,B,D)⟫
  obtainₛ Vr,hVr := ⟪v∈AllVr | ∃ c, rd_entry0_sat_l(v,c,AllRel) ∧ SL_active_rel_d(D,c)⟫ using I
  have viSub : M.MemberSubset Vi AllVi := fun v h => ((hVi v).mp h).1
  have vrSub : M.MemberSubset Vr AllVr := fun v h => ((hVr v).mp h).1
  obtain_dep ⟨Vind,hVind⟩ := ZF.exists_restriction Z I AllInd Vi
  obtain_dep ⟨Vrel,hVrel⟩ := ZF.exists_restriction Z I AllRel Vr
  have hi := hVind.isSetFunctionFromTo hI viSub
  have hr := hVrel.isSetFunctionFromTo hR vrSub
  obtain_dep ⟨Conf,hConfR⟩ := ZF.exists_range_of_setFunction Z I hr.1 hr.2.1
  have active : SL_active_registry_d Z D AllInd AllRel Vind Vrel := by
    constructor
    · intro v s
      rw [hVind.2]
      constructor
      · rintro ⟨hv,hvs⟩
        obtain_dep ⟨_,s',B,hvs',hsB⟩ := (hVi v).mp hv
        have eq := hI.1.2 v s' s hvs' hvs
        exact ⟨hvs,B,eq ▸ hsB⟩
      · rintro ⟨hvs,B,hsB⟩
        exact ⟨(hVi v).mpr ⟨hI.input_mem_of_pairMember hvs,s,B,hvs,hsB⟩,hvs⟩
    · intro v c
      rw [hVrel.2]
      constructor
      · rintro ⟨hv,hvc⟩
        obtain_dep ⟨_,c',hvc',hc'⟩ := (hVr v).mp hv
        have eq := hR.1.2 v c' c hvc' hvc
        exact ⟨hvc,eq ▸ hc'⟩
      · rintro ⟨hvc,hc⟩
        exact ⟨(hVr v).mpr ⟨hR.input_mem_of_pairMember hvc,c,hvc,hc⟩,hvc⟩
  have hi' : M.IsSetFunctionFromTo I Vind Vi S := by
    refine ⟨hi.1,hi.2.1,fun v hv => ?_⟩
    obtain_dep ⟨s,_,hvs⟩ := hi.2.2 v hv
    obtain_dep ⟨_,B,hsB⟩ := (active.1 v s).mp hvs
    exact ⟨s,hD.input_mem_of_pairMember hsB,hvs⟩
  have hr' : M.IsSetFunctionFromTo I Vrel Vr Conf := by
    refine ⟨hr.1,hr.2.1,fun v hv => ?_⟩
    obtain_dep ⟨c,_,hvc⟩ := hr.2.2 v hv
    exact ⟨c,(hConfR c).mpr ⟨v,hvc⟩,hvc⟩
  refine ⟨Vind,Vrel,Vi,Vr,Conf,active,hi',hr',fun c hc => ?_⟩
  obtain_dep ⟨v,hvc⟩ := (hConfR c).mp hc
  have h := (active.2 v c).mp hvc
  obtain_dep ⟨n,hn,hcn⟩ := hConf c (hR.output_mem_of_pairMember h.1)
  refine ⟨n,hn,hcn.1,hcn.2.1,fun i hi => ?_⟩
  obtain_dep ⟨s,_,his⟩ := hcn.2.2 i hi
  obtain_dep ⟨B,hsB⟩ := h.2 i s his
  exact ⟨s,hD.input_mem_of_pairMember hsB,his⟩

/-- Active registry entries still use exactly the same code/configuration
after domains are added. -/
theoremₛ sl_active_values_preserve_l {D D' New AllInd AllRel Vind Vrel Vind' Vrel' v z}
    (expand : SL_domain_expand_d I D New D')
    (old : SL_active_registry_d Z D AllInd AllRel Vind Vrel)
    (new : SL_active_registry_d Z D' AllInd AllRel Vind' Vrel') :
    SL_value_d I D Vind Vrel v z → SL_value_d I D' Vind' Vrel' v z := by
  have sub (s B : M.Domain) (h : Rd_entry_d s B D) : Rd_entry_d s B D' :=
    (sl_old_domains_exact_l I expand h).mpr rfl
  rintro (⟨s,B,hvs,hsB,hz⟩|⟨c,hvc,hz⟩)
  · exact Or.inl ⟨s,B,(new.1 v s).mpr ⟨((old.1 v s).mp hvs).1,B,sub s B hsB⟩,sub s B hsB,hz⟩
  · have h := (old.2 v c).mp hvc
    have hc : SL_active_rel_d Z D' c := by
      intro i s his
      obtain_dep ⟨B,hsB⟩ := h.2 i s his
      exact ⟨B,sub s B hsB⟩
    refine Or.inr ⟨c,(new.2 v c).mpr ⟨h.1,hc⟩,fun t ht => ?_⟩
    have tuple := hz t ht
    exact ⟨tuple.1,tuple.2.1,fun i s x his hix => by
      obtain_dep ⟨B,hsB,hx⟩ := tuple.2.2 i s x his hix
      exact ⟨B,sub s B hsB,hx⟩⟩

#print axioms sl_active_registry_exists_l
#print axioms sl_active_values_preserve_l
end YesMetaZFC.SetTheory.Internal
