import SortLogicAtomicImage
import SortLogicContextSatisfaction
import SortLogicSmallSyntax

/-!
Source-name conditions for every reachable normalized subformula.
We retain precisely the finite argument sequence condition, the
injective width bounds, and the names of bound variables. These
conditions suffice for the structural image proof; the source
well-formed fixed-level sentences satisfy them.
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate SL_node_names_d / sl_node_names_m (ω te tr tv tx tw ts L p) in M using I, Z.1, Z :=
  ⟪(∀ x y, RankedRelationalTruth.BinTag_d(te,p,x,y) → x∈L ∧ y∈L) ∧
    (∀ s f, RankedRelationalTruth.BinTag_d(tr,p,s,f) → s∈L ∧
      ∃ n∈ω, Formula.satisfies_isFunctionFromTo_iff(f,n,L)) ∧
    (∀ s f, RankedRelationalTruth.BinTag_d(tv,p,s,f) → s∈L ∧
      ∃ n∈ω, Formula.satisfies_isFunctionFromTo_iff(f,n,L)) ∧
    (∀ v q, SL_b_code_d(tx,p,v,q) → v∈L) ∧
    (∀ w q, SL_b_code_d(tw,p,w,q) → ∃ v u,
      kpair0_sat_l(w,v,u) ∧ v∈L ∧ u∈L) ∧
    (∀ v q, SL_b_code_d(ts,p,v,q) → v∈L)⟫

set_predicate SL_legal_raw_d / sl_legal_raw_m
    (ω μ te tr tv tn tc tx tw ts L root) in M using I, Z.1, Z :=
  ⟪∃ N, root∈N ∧ SL_full_closed_d(tn,tc,tx,tw,ts,N) ∧
    ∀ p∈N, SL_node_names_d(ω,te,tr,tv,tx,tw,ts,L,p) ∧
      ∀ A, SL_u_code_d(tc,p,A) → ∃ ν∈μ, ∃ g,
        Formula.satisfies_isInjectionFromTo_iff(g,A,ν)⟫

/-- Actual least full support preserves every local name and width
condition. The same facts hold in the ordinary support of every
subformula root, including the lower-level sort transitions. -/
theoremₛ sl_legal_full_support_l {ω μ te tr tv tn tc tx tw ts L root U}
    (hU : M.TransitiveSet U) (hr : M.mem root U)
    (legal : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L root) :
    ∃ N, M.MemberSubset N U ∧ M.mem root N ∧ SL_full_closed_d tn tc tx tw ts N ∧
      ∀ p, M.mem p N → SL_node_names_d Z ω te tr tv tx tw ts L p ∧
        ∀ A, SL_u_code_d tc p A → ∃ ν, M.mem ν μ ∧ ∃ g, M.IsSetInjectionFromTo I g A ν := by
  obtain_dep ⟨B,hrB,hB,hlegal⟩ := legal
  obtain_dep ⟨N,hN,hrN,hclosed,minimal⟩ := sl_full_support_exists_l Z hU hr
  have sub := sl_full_support_global_l Z hU hN minimal B hrB hr hB
  exact ⟨N,hN,hrN,hclosed,fun p hp => hlegal p (sub p hp)⟩

theoremₛ sl_legal_child_l {ω μ te tr tv tn tc tx tw ts L p q}
    (legal : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L p)
    (child : SL_full_child_d tn tc tx tw ts p q) :
    SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L q := by
  obtain_dep ⟨N,hp,hN,hlegal⟩ := legal
  exact ⟨N,hN p hp q child,hN,hlegal⟩

/-- Each legal ordinary support is bounded by the same genuine
transitive ambient set as the original root. -/
theoremₛ sl_legal_ordinary_support_l {ω μ te tr tv tn tc tx tw ts L root U Hull N}
    (hU : M.TransitiveSet U) (hr : M.mem root U)
    (hHull : M.TransitiveSet Hull) (hrH : M.mem root Hull)
    (support : SL_exact_support_d tn tc tx tw Hull root N)
    (legal : SL_legal_raw_d Z ω μ te tr tv tn tc tx tw ts L root) :
    M.MemberSubset N U ∧
      ∀ p, M.mem p N → SL_node_names_d Z ω te tr tv tx tw ts L p ∧
        ∀ A, SL_u_code_d tc p A → ∃ ν, M.mem ν μ ∧ ∃ g, M.IsSetInjectionFromTo I g A ν := by
  obtain_dep ⟨N0,hN0,hr0,hclosed0,hlegal⟩ := sl_legal_full_support_l Z hU hr legal
  obtain_dep ⟨_,_,_,min⟩ := sl_ordinary_support_global_l Z hHull hrH support
  have sub := min N0 hr0 (fun p hp q hq => hclosed0 p hp q (Or.inl hq))
  exact ⟨fun p hp => hN0 p (sub p hp),fun p hp => hlegal p (sub p hp)⟩

#print axioms sl_legal_full_support_l
#print axioms sl_legal_child_l
#print axioms sl_legal_ordinary_support_l
end YesMetaZFC.SetTheory.Internal
