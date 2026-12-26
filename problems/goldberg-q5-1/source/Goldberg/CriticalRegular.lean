import Goldberg.ReflectedRankRestriction
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! Critical points of actual elementary graphs on limit ranks are
internally regular. No well-foundedness or choice assumption on the
ambient model. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

set_predicate CofinalCover / cofinalCover_m (k R) in M :=
  ⟪∀ x ∈ k, ∃ y ∈ R, x ∈ y⟫

theorem critical_regular
    {ω α V c C g k k' : M.Domain} (hw : M.IsOmega ω)
    (hv : V_d J α V) (lim : M.IsLimitOrdinal α)
    (src : Smem_d J c V C) (map : Smap_d J ω c c V V g)
    (ok : M.IsOrdinal k) (ne : ∃ x, M.mem x k)
    (crit : Rd_entry_d k k' g) (moved : M.mem k k')
    (fixed : ∀ x, M.mem x k → Rd_entry_d x x g) : M.IsCofinality J k k := by
  have tr := v_transitive_l J hv
  have kl := critical_limit z hw tr src map ok ne crit moved fixed
  obtain ⟨μ,cf⟩ := ZF.cofinality_exists_l J z kl
  rcases cf.minimal (kl.hasCofinalOrdinalSequence_self z J) with e | mk
  · exact e ▸ cf
  exfalso
  obtain ⟨f,co⟩ := cf.hasCofinalSequence
  obtain ⟨R,ran,un⟩ := co.isLimit.2.2
  have fn := co.isSetFunctionFromTo
  have Rsub : M.MemberSubset R k := fun x hx => by
    obtain ⟨i,ix⟩ := (ran x).mp hx
    exact fn.output_mem_of_pairMember ix
  have kV := map.1.1.input_mem_of_pairMember crit
  have RV := v_subset_mem_l J hv kV Rsub
  have fV : M.mem f V := v_relation_mem_l J hv lim kV (fun p hp => by
    obtain ⟨i,x,pair⟩ := fn.1.1 p hp
    have ix : M.PairMember J i x f := ⟨p,pair,hp⟩
    exact ⟨i,ok.transitive μ mk i (fn.input_mem_of_pairMember ix),x,fn.output_mem_of_pairMember ix,pair⟩)
  obtain ⟨R',_,r⟩ := map.1.1.2.2 R RV
  obtain ⟨f',_,e⟩ := map.1.1.2.2 f fV
  have bounded : GraphDelta0 g := graphDelta0_of_smap z hw tr tr src src map
  have fr : M.IsSetFunctionFromTo J f μ R := ⟨fn.1,fn.2.1,fun i hi => by
    obtain ⟨x,_,ix⟩ := fn.2.2 i hi
    exact ⟨x,(ran x).mpr ⟨i,ix⟩,ix⟩⟩
  have onto : Onto0 (M := M) μ R f := fun x hx => by
    obtain ⟨i,ix⟩ := (ran x).mp hx
    exact ⟨i,fn.input_mem_of_pairMember ix,ix⟩
  have full := graphFull_of_smap_surjection z tr map bounded (fixed μ mk) r e
    (fn0_of_function_l (ZF.modelsKP z) fr) onto
    (fun i hi => ⟨i,hi,fixed i (ok.transitive μ mk i hi)⟩)
  let env (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b),fun _ => a⟩
  have law := bounded (cofinalCover_m (.bound 0) (.bound 1))
    (.forallMem _ (.existsMem _ (.mem ..))) (by decide)
    (env k R) (env k' R') (Fin.cases crit (fun _ => r))
  rw [cofinalCover_sat_l,cofinalCover_sat_l] at law
  have cofinal : CofinalCover (M := M) k R := fun x hx => (un x).mp hx
  obtain ⟨y',hy',ky'⟩ := law.mp cofinal k moved
  obtain ⟨y,hy,yy'⟩ := full y' hy'
  have eq := map.1.1.1.2 y y' y yy' (fixed y (Rsub y hy))
  exact KP.mem_irrefl_d (ZF.modelsKP z) k (ok.transitive y (Rsub y hy) k (eq ▸ ky'))

end Goldberg.Internal
