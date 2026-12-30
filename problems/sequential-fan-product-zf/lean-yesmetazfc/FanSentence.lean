import FanConclusion

namespace SequentialFan
open YesMetaZFC.SetTheory InnerModel Definitional.Project Descriptive Topology
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate ProductTop_d / productTop_m (X Y τ σ Q T) in M using Z,I :=
  ⟪Formula.satisfies_isCartesianProduct_iff(Q,X,Y) ∧
      ∀ W, W∈T ↔ ProdOpen_d(X,Y,τ,σ,Q,W)⟫

set_predicate Q320_d / q320_m (ω) in M using Z,I :=
  ⟪∃ X Y τ σ Q T, top_sat_l(X,τ) ∧ top_sat_l(Y,σ) ∧ top_sat_l(Q,T) ∧
    Hausdorff_d(X,τ) ∧ Hausdorff_d(Y,σ) ∧ ProductTop_d(X,Y,τ,σ,Q,T) ∧
    LocSeqCompact_d(ω,X,τ) ∧ Sequential_d(ω,X,τ) ∧ Sequential_d(ω,Y,σ) ∧
      ¬ Sequential_d(ω,Q,T)⟫

theorem problem3_20_formula {ω B ν : M.Domain} (hw : M.IsOmega ω)
    (h : Russell_d Z ω B ν) : Q320_d Z ω := by
  obtain ⟨X,Y,τ,σ,Q,T,hX,hY,hQ,hHX,hHY,hprod,hlocal,hSX,hSY,hnot⟩ := problem3_20 Z hw h
  exact ⟨X,Y,τ,σ,Q,T,hX,hY,hQ,hHX,hHY,⟨hprod.points,hprod.opens⟩,hlocal,hSX,hSY,hnot⟩

/-- The exact ZF bridge from a Russell family to the desired counterexample.
The antecedent is relatively consistent by the known second Cohen model,
not by assuming any choice principle inside that model. -/
set_predicate RussellToQ320_d / russellToQ320_m () bound in M using Z,I :=
  ⟪∀ ω B ν, Formula.satisfies_isOmega_iff(ω) → Russell_d(ω,B,ν) → Q320_d(ω)⟫

noncomputable def russellToQ320Sentence : Sentence := ⟨russellToQ320_m,russellToQ320_m_freeClosed⟩

omit Z
theorem russellToQ320_models (Z : M.Models ZF) : M.SatisfiesSentence russellToQ320Sentence := by
  intro free
  exact (russellToQ320_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω B ν hw h => problem3_20_formula Z hw h)

theorem russellToQ320_derives_ZF : Derives ZF russellToQ320Sentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact russellToQ320_models hN

#print axioms russellToQ320_derives_ZF
#print axioms Fan.top
#print axioms Fan.hausdorff
#print axioms Fan.sequential
#print axioms Fan.compact
#print axioms Fan.local_compact
#print axioms Russell.partial_range_fin
#print axioms ProductTopology.top

end SequentialFan
