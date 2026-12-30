import AmorphousConclusion
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- Equivalence with the usual finite-or-cofinite definition, internally
and without any choice of complements. -/
theorem amorphous_iff_finite_or_cofinite {ω A : M.Domain} :
    Amorphous_d Z ω A ↔ ¬ Finite_d I ω A ∧
      (∀ U, M.MemberSubset U A → Finite_d I ω U ∨
        ∃ V, (∀ x, M.mem x V ↔ M.mem x A ∧ ¬ M.mem x U) ∧ Finite_d I ω V) := by
  constructor
  · intro h
    exact ⟨h.1,fun U hU => finite_or_cofinite Z h hU⟩
  · rintro ⟨hInf,hFC⟩
    refine ⟨hInf,?_⟩
    intro U V hUA hVA hDisj
    rcases hFC U hUA with hu | ⟨W,hW,hw⟩
    · exact Or.inl hu
    · exact Or.inr (ZF.finite_subset_l I Z hw (fun v hv =>
        (hW v).mpr ⟨hVA v hv,fun hu => hDisj v hu hv⟩))

set_predicate Q61_d / q61_m () bound in M using Z,I :=
  ⟪∀ ω, Formula.satisfies_isOmega_iff(ω) → ∀ A X,
    amorphous_sat_l(ω,A) → powerseteq_sat_l(A,X) →
      duallydedekindinfinite_sat_l(X) → projectivetype_sat_l(ω,A)⟫

noncomputable def q61Sentence : Sentence := ⟨q61_m,q61_m_freeClosed⟩

omit Z
/-- All models of ZF satisfy the actual object-language question. -/
theorem q61_models (Z : M.Models ZF) : M.SatisfiesSentence q61Sentence := by
  intro free
  exact (q61_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω hw A X hA hX hInf => question6_1 Z hw hA hX hInf)

/-- Thus it is also formally derivable in ZF (not merely in a stronger
meta-theory posed as an added set-theoretic assumption). -/
theorem q61_derives_ZF : Derives ZF q61Sentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact q61_models hN

end HuMaoShen

#print axioms HuMaoShen.amorphous_iff_finite_or_cofinite
#print axioms HuMaoShen.q61_models
#print axioms HuMaoShen.q61_derives_ZF
