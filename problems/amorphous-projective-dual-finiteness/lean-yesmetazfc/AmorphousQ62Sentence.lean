import AmorphousQ62Family
import AmorphousProjectiveConverse
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! Negative answer to the original consistency question. The only
remaining imported mathematical direction is the source's Theorem 3.2,
which is separately formalized by AmorphousProjectiveConverse. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

/-- A gap between the first and second powers of an amorphous set is
impossible, since the second requires a projective geometry and the
latter already forces the first to be dually Dedekind infinite. -/
theorem no_power_square_gap {ω A X Y : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A)
    (hX : M.IsPowerSetOf X A) (hY : M.IsCartesianProduct I Y X X)
    (hinf : DuallyDedekindInfinite_d Z Y) : DuallyDedekindInfinite_d Z X :=
  projective_type_implies_power_dually_dedekind_infinite Z hw
    (projective_of_square_dually_dedekind_infinite Z hw hA hX hY hinf) hX

/-- The particular gap at index one already refutes the complete family. -/
theorem question6_2 {ω : M.Domain} (hw : M.IsOmega ω) :
    ¬ Q62Family_d Z ω := by
  intro h
  obtain ⟨A,X,Y,hA,hX,hY,hfin,hinf⟩ := q62_family_first_gap Z hw h
  exact hfin (no_power_square_gap Z hw hA hX hY hinf)

set_predicate Q62_d / q62_m () bound in M using Z,I :=
  ⟪∀ ω, Formula.satisfies_isOmega_iff(ω) → ¬ q62family_sat_l(ω)⟫

noncomputable def q62Sentence : Sentence := ⟨q62_m,q62_m_freeClosed⟩

omit Z
theorem q62_models (Z : M.Models ZF) :
    M.SatisfiesSentence q62Sentence := by
  intro free
  exact (q62_sat_l Z Z.1 ⟨Fin.elim0,free⟩).mpr
    (fun ω hw => question6_2 Z hw)

/-- The negative answer is derivable in first-order ZF. -/
theorem q62_derives_ZF : Derives ZF q62Sentence := by
  apply FirstOrderSemantics.complete_l
  · apply YesMetaZFC.Logic.FirstOrder.Derives.theory_axiom
    exact ⟨Axioms.extensionality,.extensionality,rfl⟩
  · intro N hN
    exact q62_models hN

end HuMaoShen

#print axioms HuMaoShen.no_power_square_gap
#print axioms HuMaoShen.question6_2
#print axioms HuMaoShen.q62_models
#print axioms HuMaoShen.q62_derives_ZF
