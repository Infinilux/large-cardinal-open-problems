import AmorphousPregeometry
import AmorphousLabelConnection

/-! Exact Question 6.1 from Hu--Mao--Shen, *Amorphous sets and dual
Dedekind finiteness*.  The quantifiers below denote actual model-owned
sets and functions; the non-projective hypothesis is precisely §3's
negation of the existence of a nondegenerate pregeometry. -/
namespace HuMaoShen
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
include Z

set_predicate DuallyDedekindInfinite_d / duallydedekindinfinite_m (X) in M using I,Z.1 :=
  ⟪∃ f, Formula.satisfies_isFunctionFromTo_iff(f,X,X) ∧
    Formula.satisfies_isSurjectiveOnto_iff(f,X,X) ∧ ¬ Formula.satisfies_isInjective_iff(f)⟫

/-- The final bridge uses a single actual pair as parameter, making both A
and any alleged noninjective surjection ordinal definable from it. -/
theorem nonprojective_power_dually_dedekind_finite {ω A X : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A)
    (hX : M.IsPowerSetOf X A) (hn : ¬ ProjectiveType_d Z ω A) :
    ¬ DuallyDedekindInfinite_d Z X := by
  rintro ⟨f,hf,honto,hninj⟩
  obtain ⟨P,hP⟩ := I.total A f
  obtain ⟨hAo,hfo⟩ := ob_pair_components_l Z P (ob_parameter_l Z P) hP
  have hdeg := not_projective_implies_degenerate Z hw hA hAo hn
  exact hninj (degenerate_surjective_injective Z hw hA hAo hfo hX hf honto hdeg)

/-- Question 6.1, affirmative: a model-internal amorphous set whose
actual powerset is dually Dedekind infinite admits a nondegenerate
pregeometry in the literal source sense. -/
theorem question6_1 {ω A X : M.Domain}
    (hw : M.IsOmega ω) (hA : Amorphous_d Z ω A)
    (hX : M.IsPowerSetOf X A) (hinf : DuallyDedekindInfinite_d Z X) :
    ProjectiveType_d Z ω A :=
  Classical.byContradiction (fun hn =>
    nonprojective_power_dually_dedekind_finite Z hw hA hX hn hinf)

end HuMaoShen

#print axioms HuMaoShen.nonprojective_power_dually_dedekind_finite
#print axioms HuMaoShen.question6_1
