import Goldberg.Q52SampleMeasure
import Goldberg.Q52ClubCompleteness

/-! Combine the independent proofs of atomicity, sample completeness,
and fine-source normalization. The target here is existence of normal
measures at arbitrarily high ordinals, not weak Mahloness. -/
set_option autoImplicit false
set_option warningAsError true

namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.FilterZF
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Actual nonprincipal complete measures exist above every ordinal.
The original measurable ultrafilter is well-founded for all
internal ordinal ranges, not merely the range of its own carrier. -/
theorem unbounded_wellfounded_measurables_of_rankBerkeley
    {ω lam b : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) :
    ∃ μ U, M.mem b μ ∧ M.mem lam μ ∧ M.IsInfiniteCardinal J ω μ ∧
      Maximal_d (ℳ := M) μ U ∧ OrdComplete z μ U ∧ Nonprincipal μ U ∧
      ∀ ξ, M.IsOrdinal ξ → ReducedWellFoundedOn z μ ξ U := by
  obtain ⟨c,oc,lc,full⟩ := eventual_full_filter_wellfounded_of_rankBerkeley z hw rb
  obtainₛ P,hP := ⟪{c,ω}⟫
  obtain ⟨a,oa,ba,upper⟩ := ordinal_member_bound z ob P
  have ca := upper c ((hP c).mpr (.inl rfl)) oc
  have wa := upper ω ((hP ω).mpr (.inr rfl)) (hw.isOrdinal (ZF.modelsKP z))
  obtain ⟨η,aη,oη,asc⟩ := asc_unbounded_of_ordinary z hw rb oa
  have bη := oη.transitive a aη b ba
  have cη := oη.transitive a aη c ca
  have wη := oη.transitive a aη ω wa
  obtain ⟨d,od,atomic⟩ := eventual_answer_of_rankBerkeley z hw rb
  obtainₛ Q,hQ := ⟪{d,d}⟫
  obtain ⟨e,oe,ηe,up⟩ := ordinal_member_bound z oη Q
  have de := up d ((hQ d).mpr (.inl rfl)) od
  obtain ⟨δ,eδ,reg⟩ := unbounded_regulars_of_rankBerkeley z hw rb e oe
  have δo := reg.1.1
  have dδ := δo.transitive e eδ d de
  obtain ⟨wδ,X,S,F,p,proper,atom⟩ := atomic δ dδ reg
  have ηδ := δo.transitive e eδ η ηe
  obtain ⟨μ,W,sub,inf,ult,compl,free⟩ := measurable_of_atomic_complete_samples z hw wη oη reg
    p proper atom (sampleFilter_etaComplete_of_asc z hw wδ oη asc reg
      (δo.transitive η ηδ) p)
  have cμ := sub c cη
  exact ⟨μ,W,sub b bη,inf.1.1.transitive c cμ lam lc,inf,ult,compl,free,
    full μ W cμ inf.1.1 ult.1 ult.2.1 compl⟩

/-- In particular there are arbitrarily high regular cardinals with
normal measures containing all ordinary internal clubs. This is
not a claim that those measures concentrate on regular cardinals. -/
theorem unbounded_normal_measures_of_rankBerkeley
    {ω lam b : M.Domain} (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam)
    (ob : M.IsOrdinal b) :
    ∃ μ U, M.mem b μ ∧ M.mem lam μ ∧ M.IsRegularCardinal J μ ∧
      Maximal_d (ℳ := M) μ U ∧ OrdNormal z μ U ∧
      (∀ C, Oc_club_d μ C → M.mem C U) := by
  obtain ⟨μ,W,bμ,lμ,inf,ult,compl,free,full⟩ :=
    unbounded_wellfounded_measurables_of_rankBerkeley z hw rb ob
  obtain ⟨regμ,U,uult,norm,clubs⟩ := wellfounded_measurable_normal_measure z hw inf
    ult compl free (full μ inf.1.1)
  exact ⟨μ,U,bμ,lμ,regμ,uult,norm,clubs⟩

#print axioms unbounded_wellfounded_measurables_of_rankBerkeley
#print axioms unbounded_normal_measures_of_rankBerkeley
end Goldberg.Internal
