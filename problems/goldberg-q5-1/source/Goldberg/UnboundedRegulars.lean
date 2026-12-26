import Goldberg.AscCover
import Goldberg.AscProductBound

/-! Unbounded regulars from the ordinary rank-Berkeley hypothesis. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Goldberg 2.18 in the sufficient limit-ASC form: every successor
of an infinite initial ordinal α at least η has cofinality at least η.
The successor's cofinality is not assumed to be regular; it is derived
from the native cofinality theorem when used below. -/
theorem asc_successor_cofinality_bound {ω η α μ γ : M.Domain}
    (hw : M.IsOmega ω) (oe : M.IsOrdinal η) (asc : AlmostSupercompactLimit z ω η)
    (ca : M.IsInfiniteCardinal J ω α) (ea : M.MemberSubset η α)
    (succ : M.IsCardinalSuccessor J μ α) (cof : M.IsCofinality J γ μ) :
    M.MemberSubset η γ := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP z) oe cof.1.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact cof.1.1.transitive η lt
  · exfalso
    obtain ⟨f,co⟩ := cof.hasCofinalSequence
    obtain ⟨β,V,P,be,hV,prod,surj⟩ := asc_product_onto_of_short_cofinality z hw oe asc gt cof.1.1 succ.2.1 co
      (fun v vm ne => by
        obtain ⟨g,inj⟩ := ZF.cardinal_succ_bound_l J z succ vm
        exact surjection_of_injection J z Classical.em inj ne)
    exact no_onto_product_of_small_sections z hw ca succ.1 succ.2.1 oe ea
      (fun τ _ et => no_onto_of_almostSupercompactLimit z Classical.em hw oe asc be hV et) prod surj

/-- Theorem 2.20: from the ordinary rank-Berkeley hypothesis, a
regular cardinal occurs above every ordinal. No object-choice or
successor-regularity assumption is used. -/
theorem unbounded_regulars_of_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    UnboundedRegulars z := by
  intro b ob
  have ow := hw.isOrdinal (ZF.modelsKP z)
  obtainₛ P,hP := ⟪{ω,ω}⟫
  obtain ⟨a,oa,ba,up⟩ := ordinal_member_bound z ob P
  have wa := up ω ((hP ω).mpr (.inl rfl)) ow
  obtain ⟨η,ae,oe,asc⟩ := asc_unbounded_of_ordinary z hw rb oa
  obtain ⟨α,ca,ea⟩ := ZF.exists_cardinalAbove z J oe
  have we := oe.transitive a ae ω wa
  have wα := ca.1.transitive η ea ω we
  have inf : M.IsInfiniteCardinal J ω α := ⟨ca,
    ZF.exists_inclusionInjection z J (ca.1.transitive ω wα)⟩
  obtain ⟨μ,succ,_⟩ := ZF.cardinalSuccessor_existsUnique z J ca.1
  have wμ := succ.1.1.transitive α succ.2.1 ω wα
  have infμ : M.IsInfiniteCardinal J ω μ := ⟨succ.1,
    ZF.exists_inclusionInjection z J (succ.1.1.transitive ω wμ)⟩
  have lm := ZF.infiniteCardinal_isLimitOrdinal z J hw (ZF.omega_cardinal_l J z hw) infμ
  obtain ⟨γ,cf⟩ := ZF.cofinality_exists_l J z lm
  have eg := asc_successor_cofinality_bound z hw oe asc inf (ca.1.transitive η ea) succ cf
  exact ⟨γ,eg b (oe.transitive a ae b ba),cf.isRegularCardinal z J⟩

end Goldberg.Internal
