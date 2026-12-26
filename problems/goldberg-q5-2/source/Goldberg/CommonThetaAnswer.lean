import Goldberg.MarkedBerkeleyQuotient
import Goldberg.QuotientCommonTheta
import Goldberg.ClosedParameterAnswer

/-! # From the actual common Scott threshold to ω-club atomicity

The uniform threshold is chosen before δ. Only the upward half of the
joint witness is needed: take γ = ω and use its pointwise fullness on
one low member of the actual Scott type. This gives the eventual theorem
directly from rank Berkeley. For the existential theorem below the
separate unbounded-regulars input is still explicit. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Convert the cardinal-and-critical-point formulation to the internal
formula used by the common-threshold argument. In particular, ω < Λ
is derived, rather than an extra assumption. -/
theorem ordinary_of_rankBerkeley {ω Λ : M.Domain}
    (hw : M.IsOmega ω) (rb : RankBerkeley z ω Λ) : OrdinaryRankBerkeley J ω Λ := by
  let kp := ZF.modelsKP z
  have ol := rb.cardinal.1
  have wl : M.mem ω Λ := by
    obtain ⟨γ,gl⟩ := rb.nonzero
    obtain ⟨ρ,orho,lr,wr⟩ := ordinal_above_pair z ol (hw.isOrdinal kp)
    obtain ⟨V,c,R,g,k,k',h⟩ := rb.atHeight γ ρ gl orho (.inr lr)
    have tr := v_transitive_l J h.rank
    have wv := ZF.v_ordinal_mem_l J z h.rank wr
    have no (fixk : Rd_entry_d k k g) : False := by
      have eq := h.map.1.1.1.2 k k' k h.critical fixk
      exact KP.mem_irrefl_d kp k (eq ▸ h.moved)
    rcases KP.ordinal_trichotomy_l kp (ol.mem h.upper) (hw.isOrdinal kp) with eq | kw | wk
    · exact (no (eq.symm ▸ h.map.omega_l J z hw tr tr h.source h.source wv)).elim
    · exact (no (h.map.natural_l z hw tr tr h.source h.source wv k kw)).elim
    · exact ol.transitive k h.upper ω wk
  refine ⟨ol,wl,?_⟩
  intro γ gl α V la hv
  obtain ⟨W,c,R,g,k,k',h⟩ := rb.atHeight γ α gl (v_ordinal_l J hv) (.inr la)
  obtain rfl := ZF.v_unique_l J z h.rank hv
  exact ⟨c,R,g,k,k',h.source,h.map,h.lower,h.upper,h.critical,h.moved,ol.mem h.upper,h.fixed⟩

/-- Choose a single θ above ω and instantiate its closure on the same
low representative at every required source height. -/
theorem uniform_closed_of_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ θ, M.IsLimitOrdinal θ ∧ M.mem ω θ ∧ UniformClosedRepresentatives z ω θ := by
  obtain ⟨θ,W,wt,lt,rw,common⟩ := quotient_common_theta z hw rb (hw.isOrdinal (ZF.modelsKP z))
  refine ⟨θ,lt,wt,?_⟩
  intro δ wd _ reg X S F P Q p pow hq
  have exactQ : ExactQuotient J ω δ P F Q := ⟨X,S,(presented_iff J).mpr p,pow,hq⟩
  obtain ⟨ρ,T,typ,_⟩ := scottType_exists J z Q
  obtain ⟨_,⟨Y,yt,yw,bij⟩,joint⟩ := common δ P F Q wd reg exactQ ρ T typ
  obtain ⟨f,hf⟩ := bij
  refine ⟨Y,W,rw,yw,⟨f,hf.1.1,hf.2⟩,?_⟩
  intro ν V tv lim rank _
  obtain ⟨μ,H,c,d,R,U,g,θ',rh,src,dst,map,_,et,rise,_,full⟩ :=
    (joint ω wt ν V tv lim rank).1.1
  obtain ⟨Y',ey,fy⟩ := full Y yt
  exact ⟨μ,H,c,d,R,U,g,θ',Y',rh,src,dst,map,et,rise,ey,fy⟩

/-- Every sufficiently large regular cardinal satisfies the claimed
atomicity, with properness and the exact internally generated filter. -/
theorem eventual_of_ordinary_rankBerkeley {ω lam : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) :
    ∃ a, M.IsOrdinal a ∧ ∀ δ, M.mem a δ → M.IsRegularCardinal J δ →
      M.mem ω δ ∧ AnswerAt J ω δ := by
  obtain ⟨_,lt,_,uniform⟩ := uniform_closed_of_rankBerkeley z hw rb
  exact eventual_of_uniform_closed z Classical.em hw lt.1 uniform

theorem eventual_of_rankBerkeley {ω Λ : M.Domain}
    (hw : M.IsOmega ω) (rb : RankBerkeley z ω Λ) :
    ∃ a, M.IsOrdinal a ∧ ∀ δ, M.mem a δ → M.IsRegularCardinal J δ →
      M.mem ω δ ∧ AnswerAt J ω δ :=
  eventual_of_ordinary_rankBerkeley z hw (ordinary_of_rankBerkeley z hw rb)

theorem question_of_rankBerkeley_and_regulars {ω Λ : M.Domain}
    (hw : M.IsOmega ω) (rb : RankBerkeley z ω Λ) (regulars : UnboundedRegulars z) :
    ∃ δ, M.mem ω δ ∧ M.IsRegularCardinal J δ ∧ AnswerAt J ω δ := by
  obtain ⟨a,oa,all⟩ := eventual_of_rankBerkeley z hw rb
  obtain ⟨δ,ad,reg⟩ := regulars a oa
  exact ⟨δ,(all δ ad reg).1,reg,(all δ ad reg).2⟩

end Goldberg.Internal
