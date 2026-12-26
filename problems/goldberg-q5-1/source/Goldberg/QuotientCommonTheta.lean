import Goldberg.CommonScottTheta
import Goldberg.BerkeleyQuotient

/-! The uniform θ applies to the *actual* Quotient over [δ]^ω.
All regular δ and all their exact Scott types use the same θ. The
upward witness is a single actual graph simultaneously full on every
member of that Scott type; the downward parameter-in-range witnesses
are actual graphs with limit source heights below θ. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- Given ordinary rank Berkeley alone, choose the common θ before δ.
The exact Scott family lies in Vθ and is nonempty, so it yields a low
representative with an actual bijection to the exact quotient. -/
theorem quotient_common_theta {ω lam b : M.Domain}
    (hw : M.IsOmega ω) (rb : OrdinaryRankBerkeley J ω lam) (ob : M.IsOrdinal b) :
    ∃ θ W, M.mem b θ ∧ M.IsLimitOrdinal θ ∧ V_d J θ W ∧
      ∀ δ P F Q, M.mem ω δ → M.IsRegularCardinal J δ → ExactQuotient J ω δ P F Q →
      ∀ ρ T, ScottType J Q ρ T →
        M.mem T W ∧ (∃ Y, M.mem Y T ∧ M.mem Y W ∧ M.Equinumerous J Y Q) ∧
        ∀ γ, M.mem γ θ → ∀ ν V, M.mem θ ν → M.IsLimitOrdinal ν → V_d J ν V →
          JointExtendibilityAt J ω T γ θ ν V ∧
          (M.mem Q V → ParamExtendibilityAt J ω Q γ θ ν V) := by
  obtain ⟨S,hS⟩ := eligible_types_set z hw rb.1 rb.2.1
  obtainₛ B,hB := ⟪{ω,S}⟫
  obtain ⟨r,U,hU,bU⟩ := ZF.v_cover_l J z B
  have tr := v_transitive_l J hU
  have ωU := tr B bU ω ((hB ω).mpr (.inl rfl))
  have sU := tr B bU S ((hB S).mpr (.inr rfl))
  obtainₛ D,hD := ⟪{r,r}⟫
  obtain ⟨h,oh,bh,upper⟩ := ordinal_member_bound z ob D
  have rh := upper r ((hD r).mpr (.inl rfl)) (v_ordinal_l J hU)
  obtain ⟨k,cf⟩ := ZF.cofinality_exists_l J z (hw.isLimitOrdinal (ZF.modelsKP z))
  obtain ⟨θ,hθ,kθ,joint⟩ := common_joint_closure z hw rb.1 rb.2.1
    (fun T ht => (hS T).mp ht) oh (cf.isRegularCardinal z J)
  obtain ⟨_,co⟩ := kθ.hasCofinalSequence
  have lim := co.isLimitOrdinal
  obtain ⟨W,w⟩ := ZF.v_exists_l J z lim.1
  have rθ := lim.1.transitive h hθ r rh
  have UW := ZF.v_mono_l J z hU w (lim.1.transitive r rθ)
  have trW := v_transitive_l J w
  refine ⟨θ,W,lim.1.transitive h hθ b bh,lim,w,fun δ P F Q wd reg quot ρ T typ => ?_⟩
  have qClosed := (quotientScott_tailClosed z hw rb wd reg quot typ).1
  have tS := (hS T).mpr ⟨Q,ρ,qClosed,typ⟩
  have tW := UW T (tr S sU T tS)
  obtain ⟨Vρ,vρ,exactT⟩ := typ.2
  obtain ⟨Y,sub,equi⟩ := low_equinumerous_of_scottBound J z vρ typ.1.1
  have yT := (exactT Y).mpr ⟨sub,equi⟩
  refine ⟨tW,⟨Y,yT,trW T tW Y yT,equi⟩,fun γ γθ ν V θν lν v => ?_⟩
  have WV := ZF.v_mono_l J z w v (lν.1.transitive θ θν)
  have tV := WV T tW
  have γV := ZF.v_ordinal_mem_l J z v (lν.1.transitive θ θν γ γθ)
  have j := jointGamma_at z (joint γ γθ T tS) θν lν v (WV ω (UW ω ωU)) γV tV
  exact ⟨j,fun qV => paramExtendibility_of_type z hw v lν qV tV typ j.1⟩

end Goldberg.Internal
