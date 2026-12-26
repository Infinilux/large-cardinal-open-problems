import Goldberg.JointClub
import Goldberg.CriticalRegular

/-! Goldberg's uniform small-parameter budget in internal ZF.
The calibrated supply is derived, not assumed. A single eventual
rank-Berkeley parameter suffices as an anchor; if none exists the
small-parameter conclusion is vacuous. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- A tail-closed parameter supplies regular critical points above each
γ<λ, not merely a cardinal at one previously selected embedding. -/
theorem regulars_below_tailClosed {ω lam A : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam)
    (ha : TailClosedRankBerkeley J ω lam A) :
    ∀ γ, M.mem γ lam → ∃ k, M.mem γ k ∧ M.mem k lam ∧ M.IsCofinality J k k := by
  obtain ⟨ζ,oζ,closed⟩ := ha
  intro γ hγ
  obtain ⟨α,V,hV,lim,aV,_,lamV,ζV⟩ :=
    limit_rank_for_parameters z (A := A) (ρ := ω) (lam := lam) (ζ := ζ)
  obtain ⟨c,R,g,_,k,k',src,map,_,_,γk,klam,crit,moved,ok,fixed⟩ :=
    closed γ hγ α V (ZF.v_ordinal_height_l z hV oζ ζV) (ZF.v_ordinal_height_l z hV ol lamV) lim hV aV
  exact ⟨k,γk,klam,critical_regular z hw hV lim src map ok ⟨γ,γk⟩ crit moved fixed⟩

/-- A joint closure point for one eligible type above its rank
is already almost supercompact in the limit-layer sense of Lemma 2.11.
Its cofinality can be prescribed without AC. -/
theorem calibrated_of_eligible {ω lam T k : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam) (ωl : M.mem ω lam)
    (eligible : EligibleType J ω lam T) (reg : M.IsCofinality J k k) :
    ∃ κ, AscLimit J ω κ ∧ M.IsCofinality J k κ := by
  obtainₛ S,hS := ⟪{T,T}⟫
  have all : ∀ U, M.mem U S → EligibleType J ω lam U := fun U hU =>
    ((hS U).mp hU).elim (fun e => e.symm ▸ eligible) (fun e => e.symm ▸ eligible)
  obtainₛ P,hP := ⟪{ω,T}⟫
  obtain ⟨b,W,bW,pW⟩ := ZF.v_cover_l J z P
  have tr := v_transitive_l J bW
  have ωW := tr P pW ω ((hP ω).mpr (.inl rfl))
  have tW := tr P pW T ((hP T).mpr (.inr rfl))
  obtain ⟨κ,bκ,cf,joint⟩ := common_joint_closure z hw ol ωl all (v_ordinal_l J bW) reg
  refine ⟨κ,?_,cf⟩
  intro ξ ξκ α V A κα rank lim aV
  have row := joint ξ ξκ T ((hS T).mpr (.inl rfl))
  have bα := lim.1.transitive κ κα b bκ
  have WV := ZF.v_mono_l J z bW rank (lim.1.transitive b bα)
  have ξV := ZF.v_ordinal_mem_l J z rank (lim.1.transitive κ κα ξ ξκ)
  exact (jointGamma_at z row κα lim rank (WV ω ωW) ξV (WV T tW)).2 A aV

/-- Cofinality-calibrated supply at *every ordinal* below λ, using a
larger actual regular critical point and a closed Scott-type anchor. -/
theorem calibrated_supply_of_tailClosed {ω lam A : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam) (ωl : M.mem ω lam)
    (closed : TailClosedRankBerkeley J ω lam A) :
    ∀ γ, M.mem γ lam → ∃ κ, AscCalibrated J ω γ κ := by
  obtain ⟨ρ,T,type,_⟩ := scottType_exists J z A
  have eligible : EligibleType J ω lam T := ⟨A,ρ,closed,type⟩
  intro γ γl
  obtain ⟨k,γk,_,reg⟩ := regulars_below_tailClosed z hw ol closed γ γl
  obtain ⟨κ,asc,cf⟩ := calibrated_of_eligible z hw ol ωl eligible reg
  exact ⟨κ,asc,k,cf,reg.1.1.transitive γ γk⟩

/-- One actual rank bounds an equinumerous representative of every
eventually closed rank-Berkeley parameter, with no external ASC supply
hypothesis and no assumption that the model is well-founded. -/
theorem uniform_small_parameters {ω lam : M.Domain}
    (hw : M.IsOmega ω) (ol : M.IsOrdinal lam) (ωl : M.mem ω lam) :
    ∃ ρ W, V_d J ρ W ∧ ∀ A, TailClosedRankBerkeley J ω lam A →
      ∃ Y, M.mem Y W ∧ M.Equinumerous J Y A := by
  by_cases h : ∃ A, TailClosedRankBerkeley J ω lam A
  · obtain ⟨A,ha⟩ := h
    exact uniform_small_of_asc_supply z hw ol ⟨ω,ωl⟩ Classical.em
      (calibrated_supply_of_tailClosed z hw ol ωl ha)
  · obtain ⟨W,hW⟩ := ZF.v_exists_l J z ol
    exact ⟨lam,W,hW,fun A hA => (h ⟨A,hA⟩).elim⟩

end Goldberg.Internal
