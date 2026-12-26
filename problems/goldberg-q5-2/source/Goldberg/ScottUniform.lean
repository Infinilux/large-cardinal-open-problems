import Goldberg.ScottLemma211
import YesMetaZFC.Model.SetTheory.LevyReflection

/-! The uniform Scott-rank budget of the proof of Theorem 2.9.
The cofinality-calibrated almost-supercompact supply is a named remaining
large-cardinal input; the set-sized collection and the bound independent
of the parameter are proved in internal ZF. -/
set_option autoImplicit false
namespace Goldberg.Internal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate AscLimit / ascLimit_m[𝒞] (ω κ) in M using I :=
  ⟪∀ ξ ∈ κ, ∀ α V A, κ ∈ α → v_sat_l(α,V) → Formula.satisfies_isLimitOrdinal_iff(α) →
    A ∈ V → ∃ β U c d R T g B, β ∈ κ ∧ v_sat_l(β,U) ∧ Formula.satisfies_isLimitOrdinal_iff(β) ∧
      smem_sat_l(c,U,R) ∧ smem_sat_l(d,V,T) ∧ smap_sat_l(ω,c,d,U,V,g) ∧
      rd_entry0_sat_l(ξ,ξ,g) ∧ rd_entry0_sat_l(B,A,g)⟫

set_predicate AscCalibrated / ascCalibrated_m[𝒞] (ω k κ) in M using I :=
  ⟪AscLimit(ω,κ) ∧ (∃ cf, Formula.satisfies_isCofinality_iff(cf,κ) ∧ k ⊆ cf)⟫

set_predicate AscCalibratedBound / ascCalibratedBound_m[𝒞] (ω k b) in M using I :=
  ⟪Formula.satisfies_isOrdinal_iff(b) ∧ ∃ κ ∈ b, AscCalibrated(ω,k,κ)⟫

variable (z : M.Models ZF)
local notation "J" => kp_pair_l (ZF.modelsKP z)

/-- The calibration supply has a uniform ordinal bound by actual ZF
Collection, even though choosing one cardinal for each k is not assumed. -/
theorem uniform_asc_budget {ω lam : M.Domain}
    (h : ∀ k, M.mem k lam → ∃ κ, AscCalibrated J ω k κ) :
    ∃ ρ, M.IsOrdinal ρ ∧ ∀ k, M.mem k lam →
      ∃ κ, M.mem κ ρ ∧ AscCalibrated J ω k κ := by
  have witnesses : ∀ k, M.mem k lam → ∃ b, AscCalibratedBound J ω k b := by
    intro k hk
    obtain ⟨κ,hκ⟩ := h k hk
    obtain ⟨cf,cof,_⟩ := hκ.2
    obtain ⟨f,hf⟩ := cof.hasCofinalSequence
    obtainₛ b,hb := ⟪succₛ(κ)⟫
    exact ⟨b,KP.successor_isOrdinal (ZF.modelsKP z) hf.isLimitOrdinal.1 hb,
      κ,hb.predecessor_mem,hκ⟩
  obtainₛ (via [witnesses]) U,hU := ⟪∀ k ∈ lam, ∃ b ∈ U, AscCalibratedBound(ω,k,b)⟫ using J
  obtainₛ D,hD := ⟪b ∈ U | Formula.satisfies_isOrdinal_iff(b)⟫
  obtainₛ ρ,hρ := ⟪⋃D⟫
  refine ⟨ρ,Structure.IsOrdinal.of_union (ZF.modelsKP z) hρ (fun b hb => ((hD b).mp hb).2),?_⟩
  intro k hk
  obtain ⟨b,hb,ord,κ,hκ,asc⟩ := hU k hk
  exact ⟨κ,(hρ κ).mpr ⟨b,(hD b).mpr ⟨hb,ord⟩,hκ⟩,asc⟩

/-- Eventual full closure along rank-Berkeley self-embeddings. All
witnesses are actual graphs of the internal model. For the Scott-budget
step one only needs sufficiently high limit ranks, not the initial
exceptional finite heights. -/
set_predicate TailClosedRankBerkeley / tailClosedRankBerkeley_m[𝒞] (ω lam A) in M using I :=
  ⟪∃ ζ, Formula.satisfies_isOrdinal_iff(ζ) ∧ ∀ γ ∈ lam, ∀ α V, ζ ∈ α → lam ∈ α →
    Formula.satisfies_isLimitOrdinal_iff(α) → v_sat_l(α,V) → A ∈ V →
      ∃ c R g A' k k', smem_sat_l(c,V,R) ∧ smap_sat_l(ω,c,c,V,V,g) ∧
        rd_entry0_sat_l(A,A',g) ∧ GraphFull(A,A',g) ∧ γ ∈ k ∧ k ∈ lam ∧
        rd_entry0_sat_l(k,k',g) ∧ k ∈ k' ∧ Formula.satisfies_isOrdinal_iff(k) ∧
        ∀ x ∈ k, rd_entry0_sat_l(x,x,g)⟫

/-- Arbitrarily high limit rank layers exist in internal ZF. The
finite-formula reflection theorem is used here only on a trivial formula,
with a set containing all finitely many desired parameters. -/
theorem limit_rank_for_parameters {A ρ lam ζ : M.Domain} :
    ∃ α V, V_d J α V ∧ M.IsLimitOrdinal α ∧ M.mem A V ∧ M.mem ρ V ∧
      M.mem lam V ∧ M.mem ζ V := by
  obtainₛ L,hL := ⟪{A,ρ}⟫
  obtainₛ R,hR := ⟪{lam,ζ}⟫
  obtainₛ T,hT := ⟪{L,R}⟫
  obtain ⟨α,V,hV,lim,tV,_⟩ := ZF.lr_reflect_l J z (.truth : Formula 1 0) (by decide) T
  have tr := v_transitive_l J hV
  have lV := tr T tV L ((hT L).mpr (.inl rfl))
  have rV := tr T tV R ((hT R).mpr (.inr rfl))
  exact ⟨α,V,hV,lim,tr L lV A ((hL A).mpr (.inl rfl)),tr L lV ρ ((hL ρ).mpr (.inr rfl)),
    tr R rV lam ((hR lam).mpr (.inl rfl)),tr R rV ζ ((hR ζ).mpr (.inr rfl))⟩

/-- A single Vρ contains a representative of every eventually closed
rank-Berkeley parameter, given the cofinality-calibrated ASC supply.
The representative is equinumerous, not merely a code for a quotient. -/
theorem uniform_small_of_asc_supply {ω lam : M.Domain}
    (hω : M.IsOmega ω) (ol : M.IsOrdinal lam) (lne : ∃ γ, M.mem γ lam)
    (em : ∀ P : Prop, P ∨ ¬P)
    (supply : ∀ k, M.mem k lam → ∃ κ, AscCalibrated J ω k κ) :
    ∃ ρ W, V_d J ρ W ∧ ∀ A, TailClosedRankBerkeley J ω lam A →
      ∃ Y, M.mem Y W ∧ M.Equinumerous J Y A := by
  obtain ⟨ρ,oρ,budget⟩ := uniform_asc_budget z supply
  obtain ⟨W,hW⟩ := ZF.v_exists_l J z oρ
  obtain ⟨γ,hγ⟩ := lne
  refine ⟨ρ,W,hW,fun A hA => ?_⟩
  obtain ⟨ζ,oζ,closed⟩ := hA
  obtain ⟨α,V,hV,lim,aV,ρV,lamV,ζV⟩ := limit_rank_for_parameters z (A := A) (ρ := ρ) (lam := lam) (ζ := ζ)
  have lamα := ZF.v_ordinal_height_l z hV ol lamV
  have ζα := ZF.v_ordinal_height_l z hV oζ ζV
  have ρα := ZF.v_ordinal_height_l z hV oρ ρV
  obtain ⟨c,R,g,A',k,k',src,map,a,full,γk,klam,crit,moved,ok,fixed⟩ :=
    closed γ hγ α V ζα lamα lim hV aV
  obtain ⟨κ,hκ,asc,cf,cof,kcf⟩ := budget k klam
  obtain ⟨U,hU⟩ := ZF.v_exists_l J z (oρ.mem hκ)
  have κα := lim.1.transitive ρ ρα κ hκ
  obtain ⟨Y,hY,equi⟩ := scott_small_of_closed_embedding z hω hV lim src map a full crit moved ok fixed em
    ⟨γ,γk⟩ cof kcf κα hU (fun ξ α V A hξ hκα hV lim hA => asc ξ hξ α V A hκα hV lim hA)
  exact ⟨Y,ZF.v_mono_l J z hU hW (oρ.transitive κ hκ) Y hY,equi⟩

end Goldberg.Internal

