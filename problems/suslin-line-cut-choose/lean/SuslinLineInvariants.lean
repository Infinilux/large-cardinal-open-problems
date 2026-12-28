import SuslinSeparationUpper

/-!
# Chiozini--Csernák--Soukup Problem 7.1 (arXiv:2510.05754v3, PDF)
The point-separating and set-membership numbers of a Suslin line are
both the initial ordinal ω₁. The proof uses genuine order-topological
ccc, nonseparability and dense linear order without endpoints. Order
completeness, part of the usual definition of a Suslin line, is not
needed by these arguments, so the result is slightly more general.
-/
namespace SuslinGames
open Set Function Cardinal Order TopologicalSpace CubeGames BaireGames
open scoped Cardinal Topology
noncomputable section

variable {A : Type} [LinearOrder A] [TopologicalSpace A] [OrderTopology A]
  [DenselyOrdered A] [NoMinOrder A] [NoMaxOrder A] [Nonempty A]

abbrev omegaOne : Ordinal.{0} := (ℵ₁ : Cardinal.{0}).ord

/-- There is one membership target, independent of the game length and
of every Seeker strategy, which defeats all countable plays. -/
lemma fixed_target (hccc : CountableChainCondition A) (hns : ¬SeparableSpace A) :
    ∃ T : Set A, ∀ α : Ordinal.{0},α<omegaOne →
      ∀ σ : Strategy A α.ToType,¬WinsMembership σ T := by
  obtain ⟨W,hW,hWn⟩ := nowhere_separable_interval hccc hns
  obtain ⟨K,hKW,hKmin⟩ := minimum_interval hW
  have hKn : NowhereSeparable K := fun U hU =>
    hWn U ⟨hU.1,hU.2.trans hKW.2⟩
  obtain ⟨T,hT,hTc⟩ := mixed_target hKW.1 (uncountable_of_nowhere hKW.1 hKn).le hKmin
  refine ⟨T,?_⟩
  intro α hα σ hwin
  have : Countable α.ToType := mk_le_aleph0_iff.1 (by
    rw [mk_toType]
    exact lt_aleph_one_iff.1 (Cardinal.lt_ord.1 hα))
  obtain ⟨h,V,hVK,hVout⟩ := terminal_interval hccc hKW.1 hKn σ
  obtain ⟨x,hxT,hxV⟩ := hT V hVK
  obtain ⟨y,hyT,hyV⟩ := hTc V hVK
  rcases hwin h with h₁|h₂
  · exact hyT (h₁ (hVout hyV))
  · exact h₂ (hVout hxV) hxT

omit [NoMinOrder A] [NoMaxOrder A] [Nonempty A] in
lemma upper_exists (hccc : CountableChainCondition A) :
    ∃ σ : Strategy A omegaOne.ToType,WinsSeparation σ := by
  exact ⟨rayStrategy,rayStrategy_wins hccc (by rw [mk_toType,card_ord]; exact aleph0_lt_aleph_one)⟩

lemma ps_eq_omega_one (hccc : CountableChainCondition A) (hns : ¬SeparableSpace A) :
    ps A=omegaOne := by
  obtain ⟨σ,hσ⟩ := upper_exists hccc
  have hu : omegaOne∈{α | ∃ σ : Strategy A α.ToType,WinsSeparation σ} := ⟨σ,hσ⟩
  obtain ⟨T,hT⟩ := fixed_target hccc hns
  unfold ps
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) hu)
  apply le_of_not_gt
  intro he
  obtain ⟨τ,hτ⟩ := csInf_mem ⟨_,hu⟩
  exact hT _ he τ (separation_wins_membership τ hτ T)

lemma sm_eq_omega_one (hccc : CountableChainCondition A) (hns : ¬SeparableSpace A) :
    sm A=omegaOne := by
  obtain ⟨σ,hσ⟩ := upper_exists hccc
  have hu : ∀ T : Set A,omegaOne∈{α | ∃ σ : Strategy A α.ToType,WinsMembership σ T} :=
    fun T=>⟨σ,separation_wins_membership σ hσ T⟩
  have hle : ∀ T : Set A,smTarget A T≤omegaOne :=
    fun T=>csInf_le (OrderBot.bddBelow _) (hu T)
  obtain ⟨T,hT⟩ := fixed_target hccc hns
  have he : smTarget A T=omegaOne := by
    apply le_antisymm (hle T)
    apply le_of_not_gt
    intro h
    obtain ⟨τ,hτ⟩ := csInf_mem ⟨_,hu T⟩
    exact hT _ h τ hτ
  have hb : BddAbove (range (smTarget A)) := ⟨_,by rintro α ⟨Y,rfl⟩; exact hle Y⟩
  unfold sm
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro α ⟨Y,rfl⟩
    exact hle Y
  · rw [←he]
    exact le_csSup hb (mem_range_self T)

/-- Full Problem 7.1, for the usual order topology and hypotheses of
a (conditionally complete) Suslin line; no additional set axiom. -/
theorem problem71 (hccc : CountableChainCondition A) (hns : ¬SeparableSpace A) :
    ps A=omegaOne ∧ sm A=omegaOne :=
  ⟨ps_eq_omega_one hccc hns,sm_eq_omega_one hccc hns⟩

#print axioms problem71
#print axioms terminal_interval
#print axioms countable_distributivity
#print axioms mixed_target
#print axioms rayStrategy_wins

end
end SuslinGames
