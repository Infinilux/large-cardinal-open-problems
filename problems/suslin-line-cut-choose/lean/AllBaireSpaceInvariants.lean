import BaireGameGeneral

/-!
# Chiozini--Csernák--Soukup Problem 7.4 (arXiv:2510.05754v3, PDF)
Full ZFC answer for every discrete alphabet A, finite or infinite:
if |A| ≥ 2, the two ordinal-valued cut-and-choose numbers of A^ω
are the initial ordinal of max(ℵ₀, log₂ |A|). Otherwise they are zero.
-/
namespace BaireGames
open Set Function Cardinal Order CubeGames
open scoped Cardinal Topology
noncomputable section

/-- The source's cardinal logarithm: the least μ with κ≤2^μ. -/
def cardinalLog (κ : Cardinal.{0}) : Cardinal.{0} :=
  sInf {μ | κ≤2^μ}

lemma cardinalLog_property (κ : Cardinal.{0}) : κ≤2^cardinalLog κ :=
  csInf_mem (s:={μ : Cardinal.{0} | κ≤2^μ}) ⟨κ,(cantor κ).le⟩

lemma cardinalLog_le {κ μ : Cardinal.{0}} (h : κ≤2^μ) : cardinalLog κ≤μ :=
  csInf_le (OrderBot.bddBelow _) h

def boundCard (κ : Cardinal.{0}) : Cardinal.{0} :=
  max ℵ₀ (cardinalLog κ)

def boundOrd (κ : Cardinal.{0}) : Ordinal.{0} := (boundCard κ).ord

lemma boundCard_infinite (κ : Cardinal.{0}) : ℵ₀≤boundCard κ := le_max_left _ _

lemma boundCard_exp (κ : Cardinal.{0}) : κ≤2^boundCard κ :=
  (cardinalLog_property κ).trans (power_le_power_left (by simp) (le_max_right _ _))

section InfiniteLower
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]

omit [DiscreteTopology A] in
/-- The source proof only needs regular successor cardinals. Build the
stationary split inside one of them, then continuously embed its alphabet
into the original alphabet. -/
lemma infinite_lower (α : Ordinal.{0}) (ha : ℵ₀≤α.card) (hc : 2^α.card<#A) :
    ∃ T : Set (ℕ→A),∀ σ : Strategy (ℕ→A) α.ToType,¬WinsMembership σ T := by
  let c : Cardinal.{0} := 2^α.card
  let lam := Order.succ c
  let B := c.ord.ToType
  let L := lam.ord.ToType
  have hB : #B=c := by rw [Cardinal.mk_toType,Cardinal.card_ord]
  have hL : #L=lam := by rw [Cardinal.mk_toType,Cardinal.card_ord]
  have hcω : ℵ₀≤c := ha.trans (cantor α.card).le
  have hcsucc : c < lam := Order.lt_succ _
  have hLω : ℵ₀<#L := by rw [hL]; exact hcω.trans_lt hcsucc
  have : Nonempty B := mk_ne_zero_iff.1 (by rw [hB]; exact (aleph0_pos.trans_le hcω).ne')
  have : Nonempty L := mk_ne_zero_iff.1 (aleph0_pos.trans hLω).ne'
  have hreg : lam.IsRegular := isRegular_succ hcω
  have : IsRegularCardinalOrder L := ⟨by
    change Ordinal.type ((· < ·) : L→L→Prop) ≤ (Order.cof L).ord
    change Ordinal.type ((· < ·) : lam.ord.ToType→lam.ord.ToType→Prop) ≤
      (Order.cof lam.ord.ToType).ord
    rw [Ordinal.type_toType,Ordinal.cof_toType,hreg.cof_ord]⟩
  let topo : TopologicalSpace L := ⊥
  have : DiscreteTopology L := ⟨rfl⟩
  have hinter : ∀ a : L,#(Iio a) ≤ #B := by
    intro a
    have hh := mk_Iio_lt a (ord_cardinalMk (α:=L))
    rw [hL] at hh
    rw [hB]
    exact (Order.lt_succ_iff_of_not_isMax (not_isMax c)).1 hh
  obtain ⟨S₀,S₁,h₀,h₁,hs₀,hs₁,hd⟩ := successor_stationary_split hLω
    (B:=B) (by rw [hB,hL]; exact hcsucc) hinter (omegaCofinals_stationary hLω)
  let e : L ↪ A := Classical.choice ((Cardinal.le_def _ _).1
    (hL.trans_le (Order.succ_le_of_lt hc)))
  let q : (ℕ→L)→(ℕ→A) := fun x n=>e (x n)
  have hq : Continuous q := continuous_pi fun n=>
    (continuous_of_discreteTopology (f:=e)).comp (continuous_apply n)
  have hqi : Injective q := by
    intro x y he
    funext n
    exact e.injective (congrFun he n)
  refine ⟨q '' stationaryTarget S₀,?_⟩
  intro σ hσ
  have hp := pull_wins hq hqi hσ
  exact stationary_game_lower hLω (by rw [Cardinal.mk_toType]; exact ha)
    (by rw [Cardinal.mk_toType,hL]; exact hcsucc) h₀ h₁ hs₀ hs₁ hd _ hp

omit [DiscreteTopology A] in
lemma finite_lower (α : Ordinal.{0}) (ha : α.card<ℵ₀) (hA : 1<#A) :
    ∃ T : Set (ℕ→A),∀ σ : Strategy (ℕ→A) α.ToType,¬WinsMembership σ T := by
  have : Nontrivial A := one_lt_iff_nontrivial.1 hA
  obtain ⟨a,b,hab⟩ := exists_pair_ne A
  have : Nonempty (ℕ→A) := ⟨fun _=>a⟩
  have : Finite α.ToType := mk_lt_aleph0_iff.1 (by rwa [Cardinal.mk_toType])
  exact ⟨eventuallyConst a,fun σ=>finite_game_lower (eventuallyConst_mixed hab) σ⟩

omit [DiscreteTopology A] in
lemma below_bound_fails (hA : 1<#A) (α : Ordinal.{0}) (hα : α<boundOrd #A) :
    ∃ T : Set (ℕ→A),∀ σ : Strategy (ℕ→A) α.ToType,¬WinsMembership σ T := by
  by_cases h : α.card<ℵ₀
  · exact finite_lower α h hA
  · have ha : ℵ₀≤α.card := le_of_not_gt h
    have hc : α.card<boundCard #A := Cardinal.lt_ord.1 hα
    have hl : α.card<cardinalLog #A := by
      by_contra hn
      exact hc.not_ge (max_le_iff.2 ⟨ha,le_of_not_gt hn⟩)
    have hpow : 2^α.card<#A := lt_of_not_ge (fun he => hl.not_ge (cardinalLog_le he))
    exact infinite_lower α ha hpow

end InfiniteLower

section FinalInvariants
variable (A : Type) [TopologicalSpace A] [DiscreteTopology A]

lemma upper_strategy_exists :
    ∃ σ : Strategy (ℕ→A) (boundOrd #A).ToType,WinsSeparation σ :=
  product_upper (boundCard_infinite #A) (boundCard_exp #A)

lemma upper_smTarget (T : Set (ℕ→A)) : smTarget (ℕ→A) T≤boundOrd #A := by
  obtain ⟨σ,hσ⟩ := upper_strategy_exists A
  exact csInf_le (OrderBot.bddBelow _) ⟨σ,separation_wins_membership σ hσ T⟩

lemma target_le_sm (T : Set (ℕ→A)) : smTarget (ℕ→A) T≤sm (ℕ→A) := by
  unfold sm
  have hb : BddAbove (range (smTarget (ℕ→A))) :=
    ⟨_,by rintro α ⟨Y,rfl⟩; exact upper_smTarget A Y⟩
  exact le_csSup hb (mem_range_self T)

lemma bad_target_rank {T : Set (ℕ→A)} {α : Ordinal.{0}}
    (hbad : ∀ σ : Strategy (ℕ→A) α.ToType,¬WinsMembership σ T) :
    α<smTarget (ℕ→A) T := by
  obtain ⟨τ,hτ⟩ := upper_strategy_exists A
  have hne : ({β | ∃ σ : Strategy (ℕ→A) β.ToType,WinsMembership σ T} :
      Set Ordinal.{0}).Nonempty :=
    ⟨boundOrd #A,τ,separation_wins_membership τ hτ T⟩
  obtain ⟨σ,hσ⟩ := csInf_mem hne
  by_contra hn
  obtain ⟨ρ,hρ⟩ := ordinal_extend_wins (le_of_not_gt hn) hσ
  exact hbad ρ hρ

lemma ps_eq_bound (hA : 1<#A) : ps (ℕ→A)=boundOrd #A := by
  obtain ⟨σ,hσ⟩ := upper_strategy_exists A
  have hu : boundOrd #A∈{β | ∃ τ : Strategy (ℕ→A) β.ToType,WinsSeparation τ} := ⟨σ,hσ⟩
  unfold ps
  apply le_antisymm (csInf_le (OrderBot.bddBelow _) hu)
  apply le_of_not_gt
  intro hn
  obtain ⟨T,hT⟩ := below_bound_fails hA _ hn
  obtain ⟨τ,hτ⟩ := csInf_mem ⟨_,hu⟩
  exact hT τ (separation_wins_membership τ hτ T)

lemma sm_eq_bound (hA : 1<#A) : sm (ℕ→A)=boundOrd #A := by
  apply le_antisymm
  · apply csSup_le (range_nonempty _)
    rintro α ⟨T,rfl⟩
    exact upper_smTarget A T
  · apply le_of_not_gt
    intro hn
    obtain ⟨T,hbad⟩ := below_bound_fails hA _ hn
    exact (bad_target_rank A hbad).not_ge (target_le_sm A T)

omit [DiscreteTopology A] in
lemma degenerate_eq_zero (hA : #A≤1) : ps (ℕ→A)=0 ∧ sm (ℕ→A)=0 := by
  have : Subsingleton A := le_one_iff_subsingleton.1 hA
  let σ : Strategy (ℕ→A) (0 : Ordinal.{0}).ToType := fun _ _ => ⟨univ,isOpen_univ⟩
  have hw : WinsSeparation σ := fun _ _ _ _ _=>Subsingleton.elim _ _
  have hps : ps (ℕ→A)≤0 := csInf_le (OrderBot.bddBelow _) ⟨σ,hw⟩
  have hsm : ∀ T : Set (ℕ→A), smTarget (ℕ→A) T≤0 :=
    fun T=>csInf_le (OrderBot.bddBelow _) ⟨σ,separation_wins_membership σ hw T⟩
  refine ⟨le_antisymm hps bot_le,le_antisymm ?_ bot_le⟩
  apply csSup_le (range_nonempty _)
  rintro α ⟨T,rfl⟩
  exact hsm T

/-- Full Problem 7.4: the answer for every Baire space, with finite and
degenerate alphabets included, and no continuum hypothesis. -/
theorem problem74 :
    (1<#A → ps (ℕ→A)=boundOrd #A ∧ sm (ℕ→A)=boundOrd #A) ∧
      (#A≤1 → ps (ℕ→A)=0 ∧ sm (ℕ→A)=0) :=
  ⟨fun h=>⟨ps_eq_bound A h,sm_eq_bound A h⟩,degenerate_eq_zero A⟩

#print axioms problem74
#print axioms closed_reflection
#print axioms stationary_game_lower
#print axioms successor_stationary_split

end FinalInvariants
end
end BaireGames
