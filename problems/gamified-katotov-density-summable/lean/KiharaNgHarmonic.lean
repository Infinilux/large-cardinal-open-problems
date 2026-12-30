import KiharaNgSparse

namespace KiharaNg
open Set Classical Filter
open scoped ENNReal BigOperators

/-- The source convention: the zeroth weight is zero and n>0 has weight 1/n. -/
noncomputable def harmonic (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1/(n:ℝ))

theorem harmonic_finite (n : ℕ) : harmonic n < ⊤ := ENNReal.ofReal_lt_top

theorem harmonic_divergent : ∑' n, harmonic n = ⊤ := by
  by_contra h
  apply Real.not_summable_one_div_natCast
  have hsum := ENNReal.summable_toReal h
  have hf : (fun n => (harmonic n).toReal) = (fun n : ℕ => 1/(n:ℝ)) := by
    funext n
    exact ENNReal.toReal_ofReal (by positivity)
  rwa [hf] at hsum

noncomputable def harmonicIdeal : IdealOn ℕ := summableIdeal harmonic harmonic_finite harmonic_divergent

theorem harmonic_small_density {A : Set ℕ} (hA : harmonicIdeal.small A) : ZeroDensity A := by
  classical
  let f : ℕ→ℝ := A.indicator (fun n => 1/(n:ℝ))
  have hne : ∑' n, A.indicator harmonic n ≠ ⊤ := by
    have h : Mass harmonic A < ⊤ := hA
    rw [Mass,tsum_subtype] at h
    exact h.ne
  have hsum : Summable f := by
    have h := ENNReal.summable_toReal hne
    convert h using 1
    ext n
    by_cases hn : n∈A <;> simp [f,hn,harmonic]
  have hnonneg (n : ℕ) : 0≤f n := by
    by_cases hn : n∈A <;> simp [f,hn]
  intro k
  by_cases hk : k=0
  · simp [hk]
  have hkpos : (0:ℝ)<k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have ht := tendsto_sum_nat_add f
  have htail : ∀ᶠ M : ℕ in atTop, (∑' j, f (j+M)) < 1/(2*(k:ℝ)) :=
    (tendsto_order.mp ht).2 _ (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp htail
  let L := M+1
  refine ⟨max (2*k*L) 1,fun N hN => ?_⟩
  have hNpos : (0:ℝ)<N := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hN))
  let B : Set ℕ := A ∩ {n | L≤n}
  let F := below B N
  have hcountA : countBelow A N ≤ L+F.card := by
    have hsub : below A N ⊆ Finset.range L ∪ F := by
      intro n hn
      obtain ⟨hnN,hnA⟩ := mem_below.mp hn
      by_cases h : n<L
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_range.mpr h))
      · exact Finset.mem_union.mpr (Or.inr (mem_below.mpr ⟨hnN,hnA,Nat.le_of_not_gt h⟩))
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_union_le (Finset.range L) F)
  have hFin : ∀ n∈F, L≤n ∧ n<N ∧ n∈A := by
    intro n hn
    obtain ⟨hnN,hnA,hnL⟩ := mem_below.mp hn
    exact ⟨hnL,hnN,hnA⟩
  have hmass : (F.card : ℝ)/(N:ℝ) ≤ ∑ n∈F, f n := by
    calc
      _ = ∑ _n∈F, (1/(N:ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ ∑ n∈F, f n := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨hnL,hnN,hnA⟩ := hFin n hn
        have hnpos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
        simp only [f,indicator_of_mem hnA]
        exact one_div_le_one_div_of_le hnpos (by exact_mod_cast hnN.le)
  have heq : (∑ n∈F.image (fun n => n-L), f (n+L)) = ∑ n∈F, f n := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [Nat.sub_add_cancel (hFin n hn).1]
    · intro x hx y hy hxy
      have hxL := (hFin x hx).1
      have hyL := (hFin y hy).1
      change x-L=y-L at hxy
      omega
  have hmass' : ∑ n∈F, f n ≤ ∑' j, f (j+L) := by
    rw [← heq]
    exact (hsum.comp_injective (show Function.Injective (fun n : ℕ => n+L) from fun _ _ h => Nat.add_right_cancel h)).sum_le_tsum _ (fun n _ => hnonneg _)
  have h' : (F.card : ℝ)/(N:ℝ) < 1/(2*(k:ℝ)) := hmass.trans_lt (hmass'.trans_lt (hM L (by omega)))
  have hL : (2:ℝ)*k*L ≤ N := by exact_mod_cast (le_max_left (2*k*L) 1 |>.trans hN)
  have hcount : (countBelow A N : ℝ) ≤ L+F.card := by exact_mod_cast hcountA
  have htail' := (lt_div_iff₀ (show 0<2*(k:ℝ) by positivity)).mp h'
  rw [div_mul_eq_mul_div] at htail'
  have htail'' := (div_lt_iff₀ hNpos).mp htail'
  have hgoal : (k:ℝ)*countBelow A N ≤ N := by
    have hh := mul_le_mul_of_nonneg_left hcount hkpos.le
    nlinarith
  exact_mod_cast hgoal

/-- The exact concrete question of Kihara--Ng Problem 6, in stronger
    form: no nontrivial summable ideal receives a gamified reduction
    from the actual zero-density ideal. -/
theorem density_not_game_below_summable (w : ℕ→ℝ≥0∞) (hw : ∀ n,w n<⊤) (hdiv : ∑' n,w n=⊤) :
    ¬ GameReduce densityIdeal (summableIdeal w hw hdiv) :=
  fun h => density_not_katetov_summable w hw hdiv ((pIdeal_collapse density_pIdeal).mp h)

/-- Exact strict comparison asked in the original concrete Problem 6
    and the subsequent Discussion 2.9. -/
theorem problem6 : GameReduce harmonicIdeal densityIdeal ∧ ¬ GameReduce densityIdeal harmonicIdeal := by
  refine ⟨katetov_game ⟨id,fun A hA => ?_⟩,density_not_game_below_summable harmonic harmonic_finite harmonic_divergent⟩
  exact harmonic_small_density hA

end KiharaNg

#print axioms KiharaNg.harmonic_small_density
#print axioms KiharaNg.density_not_game_below_summable
#print axioms KiharaNg.problem6
