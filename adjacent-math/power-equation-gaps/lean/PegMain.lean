import MathlibEnv.PegGap
import MathlibEnv.PegBaseConstruct
import MathlibEnv.PegFamily
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# power-equation-gaps 整题组装：d_min(n) = 3

原文 DerivedLengthThree.md 主定理：n 非 square-free 时，
dl≤d、exp∤n 的有限群上 P_n(G)=Pr(g^n=1) 的上确界等于 1
的最小 d 是 3。§1 给 dl≤2 均匀 gap，§2+§3 给 dl≤3 族
失败概率 (p-1)^2/p^(r+2) → 0。
-/

namespace Peg

attribute [local instance] Classical.propDecidable

/-- P_n(G) = #{g | g^n = 1} / |G|（有理数）。 -/
noncomputable def peg_prob (n : ℕ) (G : Type*) [Group G] [Fintype G] : ℚ :=
  1 - peg_fail n G / Fintype.card G

/-- dl≤d、exp∤n 的有限群上 P_n 的上确界（实数）。 -/
noncomputable def peg_sup (n d : ℕ) : ℝ :=
  sSup {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    peg_dl_le d G ∧ ¬ Monoid.exponent G ∣ n ∧ x = peg_prob n G}

/-- d_min(n)：上确界等于 1 的最小 d。 -/
noncomputable def peg_dmin (n : ℕ) : ℕ :=
  sInf {d : ℕ | peg_sup n d = 1}

private theorem peg_prob_le_one (n : ℕ) (G : Type*) [Group G] [Fintype G] :
    peg_prob n G ≤ 1 := by
  unfold peg_prob
  have h : (0 : ℚ) ≤ peg_fail n G / Fintype.card G := by positivity
  linarith

private theorem peg_prob_nonneg (n : ℕ) (G : Type*) [Group G] [Fintype G] :
    0 ≤ peg_prob n G := by
  unfold peg_prob peg_fail
  have hcard : (0 : ℚ) < Fintype.card G := by
    exact_mod_cast Fintype.card_pos
  have hle : (Finset.univ.filter (fun g : G => g ^ n ≠ 1)).card
      ≤ Fintype.card G := by
    rw [← Finset.card_univ]
    exact Finset.card_filter_le _ _
  rw [sub_nonneg, div_le_one hcard]
  exact_mod_cast hle

/-- dl≤2 时上确界 ≤ 1 - 2^{-(2n-2)} < 1（§1 gap）。 -/
theorem peg_sup_two_lt_one (n : ℕ) (hn : 2 ≤ n) : peg_sup n 2 < 1 := by
  set S := {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    peg_dl_le 2 G ∧ ¬ Monoid.exponent G ∣ n ∧ x = peg_prob n G} with hS
  have hbound : ∀ x ∈ S, x ≤ 1 - (1 : ℝ) / 2 ^ (2 * n - 2) := by
    rintro x ⟨G, _, _, hdl, hexp, rfl⟩
    have hgap := peg_gap n hn hdl hexp
    have hcard : (0 : ℚ) < Fintype.card G := by
      exact_mod_cast Fintype.card_pos
    have hfail : (1 : ℚ) / 2 ^ (2 * n - 2)
        ≤ peg_fail n G / Fintype.card G := by
      rw [div_le_div_iff₀ (by positivity) hcard]
      have h : (Fintype.card G : ℚ)
          ≤ 2 ^ (2 * n - 2) * peg_fail n G := by exact_mod_cast hgap
      calc (1 : ℚ) * Fintype.card G = Fintype.card G := one_mul _
        _ ≤ 2 ^ (2 * n - 2) * peg_fail n G := h
        _ = peg_fail n G * 2 ^ (2 * n - 2) := by ring
    have hprob : peg_prob n G ≤ 1 - 1 / 2 ^ (2 * n - 2) := by
      unfold peg_prob; linarith
    calc ((peg_prob n G : ℚ) : ℝ)
        ≤ ((1 - 1 / (2 : ℚ) ^ (2 * n - 2) : ℚ) : ℝ) := by
          exact_mod_cast hprob
      _ = 1 - (1 : ℝ) / 2 ^ (2 * n - 2) := by push_cast; ring
  have hlt : (1 : ℝ) - 1 / 2 ^ (2 * n - 2) < 1 := by
    have : (0 : ℝ) < 1 / 2 ^ (2 * n - 2) := by positivity
    linarith
  by_cases hne : S.Nonempty
  · unfold peg_sup
    rw [← hS]
    exact lt_of_le_of_lt (csSup_le hne hbound) hlt
  · unfold peg_sup
    rw [← hS, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- dl 单调：d ≤ 2 时上确界 < 1。 -/
theorem peg_sup_lt_one_of_le_two (n d : ℕ) (hn : 2 ≤ n) (hd : d ≤ 2) :
    peg_sup n d < 1 := by
  have hsub : {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        peg_dl_le d G ∧ ¬ Monoid.exponent G ∣ n ∧ x = peg_prob n G}
      ⊆ {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        peg_dl_le 2 G ∧ ¬ Monoid.exponent G ∣ n ∧ x = peg_prob n G} := by
    rintro x ⟨G, hG, hF, hdl, hexp, rfl⟩
    refine ⟨G, hG, hF, ?_, hexp, rfl⟩
    unfold peg_dl_le at hdl ⊢
    have hanti := Subgroup.derivedSeries_antitone (G := G) hd
    rw [hdl] at hanti
    exact eq_bot_iff.mpr hanti
  by_cases hne : {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      peg_dl_le d G ∧ ¬ Monoid.exponent G ∣ n ∧ x = peg_prob n G}.Nonempty
  · have hle : peg_sup n d ≤ peg_sup n 2 := by
      unfold peg_sup
      apply csSup_le_csSup
      · exact ⟨1, by
          rintro x ⟨G, _, _, _, _, rfl⟩
          have := peg_prob_le_one n G
          exact_mod_cast this⟩
      · exact hne
      · exact hsub
    exact lt_of_le_of_lt hle (peg_sup_two_lt_one n hn)
  · unfold peg_sup
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    norm_num

/-- 主定理：n 非 square-free（n ≠ 0）时 d_min(n) = 3。 -/
theorem peg_dmin_eq_three (n : ℕ) (hn0 : n ≠ 0) (hnsq : ¬ Squarefree n) :
    peg_dmin n = 3 := by
  -- 取素数 p 使 p^2 ∣ n，k = v_p(n) ≥ 2。
  obtain ⟨p, hp, hpk⟩ : ∃ p : ℕ, p.Prime ∧ 2 ≤ n.factorization p := by
    by_contra h
    push Not at h
    apply hnsq
    rw [Nat.squarefree_iff_factorization_le_one hn0]
    intro p
    by_cases hp : p.Prime
    · have := h p hp
      omega
    · by_cases hp0 : p = 0
      · simp [hp0]
      · have : n.factorization p = 0 :=
          (Nat.factorization_eq_zero_iff n p).mpr (Or.inl hp)
        omega
  set k := n.factorization p with hk
  have hk2 : 2 ≤ k := hpk
  have hn2 : 2 ≤ n := by
    have h1 : p ^ 2 ∣ n := by
      rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero) hn0]
      intro q
      by_cases hq : q = p
      · subst hq
        simp [Nat.Prime.factorization_pow hp]
        omega
      · simp [Nat.Prime.factorization_pow hp, Finsupp.single_apply, Ne.symm hq]
    have hp2 : 2 ≤ p := hp.two_le
    calc 2 ≤ p ^ 2 := by nlinarith
      _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h1
  have hdvd : p ^ k ∣ n := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero k hp.ne_zero) hn0]
    intro q
    by_cases hq : q = p
    · subst hq
      simp [Nat.Prime.factorization_pow hp, hk]
    · simp [Nat.Prime.factorization_pow hp, Finsupp.single_apply, Ne.symm hq]
  have hndvd : ¬ p ^ (k + 1) ∣ n := by
    intro h
    have hle := (Nat.factorization_le_iff_dvd
      (pow_ne_zero (k + 1) hp.ne_zero) hn0).mpr h p
    simp [Nat.Prime.factorization_pow hp] at hle
    omega
  -- §2 base + §3 family。
  obtain ⟨B, hBG, hBF, ⟨D⟩⟩ := peg_base_exists p k hp hk2
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hfam : ∀ r : ℕ, ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      peg_dl_le 3 G ∧ ¬ Monoid.exponent G ∣ n ∧
      (peg_fail n G : ℚ) / Fintype.card G = (p - 1) ^ 2 / p ^ (r + 2) :=
    fun r => peg_family hp hk2 hdvd hndvd D r
  -- dl≤3 上确界 = 1。
  have hsup3 : peg_sup n 3 = 1 := by
    have hmem : ∀ r : ℕ, (1 : ℝ) - ((p : ℝ) - 1) ^ 2 / p ^ (r + 2)
        ∈ {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
          peg_dl_le 3 G ∧ ¬ Monoid.exponent G ∣ n ∧ x = peg_prob n G} := by
      intro r
      obtain ⟨G, hG, hF, hdl, hexp, hfail⟩ := hfam r
      refine ⟨G, hG, hF, hdl, hexp, ?_⟩
      unfold peg_prob
      rw [hfail]
      push_cast
      ring
    have hbdd : BddAbove {x : ℝ | ∃ (G : Type) (_ : Group G) (_ : Fintype G),
        peg_dl_le 3 G ∧ ¬ Monoid.exponent G ∣ n ∧ x = peg_prob n G} :=
      ⟨1, by
        rintro x ⟨G, _, _, _, _, rfl⟩
        have := peg_prob_le_one n G
        exact_mod_cast this⟩
    apply le_antisymm
    · unfold peg_sup
      apply csSup_le ⟨_, hmem 0⟩
      rintro x ⟨G, _, _, _, _, rfl⟩
      have := peg_prob_le_one n G
      exact_mod_cast this
    · by_contra hlt
      push Not at hlt
      -- 取 r 大使失败比例 < 1 - sup。
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hε : (0 : ℝ) < 1 - peg_sup n 3 := by linarith
      obtain ⟨r, hr⟩ : ∃ r : ℕ, ((p : ℝ) - 1) ^ 2 / p ^ (r + 2)
          < 1 - peg_sup n 3 := by
        have htend : Filter.Tendsto
            (fun r : ℕ => ((p : ℝ) - 1) ^ 2 / p ^ (r + 2))
            Filter.atTop (nhds 0) := by
          have h1 : Filter.Tendsto (fun r : ℕ => ((p : ℝ)⁻¹) ^ r)
              Filter.atTop (nhds 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
              (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
          have h2 : (fun r : ℕ => ((p : ℝ) - 1) ^ 2 / p ^ (r + 2))
              = fun r => (((p : ℝ) - 1) ^ 2 / p ^ 2) * ((p : ℝ)⁻¹) ^ r := by
            funext r
            rw [pow_add, inv_pow]
            field_simp
          rw [h2]
          simpa using h1.const_mul _
        have hev := htend.eventually (gt_mem_nhds hε)
        obtain ⟨r, hr⟩ := Filter.eventually_atTop.mp hev
        exact ⟨r, hr r le_rfl⟩
      have hle : (1 : ℝ) - ((p : ℝ) - 1) ^ 2 / p ^ (r + 2)
          ≤ peg_sup n 3 := le_csSup hbdd (hmem r)
      linarith
  -- sInf = 3。
  unfold peg_dmin
  apply le_antisymm
  · exact Nat.sInf_le hsup3
  · apply le_csInf ⟨3, hsup3⟩
    intro d hd
    by_contra hlt
    push Not at hlt
    have hd2 : d ≤ 2 := by omega
    have := peg_sup_lt_one_of_le_two n d hn2 hd2
    rw [hd] at this
    exact lt_irrefl 1 this

end Peg
