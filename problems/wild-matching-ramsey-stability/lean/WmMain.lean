import Mathlib.Tactic
import MathlibEnv.WmLemma3
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Wild-matching Ramsey 整题形式化（四）：Theorem 1 与推广

原文 §4 Theorem 1（三角 2-core 的稳定性不等式 (2) 与极限 (1)）、
§5 的 (9)、Corollary 4、Corollary 5（例外计数 `O(log K)` 与自然密度收敛）。
连同前三模块，整题覆盖：Lemma 2、Lemma 3、(6)、(7)、Theorem 1、(9)、
Corollary 4、Corollary 5；一般图的猜想原文未证，此处亦不声称。
定义说明：`r_M` 取阈值定义、matching-immune 取割形式、2-core 取
最小度 ≥2 子集之并；Ramsey 上界指数弱于原文 §5（见模块一文件头），
结论不变。
-/

namespace WmF

open Finset Function Filter Asymptotics

attribute [local instance] Classical.propDecidable

variable {α : Type*} {G : SimpleGraph α} {k : ℕ}

/-- `K₃` 是 matching-immune。 -/
theorem wm_matchImmune_tri :
    wm_matchImmune (SimpleGraph.completeGraph (Fin 3)) := by
  intro M hM S hSne hSnu
  obtain ⟨a, haS⟩ := hSne
  obtain ⟨b, hbS⟩ : ∃ b, b ∉ S := by
    by_contra hcon
    push Not at hcon
    exact hSnu (Set.eq_univ_of_forall hcon)
  have hab : a ≠ b := fun e => hbS (e ▸ haS)
  by_cases hMab : M a b
  · -- 取第三点 c，a-c 或 c-b 跨割且不在匹配中
    obtain ⟨c, hc⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> simp_all
      all_goals first
        | exact ⟨0, by decide, by decide⟩
        | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    by_cases hcS : c ∈ S
    · refine ⟨c, hcS, b, hbS, hc.2, fun hMcb => ?_⟩
      exact hc.1 (hM.2.2 b c a (hM.1 c b hMcb) (hM.1 a b hMab))
    · refine ⟨a, haS, c, hcS, fun e => hc.1 e.symm, fun hMac => ?_⟩
      exact hc.2 (hM.2.2 a c b hMac hMab)
  · exact ⟨a, haS, b, hbS, hab, hMab⟩

/-- core 基数为 3 时 core 内任意两点相邻（最小度 ≥2）。 -/
theorem wm_core_adj_of_card_three [Fintype α] [DecidableEq α]
    (hcard : (wm_coreSet G).card = 3) {x y : α}
    (hx : x ∈ wm_coreSet G) (hy : y ∈ wm_coreSet G) (hxy : x ≠ y) :
    G.Adj x y := by
  have hdeg := wm_coreSet_minDeg hx
  have hsub : wm_nbrs G (wm_coreSet G) x ⊆ (wm_coreSet G).erase x := by
    intro u hu
    simp only [wm_nbrs, mem_filter, mem_univ, true_and] at hu
    exact mem_erase.mpr ⟨fun e => G.ne_of_adj hu.1 e.symm, hu.2⟩
  have hcard' : ((wm_coreSet G).erase x).card = 2 := by
    rw [card_erase_of_mem hx, hcard]
  have heq : wm_nbrs G (wm_coreSet G) x = (wm_coreSet G).erase x :=
    eq_of_subset_of_card_le hsub (by omega)
  have : y ∈ wm_nbrs G (wm_coreSet G) x := by
    rw [heq]
    exact mem_erase.mpr ⟨Ne.symm hxy, hy⟩
  simp only [wm_nbrs, mem_filter, mem_univ, true_and] at this
  exact this.1

/-- core 基数 3 时 `r(core;k) = r(K₃;k)`。 -/
theorem wm_r_core_eq_tri [Fintype α] [DecidableEq α] (hk : 1 ≤ k)
    (hcard : (wm_coreSet G).card = 3) :
    wm_r (G.induce (wm_coreSet G : Set α)) k =
      wm_r (SimpleGraph.completeGraph (Fin 3)) k := by
  classical
  set e : (wm_coreSet G : Set α) ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by simp [hcard]) with he
  apply le_antisymm
  · exact wm_r_le_of_embed hk e.injective (fun a b hab =>
      fun e' => G.ne_of_adj hab (congrArg Subtype.val (e.injective e')))
  · exact wm_r_le_of_embed hk e.symm.injective (fun a b hab => by
      apply wm_core_adj_of_card_three hcard (e.symm a).2 (e.symm b).2
      intro e'
      exact hab (e.symm.injective (Subtype.ext e')))

theorem wm_mul_pred_add_le {D R : ℕ} (hD : 1 ≤ D) (hR : 1 ≤ R) :
    D * (R - 1) + 1 ≤ D * R := by
  cases R with
  | zero => omega
  | succ n => simp [Nat.mul_succ]; omega

/-- Theorem 1 的不等式 (2)：`G` 连通、2-core 为三角形（基数 3），
`g = |V(G)|`，`k ≥ 2` 时
`r(G;k)/(k(2k(g-1)+1)) ≤ r_M(G;k) ≤ r(G;k)`。 -/
theorem wm_theorem1_ineq [Fintype α] [DecidableEq α]
    (_hconn : G.Connected) (hcard : (wm_coreSet G).card = 3)
    {k : ℕ} (hk : 2 ≤ k) :
    (wm_r G k : ℝ) / (k * (2 * k * (Fintype.card α - 1) + 1)) ≤
      wm_rM G k ∧ wm_rM G k ≤ wm_r G k := by
  classical
  set g := Fintype.card α with hg
  set R : ℕ → ℕ := fun k => wm_r (SimpleGraph.completeGraph (Fin 3)) k
  have hg3 : 3 ≤ g := by
    have : (wm_coreSet G).card ≤ g := by
      rw [hg]
      exact card_le_univ _
    omega
  have hcore_ne : (wm_coreSet G).Nonempty := by
    rw [← card_pos, hcard]; omega
  obtain ⟨-, hlemma3⟩ := wm_lemma3 (G := G) (by omega : 1 ≤ k) hcore_ne
  rw [wm_r_core_eq_tri (by omega) hcard] at hlemma3
  -- Lemma 2 给 r_M ≥ 2R_{k-1} - 1
  set e : (wm_coreSet G : Set α) ≃ Fin 3 :=
    Fintype.equivFinOfCardEq (by simp [hcard]) with he
  have hlemma2 : 2 * R (k - 1) - 1 ≤ wm_rM G k := by
    have h := wm_lemma2 (G := G) (H := SimpleGraph.completeGraph (Fin 3))
      wm_nonbip_tri wm_matchImmune_tri
      (φ := fun a => (e.symm a : α))
      (Subtype.val_injective.comp e.symm.injective)
      (fun a b hab => wm_core_adj_of_card_three hcard (e.symm a).2
        (e.symm b).2 (fun e' => hab
          (e.symm.injective (Subtype.ext e'))))
      (k' := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at h
  have hrec : R k ≤ k * (R (k - 1) - 1) + 2 := by
    have h := wm_tri_recurrence (k' := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at h
  have hRge : 2 ^ k < R k := wm_pow_lt_r (by omega) wm_nonbip_tri
  have hR1 : 1 ≤ R (k - 1) := by
    have h := wm_pow_lt_r (G := SimpleGraph.completeGraph (Fin 3))
      (k := k - 1) (by omega) wm_nonbip_tri
    have hpow : 0 < 2 ^ (k - 1) := pow_pos (by norm_num) _
    show 1 ≤ wm_r (SimpleGraph.completeGraph (Fin 3)) (k - 1)
    omega
  refine ⟨?_, wm_rM_le_r (by omega)⟩
  -- 实数算术：r(G) ≤ D·R_k，R_k ≤ k·r_M
  have hD : (1 : ℝ) ≤ 2 * k * (g - 1) + 1 := by
    have : (3 : ℝ) ≤ g := by exact_mod_cast hg3
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hrG : (wm_r G k : ℝ) ≤ (2 * k * (g - 1) + 1) * R k := by
    have h1 : wm_r G k ≤ (2 * k * (g - 1) + 1) * R k := by
      have hDnat : 1 ≤ 2 * k * (Fintype.card α - 1) + 1 := by omega
      have hRpos : 1 ≤ R k := by
        have hpow : 0 < 2 ^ k := pow_pos (by norm_num) _
        omega
      have hkey := wm_mul_pred_add_le hDnat hRpos
      rw [← hg] at hlemma3 hkey
      have hlemma3' : wm_r G k ≤ (2 * k * (g - 1) + 1) * (R k - 1) + 1 :=
        hlemma3
      omega
    have h1' : (wm_r G k : ℝ) ≤ ((2 * k * (g - 1) + 1 : ℕ) : ℝ) * R k := by
      exact_mod_cast h1
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast (by omega : 1 ≤ g)
    push_cast [Nat.cast_sub (by omega : 1 ≤ g)] at h1'
    linarith [h1']
  have hRk : (R k : ℝ) ≤ k * wm_rM G k := by
    have h1 : (R k : ℝ) ≤ k * (R (k - 1) - 1) + 2 := by exact_mod_cast hrec
    have h2 : (2 * R (k - 1) - 1 : ℝ) ≤ wm_rM G k := by
      have : ((2 * R (k - 1) - 1 : ℕ) : ℝ) ≤ wm_rM G k := by
        exact_mod_cast hlemma2
      have hR1' : (1 : ℝ) ≤ R (k - 1) := by exact_mod_cast hR1
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * R (k - 1))] at this
      push_cast at this
      linarith
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hRge' : (4 : ℝ) ≤ R k := by
      have : (4 : ℝ) ≤ 2 ^ k := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
      have : (2 : ℝ) ^ k < R k := by exact_mod_cast hRge
      linarith
    nlinarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) <
    k * (2 * k * (Fintype.card α - 1) + 1))]
  calc (wm_r G k : ℝ) ≤ (2 * k * (g - 1) + 1) * R k := hrG
    _ ≤ (2 * k * (g - 1) + 1) * (k * wm_rM G k) := by
        apply mul_le_mul_of_nonneg_left hRk (by linarith)
    _ = wm_rM G k * (k * (2 * k * (g - 1) + 1)) := by ring

/-- (9)：core 非空、非二部、matching-immune 时的比较链。 -/
theorem wm_eq9 [Fintype α] [DecidableEq α] (_hconn : G.Connected)
    (hcore : (wm_coreSet G).Nonempty)
    (hnb : wm_nonbip (G.induce (wm_coreSet G : Set α)))
    (hmi : wm_matchImmune (G.induce (wm_coreSet G : Set α)))
    {k : ℕ} (hk : 2 ≤ k) :
    2 * wm_r (G.induce (wm_coreSet G : Set α)) (k - 1) - 1 ≤ wm_rM G k ∧
    wm_rM G k ≤ wm_r G k ∧
    wm_r G k ≤ (2 * k * (Fintype.card α - 1) + 1) *
      wm_r (G.induce (wm_coreSet G : Set α)) k := by
  classical
  obtain ⟨hleft, hright⟩ := wm_lemma3 (G := G) (by omega : 1 ≤ k) hcore
  have hlemma2 : 2 * wm_r (G.induce (wm_coreSet G : Set α)) (k - 1) - 1 ≤
      wm_rM G k := by
    have h := wm_lemma2 (G := G)
      (H := G.induce (wm_coreSet G : Set α)) hnb hmi
      (φ := Subtype.val) Subtype.val_injective (fun a b hab => hab)
      (k' := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at h
  refine ⟨hlemma2, wm_rM_le_r (by omega), ?_⟩
  have hD : 1 ≤ 2 * k * (Fintype.card α - 1) + 1 := by omega
  have hR : 1 ≤ wm_r (G.induce (wm_coreSet G : Set α)) k := by
    have := wm_pow_lt_r (G := G.induce (wm_coreSet G : Set α))
      (k := k) (by omega) hnb
    have : 0 < 2 ^ k := pow_pos (by norm_num) _
    omega
  have hkey := wm_mul_pred_add_le hD hR
  omega


/-- `log k / k → 0`。 -/
theorem wm_tendsto_log_div :
    Tendsto (fun k : ℕ => Real.log k / k) atTop (nhds 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using h

/-- `(C + log k)/k → 0`。 -/
theorem wm_tendsto_const_add_log_div (C : ℝ) :
    Tendsto (fun k : ℕ => (C + Real.log k) / k) atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ => C / k) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat C
  have h2 := h1.add wm_tendsto_log_div
  simp only [add_zero] at h2
  apply h2.congr
  intro k
  rw [add_div]

theorem wm_div_le_div {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hc : 0 < c) (ha : 0 ≤ a) : a / d ≤ b / c := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have hb : 0 ≤ b := le_trans ha hab
  calc a / d ≤ b / d := by gcongr
    _ ≤ b / c := by gcongr

/-- `log D_k / a_k → 0`，其中 `D_k = 2k(g-1)+1`、`a_k ≥ k log 2`。 -/
theorem wm_tendsto_logD_div {g : ℕ} (hg : 1 ≤ g) {a : ℕ → ℝ}
    (ha : ∀ᶠ k in atTop, k * Real.log 2 ≤ a k) :
    Tendsto (fun k : ℕ => Real.log (2 * k * (g - 1) + 1) / a k)
      atTop (nhds 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (g := fun _ : ℕ => (0 : ℝ))
    (h := fun k : ℕ => (Real.log (2 * g + 1) + Real.log k) /
      (k * Real.log 2))
  · have h := wm_tendsto_const_add_log_div (Real.log (2 * g + 1))
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h' := h.div_const (Real.log 2)
    simp only [zero_div] at h'
    apply h'.congr
    intro k
    rw [div_div]
  · filter_upwards [ha, eventually_ge_atTop 1] with k hak hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have ha_pos : 0 < a k := lt_of_lt_of_le (by positivity) hak
    have hD1 : (1 : ℝ) ≤ 2 * k * (g - 1) + 1 := by
      have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
      nlinarith
    have hlogD_nonneg : 0 ≤ Real.log (2 * k * (g - 1) + 1) :=
      Real.log_nonneg hD1
    exact div_nonneg hlogD_nonneg ha_pos.le
  · filter_upwards [ha, eventually_ge_atTop 1] with k hak hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hDle : (2 * k * (g - 1) + 1 : ℝ) ≤ (2 * g + 1) * k := by
      have hg : (0 : ℝ) ≤ g := by positivity
      nlinarith
    have hlogD : Real.log (2 * k * (g - 1) + 1) ≤
        Real.log (2 * g + 1) + Real.log k := by
      calc Real.log (2 * k * (g - 1) + 1)
          ≤ Real.log ((2 * g + 1) * k) :=
            Real.log_le_log (by
              have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
              nlinarith) hDle
        _ = Real.log (2 * g + 1) + Real.log k := by
            rw [Real.log_mul (by positivity) (by positivity)]
    have hlogD_nonneg : 0 ≤ Real.log (2 * k * (g - 1) + 1) :=
      Real.log_nonneg (by
        have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
        nlinarith)
    exact wm_div_le_div hlogD hak (by positivity) hlogD_nonneg

/-- Theorem 1 的极限 (1)：`log r_M / log r → 1`。 -/
theorem wm_theorem1_limit [Fintype α] [DecidableEq α]
    (hconn : G.Connected) (hcard : (wm_coreSet G).card = 3) :
    Tendsto (fun k : ℕ => Real.log (wm_rM G k) / Real.log (wm_r G k))
      atTop (nhds 1) := by
  classical
  set g := Fintype.card α with hg
  have hcore_ne : (wm_coreSet G).Nonempty := by
    rw [← card_pos, hcard]; omega
  have hg3 : 3 ≤ g := by
    have h1 : (wm_coreSet G).card ≤ g := by
      rw [hg]; exact card_le_univ _
    omega
  -- log r(G;k) ≥ k log 2
  have hlogr : ∀ᶠ k in atTop, k * Real.log 2 ≤ Real.log (wm_r G k) := by
    filter_upwards [eventually_ge_atTop 2] with k hk
    have hleft := (wm_lemma3 (G := G) (k := k) (by omega) hcore_ne).1
    rw [wm_r_core_eq_tri (by omega) hcard] at hleft
    have hR : 2 ^ k < wm_r (SimpleGraph.completeGraph (Fin 3)) k :=
      wm_pow_lt_r (by omega) wm_nonbip_tri
    have hr : (2 : ℝ) ^ k < wm_r G k := by
      have : 2 ^ k < wm_r G k := lt_of_lt_of_le hR hleft
      exact_mod_cast this
    calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by
          rw [Real.log_pow]
      _ ≤ Real.log (wm_r G k) :=
          Real.log_le_log (by positivity) hr.le
  -- 下界项 1 - log(kD)/log r → 1
  have hterm : Tendsto (fun k : ℕ =>
      Real.log (k * (2 * k * (g - 1) + 1)) / Real.log (wm_r G k))
      atTop (nhds 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (g := fun _ : ℕ => (0 : ℝ))
      (h := fun k : ℕ => (Real.log (2 * g + 1) + 2 * Real.log k) /
        (k * Real.log 2))
    · have h1 := wm_tendsto_const_add_log_div (Real.log (2 * g + 1))
      have h2 : Tendsto (fun k : ℕ => Real.log k / k) atTop (nhds 0) :=
        wm_tendsto_log_div
      have h := (h1.add h2).div_const (Real.log 2)
      simp only [add_zero, mul_zero, zero_div] at h
      apply h.congr'
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have hl0 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp
      ring
    · filter_upwards [hlogr, eventually_ge_atTop 2] with k hak hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hpos : 0 < Real.log (wm_r G k) :=
        lt_of_lt_of_le (by positivity) hak
      apply div_nonneg _ hpos.le
      apply Real.log_nonneg
      have hg' : (3 : ℝ) ≤ g := by exact_mod_cast hg3
      have h1 : (1 : ℝ) ≤ 2 * k * (g - 1) + 1 := by nlinarith [hk', hg']
      calc (1 : ℝ) ≤ 2 * k * (g - 1) + 1 := h1
        _ ≤ k * (2 * k * (g - 1) + 1) :=
            le_mul_of_one_le_left (by linarith [h1]) (by linarith [hk'])
    · filter_upwards [hlogr, eventually_ge_atTop 2] with k hak hk
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      have hDle : (k * (2 * k * (g - 1) + 1) : ℝ) ≤ (2 * g + 1) * k ^ 2 := by
        have hg' : (3 : ℝ) ≤ g := by exact_mod_cast hg3
        have hk2 : (k : ℝ) ≤ 3 * k ^ 2 := by nlinarith [hk']
        have hexp : (k : ℝ) * (2 * k * (g - 1) + 1) =
            2 * k ^ 2 * (g - 1) + k := by ring
        have hexp2 : (2 * (g : ℝ) + 1) * k ^ 2 =
            2 * k ^ 2 * (g - 1) + 3 * k ^ 2 := by ring
        rw [hexp, hexp2]
        linarith [hk2]
      have hlogle : Real.log (k * (2 * k * (g - 1) + 1)) ≤
          Real.log (2 * g + 1) + 2 * Real.log k := by
        calc Real.log (k * (2 * k * (g - 1) + 1))
            ≤ Real.log ((2 * g + 1) * k ^ 2) :=
              Real.log_le_log (by
                have hg' : (3 : ℝ) ≤ g := by exact_mod_cast hg3
                nlinarith) hDle
          _ = Real.log (2 * g + 1) + 2 * Real.log k := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_pow]
              push_cast
              ring
      have hlog_nonneg : 0 ≤ Real.log (k * (2 * k * (g - 1) + 1)) := by
        apply Real.log_nonneg
        have hg' : (3 : ℝ) ≤ g := by exact_mod_cast hg3
        have h1 : (1 : ℝ) ≤ 2 * k * (g - 1) + 1 := by nlinarith [hk', hg']
        calc (1 : ℝ) ≤ 2 * k * (g - 1) + 1 := h1
          _ ≤ k * (2 * k * (g - 1) + 1) :=
              le_mul_of_one_le_left (by linarith [h1]) (by linarith [hk'])
      exact wm_div_le_div hlogle hak (mul_pos (by positivity) hlog2) hlog_nonneg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k : ℕ => 1 - Real.log (k * (2 * k * (g - 1) + 1)) /
      Real.log (wm_r G k)) (h := fun _ : ℕ => (1 : ℝ))
  · simpa using tendsto_const_nhds.sub hterm
  · exact tendsto_const_nhds
  · filter_upwards [hlogr, eventually_ge_atTop 2] with k hak hk
    obtain ⟨hineq, hupper⟩ := wm_theorem1_ineq hconn hcard hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < Real.log (wm_r G k) :=
      lt_of_lt_of_le (by positivity) hak
    have hrpos : (0 : ℝ) < wm_r G k := by
      by_contra hcon
      push Not at hcon
      have : wm_r G k = 0 := by
        have h1 : (0 : ℝ) ≤ wm_r G k := by positivity
        have h2 : (wm_r G k : ℝ) = 0 := le_antisymm hcon h1
        exact_mod_cast h2
      rw [this] at hpos
      simp at hpos
    have hkDpos : (0 : ℝ) < k * (2 * k * (g - 1) + 1) := by
      have hg' : (3 : ℝ) ≤ g := by exact_mod_cast hg3
      apply mul_pos (by positivity)
      nlinarith [hk', hg']
    have hlogineq : Real.log (wm_r G k) -
        Real.log (k * (2 * k * (g - 1) + 1)) ≤ Real.log (wm_rM G k) := by
      have h1 : Real.log ((wm_r G k : ℝ) /
          (k * (2 * k * (Fintype.card α - 1) + 1))) ≤
          Real.log (wm_rM G k) :=
        Real.log_le_log (by positivity) hineq
      rw [Real.log_div hrpos.ne' hkDpos.ne'] at h1
      have hg' : ((Fintype.card α : ℝ) - 1) = (g : ℝ) - 1 := by
        rw [hg]
      rw [hg'] at h1
      exact h1
    have heq : 1 - Real.log (k * (2 * k * (g - 1) + 1)) /
        Real.log (wm_r G k) =
        (Real.log (wm_r G k) - Real.log (k * (2 * k * (g - 1) + 1))) /
          Real.log (wm_r G k) := by
      field_simp
    rw [heq]
    gcongr
  · filter_upwards [hlogr, eventually_ge_atTop 2] with k hak hk
    obtain ⟨-, hupper⟩ := wm_theorem1_ineq hconn hcard hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hpos : 0 < Real.log (wm_r G k) :=
      lt_of_lt_of_le (by positivity) hak
    have hrMpos : (0 : ℝ) < wm_rM G k := by
      have hleft := (wm_lemma3 (G := G) (k := k) (by omega) hcore_ne).1
      rw [wm_r_core_eq_tri (by omega) hcard] at hleft
      have hR : 2 ^ k < wm_r (SimpleGraph.completeGraph (Fin 3)) k :=
        wm_pow_lt_r (by omega) wm_nonbip_tri
      have : 0 < wm_r G k := lt_of_lt_of_le (pow_pos (by norm_num) _)
        (lt_of_lt_of_le hR hleft).le
      -- r_M ≥ r/(kD) > 0 由不等式左端
      obtain ⟨hineq, -⟩ := wm_theorem1_ineq hconn hcard hk
      have hpos' : (0 : ℝ) < (wm_r G k : ℝ) /
          (k * (2 * k * (Fintype.card α - 1) + 1)) := by
        apply div_pos (by exact_mod_cast this)
        have hg' : (3 : ℝ) ≤ Fintype.card α := by
          have : 3 ≤ Fintype.card α := by
            have h1 : (wm_coreSet G).card ≤ Fintype.card α := card_le_univ _
            omega
          exact_mod_cast this
        apply mul_pos (by positivity)
        nlinarith [hk', hg']
      exact lt_of_lt_of_le hpos' hineq
    rw [div_le_one hpos]
    exact Real.log_le_log hrMpos (by exact_mod_cast hupper)

/-- Corollary 4：条件 (10) 下的完整稳定性 (1)。 -/
theorem wm_cor4 [Fintype α] [DecidableEq α] (hconn : G.Connected)
    (hcore : (wm_coreSet G).Nonempty)
    (hnb : wm_nonbip (G.induce (wm_coreSet G : Set α)))
    (hmi : wm_matchImmune (G.induce (wm_coreSet G : Set α)))
    (hlim : Tendsto (fun k : ℕ =>
      Real.log (wm_r (G.induce (wm_coreSet G : Set α)) (k - 1)) /
        Real.log (wm_r (G.induce (wm_coreSet G : Set α)) k))
      atTop (nhds 1)) :
    Tendsto (fun k : ℕ => Real.log (wm_rM G k) / Real.log (wm_r G k))
      atTop (nhds 1) := by
  classical
  set H := G.induce (wm_coreSet G : Set α) with hH
  set g := Fintype.card α with hg
  set a : ℕ → ℝ := fun k => Real.log (wm_r H k) with ha
  have ha_ge : ∀ᶠ k in atTop, k * Real.log 2 ≤ a k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hR : 2 ^ k < wm_r H k := wm_pow_lt_r hk hnb
    have hr : (2 : ℝ) ^ k < wm_r H k := by exact_mod_cast hR
    calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by
          rw [Real.log_pow]
      _ ≤ a k := Real.log_le_log (by positivity) hr.le
  have hlogD : Tendsto (fun k : ℕ =>
      Real.log (2 * k * (g - 1) + 1) / a k) atTop (nhds 0) :=
    wm_tendsto_logD_div (by
      have h1 : (wm_coreSet G).card ≤ g := by
        rw [hg]; exact card_le_univ _
      have h2 : 1 ≤ (wm_coreSet G).card := card_pos.mpr hcore
      omega) ha_ge
  -- 下界项 a(k-1)/(a k + log D) → 1
  have hlower_tendsto : Tendsto (fun k : ℕ =>
      a (k - 1) / (a k + Real.log (2 * k * (g - 1) + 1)))
      atTop (nhds 1) := by
    have hdiv := hlim.div (tendsto_const_nhds.add hlogD)
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simp only [add_zero, div_one] at hdiv
    apply hdiv.congr'
    filter_upwards [ha_ge, eventually_ge_atTop 1] with k hak hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have ha_pos : 0 < a k := lt_of_lt_of_le (by positivity) hak
    have hlogD_nonneg : 0 ≤ Real.log (2 * k * (g - 1) + 1) := by
      apply Real.log_nonneg
      have hg' : (1 : ℝ) ≤ g := by
        have h1 : (wm_coreSet G).card ≤ g := by
          rw [hg]; exact card_le_univ _
        have h2 : 1 ≤ (wm_coreSet G).card := card_pos.mpr hcore
        exact_mod_cast (by omega : 1 ≤ g)
      nlinarith [hk', hg']
    have hden : a k + Real.log (2 * k * (g - 1) + 1) ≠ 0 := by
      positivity
    simp only [Pi.div_apply]
    have ha1 : a (k - 1) = Real.log (wm_r H (k - 1)) := rfl
    have hak' : a k = Real.log (wm_r H k) := rfl
    rw [← ha1, ← hak']
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto
    tendsto_const_nhds
  · filter_upwards [ha_ge, eventually_ge_atTop 2] with k hak hk
    obtain ⟨h9a, h9b, h9c⟩ := wm_eq9 hconn hcore hnb hmi hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have ha_pos : 0 < a k := lt_of_lt_of_le (by positivity) hak
    have ha1_pos : 0 < a (k - 1) := by
      have hR : 2 ^ (k - 1) < wm_r H (k - 1) :=
        wm_pow_lt_r (by omega) hnb
      have hr : (2 : ℝ) ^ (k - 1) < wm_r H (k - 1) := by
        exact_mod_cast hR
      have h1 : ((k - 1 : ℕ) : ℝ) * Real.log 2 ≤ a (k - 1) := by
        calc ((k - 1 : ℕ) : ℝ) * Real.log 2 =
            Real.log ((2 : ℝ) ^ (k - 1)) := by
              rw [Real.log_pow]
          _ ≤ a (k - 1) := Real.log_le_log (by positivity) hr.le
      have : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) * Real.log 2 := by
        apply mul_pos _ hlog2
        exact_mod_cast (by omega : 0 < k - 1)
      linarith
    have hlogrM : a (k - 1) ≤ Real.log (wm_rM G k) := by
      have hR1 : 1 ≤ wm_r H (k - 1) := by
        have hR : 2 ^ (k - 1) < wm_r H (k - 1) :=
          wm_pow_lt_r (by omega) hnb
        have : 0 < 2 ^ (k - 1) := pow_pos (by norm_num) _
        omega
      have h9a' : 2 * wm_r H (k - 1) - 1 ≤ wm_rM G k := h9a
      have hle : wm_r H (k - 1) ≤ wm_rM G k := by omega
      exact Real.log_le_log (by exact_mod_cast (by omega :
        0 < wm_r H (k - 1))) (by exact_mod_cast hle)
    have hlogrG : Real.log (wm_r G k) ≤
        a k + Real.log (2 * k * (g - 1) + 1) := by
      have hDpos : (0 : ℝ) < 2 * k * (g - 1) + 1 := by
        have hg' : (1 : ℝ) ≤ g := by
          have h1 : (wm_coreSet G).card ≤ g := by
            rw [hg]; exact card_le_univ _
          have h2 : 1 ≤ (wm_coreSet G).card := card_pos.mpr hcore
          exact_mod_cast (by omega : 1 ≤ g)
        nlinarith [hk', hg']
      have hrHpos : (0 : ℝ) < wm_r H k := by
        have hR : 2 ^ k < wm_r H k := wm_pow_lt_r (by omega) hnb
        have : (0 : ℝ) < 2 ^ k := by positivity
        have hr : (2 : ℝ) ^ k < wm_r H k := by exact_mod_cast hR
        linarith
      calc Real.log (wm_r G k)
          ≤ Real.log ((2 * k * (Fintype.card α - 1) + 1 : ℕ) *
              wm_r H k) := by
            apply Real.log_le_log (by
              have : 0 < wm_r G k := by
                have hleft := (wm_lemma3 (G := G) (k := k) (by omega)
                  hcore).1
                have hR : 2 ^ k < wm_r H k := wm_pow_lt_r (by omega) hnb
                have hpow : 0 < 2 ^ k := pow_pos (by norm_num) _
                have hleft' : wm_r H k ≤ wm_r G k := hleft
                omega
              exact_mod_cast this)
            exact_mod_cast h9c
        _ = a k + Real.log (2 * k * (g - 1) + 1) := by
            rw [Real.log_mul (by positivity) hrHpos.ne',
              add_comm]
            congr 1
            · congr 1
              push_cast [Nat.cast_sub (by
                have h1 : (wm_coreSet G).card ≤ g := by
                  rw [hg]; exact card_le_univ _
                have h2 : 1 ≤ (wm_coreSet G).card := card_pos.mpr hcore
                omega : 1 ≤ g)]
              push_cast [Nat.cast_sub (by
                have h1 : (wm_coreSet G).card ≤ Fintype.card α :=
                  card_le_univ _
                have h2 : 1 ≤ (wm_coreSet G).card := card_pos.mpr hcore
                omega : 1 ≤ Fintype.card α)]
              rw [hg]
    have hlogrG_pos : 0 < Real.log (wm_r G k) := by
      have hleft := (wm_lemma3 (G := G) (k := k) (by omega) hcore).1
      have hR : 2 ^ k < wm_r H k := wm_pow_lt_r (by omega) hnb
      have hr : (2 : ℝ) ^ k < wm_r G k := by
        have : 2 ^ k < wm_r G k := lt_of_lt_of_le hR hleft
        exact_mod_cast this
      calc (0 : ℝ) < k * Real.log 2 := by positivity
        _ = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
        _ ≤ Real.log (wm_r G k) :=
            Real.log_le_log (by positivity) hr.le
    exact wm_div_le_div hlogrM hlogrG hlogrG_pos ha1_pos.le
  · filter_upwards [ha_ge, eventually_ge_atTop 2] with k hak hk
    obtain ⟨h9a, h9b, -⟩ := wm_eq9 hconn hcore hnb hmi hk
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogrG_pos : 0 < Real.log (wm_r G k) := by
      have hleft := (wm_lemma3 (G := G) (k := k) (by omega) hcore).1
      have hR : 2 ^ k < wm_r H k := wm_pow_lt_r (by omega) hnb
      have hr : (2 : ℝ) ^ k < wm_r G k := by
        have : 2 ^ k < wm_r G k := lt_of_lt_of_le hR hleft
        exact_mod_cast this
      calc (0 : ℝ) < k * Real.log 2 := by positivity
        _ = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
        _ ≤ Real.log (wm_r G k) :=
            Real.log_le_log (by positivity) hr.le
    have hrMpos : (0 : ℝ) < wm_rM G k := by
      have hR1 : 1 ≤ wm_r H (k - 1) := by
        have hR : 2 ^ (k - 1) < wm_r H (k - 1) :=
          wm_pow_lt_r (by omega) hnb
        have : 0 < 2 ^ (k - 1) := pow_pos (by norm_num) _
        omega
      have h9a' : 2 * wm_r H (k - 1) - 1 ≤ wm_rM G k := h9a
      have : 0 < wm_rM G k := by omega
      exact_mod_cast this
    rw [div_le_one hlogrG_pos]
    exact Real.log_le_log hrMpos (by exact_mod_cast h9b)


/-- Corollary 5 的例外计数：`2 ≤ k ≤ K` 且 (11) 成立的 `k` 的个数。 -/
noncomputable def wm_excCount (G : SimpleGraph α) (ε : ℝ) (K : ℕ) : ℕ :=
  ((Finset.Icc 2 K).filter fun k =>
    Real.log (wm_rM G k) < (1 - ε) * Real.log (wm_r G k)).card

/-- Corollary 5：例外颜色数个数为 `O(log K)`，对数比在自然密度意义下趋于 1。 -/
theorem wm_cor5 [Fintype α] [DecidableEq α] (hconn : G.Connected)
    (hcore : (wm_coreSet G).Nonempty)
    (hnb : wm_nonbip (G.induce (wm_coreSet G : Set α)))
    (hmi : wm_matchImmune (G.induce (wm_coreSet G : Set α)))
    {ε : ℝ} (hε : 0 < ε) :
    Asymptotics.IsBigO atTop (fun K : ℕ => (wm_excCount G ε K : ℝ))
        (fun K : ℕ => Real.log K) ∧
      Tendsto (fun K : ℕ => (wm_excCount G ε K : ℝ) / K) atTop (nhds 0) := by
  classical
  set H := G.induce (wm_coreSet G : Set α) with hH
  set g := Fintype.card α with hg
  set a : ℕ → ℝ := fun k => Real.log (wm_r H k) with ha
  have hg1 : 1 ≤ g := by
    have h1 : (wm_coreSet G).card ≤ g := by
      rw [hg]; exact card_le_univ _
    have h2 : 1 ≤ (wm_coreSet G).card := card_pos.mpr hcore
    omega
  have ha_pos : ∀ k, 1 ≤ k → 0 < a k := by
    intro k hk
    have hR : 2 ^ k < wm_r H k := wm_pow_lt_r hk hnb
    have hr : (2 : ℝ) ^ k < wm_r H k := by exact_mod_cast hR
    have h1 : (k : ℝ) * Real.log 2 ≤ a k := by
      calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by
            rw [Real.log_pow]
        _ ≤ a k := Real.log_le_log (by positivity) hr.le
    have h2 : (0 : ℝ) < k * Real.log 2 :=
      mul_pos (by exact_mod_cast hk) (Real.log_pos (by norm_num))
    linarith
  have hedge : ∃ x y, H.Adj x y := by
    obtain ⟨x, y, hxy, -⟩ := hnb (fun _ => false)
    exact ⟨x, y, hxy⟩
  have ha_step : ∀ k, 2 ≤ k → a (k - 1) ≤ a k := by
    intro k hk
    have hmono : wm_r H (k - 1) ≤ wm_r H k := by
      have h := wm_r_mono_succ (G := H) (k := k - 1) (by omega) hedge
      rwa [show k - 1 + 1 = k by omega] at h
    have hpos : (0 : ℝ) < wm_r H (k - 1) := by
      have hR : 2 ^ (k - 1) < wm_r H (k - 1) :=
        wm_pow_lt_r (by omega) hnb
      have : (0 : ℝ) < 2 ^ (k - 1) := by positivity
      have hr : (2 : ℝ) ^ (k - 1) < wm_r H (k - 1) := by
        exact_mod_cast hR
      linarith
    exact Real.log_le_log hpos (by exact_mod_cast hmono)
  -- 核心估计：存在 C 使计数 ≤ C (log K + 1)
  obtain ⟨C, hC0, hbound⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ,
      (wm_excCount G ε K : ℝ) ≤ C * (Real.log K + 1) := by
    by_cases hε1 : 1 ≤ ε
    · refine ⟨0, le_rfl, fun K => ?_⟩
      have hempty : wm_excCount G ε K = 0 := by
        unfold wm_excCount
        rw [Finset.card_eq_zero, Finset.filter_false_of_mem]
        intro k hk
        simp only [Finset.mem_Icc] at hk
        obtain ⟨h9a, h9b, -⟩ := wm_eq9 hconn hcore hnb hmi hk.1
        have hrM : 1 ≤ wm_rM G k := by
          have hR : 2 ^ (k - 1) < wm_r H (k - 1) :=
            wm_pow_lt_r (by omega) hnb
          have h9a' : 2 * wm_r H (k - 1) - 1 ≤ wm_rM G k := h9a
          have : 0 < 2 ^ (k - 1) := pow_pos (by norm_num) _
          omega
        have hlogM : 0 ≤ Real.log (wm_rM G k) :=
          Real.log_nonneg (by exact_mod_cast hrM)
        have hlogG : 0 ≤ Real.log (wm_r G k) :=
          Real.log_nonneg (by exact_mod_cast le_trans hrM h9b)
        have hprod : (1 - ε) * Real.log (wm_r G k) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hlogG
        linarith
      rw [hempty]
      simp
    · push Not at hε1
      -- log D_k = o(a_k)，取阈值 K₀
      have ha_ge : ∀ᶠ k in atTop, k * Real.log 2 ≤ a k := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        have hR : 2 ^ k < wm_r H k := wm_pow_lt_r hk hnb
        have hr : (2 : ℝ) ^ k < wm_r H k := by exact_mod_cast hR
        calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by
              rw [Real.log_pow]
          _ ≤ a k := Real.log_le_log (by positivity) hr.le
      have hlogD : Tendsto (fun k : ℕ =>
          Real.log (2 * k * (g - 1) + 1) / a k) atTop (nhds 0) :=
        wm_tendsto_logD_div hg1 ha_ge
      set δ : ℝ := ε / (2 * (1 - ε)) with hδ
      have hδpos : 0 < δ := by
        rw [hδ]; positivity
      obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
        (hlogD.eventually_lt_const hδpos)
      set K₁ : ℕ := max K₀ 3 with hK₁
      have hK₁3 : 3 ≤ K₁ := le_max_right _ _
      have hK₁K₀ : K₀ ≤ K₁ := le_max_left _ _
      set c : ℝ := -Real.log (1 - ε / 2) with hc
      have hcpos : 0 < c := by
        rw [hc]
        have : Real.log (1 - ε / 2) < 0 :=
          Real.log_neg (by linarith) (by linarith)
        linarith
      -- 大例外必有 a(k-1) < (1-ε/2) a k
      have hexc : ∀ k, K₁ < k →
          Real.log (wm_rM G k) < (1 - ε) * Real.log (wm_r G k) →
          a (k - 1) < (1 - ε / 2) * a k := by
        intro k hk hex
        have hk2 : 2 ≤ k := by omega
        have hkK₀ : K₀ ≤ k := le_trans hK₁K₀ hk.le
        obtain ⟨h9a, h9b, h9c⟩ := wm_eq9 hconn hcore hnb hmi hk2
        have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have ha_posk : 0 < a k := ha_pos k (by omega)
        have ha1_pos : 0 < a (k - 1) := ha_pos (k - 1) (by omega)
        have hlogrM : a (k - 1) ≤ Real.log (wm_rM G k) := by
          have h9a' : 2 * wm_r H (k - 1) - 1 ≤ wm_rM G k := h9a
          have hR : 2 ^ (k - 1) < wm_r H (k - 1) :=
            wm_pow_lt_r (by omega) hnb
          have hle : wm_r H (k - 1) ≤ wm_rM G k := by
            have : 0 < 2 ^ (k - 1) := pow_pos (by norm_num) _
            omega
          have hpos : (0 : ℝ) < wm_r H (k - 1) := by
            have hr : (2 : ℝ) ^ (k - 1) < wm_r H (k - 1) := by
              exact_mod_cast hR
            have : (0 : ℝ) < 2 ^ (k - 1) := by positivity
            linarith
          exact Real.log_le_log hpos (by exact_mod_cast hle)
        have hlogrG : Real.log (wm_r G k) ≤
            a k + Real.log (2 * k * (g - 1) + 1) := by
          have hrHpos : (0 : ℝ) < wm_r H k := by
            have hR : 2 ^ k < wm_r H k := wm_pow_lt_r (by omega) hnb
            have hr : (2 : ℝ) ^ k < wm_r H k := by exact_mod_cast hR
            have : (0 : ℝ) < 2 ^ k := by positivity
            linarith
          calc Real.log (wm_r G k)
              ≤ Real.log ((2 * k * (Fintype.card α - 1) + 1 : ℕ) *
                  wm_r H k) := by
                apply Real.log_le_log _ (by exact_mod_cast h9c)
                have hleft := (wm_lemma3 (G := G) (k := k) (by omega)
                  hcore).1
                have hleft' : wm_r H k ≤ wm_r G k := hleft
                have hR : 2 ^ k < wm_r H k :=
                  wm_pow_lt_r (by omega) hnb
                have : 0 < wm_r G k := by
                  have : 0 < 2 ^ k := pow_pos (by norm_num) _
                  omega
                exact_mod_cast this
            _ = a k + Real.log (2 * k * (g - 1) + 1) := by
                rw [Real.log_mul (by positivity) hrHpos.ne', add_comm]
                congr 1
                congr 1
                push_cast [Nat.cast_sub (by
                  have h1 : (wm_coreSet G).card ≤ g := by
                    rw [hg]; exact card_le_univ _
                  have h2 : 1 ≤ (wm_coreSet G).card :=
                    card_pos.mpr hcore
                  omega : 1 ≤ g)]
                push_cast [Nat.cast_sub (by
                  have h1 : (wm_coreSet G).card ≤ Fintype.card α :=
                    card_le_univ _
                  have h2 : 1 ≤ (wm_coreSet G).card :=
                    card_pos.mpr hcore
                  omega : 1 ≤ Fintype.card α)]
                rw [hg]
        have hlogD_le : Real.log (2 * k * (g - 1) + 1) ≤ δ * a k := by
          have h := hK₀ k hkK₀
          have := (div_lt_iff₀ ha_posk).mp h
          linarith [this.le]
        by_contra hcon
        push Not at hcon
        have hδeq : (1 - ε) * δ = ε / 2 := by
          rw [hδ]; field_simp
        have hlogG_nonneg : 0 ≤ Real.log (wm_r G k) := by
          have hleft := (wm_lemma3 (G := G) (k := k) (by omega)
            hcore).1
          have hleft' : wm_r H k ≤ wm_r G k := hleft
          have hR : 2 ^ k < wm_r H k := wm_pow_lt_r (by omega) hnb
          have : 1 ≤ wm_r G k := by
            have : 0 < 2 ^ k := pow_pos (by norm_num) _
            omega
          exact Real.log_nonneg (by exact_mod_cast this)
        have key : (1 - ε) * Real.log (wm_r G k) ≤ a (k - 1) := by
          calc (1 - ε) * Real.log (wm_r G k)
              ≤ (1 - ε) * (a k + δ * a k) := by
                apply mul_le_mul_of_nonneg_left _ (by linarith)
                linarith [hlogrG, hlogD_le]
            _ = (1 - ε / 2) * a k := by
                have : (1 - ε) * (a k + δ * a k) =
                    (1 - ε) * a k + ((1 - ε) * δ) * a k := by ring
                rw [this, hδeq]; ring
            _ ≤ a (k - 1) := hcon
        linarith [hex, hlogrM, key]
      -- log a_K 的上界
      have hloga : ∀ K, 2 ≤ K →
          Real.log (a K) ≤ (|Real.log g| + 2) * (Real.log K + 1) := by
        intro K hK
        have hK' : (2 : ℝ) ≤ K := by exact_mod_cast hK
        have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg1
        have hcardH : Fintype.card (wm_coreSet G) ≤ g := by
          rw [hg]
          exact Fintype.card_subtype_le _
        have haK_le : a K ≤ g * K ^ 2 := by
          have hrle : wm_r H K ≤
              (K + 1) ^ (K * (Fintype.card (wm_coreSet G) - 1)) :=
            wm_r_le (by omega)
          have hpos : (0 : ℝ) < wm_r H K := by
            have hR : 2 ^ K < wm_r H K := wm_pow_lt_r (by omega) hnb
            have hr : (2 : ℝ) ^ K < wm_r H K := by exact_mod_cast hR
            have : (0 : ℝ) < 2 ^ K := by positivity
            linarith
          calc a K ≤ Real.log ((K + 1 : ℕ) ^
                  (K * (Fintype.card (wm_coreSet G) - 1))) :=
                Real.log_le_log hpos (by exact_mod_cast hrle)
            _ = (K * (Fintype.card (wm_coreSet G) - 1) : ℕ) *
                  Real.log (K + 1) := by
                rw [Real.log_pow]
                push_cast
                ring
            _ ≤ g * K ^ 2 := by
                have hlog : Real.log ((K : ℝ) + 1) ≤ K := by
                  have h := Real.log_le_sub_one_of_pos
                    (show (0 : ℝ) < K + 1 by positivity)
                  linarith
                have hlog_nonneg : 0 ≤ Real.log ((K : ℝ) + 1) :=
                  Real.log_nonneg (by linarith)
                have hcoef : ((K * (Fintype.card (wm_coreSet G) - 1) : ℕ) : ℝ)
                    ≤ K * g := by
                  push_cast
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  have h1 : ((Fintype.card (wm_coreSet G) - 1 : ℕ) : ℝ)
                      ≤ g := by
                    have : Fintype.card (wm_coreSet G) - 1 ≤ g := by
                      omega
                    exact_mod_cast this
                  exact h1
                calc ((K * (Fintype.card (wm_coreSet G) - 1) : ℕ) : ℝ) *
                      Real.log (K + 1)
                    ≤ (K * g) * K :=
                      mul_le_mul hcoef hlog hlog_nonneg (by positivity)
                  _ = g * K ^ 2 := by ring
        have haKpos : 0 < a K := ha_pos K (by omega)
        calc Real.log (a K) ≤ Real.log (g * K ^ 2) :=
              Real.log_le_log haKpos haK_le
          _ = Real.log g + 2 * Real.log K := by
              rw [Real.log_mul (by positivity) (by positivity),
                Real.log_pow]
              push_cast
              ring
          _ ≤ (|Real.log g| + 2) * (Real.log K + 1) := by
              have hlogK : 0 < Real.log (K : ℝ) :=
                Real.log_pos (by linarith)
              have h1 : Real.log g ≤ |Real.log g| := le_abs_self _
              nlinarith [abs_nonneg (Real.log g), hlogK, h1]
      refine ⟨K₁ + (|Real.log g| + 2) / c,
        by positivity, fun K => ?_⟩
      have hlogK1 : (1 : ℝ) ≤ Real.log K + 1 := by
        rcases Nat.lt_or_ge K 2 with hK | hK
        · interval_cases K <;> simp
        · have : 0 ≤ Real.log (K : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
          linarith
      by_cases hKK : K ≤ K₁
      · have hcount : wm_excCount G ε K ≤ K₁ := by
          unfold wm_excCount
          calc ((Finset.Icc 2 K).filter _).card
              ≤ (Finset.Icc 2 K).card := Finset.card_filter_le _ _
            _ ≤ K := by simp [Nat.card_Icc]
            _ ≤ K₁ := hKK
        calc (wm_excCount G ε K : ℝ) ≤ K₁ := by exact_mod_cast hcount
          _ ≤ (K₁ + (|Real.log g| + 2) / c) * (Real.log K + 1) := by
              have hcoef : (0 : ℝ) ≤ (|Real.log g| + 2) / c := by
                positivity
              nlinarith [hlogK1, hcoef,
                show (0 : ℝ) ≤ K₁ by positivity]
      · push Not at hKK
        -- 大例外集与伸缩和
        set E : Finset ℕ := (Finset.Icc 2 K).filter fun k =>
          Real.log (wm_rM G k) < (1 - ε) * Real.log (wm_r G k) with hE
        set E' : Finset ℕ := E.filter (K₁ < ·) with hE'
        have hcount_split : E.card ≤ K₁ + E'.card := by
          have h1 : E.card = (E.filter (K₁ < ·)).card +
              (E.filter (¬ K₁ < ·)).card :=
            (Finset.card_filter_add_card_filter_not (s := E)
              (fun k => K₁ < k)).symm
          have h2 : (E.filter (¬ K₁ < ·)).card ≤ K₁ := by
            calc (E.filter (¬ K₁ < ·)).card
                ≤ (Finset.Icc 2 K₁).card := by
                  apply Finset.card_le_card
                  intro k hk
                  simp only [hE, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
                  omega
              _ ≤ K₁ := by simp [Nat.card_Icc]
          have hE'eq : E'.card = (E.filter (K₁ < ·)).card := rfl
          omega
        have hterm : ∀ k ∈ E',
            c < Real.log (a k) - Real.log (a (k - 1)) := by
          intro k hk
          simp only [hE', hE, Finset.mem_filter, Finset.mem_Icc] at hk
          have hkK₁ : K₁ < k := hk.2
          have hex := hexc k hkK₁ hk.1.2
          have ha_posk : 0 < a k := ha_pos k (by omega)
          have ha1_pos : 0 < a (k - 1) := ha_pos (k - 1) (by omega)
          have hratio : a (k - 1) / a k < 1 - ε / 2 := by
            rw [div_lt_iff₀ ha_posk]
            linarith [hex]
          have hlogratio : Real.log (a (k - 1) / a k) <
              Real.log (1 - ε / 2) :=
            Real.log_lt_log (by positivity) hratio
          rw [Real.log_div ha1_pos.ne' ha_posk.ne'] at hlogratio
          rw [hc]
          linarith [hlogratio]
        have hsum : c * E'.card ≤ Real.log (a K) := by
          have h1 : c * E'.card ≤
              ∑ k ∈ E', (Real.log (a k) - Real.log (a (k - 1))) := by
            have hconst : c * E'.card = ∑ _k ∈ E', c := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hconst]
            exact Finset.sum_le_sum fun k hk => (hterm k hk).le
          have h2 : ∑ k ∈ E', (Real.log (a k) - Real.log (a (k - 1))) =
              ∑ i ∈ E'.image (· - 1),
                (Real.log (a (i + 1)) - Real.log (a i)) := by
            rw [Finset.sum_image]
            · apply Finset.sum_congr rfl
              intro k hk
              simp only [hE', Finset.mem_filter] at hk
              have : k - 1 + 1 = k := by omega
              rw [this]
            · intro x hx y hy hxy
              have hx2 : K₁ < x := (Finset.mem_filter.mp hx).2
              have hy2 : K₁ < y := (Finset.mem_filter.mp hy).2
              simp only [] at hxy
              omega
          have h3 : ∑ i ∈ E'.image (· - 1),
                (Real.log (a (i + 1)) - Real.log (a i)) ≤
              ∑ i ∈ Finset.Ico K₁ K,
                (Real.log (a (i + 1)) - Real.log (a i)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro i hi
              simp only [Finset.mem_image, hE', hE, Finset.mem_filter,
                Finset.mem_Icc] at hi
              obtain ⟨k, ⟨⟨⟨hk2, hkK⟩, -⟩, hkK₁⟩, rfl⟩ := hi
              simp only [Finset.mem_Ico]
              omega
            · intro i hi _
              simp only [Finset.mem_Ico] at hi
              have hstep : a i ≤ a (i + 1) := by
                have h := ha_step (i + 1) (by omega)
                rwa [show i + 1 - 1 = i by omega] at h
              have hai : 0 < a i := ha_pos i (by omega)
              have := Real.log_le_log hai hstep
              linarith
          have h4 : ∑ i ∈ Finset.Ico K₁ K,
                (Real.log (a (i + 1)) - Real.log (a i)) =
              Real.log (a K) - Real.log (a K₁) :=
            by
            rw [Finset.sum_Ico_eq_sum_range]
            have h := Finset.sum_range_sub
              (fun i => Real.log (a (K₁ + i))) (K - K₁)
            rw [show K₁ + (K - K₁) = K by omega] at h
            simpa [add_assoc] using h
          have hlogK₁ : 0 ≤ Real.log (a K₁) := by
            apply Real.log_nonneg
            have h := ha_pos K₁ (by omega)
            have hge : (K₁ : ℝ) * Real.log 2 ≤ a K₁ := by
              have hR : 2 ^ K₁ < wm_r H K₁ :=
                wm_pow_lt_r (by omega) hnb
              have hr : (2 : ℝ) ^ K₁ < wm_r H K₁ := by
                exact_mod_cast hR
              calc (K₁ : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ K₁) := by
                    rw [Real.log_pow]
                _ ≤ a K₁ := Real.log_le_log (by positivity) hr.le
            have : (1 : ℝ) ≤ K₁ * Real.log 2 := by
              have hlog2 : (0.5 : ℝ) < Real.log 2 := by
                have h := Real.log_two_gt_d9
                norm_num at h ⊢
                linarith
              have hK₁' : (3 : ℝ) ≤ K₁ := by
                exact_mod_cast le_max_right K₀ 3
              nlinarith
            linarith
          linarith [h1, h2.le, h3, h4.le, hlogK₁]
        have hE'card : (E'.card : ℝ) ≤
            ((|Real.log g| + 2) / c) * (Real.log K + 1) := by
          have h := hloga K (by omega)
          have hcc : c * E'.card ≤
              (|Real.log g| + 2) * (Real.log K + 1) :=
            le_trans hsum h
          rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
          linarith [hcc]
        calc (wm_excCount G ε K : ℝ) = E.card := rfl
          _ ≤ K₁ + E'.card := by exact_mod_cast hcount_split
          _ ≤ (K₁ + (|Real.log g| + 2) / c) * (Real.log K + 1) := by
              have hcoef : (0 : ℝ) ≤ (|Real.log g| + 2) / c := by
                positivity
              have hK₁le : (K₁ : ℝ) ≤ K₁ * (Real.log K + 1) := by
                nlinarith [hlogK1, show (0 : ℝ) ≤ K₁ by positivity]
              calc (K₁ : ℝ) + E'.card
                  ≤ K₁ * (Real.log K + 1) +
                      ((|Real.log g| + 2) / c) * (Real.log K + 1) :=
                    add_le_add hK₁le hE'card
                _ = (K₁ + (|Real.log g| + 2) / c) *
                      (Real.log K + 1) := by ring
  constructor
  · rw [Asymptotics.isBigO_iff]
    refine ⟨2 * C, ?_⟩
    filter_upwards [eventually_ge_atTop 3] with K hK
    have hlogK : 1 ≤ Real.log (K : ℝ) := by
      have h1 : Real.log 3 ≤ Real.log K :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hK)
      have h2 : (1 : ℝ) < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have h := Real.exp_one_lt_three
        norm_num at h ⊢
        linarith
      linarith
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by linarith)]
    calc (wm_excCount G ε K : ℝ) ≤ C * (Real.log K + 1) := hbound K
      _ ≤ 2 * C * Real.log K := by nlinarith [hC0, hlogK]
  · apply squeeze_zero (g := fun K : ℕ => C * (Real.log K / K) + C / K) (fun K => by positivity) _ _
    · intro K
      by_cases hK : K = 0
      · subst hK; simp [wm_excCount]
      · have hKpos : 0 < K := Nat.pos_of_ne_zero hK
        rw [div_le_iff₀ (by exact_mod_cast hKpos : (0 : ℝ) < K)]
        calc (wm_excCount G ε K : ℝ) ≤ C * (Real.log K + 1) := hbound K
          _ = (C * (Real.log K / K) + C / K) * K := by
              field_simp
    · have h1 : Tendsto (fun K : ℕ => C * (Real.log K / K))
          atTop (nhds 0) := by
        simpa using wm_tendsto_log_div.const_mul C
      have h2 : Tendsto (fun K : ℕ => C / K) atTop (nhds 0) :=
        tendsto_const_div_atTop_nhds_zero_nat C
      simpa using h1.add h2

end WmF
