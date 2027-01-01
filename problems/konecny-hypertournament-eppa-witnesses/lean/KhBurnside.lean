import Mathlib.GroupTheory.Transfer

/-!
# Burnside 正规 p-补定理（有限群分类前置之二）

前置背景：`problems/konecny-hypertournament-eppa-witnesses` 伴随文
`TernaryFamilies.md` §2 用 Burnside transfer 得奇阶正规补
（p = 2、Sylow 2-子群循环情形）。

Mathlib 已有转移同态与 Burnside 定理核心
（`MonoidHom.ker_transferSylow_isComplement'`，假设 `N_G(P) ≤ C_G(P)`），
本文件不重造转移，只做两层封装：
1. 一般 p 版：假设写成 `P ⊆ Z(N_G(P))` 的逐点形式，
   结论打包为正规子群 `N`、补关系 `IsComplement' N P`
   （即 `N ∩ P = 1` 且 `N * P = G`）与 `p ∤ |N|`；
2. 特例：Sylow 2-子群循环 ⇒ 存在正规奇阶补
   （2 是偶阶群的最小素因子，用 Mathlib 的
   `IsCyclic.isComplement'`；奇阶群取 `N = G`）。
-/

open Subgroup

/-- `2 ∤ n` 蕴含 `n` 为奇数。 -/
theorem bn_odd_of_not_dvd_two {n : ℕ} (h : ¬ 2 ∣ n) : Odd n := by
  rw [Nat.odd_iff]
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · exact absurd (Nat.dvd_of_mod_eq_zero h0) h
  · exact h1

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- **Burnside 正规 p-补定理**：`P` 为 Sylow p-子群且含于其正规化子的中心
（逐点形式：正规化子中元素与 `P` 中元素逐个交换），
则存在正规 p-补 `N`：`N` 正规、`IsComplement' N P`、`p ∤ |N|`。 -/
theorem bn_normal_complement (P : Sylow p G)
    (h : ∀ n ∈ normalizer (P : Subgroup G), ∀ x ∈ (P : Subgroup G), n * x = x * n) :
    ∃ N : Subgroup G, N.Normal ∧ IsComplement' N (P : Subgroup G) ∧
      ¬ p ∣ Nat.card N := by
  have hP : normalizer (P : Subgroup G) ≤ centralizer ((P : Subgroup G) : Set G) :=
    fun n hn x hx => (h n hn x hx).symm
  exact ⟨(MonoidHom.transferSylow P hP).ker, inferInstance,
    MonoidHom.ker_transferSylow_isComplement' P hP,
    MonoidHom.not_dvd_card_ker_transferSylow P hP⟩

/-- 同上，假设写成子群包含 `P ≤ Z(N_G(P))`（中心经子群包含映射到 `G`）。 -/
theorem bn_normal_complement_of_le_center (P : Sylow p G)
    (h : (P : Subgroup G) ≤
      (Subgroup.center (normalizer (P : Subgroup G) : Subgroup G)).map (normalizer (P : Subgroup G)).subtype) :
    ∃ N : Subgroup G, N.Normal ∧ IsComplement' N (P : Subgroup G) ∧
      ¬ p ∣ Nat.card N := by
  apply bn_normal_complement P
  intro n hn x hx
  obtain ⟨⟨y, hy⟩, hyz, rfl⟩ := h hx
  have hc := congrArg Subtype.val (Subgroup.mem_center_iff.mp hyz ⟨n, hn⟩)
  simpa using hc

/-- **特例（TernaryFamilies §2 所需）**：Sylow 2-子群循环，
则存在正规奇阶补 `N`：`N` 正规、`IsComplement' N P`、`|N|` 为奇数。 -/
theorem bn_odd_normal_complement_of_cyclic_sylow_two (P : Sylow 2 G)
    (hP : IsCyclic P) :
    ∃ N : Subgroup G, N.Normal ∧ IsComplement' N (P : Subgroup G) ∧
      Odd (Nat.card N) := by
  by_cases h2 : 2 ∣ Nat.card G
  · -- 偶阶：2 是最小素因子，套 Mathlib 的循环 Sylow 补定理
    have hmin : (Nat.card G).minFac = 2 :=
      le_antisymm (Nat.minFac_le_of_dvd (by norm_num) h2)
        (Nat.minFac_prime (by
          rintro h1; rw [h1] at h2; exact absurd h2 (by norm_num))).two_le
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine ⟨(MonoidHom.transferSylow P
        (hP.normalizer_le_centralizer hmin)).ker, inferInstance,
      hP.isComplement' hmin, ?_⟩
    exact bn_odd_of_not_dvd_two (MonoidHom.not_dvd_card_ker_transferSylow P
      (hP.normalizer_le_centralizer hmin))
  · -- 奇阶：P 平凡，取 N = G
    obtain ⟨k, hk⟩ := P.isPGroup.exists_card_eq
    have hk0 : k = 0 := by
      by_contra hk0
      exact h2 ((dvd_pow_self 2 hk0) |>.trans (hk ▸ card_subgroup_dvd_card _))
    have hPbot : (P : Subgroup G) = ⊥ :=
      eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero])
    refine ⟨⊤, inferInstance, hPbot ▸ isComplement'_top_bot, ?_⟩
    rw [Subgroup.card_top]
    exact bn_odd_of_not_dvd_two h2
