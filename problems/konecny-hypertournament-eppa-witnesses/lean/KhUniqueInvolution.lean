import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Group.Semiconj.Basic

/-!
# 唯一对合的有限 2-群刻画（有限群分类前置引理）

`TernaryFamilies.md` §2 用到的 standard characterization：
有限 2-群若恰有一个对合，则它循环或广义四元数群。
本模块证显式呈现版：或由单个元素生成；或存在 `n ≥ 2` 与生成元
`a b`，`orderOf a = 2^n`，`b^2 = a^(2^(n-1))`（即唯一对合），
`b⁻¹ * a * b = a⁻¹`，且每元素形如 `a^i` 或 `b * a^i`。
另证唯一对合在中心、每非单位元的适当 2 幂次幂等于该对合。
-/

namespace Kh

open Subgroup

variable {G : Type*} [Group G]

/-- 循环或广义四元数的显式呈现。 -/
def UiPres (G : Type*) [Group G] : Prop :=
  (∃ a : G, ∀ x : G, x ∈ zpowers a) ∨
  ∃ (n : ℕ) (a b : G), 2 ≤ n ∧ orderOf a = 2 ^ n ∧
    b ^ 2 = a ^ (2 ^ (n - 1)) ∧ b⁻¹ * a * b = a⁻¹ ∧
    ∀ x : G, x ∈ zpowers a ∨ ∃ i : ℤ, x = b * a ^ i

/-- 恰有一个对合。 -/
def UiUnique (G : Type*) [Group G] : Prop :=
  ∃ z : G, orderOf z = 2 ∧ ∀ x : G, orderOf x = 2 → x = z

theorem ui_z_ne_one {z : G} (hz : orderOf z = 2) : z ≠ 1 := by
  intro h; rw [h, orderOf_one] at hz; exact absurd hz (by norm_num)

theorem ui_z_sq {z : G} (hz : orderOf z = 2) : z ^ 2 = 1 := by
  rw [← hz]; exact pow_orderOf_eq_one z

/-- 共轭保持阶，故唯一对合在中心。 -/
theorem ui_central {z : G} (hz : orderOf z = 2)
    (hu : ∀ x : G, orderOf x = 2 → x = z) (g : G) : g * z = z * g := by
  have h : orderOf (g * z * g⁻¹) = 2 := by
    have hs : SemiconjBy g z (g * z * g⁻¹) := by
      rw [SemiconjBy]; group
    rw [← hs.orderOf_eq g]; exact hz
  have h2 := hu _ h
  calc g * z = (g * z * g⁻¹) * g := by group
    _ = z * g := by rw [h2]

/-- 平方为 1 的非单位元即唯一对合。 -/
theorem ui_eq_z_of_sq {z x : G} (hu : ∀ y : G, orderOf y = 2 → y = z)
    (hx : x ≠ 1) (h : x ^ 2 = 1) : x = z := by
  apply hu
  have hdvd : orderOf x ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) hx
  · exact h2

/-- 2-群中每非单位元的适当幂是唯一对合。 -/
theorem ui_pow_eq_z [Finite G] (hG : IsPGroup 2 G) {z x : G}
    (hu : ∀ y : G, orderOf y = 2 → y = z) (hx : x ≠ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ orderOf x = 2 ^ k ∧ x ^ (2 ^ (k - 1)) = z := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) x
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk; exact absurd hk hx
    · exact h
  refine ⟨k, hk1, hk, hu _ ?_⟩
  rw [orderOf_pow' _ (by positivity : 2 ^ (k - 1) ≠ 0), hk]
  have : Nat.gcd (2 ^ k) (2 ^ (k - 1)) = 2 ^ (k - 1) :=
    Nat.gcd_eq_right (pow_dvd_pow 2 (Nat.sub_le k 1))
  rw [this]
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp [pow_succ]

/-- 数论步：`u` 奇、`2^n ∤ u±1`、`2^n ∣ (u-1)k` 时方程
`i(1+u)+k ≡ 0 (mod 2^n)` 可解。 -/
theorem ui_coprime_pow_two {w : ℤ} (hw : Odd w) (t : ℕ) :
    IsCoprime w ((2 : ℤ) ^ t) := by
  rw [Int.isCoprime_iff_nat_coprime]
  simp only [Int.natAbs_pow]
  show Nat.Coprime w.natAbs (2 ^ t)
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm]
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
    (by obtain ⟨t, ht⟩ := hw.natAbs; rintro ⟨s, hs⟩; omega)

theorem ui_solve {n : ℕ} {u k : ℤ} (hu : Odd u)
    (h1 : ¬ (2 : ℤ) ^ n ∣ u - 1) (h2 : ¬ (2 : ℤ) ^ n ∣ u + 1)
    (hk : (2 : ℤ) ^ n ∣ (u - 1) * k) :
    ∃ i : ℤ, (2 : ℤ) ^ n ∣ i * (1 + u) + k := by
  have hup1 : 1 + u ≠ 0 := by
    intro h; apply h2; rw [show u + 1 = 0 by linarith]; exact dvd_zero _
  obtain ⟨s, m, hm, hfac⟩ := Nat.exists_eq_two_pow_mul_odd
    (Int.natAbs_ne_zero.mpr hup1)
  -- 1+u = 2^s * w，w 奇
  obtain ⟨w, hw, hwu⟩ : ∃ w : ℤ, Odd w ∧ 1 + u = 2 ^ s * w := by
    rcases Int.natAbs_eq_iff.mp (by rw [hfac] : (1 + u).natAbs = 2 ^ s * m) with h | h
    · exact ⟨m, hm.natCast, by rw [h]; push_cast; ring⟩
    · exact ⟨-(m : ℤ), hm.natCast.neg, by rw [h]; push_cast; ring⟩
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · exfalso; simp at hwu
      obtain ⟨t, ht⟩ := hu; obtain ⟨t', ht'⟩ := hw; omega
    · exact h
  have hsn : s < n := by
    by_contra h
    apply h2
    have : (2 : ℤ) ^ n ∣ 2 ^ s := pow_dvd_pow 2 (Nat.le_of_not_lt h)
    have : (2 : ℤ) ^ n ∣ 1 + u := dvd_trans this (by rw [hwu]; exact dvd_mul_right _ _)
    rwa [add_comm] at this
  have hcop : ∀ t : ℕ, IsCoprime w ((2 : ℤ) ^ t) := fun t => ui_coprime_pow_two hw t
  -- 2^s ∣ k
  have hsk : (2 : ℤ) ^ s ∣ k := by
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · -- s = 1：k 偶，否则与 2^n 互素推出 2^n ∣ u-1
      by_contra hcon
      have hodd : Odd k := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        simpa using hcon
      apply h1
      have hc : IsCoprime k ((2 : ℤ) ^ n) := ui_coprime_pow_two hodd n
      exact hc.symm.dvd_of_dvd_mul_right hk
    · -- s ≥ 2：u ≡ 3 (mod 4)，u-1 = 2 * 奇数
      have h4 : (4 : ℤ) ∣ 1 + u := by
        rw [hwu]
        exact dvd_trans (show (4 : ℤ) ∣ 2 ^ s by
          have : (4 : ℤ) = 2 ^ 2 := by norm_num
          rw [this]; exact pow_dvd_pow 2 (by omega)) (dvd_mul_right _ _)
      obtain ⟨w', hw', hu'⟩ : ∃ w' : ℤ, Odd w' ∧ u - 1 = 2 * w' := by
        obtain ⟨t, ht⟩ := h4
        refine ⟨2 * t - 1, by use t - 1; ring, by linarith⟩
      have h2n : (2 : ℤ) ^ (n - 1) ∣ k := by
        have hn1 : (2 : ℤ) ^ n = 2 * 2 ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        rw [hn1, hu'] at hk
        have hk' : (2 : ℤ) ^ (n - 1) ∣ w' * k := by
          rw [mul_assoc] at hk
          exact Int.dvd_of_mul_dvd_mul_left (by norm_num : (2 : ℤ) ≠ 0) (a := 2) hk
        have hc : IsCoprime w' ((2 : ℤ) ^ (n - 1)) := ui_coprime_pow_two hw' (n - 1)
        exact hc.symm.dvd_of_dvd_mul_left hk'
      exact dvd_trans (pow_dvd_pow 2 (by omega : s ≤ n - 1)) h2n
  obtain ⟨k', hk'⟩ := hsk
  obtain ⟨i, j, hij⟩ := hcop (n - s)
  refine ⟨-k' * i, ?_⟩
  have hn2 : (2 : ℤ) ^ n = 2 ^ s * 2 ^ (n - s) := by
    rw [← pow_add]; congr 1; omega
  rw [hn2]
  use k' * j
  rw [hwu, hk']
  have : (-k' * i) * (2 ^ s * w) + 2 ^ s * k'
      = 2 ^ s * k' * (1 - i * w) := by ring
  rw [this]
  have h1w : 1 - i * w = j * 2 ^ (n - s) := by linarith [hij]
  rw [h1w]; ring

/-- 指数 2 子群的陪集分解与平方落入。 -/
theorem ui_index_two {H : Subgroup G} (hH : H.index = 2) {x : G} (hx : x ∉ H) :
    (∀ y : G, y ∈ H ∨ ∃ h ∈ H, y = x * h) ∧ ∀ y : G, y ^ 2 ∈ H := by
  classical
  haveI : H.Normal := H.normal_of_index_eq_two hH
  haveI : H.FiniteIndex := ⟨by rw [hH]; norm_num⟩
  haveI : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hcard : Nat.card (G ⧸ H) = 2 := by rw [← H.index_eq_card]; exact hH
  have hsq : ∀ q : G ⧸ H, q ^ 2 = 1 := by
    intro q
    apply (orderOf_dvd_iff_pow_eq_one).mp
    have h := orderOf_dvd_natCard q
    rw [hcard] at h; exact h
  constructor
  · intro y
    by_cases hy : y ∈ H
    · exact Or.inl hy
    · right
      have hxy : (QuotientGroup.mk y : G ⧸ H) = QuotientGroup.mk x := by
        have hne : ∀ q : G ⧸ H, q ≠ 1 → q = QuotientGroup.mk x := by
          intro q hq
          by_contra hcon
          -- 1、mk x、q 三个不同元素与基数 2 矛盾
          have hx1 : (QuotientGroup.mk x : G ⧸ H) ≠ 1 := by
            rw [Ne, QuotientGroup.eq_one_iff]; exact hx
          have hfin : Fintype.card (G ⧸ H) = 2 := by
            rw [← Nat.card_eq_fintype_card]; exact hcard
          have h3 : ({1, QuotientGroup.mk x, q} : Finset (G ⧸ H)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_singleton]
            · simp [Ne.symm hcon]
            · simp [Ne.symm hx1, Ne.symm hq]
          have := Finset.card_le_univ ({1, QuotientGroup.mk x, q} : Finset (G ⧸ H))
          rw [h3, hfin] at this; omega
        apply hne
        rw [Ne, QuotientGroup.eq_one_iff]; exact hy
      refine ⟨x⁻¹ * y, ?_, by group⟩
      have : (QuotientGroup.mk (x⁻¹ * y) : G ⧸ H) = 1 := by
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hxy, inv_mul_cancel]
      rwa [QuotientGroup.eq_one_iff] at this
  · intro y
    have h : (QuotientGroup.mk (y ^ 2) : G ⧸ H) = 1 := by
      rw [QuotientGroup.mk_pow]; exact hsq _
    rwa [QuotientGroup.eq_one_iff] at h

/-- 指数 2 子群外的元素平方为 1 不可能（唯一对合在子群内）。 -/
theorem ui_no_invol_out {H : Subgroup G} {z y : G}
    (hu : ∀ w : G, orderOf w = 2 → w = z) (hzH : z ∈ H)
    (hy : y ∉ H) (h : y ^ 2 = 1) : False := by
  have hy1 : y ≠ 1 := fun e => hy (e.symm ▸ H.one_mem)
  exact hy (ui_eq_z_of_sq hu hy1 h ▸ hzH)

/-- 最大阶界：`y^(2^n) = z ≠ 1` 与阶 ≤ 2^n 矛盾。 -/
theorem ui_max_contra [Finite G] (hG : IsPGroup 2 G) {z y : G} {n : ℕ}
    (hz : z ≠ 1) (hmax : ∀ w : G, orderOf w ≤ 2 ^ n) (h : y ^ (2 ^ n) = z) :
    False := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := (IsPGroup.iff_orderOf.mp hG) y
  have htn : t ≤ n := by
    have hle := hmax y; rw [ht] at hle
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
  apply hz
  rw [← h]
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [ht]; exact pow_dvd_pow 2 htn

/-- 共轭作用 `a ↦ a^u`、`x^2 = a^k` 时 `(a^i x)^2` 的公式。 -/
theorem ui_sq_formula {a x : G} {u k i : ℤ}
    (hconj : x * a * x⁻¹ = a ^ u) (hx2 : x ^ 2 = a ^ k) :
    (a ^ i * x) ^ 2 = a ^ (i * (1 + u) + k) := by
  have hc : x * a ^ i * x⁻¹ = a ^ (u * i) := by
    rw [← conj_zpow, hconj, ← zpow_mul]
  calc (a ^ i * x) ^ 2 = a ^ i * (x * a ^ i * x⁻¹) * x ^ 2 := by rw [pow_two]; group
    _ = a ^ (i * (1 + u) + k) := by
        rw [hc, hx2, ← zpow_add, ← zpow_add]; congr 1; ring

/-- 作用指数必为 ±1：否则调整出子群外的对合。 -/
theorem ui_action_pm {H : Subgroup G} {z a x : G} {n : ℕ} {u k : ℤ}
    (hu : ∀ w : G, orderOf w = 2 → w = z) (hzH : z ∈ H)
    (ha : orderOf a = 2 ^ n) (hxH : x ∉ H) (haH : a ∈ H)
    (hconj : x * a * x⁻¹ = a ^ u) (hx2 : x ^ 2 = a ^ k) (huodd : Odd u) :
    (2 : ℤ) ^ n ∣ u - 1 ∨ (2 : ℤ) ^ n ∣ u + 1 := by
  by_contra hcon
  push_neg at hcon
  -- 共轭固定 x^2 给出 2^n ∣ (u-1)k
  have hfix : x * a ^ k * x⁻¹ = a ^ k := by
    rw [← hx2]; group
  have hck : x * a ^ k * x⁻¹ = a ^ (u * k) := by
    rw [← conj_zpow, hconj, ← zpow_mul]
  have hdvd : (2 : ℤ) ^ n ∣ (u - 1) * k := by
    have h1 : a ^ ((u - 1) * k) = 1 := by
      rw [show (u - 1) * k = u * k - k by ring, zpow_sub, ← hck, hfix,
        mul_inv_cancel]
    have h2 : (orderOf a : ℤ) ∣ (u - 1) * k :=
      orderOf_dvd_iff_zpow_eq_one.mpr h1
    rw [ha] at h2; exact_mod_cast h2
  obtain ⟨i, hi⟩ := ui_solve huodd hcon.1 hcon.2 hdvd
  apply ui_no_invol_out hu hzH (y := a ^ i * x) ?_ ?_
  · intro hmem
    apply hxH
    have : x = (a ^ i)⁻¹ * (a ^ i * x) := by group
    rw [this]
    exact H.mul_mem (H.inv_mem (zpow_mem haH i)) hmem
  · rw [ui_sq_formula hconj hx2]
    obtain ⟨t, ht⟩ := hi
    have h1 : a ^ ((2 : ℤ) ^ n) = 1 := by
      have e : (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) := by push_cast; ring
      rw [e, zpow_natCast, ← ha]; exact pow_orderOf_eq_one a
    rw [ht, zpow_mul, h1, one_zpow]

/-- 平方为唯一对合的元素阶为 4。 -/
theorem ui_orderOf_four {z y : G} (hz : orderOf z = 2) (h : y ^ 2 = z) :
    orderOf y = 4 := by
  have h4 : y ^ 4 = 1 := by
    have : y ^ 4 = (y ^ 2) ^ 2 := by rw [← pow_mul]
    rw [this, h]; exact ui_z_sq hz
  have hdvd : orderOf y ∣ 4 := orderOf_dvd_iff_pow_eq_one.mpr h4
  have hne : orderOf y ≠ 1 ∧ orderOf y ≠ 2 := by
    constructor
    · intro e; rw [orderOf_eq_one_iff] at e; rw [e] at h
      simp at h; exact ui_z_ne_one hz h.symm
    · intro e; have : y ^ 2 = 1 := by rw [← e]; exact pow_orderOf_eq_one y
      rw [h] at this; exact ui_z_ne_one hz this
  have hle : orderOf y ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < orderOf y := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, h4⟩)
  interval_cases h' : orderOf y <;> simp_all

/-- 奇数次幂保持对合。 -/
theorem ui_zpow_odd {z : G} (hz : orderOf z = 2) {k : ℤ} (hk : Odd k) :
    z ^ k = z := by
  obtain ⟨t, rfl⟩ := hk
  rw [zpow_add, zpow_mul, show z ^ (2 : ℤ) = 1 by
    rw [zpow_ofNat]; exact ui_z_sq hz, one_zpow, one_mul, zpow_one]

/-- 若 `y⁻¹ a y = a⁻¹` 则 `y a y⁻¹ = a⁻¹`。 -/
theorem ui_inv_conj {a y : G} (h : y⁻¹ * a * y = a⁻¹) : y * a * y⁻¹ = a⁻¹ := by
  have hs : SemiconjBy y⁻¹ a a⁻¹ := by
    rw [SemiconjBy]
    calc y⁻¹ * a = (y⁻¹ * a * y) * y⁻¹ := by group
      _ = a⁻¹ * y⁻¹ := by rw [h]
  have hs2 : SemiconjBy y a a⁻¹ := by
    have h1 := hs.inv_right
    have h2 := h1.inv_symm_left
    simpa using h2
  calc y * a * y⁻¹ = a⁻¹ * y * y⁻¹ := by rw [hs2.eq]
    _ = a⁻¹ := by group

/-- 极大子群循环情形：组装呈现。 -/
theorem ui_cyclic_max [Finite G] {z a x : G} {M : Subgroup G} {n : ℕ}
    (hz : orderOf z = 2) (hu : ∀ w : G, orderOf w = 2 → w = z)
    (hM : M.index = 2) (hx : x ∉ M) (haM : a ∈ M)
    (ha : orderOf a = 2 ^ n) (hn : 1 ≤ n) (hza : z = a ^ (2 ^ (n - 1)))
    (hform : ∀ m ∈ M, m ∈ zpowers a) : UiPres G := by
  have hzM : z ∈ M := hza.symm ▸ pow_mem haM _
  obtain ⟨hcos, hsqM⟩ := ui_index_two hM hx
  haveI : M.Normal := M.normal_of_index_eq_two hM
  obtain ⟨u, hu_eq⟩ := mem_zpowers_iff.mp (hform _ (Normal.conj_mem a haM x))
  obtain ⟨k, hk_eq⟩ := mem_zpowers_iff.mp (hform _ (hsqM x))
  -- hu_eq : a^u = x*a*x⁻¹；hk_eq : a^k = x^2
  have hconj : x * a * x⁻¹ = a ^ u := hu_eq.symm
  have hx2 : x ^ 2 = a ^ k := hk_eq.symm
  have huodd : Odd u := by
    have hord : orderOf (a ^ u) = 2 ^ n := by
      rw [← hconj]
      have hs : SemiconjBy x a (x * a * x⁻¹) := by
        rw [SemiconjBy]; group
      rw [← hs.orderOf_eq x]; exact ha
    rw [orderOf_zpow, ha] at hord
    have hgcd : Nat.gcd (2 ^ n) u.natAbs = 1 := by
      by_contra hcon
      have hdvd : Nat.gcd (2 ^ n) u.natAbs ∣ 2 ^ n := Nat.gcd_dvd_left _ _
      have hpos : 0 < Nat.gcd (2 ^ n) u.natAbs := by
        rcases Nat.eq_zero_or_pos (Nat.gcd (2 ^ n) u.natAbs) with e | e
        · rw [Nat.gcd_eq_zero_iff] at e; simp at e
        · exact e
      have hlt : 2 ^ n / Nat.gcd (2 ^ n) u.natAbs < 2 ^ n :=
        Nat.div_lt_self (by positivity) (by omega)
      omega
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    intro h2u
    have h2d : 2 ∣ Nat.gcd (2 ^ n) u.natAbs :=
      Nat.dvd_gcd (dvd_trans (by norm_num) (pow_dvd_pow 2 hn))
        (by obtain ⟨t, ht⟩ := h2u; exact ⟨t.natAbs, by rw [ht]; simp [Int.natAbs_mul]⟩)
    rw [hgcd] at h2d; norm_num at h2d
  have houtside : ∀ i : ℤ, a ^ i * x ∉ M := by
    intro i hmem; apply hx
    have e : x = (a ^ i)⁻¹ * (a ^ i * x) := by group
    rw [e]; exact M.mul_mem (M.inv_mem (zpow_mem haM i)) hmem
  rcases ui_action_pm hu hzM ha hx haM hconj hx2 huodd with hpm | hpm
  · -- u ≡ 1：x 与 a 交换
    have hau : a ^ u = a := by
      have h1 : a ^ (u - 1) = 1 := by
        apply orderOf_dvd_iff_zpow_eq_one.mp
        rw [ha]; exact_mod_cast hpm
      calc a ^ u = a ^ ((u - 1) + 1) := by congr 1; ring
        _ = a ^ (u - 1) * a := by rw [zpow_add, zpow_one]
        _ = a := by rw [h1, one_mul]
    have hconj1 : x * a * x⁻¹ = a ^ (1 : ℤ) := by rw [hconj, hau, zpow_one]
    by_cases hk_even : Even k
    · obtain ⟨i, rfl⟩ := hk_even
      exfalso
      apply ui_no_invol_out hu hzM (houtside (-i))
      rw [ui_sq_formula hconj1 hx2]
      simp only [show -i * (1 + 1) + (i + i) = 0 by ring, zpow_zero]
    · -- k 奇：G 由 x 生成
      left
      refine ⟨x, fun y => ?_⟩
      have ha_mem : a ∈ zpowers x := by
        have h1 : a ∈ zpowers (a ^ k) := by
          rw [mem_zpowers_zpow_iff, ha]
          have hkodd : Odd k := Int.not_even_iff_odd.mp hk_even
          rw [Int.gcd_comm]
          exact Nat.Coprime.symm (by
            simp only [Int.natAbs_natCast]
            apply Nat.Coprime.pow_right
            rw [Nat.coprime_comm]
            exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
              obtain ⟨t, ht⟩ := hkodd.natAbs; rintro ⟨s, hs⟩; omega))
        rw [← hx2] at h1
        exact zpowers_le.mpr (by
          rw [mem_zpowers_iff]; exact ⟨2, by rw [zpow_ofNat]⟩) h1
      rcases hcos y with hy | ⟨h, hhM, rfl⟩
      · exact zpowers_le.mpr ha_mem (hform y hy)
      · exact mul_mem (mem_zpowers x) (zpowers_le.mpr ha_mem (hform h hhM))
  · -- u ≡ -1：x 反演 a
    have hau : a ^ u = a⁻¹ := by
      have h1 : a ^ (u + 1) = 1 := by
        apply orderOf_dvd_iff_zpow_eq_one.mp
        rw [ha]; exact_mod_cast hpm
      calc a ^ u = a ^ ((u + 1) + (-1)) := by congr 1; ring
        _ = a ^ (u + 1) * a⁻¹ := by rw [zpow_add, zpow_neg_one]
        _ = a⁻¹ := by rw [h1, one_mul]
    have hconj1 : x * a * x⁻¹ = a ^ (-1 : ℤ) := by rw [hconj, hau, zpow_neg_one]
    -- x^2 = a^k 为 1 或 z
    have hfix : a ^ (-k) = a ^ k := by
      have h1 : x * a ^ k * x⁻¹ = a ^ (-k) := by
        rw [← conj_zpow, hconj, hau]; simp [inv_zpow, zpow_neg]
      have h2 : x * a ^ k * x⁻¹ = a ^ k := by rw [← hx2]; group
      rw [← h1, h2]
    have hksq : (a ^ k) ^ 2 = 1 := by
      rw [← zpow_ofNat, ← zpow_mul]
      have : a ^ (k * 2) = a ^ k * a ^ k := by rw [← zpow_add]; congr 1; ring
      rw [this]
      nth_rewrite 1 [← hfix]
      rw [← zpow_add]
      simp only [show -k + k = 0 by ring, zpow_zero]
    have hx2z : x ^ 2 = z := by
      by_cases h1 : a ^ k = 1
      · exfalso; exact ui_no_invol_out hu hzM hx (by rw [hx2, h1])
      · rw [hx2]; exact ui_eq_z_of_sq hu h1 hksq
    by_cases hn1 : n = 1
    · -- n = 1：x^2 = a，G 由 x 生成
      left
      refine ⟨x, fun y => ?_⟩
      have ha_mem : a ∈ zpowers x := by
        have : a = x ^ 2 := by
          rw [hx2z, hza, hn1]; simp
        rw [this]; exact pow_mem (mem_zpowers x) 2
      rcases hcos y with hy | ⟨h, hhM, rfl⟩
      · exact zpowers_le.mpr ha_mem (hform y hy)
      · exact mul_mem (mem_zpowers x) (zpowers_le.mpr ha_mem (hform h hhM))
    · right
      refine ⟨n, a, x, by omega, ha, ?_, ?_, fun y => ?_⟩
      · rw [hx2z, hza]
      · have h := hconj1
        rw [zpow_neg_one] at h
        have h2 : (x⁻¹)⁻¹ * a * x⁻¹ = a⁻¹ := by simpa using h
        simpa using ui_inv_conj h2
      · rcases hcos y with hy | ⟨h, hhM, rfl⟩
        · exact Or.inl (hform y hy)
        · obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (hform h hhM)
          exact Or.inr ⟨i, by rw [← hi]⟩

/-- 四元数关系 `b⁻¹ab = a⁻¹` 的推论：`b a^i = a^{-i} b`。 -/
theorem ui_quat_ba {a b : G} (h : b⁻¹ * a * b = a⁻¹) (i : ℤ) :
    b * a ^ i = a ^ (-i) * b := by
  have hba : b * a * b⁻¹ = a⁻¹ := ui_inv_conj h
  have h2 : b * a ^ i * b⁻¹ = a ^ (-i) := by
    rw [← conj_zpow, hba]; simp [inv_zpow, zpow_neg]
  calc b * a ^ i = (b * a ^ i * b⁻¹) * b := by group
    _ = a ^ (-i) * b := by rw [h2]

/-- 四元数关系下 `(b a^i)^2 = b^2`。 -/
theorem ui_quat_sq {a b z : G} (h : b⁻¹ * a * b = a⁻¹) (hb : b ^ 2 = z) (i : ℤ) :
    (b * a ^ i) ^ 2 = z := by
  calc (b * a ^ i) ^ 2 = b * (a ^ i * b) * a ^ i := by rw [pow_two]; group
    _ = b * (b * a ^ (-i)) * a ^ i := by
        congr 2
        have := ui_quat_ba h (-i)
        simpa using this.symm
    _ = z := by
        have e : b * (b * a ^ (-i)) * a ^ i = b ^ 2 * (a ^ (-i) * a ^ i) := by
          rw [pow_two]; group
        rw [e, hb, ← zpow_add]
        simp

/-- 四元数关系下 `b a^i` 反演 `a`。 -/
theorem ui_quat_inv {a b : G} (h : b⁻¹ * a * b = a⁻¹) (i : ℤ) :
    (b * a ^ i)⁻¹ * a * (b * a ^ i) = a⁻¹ := by
  calc (b * a ^ i)⁻¹ * a * (b * a ^ i)
      = a ^ (-i) * (b⁻¹ * a * b) * a ^ i := by
        simp only [mul_inv_rev, zpow_neg]; group
    _ = a ^ (-i) * a⁻¹ * a ^ i := by rw [h]
    _ = a⁻¹ := by
        rw [← zpow_neg_one, ← zpow_add, ← zpow_add]
        simp

/-- 阶为 `2^n` 的元素幂次仍同阶则指数奇。 -/
theorem ui_odd_of_order [Finite G] {a : G} {n : ℕ} {u : ℤ} (hn : 1 ≤ n)
    (ha : orderOf a = 2 ^ n) (h : orderOf (a ^ u) = 2 ^ n) : Odd u := by
  rw [orderOf_zpow, ha] at h
  have hgcd : Nat.gcd (2 ^ n) u.natAbs = 1 := by
    by_contra hcon
    have hdvd : Nat.gcd (2 ^ n) u.natAbs ∣ 2 ^ n := Nat.gcd_dvd_left _ _
    have hpos : 0 < Nat.gcd (2 ^ n) u.natAbs := by
      rcases Nat.eq_zero_or_pos (Nat.gcd (2 ^ n) u.natAbs) with e | e
      · rw [Nat.gcd_eq_zero_iff] at e; simp at e
      · exact e
    have hlt : 2 ^ n / Nat.gcd (2 ^ n) u.natAbs < 2 ^ n :=
      Nat.div_lt_self (by positivity) (by omega)
    omega
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  intro h2u
  have h2d : 2 ∣ Nat.gcd (2 ^ n) u.natAbs :=
    Nat.dvd_gcd (dvd_trans (by norm_num) (pow_dvd_pow 2 hn))
      (by obtain ⟨t, ht⟩ := h2u; exact ⟨t.natAbs, by rw [ht]; simp [Int.natAbs_mul]⟩)
  rw [hgcd] at h2d; norm_num at h2d

/-- `a^(2^(n-1))` 是唯一对合（`orderOf a = 2^n`，`n ≥ 1`）。 -/
theorem ui_half_pow {z a : G} {n : ℕ} (hn : 1 ≤ n)
    (hu : ∀ w : G, orderOf w = 2 → w = z) (ha : orderOf a = 2 ^ n) :
    a ^ (2 ^ (n - 1)) = z := by
  apply hu
  rw [orderOf_pow' _ (by positivity : 2 ^ (n - 1) ≠ 0), ha,
    Nat.gcd_eq_right (pow_dvd_pow 2 (Nat.sub_le n 1))]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp [pow_succ]

/-- 极大子群为 Q₈ 时不可能（最大阶为 4）。 -/
theorem ui_quat_contra_two [Finite G] (hG : IsPGroup 2 G) {z x A B : G}
    {M : Subgroup G}
    (hz : orderOf z = 2) (hu : ∀ w : G, orderOf w = 2 → w = z)
    (hM : M.index = 2) (hx : x ∉ M) (hzM : z ∈ M)
    (hmax : ∀ w : G, orderOf w ≤ 4)
    (hAM : A ∈ M) (hBM : B ∈ M) (hA : orderOf A = 4)
    (hB2 : B ^ 2 = z) (hBinv : B⁻¹ * A * B = A⁻¹)
    (hform : ∀ m ∈ M, m ∈ zpowers A ∨ ∃ i : ℤ, m = B * A ^ i) : False := by
  obtain ⟨hcos, hsqM⟩ := ui_index_two hM hx
  have hAz : A ^ 2 = z := by
    have h := ui_half_pow (n := 2) (by norm_num) hu (by rw [hA]; norm_num)
    simpa using h
  have hAne : A ≠ A⁻¹ := by
    intro e
    have : A ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [e]; exact mul_inv_cancel A
    rw [hAz] at this; exact ui_z_ne_one hz this
  -- M 中元素平方为 1 或 z
  have hsq_form : ∀ m ∈ M, m ^ 2 = 1 ∨ m ^ 2 = z := by
    intro m hm
    rcases hform m hm with h | ⟨i, rfl⟩
    · obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp h
      by_cases h1 : (A ^ i) ^ 2 = 1
      · exact Or.inl h1
      · right
        apply ui_eq_z_of_sq hu h1
        have e : ((A ^ i) ^ 2) ^ 2 = (A ^ 4) ^ i := by
          rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
            ← zpow_mul, ← zpow_mul]
          congr 1; ring
        rw [e, show A ^ 4 = 1 by rw [← hA]; exact pow_orderOf_eq_one A,
          one_zpow]
    · exact Or.inr (ui_quat_sq hBinv hB2 i)
  have hsq_ne : ∀ m ∈ M, m ≠ 1 → m ≠ z → m ^ 2 = z := by
    intro m hm h1 hz1
    rcases hsq_form m hm with h | h
    · exfalso
      by_cases hm1 : m = 1
      · exact h1 hm1
      · exact hz1 (ui_eq_z_of_sq hu hm1 h)
    · exact h
  -- x^2 = z
  have hx2z : x ^ 2 = z := by
    by_contra hcon
    have hne1 : x ^ 2 ≠ 1 := fun e => ui_no_invol_out hu hzM hx e
    have h4 : x ^ (2 ^ 2) = z := by
      have h := hsq_ne (x ^ 2) (hsqM x) hne1 hcon
      have e : x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; norm_num
      rw [e]; exact h
    exact ui_max_contra hG (ui_z_ne_one hz) (n := 2) (by simpa using hmax) h4
  -- 对 m ∈ M、m^2 = z，有 x m x⁻¹ = m⁻¹
  have hclaim : ∀ m ∈ M, m ^ 2 = z → x * m * x⁻¹ = m⁻¹ := by
    intro m hm hmsq
    have hy_out : m * x ∉ M := by
      intro hmem; apply hx
      have e : x = m⁻¹ * (m * x) := by group
      rw [e]; exact M.mul_mem (M.inv_mem hm) hmem
    have hy2 : (m * x) ^ 2 = m * (x * m * x⁻¹) * z := by
      calc (m * x) ^ 2 = m * (x * m * x⁻¹) * x ^ 2 := by rw [pow_two]; group
        _ = m * (x * m * x⁻¹) * z := by rw [hx2z]
    have hy2z : (m * x) ^ 2 = z := by
      by_contra hcon
      have hne1 : (m * x) ^ 2 ≠ 1 := fun e => ui_no_invol_out hu hzM hy_out e
      have h4 : (m * x) ^ (2 ^ 2) = z := by
        have h := hsq_ne ((m * x) ^ 2) (hsqM (m * x)) hne1 hcon
        have e : (m * x) ^ (2 ^ 2) = ((m * x) ^ 2) ^ 2 := by rw [← pow_mul]; norm_num
        rw [e]; exact h
      exact ui_max_contra hG (ui_z_ne_one hz) (n := 2) (by simpa using hmax) h4
    rw [hy2] at hy2z
    have hmul : m * (x * m * x⁻¹) = 1 := by
      calc m * (x * m * x⁻¹) = (m * (x * m * x⁻¹) * z) * z := by
            conv_rhs => rw [mul_assoc, ← pow_two, ui_z_sq hz, mul_one]
        _ = z * z := by rw [hy2z]
        _ = 1 := by rw [← pow_two]; exact ui_z_sq hz
    exact eq_inv_of_mul_eq_one_right hmul
  have hA' := hclaim A hAM hAz
  have hB' := hclaim B hBM hB2
  have hABsq : (A * B) ^ 2 = z := by
    have e : A * B = B * A ^ (-1 : ℤ) := by
      have h := ui_quat_ba hBinv (-1)
      simpa using h.symm
    rw [e]; exact ui_quat_sq hBinv hB2 (-1)
  have hAB' := hclaim (A * B) (M.mul_mem hAM hBM) hABsq
  have hcomm : B * A = A * B := by
    have h1 : A⁻¹ * B⁻¹ = B⁻¹ * A⁻¹ := by
      calc A⁻¹ * B⁻¹ = (x * A * x⁻¹) * (x * B * x⁻¹) := by rw [hA', hB']
        _ = x * (A * B) * x⁻¹ := by group
        _ = (A * B)⁻¹ := hAB'
        _ = B⁻¹ * A⁻¹ := by rw [mul_inv_rev]
    have h2 := congrArg Inv.inv h1
    simpa [mul_inv_rev] using h2
  have hAB : A * B = B * A⁻¹ := by
    have h := ui_quat_ba hBinv (-1)
    simpa using h.symm
  apply hAne
  have : B * A = B * A⁻¹ := by rw [hcomm, hAB]
  exact mul_left_cancel this

/-- 极大子群为广义四元数（n > 2）时不可能，a 为最大阶元素。 -/
theorem ui_quat_contra_gt [Finite G] (hG : IsPGroup 2 G) {z a x A B : G}
    {M : Subgroup G} {N n : ℕ}
    (hz : orderOf z = 2) (hu : ∀ w : G, orderOf w = 2 → w = z)
    (hM : M.index = 2) (hx : x ∉ M) (hzM : z ∈ M) (haM : a ∈ M)
    (ha : orderOf a = 2 ^ N) (hmax : ∀ w : G, orderOf w ≤ 2 ^ N)
    (hn : 2 < n) (hA : orderOf A = 2 ^ n) (hAM : A ∈ M) (hBM : B ∈ M)
    (hB2 : B ^ 2 = A ^ (2 ^ (n - 1))) (hBinv : B⁻¹ * A * B = A⁻¹)
    (hform : ∀ m ∈ M, m ∈ zpowers A ∨ ∃ i : ℤ, m = B * A ^ i) : False := by
  obtain ⟨hcos, hsqM⟩ := ui_index_two hM hx
  haveI : M.Normal := M.normal_of_index_eq_two hM
  have hzA : A ^ (2 ^ (n - 1)) = z := ui_half_pow (by omega) hu hA
  have hB2z : B ^ 2 = z := by rw [hB2, hzA]
  -- a ∈ ⟨A⟩，且 N = n
  have ha_in : a ∈ zpowers A := by
    rcases hform a haM with h | ⟨i, hi⟩
    · exact h
    · exfalso
      have hord : orderOf a = 4 := by
        rw [hi]; exact ui_orderOf_four hz (ui_quat_sq hBinv hB2z i)
      have hle := hmax A
      rw [hA] at hle
      have : 2 ^ n ≤ 4 := by
        calc 2 ^ n ≤ 2 ^ N := hle
          _ = 4 := by rw [← ha, hord]
      have : 2 ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      omega
  obtain ⟨i0, hi0⟩ := mem_zpowers_iff.mp ha_in
  have hNn : N = n := by
    have h1 : N ≤ n := by
      have hdvd : orderOf a ∣ orderOf A := orderOf_dvd_of_mem_zpowers ha_in
      rw [ha, hA] at hdvd
      exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp hdvd
    have h2 : n ≤ N := by
      have hle := hmax A; rw [hA] at hle
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hle
    omega
  rw [hNn] at ha hmax
  have hza : a ^ (2 ^ (n - 1)) = z := ui_half_pow (by omega) hu ha
  have ha_ne : a ≠ a⁻¹ := by
    intro e
    have h2 : a ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [e]; exact mul_inv_cancel a
    have hdvd : orderOf a ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr h2
    rw [ha] at hdvd
    have : 2 ^ 3 ∣ 2 ^ n := pow_dvd_pow 2 (by omega)
    have := Nat.le_of_dvd (by norm_num) (dvd_trans this hdvd)
    norm_num at this
  -- ⟨a⟩ = ⟨A⟩
  have hzpow_eq : zpowers a = zpowers A := by
    apply le_antisymm
    · exact zpowers_le.mpr ha_in
    · apply zpowers_le.mpr
      rw [← hi0, mem_zpowers_zpow_iff, hA]
      have hord : orderOf (A ^ i0) = 2 ^ n := by rw [hi0]; exact ha
      have hodd := ui_odd_of_order (by omega) hA hord
      rw [orderOf_zpow, hA] at hord
      have hgcd : Nat.gcd (2 ^ n) i0.natAbs = 1 := by
        by_contra hcon
        have hdvd : Nat.gcd (2 ^ n) i0.natAbs ∣ 2 ^ n := Nat.gcd_dvd_left _ _
        have hpos : 0 < Nat.gcd (2 ^ n) i0.natAbs := by
          rcases Nat.eq_zero_or_pos (Nat.gcd (2 ^ n) i0.natAbs) with e | e
          · rw [Nat.gcd_eq_zero_iff] at e
            exact absurd e.1 (pow_ne_zero n (by norm_num))
          · exact e
        have hlt : 2 ^ n / Nat.gcd (2 ^ n) i0.natAbs < 2 ^ n :=
          Nat.div_lt_self (by positivity) (by omega)
        omega
      rw [Int.gcd_comm, Int.gcd_def]
      exact hgcd
  -- B 相对 a 的关系与 M 的正规形
  have hBinv_a : B⁻¹ * a * B = a⁻¹ := by
    calc B⁻¹ * a * B = (B⁻¹ * A * B) ^ i0 := by
          rw [← hi0]
          have h := conj_zpow (a := B⁻¹) (b := A) (i := i0)
          simpa using h.symm
      _ = a⁻¹ := by rw [hBinv, ← hi0, inv_zpow]
  have hform_a : ∀ m ∈ M, m ∈ zpowers a ∨ ∃ i : ℤ, m = B * a ^ i := by
    intro m hm
    rcases hform m hm with h | ⟨i, hi⟩
    · exact Or.inl (hzpow_eq.symm ▸ h)
    · right
      have hAi : A ^ i ∈ zpowers a := hzpow_eq.symm ▸ zpow_mem (mem_zpowers A) i
      obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hAi
      exact ⟨j, by rw [hi, ← hj]⟩
  -- 共轭作用 x a x⁻¹ = a^u
  have hφaM : x * a * x⁻¹ ∈ M := Normal.conj_mem a haM x
  have hφa_in : x * a * x⁻¹ ∈ zpowers a := by
    rcases hform_a _ hφaM with h | ⟨i, hi⟩
    · exact h
    · exfalso
      have hord : orderOf (x * a * x⁻¹) = 4 := by
        rw [hi]; exact ui_orderOf_four hz (ui_quat_sq hBinv_a hB2z i)
      have hs : SemiconjBy x a (x * a * x⁻¹) := by
        rw [SemiconjBy]; group
      have hord2 : orderOf (x * a * x⁻¹) = 2 ^ n := by
        rw [← hs.orderOf_eq x]; exact ha
      rw [hord] at hord2
      have : 2 ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
      omega
  obtain ⟨u, hu_eq⟩ := mem_zpowers_iff.mp hφa_in
  have hconj : x * a * x⁻¹ = a ^ u := hu_eq.symm
  have huodd : Odd u := by
    apply ui_odd_of_order (by omega) ha
    rw [← hconj]
    have hs : SemiconjBy x a (x * a * x⁻¹) := by
      rw [SemiconjBy]; group
    rw [← hs.orderOf_eq x]; exact ha
  -- x^2 ∈ ⟨a⟩
  obtain ⟨k, hk_eq⟩ : ∃ k : ℤ, x ^ 2 = a ^ k := by
    rcases hform_a _ (hsqM x) with h | ⟨k, hk⟩
    · obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
      exact ⟨k, hk.symm⟩
    · exfalso
      -- 共轭两次：a^(u^2) = a⁻¹，与 u 奇矛盾
      have hsq_conj : x ^ 2 * a * (x ^ 2)⁻¹ = a ^ (u * u) := by
        calc x ^ 2 * a * (x ^ 2)⁻¹ = x * (x * a * x⁻¹) * x⁻¹ := by rw [pow_two]; group
          _ = x * a ^ u * x⁻¹ := by rw [hconj]
          _ = a ^ (u * u) := by rw [← conj_zpow, hconj, ← zpow_mul]
      have hinv : x ^ 2 * a * (x ^ 2)⁻¹ = a⁻¹ := by
        rw [hk]
        exact ui_inv_conj (ui_quat_inv hBinv_a k)
      have hpow : a ^ (u * u + 1) = 1 := by
        calc a ^ (u * u + 1) = a ^ (u * u) * a := by rw [zpow_add, zpow_one]
          _ = a⁻¹ * a := by rw [← hsq_conj, hinv]
          _ = 1 := inv_mul_cancel a
      have hdvd : (2 : ℤ) ^ n ∣ u * u + 1 := by
        have h := orderOf_dvd_iff_zpow_eq_one.mpr hpow
        rw [ha] at h; exact_mod_cast h
      have h4 : (4 : ℤ) ∣ u * u + 1 :=
        dvd_trans (by exact_mod_cast pow_dvd_pow 2 (by omega : 2 ≤ n)) hdvd
      obtain ⟨t, ht⟩ := huodd
      obtain ⟨s, hs⟩ := h4
      rw [ht] at hs
      have : (2 * t + 1) * (2 * t + 1) + 1 = 4 * (t * t + t) + 2 := by ring
      omega
  have hx2 : x ^ 2 = a ^ k := hk_eq
  have houtside : ∀ i : ℤ, a ^ i * x ∉ M := by
    intro i hmem; apply hx
    have e : x = (a ^ i)⁻¹ * (a ^ i * x) := by group
    rw [e]; exact M.mul_mem (M.inv_mem (zpow_mem haM i)) hmem
  -- y^2 = a^k（k 奇）与最大阶矛盾的常用步
  have hpow_max : ∀ (y : G) (j : ℤ), y ^ 2 = a ^ j → Odd j → False := by
    intro y j hy hj
    apply ui_max_contra hG (ui_z_ne_one hz) hmax (y := y)
    calc y ^ (2 ^ n) = (y ^ 2) ^ (2 ^ (n - 1)) := by
          rw [← pow_mul]
          congr 1
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          simp [pow_succ]; ring
      _ = (a ^ (2 ^ (n - 1))) ^ j := by
          rw [hy, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
          congr 1; push_cast; ring
      _ = z := by rw [hza]; exact ui_zpow_odd hz hj
  rcases ui_action_pm hu hzM ha hx haM hconj hx2 huodd with hpm | hpm
  · -- u ≡ 1
    have hau : a ^ u = a := by
      have h1 : a ^ (u - 1) = 1 := by
        apply orderOf_dvd_iff_zpow_eq_one.mp
        rw [ha]; exact_mod_cast hpm
      calc a ^ u = a ^ ((u - 1) + 1) := by congr 1; ring
        _ = a ^ (u - 1) * a := by rw [zpow_add, zpow_one]
        _ = a := by rw [h1, one_mul]
    have hconj1 : x * a * x⁻¹ = a ^ (1 : ℤ) := by rw [hconj, hau, zpow_one]
    by_cases hk_even : Even k
    · obtain ⟨i, rfl⟩ := hk_even
      exact ui_no_invol_out hu hzM (houtside (-i)) (by
        rw [ui_sq_formula hconj1 hx2]
        simp only [show -i * (1 + 1) + (i + i) = 0 by ring, zpow_zero])
    · exact hpow_max x k hx2 (Int.not_even_iff_odd.mp hk_even)
  · -- u ≡ -1
    have hau : a ^ u = a⁻¹ := by
      have h1 : a ^ (u + 1) = 1 := by
        apply orderOf_dvd_iff_zpow_eq_one.mp
        rw [ha]; exact_mod_cast hpm
      calc a ^ u = a ^ ((u + 1) + (-1)) := by congr 1; ring
        _ = a ^ (u + 1) * a⁻¹ := by rw [zpow_add, zpow_neg_one]
        _ = a⁻¹ := by rw [h1, one_mul]
    have hxinv : x⁻¹ * a * x = a⁻¹ := by
      have h : x * a * x⁻¹ = a⁻¹ := by rw [hconj, hau]
      have h2 : (x⁻¹)⁻¹ * a * x⁻¹ = a⁻¹ := by simpa using h
      simpa using ui_inv_conj h2
    -- x^2 = z
    have hx2z : x ^ 2 = z := by
      have hfix : a ^ (-k) = a ^ k := by
        have h1 : x * a ^ k * x⁻¹ = a ^ (-k) := by
          rw [← conj_zpow, hconj, hau]; simp [inv_zpow, zpow_neg]
        have h2 : x * a ^ k * x⁻¹ = a ^ k := by rw [← hx2]; group
        rw [← h1, h2]
      have hksq : (a ^ k) ^ 2 = 1 := by
        have e : (a ^ k) ^ 2 = a ^ k * a ^ k := by rw [pow_two]
        rw [e]; nth_rewrite 1 [← hfix]; rw [← zpow_add]
        simp only [show -k + k = 0 by ring, zpow_zero]
      by_cases h1 : a ^ k = 1
      · exfalso; exact ui_no_invol_out hu hzM hx (by rw [hx2, h1])
      · rw [hx2]; exact ui_eq_z_of_sq hu h1 hksq
    -- φ(B) = B a^j
    have hφBM : x * B * x⁻¹ ∈ M := Normal.conj_mem B hBM x
    obtain ⟨j, hj⟩ : ∃ j : ℤ, x * B * x⁻¹ = B * a ^ j := by
      rcases hform_a _ hφBM with h | ⟨j, hj⟩
      · exfalso
        obtain ⟨j, hj⟩ := mem_zpowers_iff.mp h
        have hφB : x * B * x⁻¹ = a ^ j := hj.symm
        have hinvφ : (x * B * x⁻¹)⁻¹ * a * (x * B * x⁻¹) = a⁻¹ := by
          calc (x * B * x⁻¹)⁻¹ * a * (x * B * x⁻¹)
              = x * B⁻¹ * (x⁻¹ * a * x) * B * x⁻¹ := by group
            _ = x * B⁻¹ * a⁻¹ * B * x⁻¹ := by rw [hxinv]
            _ = x * (B⁻¹ * a⁻¹ * B) * x⁻¹ := by group
            _ = x * a * x⁻¹ := by
                have e : B⁻¹ * a⁻¹ * B = a := by
                  calc B⁻¹ * a⁻¹ * B = (B⁻¹ * a * B)⁻¹ := by group
                    _ = a := by rw [hBinv_a]; simp
                rw [e]
            _ = a⁻¹ := by rw [hconj, hau]
        rw [hφB] at hinvφ
        have hcomm : (a ^ j)⁻¹ * a * a ^ j = a := by
          rw [← zpow_neg]
          nth_rewrite 2 [show a = a ^ (1 : ℤ) by rw [zpow_one]]
          rw [← zpow_add,
            ← zpow_add]
          simp only [show -j + 1 + j = 1 by ring, zpow_one]
        rw [hcomm] at hinvφ
        exact ha_ne hinvφ
      · exact ⟨j, hj⟩
    -- (B x)^2 = a^j
    have hBx : (B * x) ^ 2 = a ^ j := by
      calc (B * x) ^ 2 = B * (x * B * x⁻¹) * x ^ 2 := by rw [pow_two]; group
        _ = B * (B * a ^ j) * z := by rw [hj, hx2z]
        _ = z * a ^ j * z := by
            have e : B * (B * a ^ j) * z = B ^ 2 * a ^ j * z := by
              rw [pow_two]; group
            rw [e, hB2z]
        _ = a ^ j := by
            have hc : z * a ^ j = a ^ j * z := (ui_central hz hu (a ^ j)).symm
            rw [hc, mul_assoc, ← pow_two, ui_z_sq hz, mul_one]
    by_cases hj_even : Even j
    · obtain ⟨t, rfl⟩ := hj_even
      -- a^{-t} B x 是 M 外对合
      have hy_out : a ^ (-t) * B * x ∉ M := by
        intro hmem; apply hx
        have e : x = (a ^ (-t) * B)⁻¹ * (a ^ (-t) * B * x) := by group
        rw [e]
        exact M.mul_mem (M.inv_mem (M.mul_mem (zpow_mem haM _) hBM)) hmem
      apply ui_no_invol_out hu hzM hy_out
      have hφm : x * (a ^ (-t) * B) * x⁻¹ = B * a ^ t := by
        calc x * (a ^ (-t) * B) * x⁻¹
            = (x * a ^ (-t) * x⁻¹) * (x * B * x⁻¹) := by group
          _ = a ^ t * (B * a ^ (2 * t)) := by
              rw [hj, show t + t = 2 * t by ring]
              congr 1
              rw [← conj_zpow, hconj, hau]; simp [inv_zpow, zpow_neg]
          _ = B * a ^ t := by
              have e1 : a ^ t * B = B * a ^ (-t) := by
                have h := ui_quat_ba hBinv_a (-t)
                simpa using h.symm
              calc a ^ t * (B * a ^ (2 * t)) = (a ^ t * B) * a ^ (2 * t) := by
                    rw [mul_assoc]
                _ = B * a ^ (-t) * a ^ (2 * t) := by rw [e1]
                _ = B * a ^ t := by
                    rw [mul_assoc, ← zpow_add]
                    simp only [show -t + 2 * t = t by ring]
      calc (a ^ (-t) * B * x) ^ 2
          = (a ^ (-t) * B) * (x * (a ^ (-t) * B) * x⁻¹) * x ^ 2 := by
            rw [pow_two]; group
        _ = (a ^ (-t) * B) * (B * a ^ t) * z := by rw [hφm, hx2z]
        _ = 1 := by
            have e : (a ^ (-t) * B) * (B * a ^ t) * z
                = a ^ (-t) * (B ^ 2) * a ^ t * z := by rw [pow_two]; group
            rw [e, hB2z]
            have hc : a ^ (-t) * z = z * a ^ (-t) := ui_central hz hu _
            calc a ^ (-t) * z * a ^ t * z
                = z * (a ^ (-t) * a ^ t) * z := by
                  rw [hc]; group
              _ = z * z := by
                  rw [← zpow_add]; simp
              _ = 1 := by rw [← pow_two]; exact ui_z_sq hz
    · exact hpow_max (B * x) j hBx (Int.not_even_iff_odd.mp hj_even)

universe u

/-- 主定理（对群阶强归纳）。 -/
theorem ui_aux : ∀ (N : ℕ) (G : Type u) [Group G] [Finite G],
    Nat.card G = N → IsPGroup 2 G → UiUnique G → UiPres G := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro G _ _ hcard hG huniq
    obtain ⟨z, hz, hu⟩ := huniq
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : Fintype G := Fintype.ofFinite G
    -- 最大阶元素 a
    obtain ⟨a, -, ha_max⟩ := Finset.exists_max_image Finset.univ orderOf
      ⟨z, Finset.mem_univ z⟩
    have hmax : ∀ w : G, orderOf w ≤ orderOf a :=
      fun w => ha_max w (Finset.mem_univ w)
    obtain ⟨n, hn⟩ := (IsPGroup.iff_orderOf.mp hG) a
    have hn1 : 1 ≤ n := by
      have hle := hmax z
      rw [hz, hn] at hle
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp at hle
      · exact h
    have hza : a ^ (2 ^ (n - 1)) = z := ui_half_pow hn1 hu hn
    by_cases htop : zpowers a = ⊤
    · left
      exact ⟨a, fun y => htop.symm ▸ Subgroup.mem_top y⟩
    · obtain ⟨M, hMcoat, hleM⟩ :=
        (IsCoatomic.eq_top_or_exists_le_coatom (zpowers a)).resolve_left htop
      haveI : Group.IsNilpotent G := hG.isNilpotent
      have hMindex : M.index = 2 :=
        (IsPGroup.isCoatom_iff_index_eq_prime hG).mp hMcoat
      have hMne : M ≠ ⊤ := ne_of_lt hMcoat.lt_top
      obtain ⟨x, hx⟩ : ∃ x : G, x ∉ M := by
        by_contra hcon
        push_neg at hcon
        exact hMne ((Subgroup.eq_top_iff' M).mpr hcon)
      have haM : a ∈ M := hleM (mem_zpowers a)
      have hzM : z ∈ M := hza.symm ▸ pow_mem haM _
      -- 对 M 用归纳假设
      have hcardM : Nat.card M < N := by
        have h1 := M.index_mul_card
        rw [hMindex, hcard] at h1
        have hpos : 0 < Nat.card M := Nat.card_pos
        omega
      have huniqM : UiUnique M := by
        refine ⟨⟨z, hzM⟩, ?_, ?_⟩
        · rw [Subgroup.orderOf_mk]; exact hz
        · intro y hy
          apply Subtype.ext
          show (y : G) = z
          apply hu
          rw [Subgroup.orderOf_coe]; exact hy
      obtain presM := ih (Nat.card M) hcardM M rfl (hG.to_subgroup M) huniqM
      rcases presM with ⟨a0, ha0⟩ | ⟨m, a0, b0, hm2, ha0ord, hb02, hb0inv, hform0⟩
      · -- M 循环：M = ⟨a⟩
        have hform : ∀ w ∈ M, w ∈ zpowers a := by
          -- 先证 M ≤ ⟨a0⟩ 且基数比较得 M = ⟨a⟩
          have hMle : M ≤ zpowers (a0 : G) := by
            intro w hw
            obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (ha0 ⟨w, hw⟩)
            rw [mem_zpowers_iff]
            refine ⟨i, ?_⟩
            have h := congrArg (fun y : M => (y : G)) hi
            simpa using h
          have hcard_eq : Nat.card M = orderOf (a0 : G) := by
            have h1 : zpowers a0 = ⊤ := (Subgroup.eq_top_iff' _).mpr ha0
            calc Nat.card M = Nat.card (zpowers a0) := by simp [h1]
              _ = orderOf a0 := Nat.card_zpowers a0
              _ = orderOf (a0 : G) := (Subgroup.orderOf_coe a0).symm
          have hle_card : Nat.card M ≤ Nat.card (zpowers a) := by
            rw [hcard_eq, Nat.card_zpowers]
            exact hmax (a0 : G)
          have heq : zpowers a = M :=
            Subgroup.eq_of_le_of_card_ge hleM hle_card
          intro w hw
          rw [heq]; exact hw
        exact ui_cyclic_max hz hu hMindex hx haM hn hn1 hza.symm hform
      · -- M 广义四元数：矛盾
        exfalso
        -- 把呈现搬到 G
        have hAord : orderOf (a0 : G) = 2 ^ m := by
          rw [Subgroup.orderOf_coe]; exact ha0ord
        have hB2 : (b0 : G) ^ 2 = (a0 : G) ^ (2 ^ (m - 1)) := by
          have h := congrArg (fun y : M => (y : G)) hb02
          simpa using h
        have hBinv : (b0 : G)⁻¹ * (a0 : G) * (b0 : G) = (a0 : G)⁻¹ := by
          have h := congrArg (fun y : M => (y : G)) hb0inv
          simpa using h
        have hform : ∀ w ∈ M, w ∈ zpowers (a0 : G) ∨
            ∃ i : ℤ, w = (b0 : G) * (a0 : G) ^ i := by
          intro w hw
          rcases hform0 ⟨w, hw⟩ with h | ⟨i, hi⟩
          · left
            obtain ⟨j, hj⟩ := mem_zpowers_iff.mp h
            rw [mem_zpowers_iff]
            refine ⟨j, ?_⟩
            have h2 := congrArg (fun y : M => (y : G)) hj
            simpa using h2
          · right
            refine ⟨i, ?_⟩
            have h2 := congrArg (fun y : M => (y : G)) hi
            simpa using h2
        by_cases hm : m = 2
        · subst hm
          have hmax4 : ∀ w : G, orderOf w ≤ 4 := by
            intro w
            have h1 := hmax w
            have h2 : orderOf a ≤ 4 := by
              rcases hform a haM with h | ⟨i, hi⟩
              · obtain ⟨j, hj⟩ := mem_zpowers_iff.mp h
                have hdvd : orderOf a ∣ orderOf (a0 : G) :=
                  orderOf_dvd_of_mem_zpowers (by rw [mem_zpowers_iff]; exact ⟨j, hj⟩)
                rw [hAord] at hdvd
                exact Nat.le_of_dvd (by norm_num) hdvd
              · have hzA : (a0 : G) ^ (2 ^ (2 - 1)) = z :=
                  ui_half_pow (by norm_num) hu hAord
                have hord : orderOf a = 4 := by
                  rw [hi]
                  apply ui_orderOf_four hz
                  rw [ui_quat_sq hBinv _ i]
                  rw [hB2]; exact hzA
                omega
            omega
          exact ui_quat_contra_two hG hz hu hMindex hx hzM hmax4
            a0.2 b0.2 (by rw [hAord]; norm_num)
            (by rw [hB2]; exact ui_half_pow (by norm_num) hu hAord)
            hBinv hform
        · exact ui_quat_contra_gt hG hz hu hMindex hx hzM haM hn
            (fun w => by rw [← hn]; exact hmax w)
            (by omega) hAord a0.2 b0.2 hB2 hBinv hform

/-- 唯一对合的有限 2-群循环或广义四元数（显式呈现）。 -/
theorem ui_pres [Finite G] (hG : IsPGroup 2 G) (huniq : UiUnique G) :
    UiPres G :=
  ui_aux (Nat.card G) G rfl hG huniq

/-- 唯一对合在中心。 -/
theorem ui_center [Finite G] (hG : IsPGroup 2 G) {z : G}
    (hz : orderOf z = 2) (hu : ∀ w : G, orderOf w = 2 → w = z) :
    z ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro g
  exact ui_central hz hu g

end Kh
