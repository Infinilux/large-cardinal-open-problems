/-
组装：Burr 模分类（原文 §1 语句 3⇔4）与主定理四语句等价。

路线（Burr 1971）：非缺陷模的素因子只能是 2,3,5,7（`dd_prime_complete`）；
写 m = 2^a·3^b·5^c·7^d，排除组合分别被 8,12,18,21,28,49 整除（`dd_defective_small`）；
反之各家族是 6·5^k、14·5^k、20·5^k、3^j·5^k 的因子（`BurrFive`），因子继承非缺陷。
-/
import GeneralFormula
import BurrPrime
import BurrFive
import Mathlib.Tactic.NormNum.Prime

namespace DingDefective

/-- 原文 (2) 的家族（m ≥ 2 时自动排除 m = 1 的平凡情形）。 -/
def dd_family (m : ℕ) : Prop :=
  (∃ k, m = 5 ^ k) ∨ (∃ k, m = 2 * 5 ^ k) ∨ (∃ k, m = 4 * 5 ^ k)
    ∨ (∃ j k, 1 ≤ j ∧ m = 3 ^ j * 5 ^ k) ∨ (∃ k, m = 6 * 5 ^ k)
    ∨ (∃ k, m = 7 * 5 ^ k) ∨ (∃ k, m = 14 * 5 ^ k)

/-- 抽出素幂因子：m = p^a · r，p ∤ r。 -/
lemma dd_extract {p m : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    ∃ a r, m = p ^ a * r ∧ ¬ p ∣ r := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases h : p ∣ m
    · obtain ⟨m', rfl⟩ := h
      have hm' : m' ≠ 0 := by
        rintro rfl
        simp at hm
      obtain ⟨a, r, hr, hpr⟩ := ih m' (by
        have := hp.two_le
        nlinarith [Nat.pos_of_ne_zero hm']) hm'
      exact ⟨a + 1, r, by rw [hr, pow_succ]; ring, hpr⟩
    · exact ⟨0, m, by simp, h⟩

lemma dd_complete_one : dd_complete 1 := by
  apply Set.eq_univ_of_forall
  intro x
  have : x = 0 := Subsingleton.elim _ _
  rw [this]
  exact ⟨0, by simp [R]⟩

/-- 家族 ⇒ 非缺陷：各家族整除已证完整的模。 -/
lemma dd_complete_of_family {m : ℕ} (hm : 2 ≤ m) (h : dd_family m) :
    dd_complete m := by
  rcases h with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨j, k, hj, rfl⟩ | ⟨k, rfl⟩
    | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hm
    · exact dd_complete_of_dvd hm ⟨20, by ring⟩ (dd_complete_twenty_mul_pow_five k)
  · exact dd_complete_of_dvd hm ⟨3, by ring⟩ (dd_complete_six_mul_pow_five k)
  · exact dd_complete_of_dvd hm ⟨5, by ring⟩ (dd_complete_twenty_mul_pow_five k)
  · exact dd_complete_three_pow_mul_pow_five hj k
  · exact dd_complete_six_mul_pow_five k
  · exact dd_complete_of_dvd hm ⟨2, by ring⟩ (dd_complete_fourteen_mul_pow_five k)
  · exact dd_complete_fourteen_mul_pow_five k

/-- 非缺陷 ⇒ 家族。 -/
lemma dd_family_of_complete {m : ℕ} (hm : 2 ≤ m) (hc : dd_complete m) :
    dd_family m := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨a, m1, hm1, h2⟩ := dd_extract (p := 2) (m := m) (by norm_num) hm0
  obtain ⟨b, m2, hm2, h3⟩ := dd_extract (p := 3) (m := m1) (by norm_num)
    (by rintro rfl; simp at hm1; omega)
  obtain ⟨c, m3, hm3, h5⟩ := dd_extract (p := 5) (m := m2) (by norm_num)
    (by rintro rfl; simp at hm2; omega)
  obtain ⟨d, r, hm4, h7⟩ := dd_extract (p := 7) (m := m3) (by norm_num)
    (by rintro rfl; simp at hm3; omega)
  have hmeq : m = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * r := by
    rw [hm1, hm2, hm3, hm4]; ring
  -- r = 1：否则 r 的素因子整除 m 且非缺陷，只能是 2,3,5,7，与抽取矛盾
  have hr1 : r = 1 := by
    by_contra hr
    obtain ⟨p, hp, hpr⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 from hr)
    have hpm : p ∣ m := by
      rw [hmeq]
      exact Dvd.dvd.mul_left hpr _
    have hpc : dd_complete p := dd_complete_of_dvd hp.two_le hpm hc
    rcases dd_prime_complete hp hpc with rfl | rfl | rfl | rfl
    · exact h2 (by
        have : (2 : ℕ) ∣ m1 := by
          rw [hm2, hm3, hm4]
          exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (Dvd.dvd.mul_left hpr _) _) _
        exact this)
    · exact h3 (by
        rw [hm3, hm4]
        exact Dvd.dvd.mul_left (Dvd.dvd.mul_left hpr _) _)
    · exact h5 (by
        rw [hm4]
        exact Dvd.dvd.mul_left hpr _)
    · exact h7 hpr
  rw [hr1, mul_one] at hmeq
  -- 排除组合：被缺陷小模整除
  obtain ⟨h8, h12, h18, h21, h28, h49⟩ := dd_defective_small
  have key : ∀ {t : ℕ}, 2 ≤ t → t ∣ m → dd_complete t :=
    fun ht hdvd => dd_complete_of_dvd ht hdvd hc
  have dvd_of : ∀ {x : ℕ}, x ∣ 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d → x ∣ m := by
    intro x hx
    rwa [hmeq]
  -- 逐项排除后只剩家族组合
  by_cases ha3 : 3 ≤ a
  · exfalso
    exact h8 (key (by norm_num) (dvd_of (by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le ha3
      use 2 ^ a' * 3 ^ b * 5 ^ c * 7 ^ d
      ring)))
  by_cases hd2 : 2 ≤ d
  · exfalso
    exact h49 (key (by norm_num) (dvd_of (by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd2
      use 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d'
      ring)))
  by_cases hbd : 1 ≤ b ∧ 1 ≤ d
  · exfalso
    exact h21 (key (by norm_num) (dvd_of (by
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hbd.1
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hbd.2
      use 2 ^ a * 3 ^ b' * 5 ^ c * 7 ^ d'
      ring)))
  by_cases ha2b : a = 2 ∧ 1 ≤ b
  · exfalso
    exact h12 (key (by norm_num) (dvd_of (by
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le ha2b.2
      rw [ha2b.1]
      use 3 ^ b' * 5 ^ c * 7 ^ d
      ring)))
  by_cases ha2d : a = 2 ∧ 1 ≤ d
  · exfalso
    exact h28 (key (by norm_num) (dvd_of (by
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le ha2d.2
      rw [ha2d.1]
      use 3 ^ b * 5 ^ c * 7 ^ d'
      ring)))
  by_cases ha1b : a = 1 ∧ 2 ≤ b
  · exfalso
    exact h18 (key (by norm_num) (dvd_of (by
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le ha1b.2
      rw [ha1b.1]
      use 3 ^ b' * 5 ^ c * 7 ^ d
      ring)))
  -- 剩余：a ≤ 2, d ≤ 1, ¬(b≥1∧d≥1), ¬(a=2∧b≥1), ¬(a=2∧d≥1), ¬(a=1∧b≥2)
  interval_cases a <;> interval_cases d
  · -- a=0,d=0
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact Or.inl ⟨c, by rw [hmeq]; simp only [pow_zero, pow_one, one_mul, mul_one]⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, c, hb, by rw [hmeq]; simp only [pow_zero, pow_one, one_mul, mul_one]⟩)))
  · -- a=0,d=1：则 b=0
    have hb : b = 0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, by
      rw [hmeq, hb]; simp only [pow_zero, pow_one, one_mul, mul_one]; ring⟩)))))
  · -- a=1,d=0：b ≤ 1
    have hb1 : b ≤ 1 := by
      by_contra h
      exact ha1b ⟨rfl, by omega⟩
    interval_cases b
    · exact Or.inr (Or.inl ⟨c, by rw [hmeq]; simp only [pow_zero, pow_one, one_mul, mul_one]⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, by rw [hmeq]; simp only [pow_zero, pow_one, one_mul, mul_one]⟩))))
  · -- a=1,d=1：b=0
    have hb : b = 0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨c, by
      rw [hmeq, hb]; simp only [pow_zero, pow_one, one_mul, mul_one]; ring⟩)))))
  · -- a=2,d=0：b=0
    have hb : b = 0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨c, by rw [hmeq, hb]; simp only [pow_zero, pow_one, one_mul, mul_one]; ring⟩))
  · -- a=2,d=1：与 ha2d 矛盾
    omega

/-- Burr 分类：m ≥ 2 时 R_m = ℤ_m ⟺ m 属家族 (2)。 -/
theorem dd_burr {m : ℕ} (hm : 2 ≤ m) : dd_complete m ↔ dd_family m :=
  ⟨dd_family_of_complete hm, dd_complete_of_family hm⟩

/-- 主定理：原文 §1 四语句等价。 -/
theorem dd_main {m : ℕ} (hm : 2 ≤ m) :
    ((∀ q, 1 ≤ q → Δ m q = Set.univ) ↔ Δ m 1 = Set.univ)
      ∧ (Δ m 1 = Set.univ ↔ R m = Set.univ)
      ∧ (R m = Set.univ ↔ dd_family m) :=
  ⟨(dd_equiv_123 hm).1, (dd_equiv_123 hm).2, dd_burr hm⟩

end DingDefective
