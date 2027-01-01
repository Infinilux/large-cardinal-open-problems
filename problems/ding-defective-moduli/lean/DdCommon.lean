/-
公共基础：`problems/ding-defective-moduli/paper/DefectiveModuli.md` 整题形式化共用定义与引理。

- `dd_complete m`：原文 R_m = ℤ_m（模 m 非缺陷）。
- `dd_isPeriod m t`：(F_t, F_{t+1}) ≡ (0, 1) (mod m)；`dd_period m` 为最小正周期（m ≥ 2）。
- `dd_fibmod m j = F_j mod m` 迭代计算，供有限核查用 `decide`。
- Fibonacci 恒等式在 ℤ 与 ZMod m 中的常用形式（加法公式、Cassini、不变量、移位）。
-/
import OffsetOneFormula
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

namespace DingDefective

/-- 模 m 非缺陷：R_m = ℤ_m。 -/
def dd_complete (m : ℕ) : Prop := R m = Set.univ

/-- t 是模 m 的周期：(F_t, F_{t+1}) ≡ (0, 1) (mod m)。 -/
def dd_isPeriod (m t : ℕ) : Prop :=
  (Nat.fib t : ZMod m) = 0 ∧ (Nat.fib (t + 1) : ZMod m) = 1

/-- 迭代计算 F_j mod m（有限核查用）。 -/
def dd_fibmod (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1 % m
  | j + 2 => (dd_fibmod m j + dd_fibmod m (j + 1)) % m

lemma dd_fibmod_eq (m j : ℕ) : dd_fibmod m j = Nat.fib j % m := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => simp [dd_fibmod]
    | 1 => simp [dd_fibmod]
    | j + 2 =>
      rw [dd_fibmod, ih j (by omega), ih (j + 1) (by omega), Nat.fib_add_two]
      simp [Nat.add_mod]

/-- ZMod m 中 F_{a+b} 的加法公式（a ≥ 1 时用 F_{a-1} 形式）。 -/
lemma dd_fib_add (m a b : ℕ) :
    (Nat.fib (a + b + 1) : ZMod m)
      = (Nat.fib a : ZMod m) * (Nat.fib b : ZMod m)
        + (Nat.fib (a + 1) : ZMod m) * (Nat.fib (b + 1) : ZMod m) := by
  have h := congrArg (fun n : ℕ => (n : ZMod m)) (Nat.fib_add a b)
  push_cast at h
  exact h

/-- 移位公式：F_{n+t} = F_n·F_{t+1} + F_{n-1}·F_t（n ≥ 1，ZMod m）。 -/
lemma dd_fib_shift (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    (Nat.fib (n + t) : ZMod m)
      = (Nat.fib n : ZMod m) * (Nat.fib (t + 1) : ZMod m)
        + (Nat.fib (n - 1) : ZMod m) * (Nat.fib t : ZMod m) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 1 + a + t = a + t + 1 by omega, show 1 + a - 1 = a by omega,
    show 1 + a = a + 1 by omega]
  rw [dd_fib_add]
  ring

/-- Cassini（ZMod m）：F_{n+1}F_{n-1} - F_n² = (-1)^n（n ≥ 1）。 -/
lemma dd_cassini (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (n + 1) : ZMod m) * (Nat.fib (n - 1) : ZMod m)
      - (Nat.fib n : ZMod m) ^ 2 = (-1 : ZMod m) ^ n := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (n : ℤ)
  have hcast : ∀ k : ℕ, ((Int.fib (k : ℤ) : ℤ) : ZMod m) = (Nat.fib k : ZMod m) := by
    intro k
    rw [Int.fib_of_nonneg (Int.natCast_nonneg k)]
    simp
  have h2 := congrArg (fun z : ℤ => (z : ZMod m)) h
  push_cast at h2
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show ((1 + a : ℕ) : ℤ) + 1 = ((a + 2 : ℕ) : ℤ) by push_cast; ring,
    show ((1 + a : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring] at h2
  rw [hcast, hcast, hcast] at h2
  simp only [Int.natAbs_natCast] at h2
  rw [show 1 + a + 1 = a + 2 by omega, show 1 + a - 1 = a by omega]
  convert h2 using 2

/-- 不变量：F_n² + F_n·F_{n+1} - F_{n+1}² = (-1)^{n+1}（ZMod m）。 -/
lemma dd_invariant (m n : ℕ) :
    (Nat.fib n : ZMod m) ^ 2 + (Nat.fib n : ZMod m) * (Nat.fib (n + 1) : ZMod m)
      - (Nat.fib (n + 1) : ZMod m) ^ 2 = (-1 : ZMod m) ^ (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := dd_cassini m hn
    have hrec : (Nat.fib (n + 1) : ZMod m)
        = (Nat.fib n : ZMod m) + (Nat.fib (n - 1) : ZMod m) := by
      obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 1 + a + 1 = a + 2 by omega, show 1 + a - 1 = a by omega,
        Nat.fib_add_two]
      push_cast
      ring
    have hpow : (-1 : ZMod m) ^ (n + 1) = -(-1 : ZMod m) ^ n := by
      rw [pow_succ]; ring
    rw [hpow]
    linear_combination -h - (Nat.fib (n + 1) : ZMod m) * hrec

/-- 周期存在（m ≥ 2）：数对 (F_j, F_{j+1}) 在有限空间中重复，倒推回起点。 -/
lemma dd_exists_period {m : ℕ} (hm : 2 ≤ m) : ∃ t, 0 < t ∧ dd_isPeriod m t := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : Fintype (ZMod m) := ZMod.fintype m
  haveI : Finite (ZMod m × ZMod m) := Finite.of_fintype _
  obtain ⟨a, b, hab, hpair⟩ :=
    Finite.exists_ne_map_eq_of_infinite
      (fun j : ℕ => ((Nat.fib j : ZMod m), (Nat.fib (j + 1) : ZMod m)))
  wlog hlt : a < b generalizing a b with H
  · exact H b a (Ne.symm hab) hpair.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hab))
  have hback : ∀ i ≤ a,
      (Nat.fib (a - i) : ZMod m) = (Nat.fib (b - i) : ZMod m) ∧
      (Nat.fib (a - i + 1) : ZMod m) = (Nat.fib (b - i + 1) : ZMod m) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      constructor
      · have ea : a - (i + 1) + 2 = a - i + 1 := by omega
        have eb : b - (i + 1) + 2 = b - i + 1 := by omega
        have fa := congrArg (fun n : ℕ => (n : ZMod m))
          (Nat.fib_add_two (n := a - (i + 1)))
        have fb := congrArg (fun n : ℕ => (n : ZMod m))
          (Nat.fib_add_two (n := b - (i + 1)))
        push_cast at fa fb
        rw [ea] at fa
        rw [eb] at fb
        have e1 : a - (i + 1) + 1 = a - i := by omega
        have e2 : b - (i + 1) + 1 = b - i := by omega
        rw [e1] at fa
        rw [e2] at fb
        linear_combination -fa + fb + h2 - h1
      · have e1 : a - (i + 1) + 1 = a - i := by omega
        have e2 : b - (i + 1) + 1 = b - i := by omega
        rw [e1, e2]
        exact h1
  obtain ⟨h1, h2⟩ := hback a le_rfl
  rw [Nat.sub_self] at h1 h2
  simp only [Nat.fib_zero, Nat.cast_zero, zero_add, Nat.fib_one, Nat.cast_one] at h1 h2
  exact ⟨b - a, by omega, h1.symm, h2.symm⟩

attribute [local instance] Classical.propDecidable

/-- Pisano 周期（m < 2 时约定为 1）。 -/

noncomputable def dd_period (m : ℕ) : ℕ :=
  if h : 2 ≤ m then Nat.find (dd_exists_period h) else 1

lemma dd_period_pos {m : ℕ} (hm : 2 ≤ m) : 0 < dd_period m := by
  unfold dd_period
  rw [dif_pos hm]
  exact (Nat.find_spec (dd_exists_period hm)).1

lemma dd_period_isPeriod {m : ℕ} (hm : 2 ≤ m) : dd_isPeriod m (dd_period m) := by
  unfold dd_period
  rw [dif_pos hm]
  exact (Nat.find_spec (dd_exists_period hm)).2

lemma dd_period_min {m t : ℕ} (hm : 2 ≤ m) (ht : 0 < t) (h : dd_isPeriod m t) :
    dd_period m ≤ t := by
  unfold dd_period
  rw [dif_pos hm]
  exact Nat.find_min' _ ⟨ht, h⟩

/-- 周期整除任一周期。 -/
lemma dd_period_dvd {m t : ℕ} (hm : 2 ≤ m) (h : dd_isPeriod m t) :
    dd_period m ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact dvd_zero _
  set π := dd_period m with hπ
  have hπpos := dd_period_pos hm
  have hπper := dd_period_isPeriod hm
  -- F_{j+π} = F_j 对一切 j
  have hshift : ∀ j, (Nat.fib (j + π) : ZMod m) = (Nat.fib j : ZMod m) := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using hπper.1
    · rw [dd_fib_shift m hj π, hπper.1, hπper.2]
      simp
  have hmul : ∀ q r, (Nat.fib (r + q * π) : ZMod m) = (Nat.fib r : ZMod m) := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show r + (q + 1) * π = (r + q * π) + π by ring, hshift, ih]
  obtain ⟨q, r, hr, hqr⟩ : ∃ q r, r < π ∧ t = q * π + r :=
    ⟨t / π, t % π, Nat.mod_lt _ hπpos, by rw [mul_comm]; exact (Nat.div_add_mod t π).symm⟩
  have hper_r : dd_isPeriod m r := by
    constructor
    · have h1 := hmul q r
      rw [show r + q * π = t by omega] at h1
      rw [← h1]; exact h.1
    · have h1 := hmul q (r + 1)
      rw [show r + 1 + q * π = t + 1 by omega] at h1
      rw [← h1]; exact h.2
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · exact ⟨q, by rw [hqr]; ring⟩
  · have hmin := dd_period_min hm hrpos hper_r
    omega

/-- 周期平移不变：F_{j+π} ≡ F_j (mod m)。 -/
lemma dd_fib_add_period {m : ℕ} (hm : 2 ≤ m) (j : ℕ) :
    (Nat.fib (j + dd_period m) : ZMod m) = (Nat.fib j : ZMod m) := by
  have hπper := dd_period_isPeriod hm
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using hπper.1
  · rw [dd_fib_shift m hj (dd_period m), hπper.1, hπper.2]
    simp

/-- d ∣ m 且 m 非缺陷 ⇒ d 非缺陷。 -/
lemma dd_complete_of_dvd {d m : ℕ} (hd : 2 ≤ d) (h : d ∣ m) (hc : dd_complete m) :
    dd_complete d := by
  apply Set.eq_univ_of_forall
  intro x
  haveI : NeZero d := ⟨by omega⟩
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  have : (a : ZMod m) ∈ R m := by rw [hc]; exact Set.mem_univ _
  obtain ⟨j, hj⟩ := this
  refine ⟨j, ?_⟩
  have h2 := congrArg (ZMod.castHom h (ZMod d)) hj
  rwa [map_natCast, map_natCast] at h2

end DingDefective
