/-
Burr 分类中 3 的幂情形：∀ j ≥ 1, 模 3^j 非缺陷，且 Pisano 周期为 8·3^{j-1}。

以 i 归纳（模数 3^{i+1}，k_i = 8·3^i）：
- 关键估计：F_{k_i} = 3^{i+1}·u（3 ∤ u），F_{k_i+1} = 1 + 3^{i+1}·v。
  归纳步用三倍恒等式 F_{3k} = F_k(5F_k²+3)（k 偶）、
  F_{3k+1} = F_{k+1}³ + 3F_k²F_{k+1} - F_k³。
- 加强归纳：每个剩余类 mod 3^{i+1} 都有预像 n 且 n % 4 ≠ 2。
  提升步看 F_{n+tk_i}（t = 0,1,2），步长系数 c 满足 2c ≡ u·L_n (mod 3)，
  n % 4 ≠ 2 ⇒ L_n ≢ 0 (mod 3)，故三步取遍三个提升。
- 周期：π ∣ k_i 且 8 ∣ π（mod 3 周期为 8 的倍数），
  π = 8·3^s；s < i 与 v₃(F_π) = s+1 < i+1 矛盾。
-/
import DdCommon
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Field.ZMod

namespace DingDefective

/-- 8 是 mod 3 的周期。 -/
lemma dd_isPeriod_three_eight : dd_isPeriod 3 8 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- mod 3 下 F_{m+8} = F_m。 -/
lemma dd_fib_mod_three_add_eight (m : ℕ) :
    (Nat.fib (m + 8) : ZMod 3) = (Nat.fib m : ZMod 3) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using dd_isPeriod_three_eight.1
  · rw [dd_fib_shift 3 hm 8, dd_isPeriod_three_eight.1, dd_isPeriod_three_eight.2]
    simp

/-- mod 3 下 F_{m+8q} = F_m。 -/
lemma dd_fib_mod_three_add_mul_eight (m q : ℕ) :
    (Nat.fib (m + 8 * q) : ZMod 3) = (Nat.fib m : ZMod 3) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show m + 8 * (q + 1) = (m + 8 * q) + 8 by ring,
      dd_fib_mod_three_add_eight, ih]

/-- mod 3 的任一周期都是 8 的倍数。 -/
lemma dd_eight_dvd_of_isPeriod_three {t : ℕ} (h : dd_isPeriod 3 t) : 8 ∣ t := by
  obtain ⟨q, r, hr, ht⟩ : ∃ q r, r < 8 ∧ t = r + 8 * q :=
    ⟨t / 8, t % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  have h1 : (Nat.fib r : ZMod 3) = 0 := by
    have := h.1
    rw [ht, dd_fib_mod_three_add_mul_eight] at this
    exact this
  have h2 : (Nat.fib (r + 1) : ZMod 3) = 1 := by
    have := h.2
    rw [show t + 1 = (r + 1) + 8 * q by omega,
      dd_fib_mod_three_add_mul_eight] at this
    exact this
  interval_cases r
  · exact ⟨q, by rw [ht]; ring⟩
  all_goals exfalso
  all_goals revert h1 h2
  all_goals decide

/-- ℤ 上 Cassini：F_{k+1}F_{k-1} - F_k² = (-1)^k（k ≥ 1）。 -/
lemma dd_cassini_int {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (k + 1) : ℤ) * (Nat.fib (k - 1) : ℤ) - (Nat.fib k : ℤ) ^ 2
      = (-1 : ℤ) ^ k := by
  have h := Int.fib_succ_mul_fib_pred_sub_fib_sq (k : ℤ)
  have hcast : ∀ j : ℕ, Int.fib (j : ℤ) = (Nat.fib j : ℤ) := by
    intro j
    rw [Int.fib_of_nonneg (Int.natCast_nonneg j)]
    simp
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show ((1 + a : ℕ) : ℤ) + 1 = ((a + 2 : ℕ) : ℤ) by push_cast; ring,
    show ((1 + a : ℕ) : ℤ) - 1 = (a : ℤ) by push_cast; ring,
    hcast, hcast, hcast] at h
  rw [show 1 + a + 1 = a + 2 by omega, show 1 + a - 1 = a by omega]
  rw [Int.natAbs_natCast] at h
  exact h

/-- F_{k-1} = F_{k+1} - F_k（ℤ 上，k ≥ 1）。 -/
lemma dd_fib_pred_int {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (k - 1) : ℤ) = (Nat.fib (k + 1) : ℤ) - (Nat.fib k : ℤ) := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + c - 1 = c by omega, show 1 + c + 1 = c + 2 by omega,
    Nat.fib_add_two]
  push_cast
  ring

/-- 三倍恒等式（k ≥ 1 偶）：F_{3k} = F_k(5F_k²+3)（ℤ 上）。 -/
lemma dd_fib_three_mul {k : ℕ} (hk : 1 ≤ k) (heven : Even k) :
    (Nat.fib (3 * k) : ℤ)
      = (Nat.fib k : ℤ) * (5 * (Nat.fib k : ℤ) ^ 2 + 3) := by
  set a : ℤ := (Nat.fib k : ℤ) with ha
  set b : ℤ := (Nat.fib (k + 1) : ℤ) with hb
  have hprev : (Nat.fib (k - 1) : ℤ) = b - a := by
    rw [dd_fib_pred_int hk, ← ha, ← hb]
  have hcass : b * (b - a) - a ^ 2 = 1 := by
    have h := dd_cassini_int hk
    rw [hprev, Even.neg_one_pow heven] at h
    exact h
  have h2k : (Nat.fib (2 * k) : ℤ) = a * (2 * b - a) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.fib_add (k - 1) k)
    rw [show k - 1 + k + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h
    push_cast at h
    rw [hprev, ← ha, ← hb] at h
    linear_combination h
  have h2k1 : (Nat.fib (2 * k + 1) : ℤ) = a ^ 2 + b ^ 2 := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.fib_add k k)
    rw [show k + k + 1 = 2 * k + 1 by omega] at h
    push_cast at h
    rw [← ha, ← hb] at h
    linear_combination h
  have h3k : (Nat.fib (3 * k) : ℤ)
      = ((Nat.fib (2 * k + 1) : ℤ) - (Nat.fib (2 * k) : ℤ)) * a
        + (Nat.fib (2 * k) : ℤ) * b := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.fib_add (2 * k - 1) k)
    rw [show 2 * k - 1 + k + 1 = 3 * k by omega,
      show 2 * k - 1 + 1 = 2 * k by omega] at h
    push_cast at h
    have hprev2 : (Nat.fib (2 * k - 1) : ℤ)
        = (Nat.fib (2 * k + 1) : ℤ) - (Nat.fib (2 * k) : ℤ) := by
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 2 * (1 + c) - 1 = c + (c + 1) by omega,
        show 2 * (1 + c) + 1 = (c + (c + 1)) + 2 by omega,
        show 2 * (1 + c) = (c + (c + 1)) + 1 by omega, Nat.fib_add_two]
      push_cast
      ring
    rw [hprev2, ← ha, ← hb] at h
    linear_combination h
  linear_combination h3k + (3 * a) * hcass
    + (b - a) * h2k + a * h2k1

/-- 三倍恒等式：F_{3k+1} = F_{k+1}³ + 3F_k²F_{k+1} - F_k³（ℤ 上，k ≥ 1）。 -/
lemma dd_fib_three_mul_add_one {k : ℕ} (hk : 1 ≤ k) :
    (Nat.fib (3 * k + 1) : ℤ)
      = (Nat.fib (k + 1) : ℤ) ^ 3 + 3 * (Nat.fib k : ℤ) ^ 2 * (Nat.fib (k + 1) : ℤ)
        - (Nat.fib k : ℤ) ^ 3 := by
  set a : ℤ := (Nat.fib k : ℤ) with ha
  set b : ℤ := (Nat.fib (k + 1) : ℤ) with hb
  have hprev : (Nat.fib (k - 1) : ℤ) = b - a := by
    rw [dd_fib_pred_int hk, ← ha, ← hb]
  have h2k : (Nat.fib (2 * k) : ℤ) = a * (2 * b - a) := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.fib_add (k - 1) k)
    rw [show k - 1 + k + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h
    push_cast at h
    rw [hprev, ← ha, ← hb] at h
    linear_combination h
  have h2k1 : (Nat.fib (2 * k + 1) : ℤ) = a ^ 2 + b ^ 2 := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.fib_add k k)
    rw [show k + k + 1 = 2 * k + 1 by omega] at h
    push_cast at h
    rw [← ha, ← hb] at h
    linear_combination h
  have h3k1 : (Nat.fib (3 * k + 1) : ℤ)
      = (Nat.fib (2 * k) : ℤ) * a + (Nat.fib (2 * k + 1) : ℤ) * b := by
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.fib_add (2 * k) k)
    rw [show 2 * k + k + 1 = 3 * k + 1 by omega] at h
    push_cast at h
    rw [← ha, ← hb] at h
    linear_combination h
  linear_combination h3k1 + a * h2k + b * h2k1


/-- 关键估计：k_i = 8·3^i 时 F_{k_i} = 3^{i+1}·u（3 ∤ u），
F_{k_i+1} = 1 + 3^{i+1}·v。即 v₃(F_{k_i}) 恰为 i+1 且 k_i 是 mod 3^{i+1} 周期。 -/
lemma dd_three_key (i : ℕ) :
    ∃ u v, Nat.fib (8 * 3 ^ i) = 3 ^ (i + 1) * u ∧ ¬ 3 ∣ u
      ∧ Nat.fib (8 * 3 ^ i + 1) = 1 + 3 ^ (i + 1) * v := by
  induction i with
  | zero => exact ⟨7, 11, by decide, by decide, by decide⟩
  | succ i ih =>
    obtain ⟨u, v, hu, hu3, hv⟩ := ih
    set k : ℕ := 8 * 3 ^ i with hk
    have hk1 : 1 ≤ k := by rw [hk]; exact Nat.mul_pos (by norm_num) (pow_pos (by norm_num) i)
    have hkeven : Even k := ⟨4 * 3 ^ i, by ring⟩
    have hk3 : 8 * 3 ^ (i + 1) = 3 * k := by
      rw [hk, pow_succ]; ring
    -- 记 ε = 3^{i+1}，w = 3^{2i+1}，则 ε² = 3w
    set ε : ℕ := 3 ^ (i + 1) with hε
    set w : ℕ := 3 ^ (2 * i + 1) with hw
    have hεw : ε ^ 2 = 3 * w := by
      rw [hε, hw, ← pow_mul, show (i + 1) * 2 = (2 * i + 1) + 1 by omega,
        pow_succ]
      ring
    have hpow2 : 3 ^ (i + 1 + 1) = 3 * ε := by
      rw [pow_succ, hε]; ring
    -- F_{3k+1} = 1 + 3^{i+2}·v'（先在 ℤ 上整除，再转回 ℕ）
    obtain ⟨v', hv'⟩ : ∃ v', Nat.fib (3 * k + 1) = 1 + 3 ^ (i + 1 + 1) * v' := by
      have ha : (Nat.fib k : ℤ) = (ε : ℤ) * (u : ℤ) := by
        have h : Nat.fib k = ε * u := hu
        exact_mod_cast h
      have hb : (Nat.fib (k + 1) : ℤ) = 1 + (ε : ℤ) * (v : ℤ) := by
        have h : Nat.fib (k + 1) = 1 + ε * v := hv
        exact_mod_cast h
      have hεwZ : (ε : ℤ) ^ 2 = 3 * (w : ℤ) := by exact_mod_cast hεw
      have hdvd : (3 : ℤ) * (ε : ℤ) ∣ (Nat.fib (3 * k + 1) : ℤ) - 1 := by
        rw [dd_fib_three_mul_add_one hk1, ha, hb]
        refine ⟨(v : ℤ) + (ε : ℤ) * ((v : ℤ) ^ 2 + (u : ℤ) ^ 2)
          + (w : ℤ) * ((v : ℤ) ^ 3 + 3 * (u : ℤ) ^ 2 * (v : ℤ) - (u : ℤ) ^ 3), ?_⟩
        linear_combination
          ((ε : ℤ) * ((v : ℤ) ^ 3 + 3 * (u : ℤ) ^ 2 * (v : ℤ) - (u : ℤ) ^ 3))
            * hεwZ
      obtain ⟨s, hs⟩ := hdvd
      have hFpos : 1 ≤ Nat.fib (3 * k + 1) := Nat.fib_pos.mpr (by omega)
      have hs0 : 0 ≤ s := by
        by_contra hneg
        push_neg at hneg
        have h1 : (Nat.fib (3 * k + 1) : ℤ) - 1 < 0 := by
          rw [hs]
          have hεpos : (0 : ℤ) < 3 * (ε : ℤ) := by positivity
          exact mul_neg_of_pos_of_neg hεpos hneg
        have h2 : (1 : ℤ) ≤ (Nat.fib (3 * k + 1) : ℤ) := by exact_mod_cast hFpos
        linarith
      obtain ⟨v', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
      refine ⟨v', ?_⟩
      have hZ : (Nat.fib (3 * k + 1) : ℤ)
          = 1 + (3 ^ (i + 1 + 1) : ℕ) * (v' : ℤ) := by
        rw [hpow2]
        push_cast
        push_cast at hs
        linarith [hs]
      exact_mod_cast hZ
    refine ⟨u * (1 + 5 * w * u ^ 2), v', ?_, ?_, ?_⟩
    · -- F_{3k} = 3^{i+2}·u(1+5wu²)
      rw [hk3]
      have hnat : Nat.fib (3 * k)
          = Nat.fib k * (5 * Nat.fib k ^ 2 + 3) := by
        have h := dd_fib_three_mul hk1 hkeven
        exact_mod_cast h
      have hZ : (Nat.fib (3 * k) : ℤ)
          = ((3 ^ (i + 1 + 1) * (u * (1 + 5 * w * u ^ 2)) : ℕ) : ℤ) := by
        rw [hnat, show Nat.fib k = ε * u from hu, hpow2]
        push_cast
        have hεwZ : (ε : ℤ) ^ 2 = 3 * (w : ℤ) := by exact_mod_cast hεw
        linear_combination (5 * (ε : ℤ) * (u : ℤ) ^ 3) * hεwZ
      exact_mod_cast hZ
    · -- 3 ∤ u(1+5wu²)：第二因子 ≡ 1 (mod 3)
      intro hdvd
      rcases (Nat.prime_three.dvd_mul.mp hdvd) with h | h
      · exact hu3 h
      · have hcast : ((1 + 5 * w * u ^ 2 : ℕ) : ZMod 3) = 1 := by
          have hw0 : (w : ZMod 3) = 0 := by
            rw [hw]
            exact (ZMod.natCast_eq_zero_iff _ _).mpr
              ⟨3 ^ (2 * i), pow_succ' 3 (2 * i)⟩
          push_cast
          rw [hw0]
          simp
        have h0 : ((1 + 5 * w * u ^ 2 : ℕ) : ZMod 3) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr h
        rw [hcast] at h0
        exact one_ne_zero h0
    · rw [hk3]
      exact hv'


/-- Cassini 给出 2v ≡ u (mod 3)（k 偶，F_k = 3^{i+1}u，F_{k+1} = 1+3^{i+1}v）。 -/
lemma dd_two_v_mod_three {i k u v : ℕ} (hk : 1 ≤ k) (heven : Even k)
    (hu : Nat.fib k = 3 ^ (i + 1) * u)
    (hv : Nat.fib (k + 1) = 1 + 3 ^ (i + 1) * v) :
    ((2 * v : ℕ) : ZMod 3) = (u : ZMod 3) := by
  have hcass := dd_cassini_int hk
  rw [dd_fib_pred_int hk, hu, hv, Even.neg_one_pow heven] at hcass
  push_cast at hcass
  have hfact : (3 : ℤ) ^ (i + 1)
      * ((2 * (v : ℤ) - (u : ℤ))
        + (3 : ℤ) ^ (i + 1)
          * ((v : ℤ) * ((v : ℤ) - (u : ℤ)) - (u : ℤ) ^ 2)) = 0 := by
    linear_combination hcass
  have hzero := (mul_eq_zero.mp hfact).resolve_left
    (pow_ne_zero _ (by norm_num : (3 : ℤ) ≠ 0))
  have hdvd : (3 : ℤ) ∣ (2 * (v : ℤ) - (u : ℤ)) := by
    have heq : (2 * (v : ℤ) - (u : ℤ))
        = -((3 : ℤ) ^ (i + 1)
          * ((v : ℤ) * ((v : ℤ) - (u : ℤ)) - (u : ℤ) ^ 2)) := by
      linarith [hzero]
    rw [heq]
    apply dvd_neg.mpr
    apply dvd_mul_of_dvd_left _ _
    exact ⟨3 ^ i, by rw [pow_succ']⟩
  have h0 : (((2 * (v : ℤ) - (u : ℤ)) : ℤ) : ZMod 3) = 0 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c, rfl⟩
  push_cast at h0 ⊢
  linear_combination h0

/-- n % 4 ≠ 2 ⇒ F_n + 2F_{n-1} ≢ 0 (mod 3)（即 L_n ≢ 0，mod 3 周期 8 核查）。 -/
lemma dd_fib_add_two_pred_mod_three_ne {n : ℕ} (hn : 1 ≤ n) (hmod : n % 4 ≠ 2) :
    (Nat.fib n : ZMod 3) + 2 * (Nat.fib (n - 1) : ZMod 3) ≠ 0 := by
  obtain ⟨q, r, hr, hnr⟩ : ∃ q r, r < 8 ∧ n = r + 8 * q :=
    ⟨n / 8, n % 8, Nat.mod_lt _ (by norm_num), by omega⟩
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · have hq : 1 ≤ q := by omega
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [hnr, show 0 + 8 * (q' + 1) = 8 + 8 * q' by ring,
      show 8 + 8 * q' - 1 = 7 + 8 * q' by omega,
      dd_fib_mod_three_add_mul_eight, dd_fib_mod_three_add_mul_eight]
    decide
  · have hr4 : r % 4 ≠ 2 := by
      have h : n % 4 = r % 4 := by rw [hnr]; omega
      rw [h] at hmod
      exact hmod
    rw [hnr, show r + 8 * q - 1 = (r - 1) + 8 * q by omega,
      dd_fib_mod_three_add_mul_eight, dd_fib_mod_three_add_mul_eight]
    interval_cases r <;> first
      | decide
      | (norm_num at hr4)

/-- ε = 3^{i+1} 在 ZMod 3^{i+2} 中：εx = εy ⟺ x ≡ y (mod 3)。 -/
lemma dd_eps_mul_eq_iff {i : ℕ} (h3 : 3 ∣ 3 ^ (i + 1 + 1))
    (x y : ZMod (3 ^ (i + 1 + 1))) :
    ((3 ^ (i + 1) : ℕ) : ZMod (3 ^ (i + 1 + 1))) * x
        = ((3 ^ (i + 1) : ℕ) : ZMod (3 ^ (i + 1 + 1))) * y
      ↔ ZMod.castHom h3 (ZMod 3) x = ZMod.castHom h3 (ZMod 3) y := by
  have hzero : ∀ z : ZMod (3 ^ (i + 1 + 1)),
      ((3 ^ (i + 1) : ℕ) : ZMod (3 ^ (i + 1 + 1))) * z = 0
        ↔ ZMod.castHom h3 (ZMod 3) z = 0 := by
    intro z
    obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective z
    haveI : NeZero (3 ^ (i + 1 + 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
    rw [map_natCast, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff,
      show 3 ^ (i + 1 + 1) = 3 ^ (i + 1) * 3 from pow_succ 3 (i + 1),
      Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num : 0 < 3) _)]
  constructor
  · intro h
    have h1 : ((3 ^ (i + 1) : ℕ) : ZMod (3 ^ (i + 1 + 1))) * (x - y) = 0 := by
      rw [mul_sub, h, sub_self]
    have h2 := (hzero (x - y)).mp h1
    rw [map_sub, sub_eq_zero] at h2
    exact h2
  · intro h
    have h1 : ZMod.castHom h3 (ZMod 3) (x - y) = 0 := by
      rw [map_sub, h, sub_self]
    have h2 := (hzero (x - y)).mpr h1
    rw [mul_sub, sub_eq_zero] at h2
    exact h2

/-- x ≡ y (mod 3^{i+1}) ⇒ x = y + εs（ε = 3^{i+1}，在 ZMod 3^{i+2} 中）。 -/
lemma dd_eq_add_eps_of_castHom_eq {i : ℕ} (h : 3 ^ (i + 1) ∣ 3 ^ (i + 1 + 1))
    {x y : ZMod (3 ^ (i + 1 + 1))}
    (hxy : ZMod.castHom h (ZMod (3 ^ (i + 1))) x
      = ZMod.castHom h (ZMod (3 ^ (i + 1))) y) :
    ∃ s, x = y + ((3 ^ (i + 1) : ℕ) : ZMod (3 ^ (i + 1 + 1))) * s := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective y
  rw [map_natCast, map_natCast] at hxy
  haveI : NeZero (3 ^ (i + 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hmodeq : a ≡ b [MOD 3 ^ (i + 1)] :=
    (ZMod.natCast_eq_natCast_iff a b _).mp hxy
  rcases le_total b a with hba | hab
  · obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hba).mp hmodeq.symm
    refine ⟨(s : ZMod (3 ^ (i + 1 + 1))), ?_⟩
    have habs : a = b + 3 ^ (i + 1) * s := by omega
    rw [habs]
    push_cast
    ring
  · obtain ⟨s, hs⟩ := (Nat.modEq_iff_dvd' hab).mp hmodeq
    refine ⟨-(s : ZMod (3 ^ (i + 1 + 1))), ?_⟩
    have hbas : b = a + 3 ^ (i + 1) * s := by omega
    rw [hbas]
    push_cast
    ring


/-- 加强归纳：每个剩余类 mod 3^{i+1} 都有预像 n 且 n % 4 ≠ 2、n ≥ 1。 -/
lemma dd_three_lift (i : ℕ) (a : ZMod (3 ^ (i + 1))) :
    ∃ n, (Nat.fib n : ZMod (3 ^ (i + 1))) = a ∧ n % 4 ≠ 2 ∧ 1 ≤ n := by
  induction i with
  | zero =>
    obtain ⟨t, rfl⟩ := ZMod.natCast_zmod_surjective a
    have hcast : ((t : ℕ) : ZMod (3 ^ (0 + 1)))
        = ((t % 3 : ℕ) : ZMod (3 ^ (0 + 1))) := by
      rw [show (3 : ℕ) ^ (0 + 1) = 3 from rfl, ZMod.natCast_mod]
    have hr : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
    rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h <;>
      rw [hcast, h]
    · exact ⟨4, by decide, by decide, by norm_num⟩
    · exact ⟨1, by decide, by decide, by norm_num⟩
    · exact ⟨3, by decide, by decide, by norm_num⟩
  | succ i ih =>
    obtain ⟨u, v, hu, hu3, hv⟩ := dd_three_key i
    set k : ℕ := 8 * 3 ^ i with hk
    have hk1 : 1 ≤ k := by rw [hk]; exact Nat.mul_pos (by norm_num) (pow_pos (by norm_num) i)
    have hkeven : Even k := ⟨4 * 3 ^ i, by rw [hk]; ring⟩
    have hdvd_prev : 3 ^ (i + 1) ∣ 3 ^ (i + 1 + 1) :=
      ⟨3, pow_succ 3 (i + 1)⟩
    have h3 : 3 ∣ 3 ^ (i + 1 + 1) :=
      ⟨3 ^ (i + 1), pow_succ' 3 (i + 1)⟩
    obtain ⟨n, hn, hnmod, hn1⟩ :=
      ih (ZMod.castHom hdvd_prev (ZMod (3 ^ (i + 1))) a)
    -- a = F_n + εs（ε = 3^{i+1}，在 ZMod 3^{i+2} 中）
    obtain ⟨s, hs⟩ := dd_eq_add_eps_of_castHom_eq hdvd_prev
      (x := a) (y := (Nat.fib n : ZMod (3 ^ (i + 1 + 1))))
      (by rw [map_natCast]; exact hn.symm)
    set ε : ZMod (3 ^ (i + 1 + 1)) :=
      ((3 ^ (i + 1) : ℕ) : ZMod (3 ^ (i + 1 + 1))) with hε
    set c : ZMod (3 ^ (i + 1 + 1)) :=
      (Nat.fib n : ZMod (3 ^ (i + 1 + 1))) * (v : ZMod (3 ^ (i + 1 + 1)))
        + (Nat.fib (n - 1) : ZMod (3 ^ (i + 1 + 1)))
          * (u : ZMod (3 ^ (i + 1 + 1))) with hc
    -- 一步平移：F_{m+k} = F_m + ε(F_m·v + F_{m-1}·u)
    have hstep : ∀ m : ℕ, 1 ≤ m →
        (Nat.fib (m + k) : ZMod (3 ^ (i + 1 + 1)))
          = (Nat.fib m : ZMod (3 ^ (i + 1 + 1)))
            + ε * ((Nat.fib m : ZMod (3 ^ (i + 1 + 1)))
                * (v : ZMod (3 ^ (i + 1 + 1)))
              + (Nat.fib (m - 1) : ZMod (3 ^ (i + 1 + 1)))
                * (u : ZMod (3 ^ (i + 1 + 1)))) := by
      intro m hm
      have hFk : (Nat.fib k : ZMod (3 ^ (i + 1 + 1)))
          = ε * (u : ZMod (3 ^ (i + 1 + 1))) := by
        rw [show Nat.fib k = 3 ^ (i + 1) * u from hu, hε]
        push_cast
        ring
      have hFk1 : (Nat.fib (k + 1) : ZMod (3 ^ (i + 1 + 1)))
          = 1 + ε * (v : ZMod (3 ^ (i + 1 + 1))) := by
        rw [show Nat.fib (k + 1) = 1 + 3 ^ (i + 1) * v from hv, hε]
        push_cast
        ring
      rw [dd_fib_shift _ hm k, hFk, hFk1]
      ring
    have hstep1 : (Nat.fib (n + k) : ZMod (3 ^ (i + 1 + 1)))
        = (Nat.fib n : ZMod (3 ^ (i + 1 + 1))) + ε * c :=
      hstep n hn1
    -- 两步平移：F_{n+2k} = F_n + 2εc（第二步系数与 c mod 3 相同）
    have hstep2 : (Nat.fib (n + 2 * k) : ZMod (3 ^ (i + 1 + 1)))
        = (Nat.fib n : ZMod (3 ^ (i + 1 + 1))) + 2 * (ε * c) := by
      have h := hstep (n + k) (by omega)
      rw [show n + k + k = n + 2 * k by ring, hstep1] at h
      have hεc : ε * (((Nat.fib n : ZMod (3 ^ (i + 1 + 1))) + ε * c)
            * (v : ZMod (3 ^ (i + 1 + 1)))
          + (Nat.fib (n + k - 1) : ZMod (3 ^ (i + 1 + 1)))
            * (u : ZMod (3 ^ (i + 1 + 1)))) = ε * c := by
        have hφε : ZMod.castHom h3 (ZMod 3) ε = 0 := by
          rw [hε, map_natCast]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨3 ^ i, pow_succ' 3 i⟩
        have e1 : ZMod.castHom h3 (ZMod 3)
            ((Nat.fib n : ZMod (3 ^ (i + 1 + 1))) + ε * c)
            = (Nat.fib n : ZMod 3) := by
          rw [map_add, map_mul, hφε, zero_mul, add_zero, map_natCast]
        have e2 : (Nat.fib (n + k - 1) : ZMod 3)
            = (Nat.fib (n - 1) : ZMod 3) := by
          rw [show n + k - 1 = (n - 1) + 8 * 3 ^ i by rw [hk]; omega,
            dd_fib_mod_three_add_mul_eight]
        rw [hε, dd_eps_mul_eq_iff h3, map_add, map_mul, map_mul, e1,
          map_natCast, map_natCast, e2, hc]
        simp only [map_add, map_mul, map_natCast]
      rw [hεc] at h
      linear_combination h
    -- c ≢ 0 (mod 3)：2c ≡ u(F_n + 2F_{n-1})，两因子皆非零
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hφc : ZMod.castHom h3 (ZMod 3) c ≠ 0 := by
      intro h0
      have h2v : 2 * (v : ZMod 3) = (u : ZMod 3) := by
        have h := dd_two_v_mod_three hk1 hkeven hu hv
        push_cast at h
        linear_combination h
      have h2c : 2 * ZMod.castHom h3 (ZMod 3) c
          = (u : ZMod 3)
            * ((Nat.fib n : ZMod 3) + 2 * (Nat.fib (n - 1) : ZMod 3)) := by
        rw [hc]
        simp only [map_add, map_mul, map_natCast]
        linear_combination (Nat.fib n : ZMod 3) * h2v
      rw [h0, mul_zero] at h2c
      rcases mul_eq_zero.mp h2c.symm with hu0 | hE0
      · apply hu3
        haveI : NeZero (3 : ℕ) := ⟨by norm_num⟩
        exact (ZMod.natCast_eq_zero_iff u 3).mp hu0
      · exact dd_fib_add_two_pred_mod_three_ne hn1 hnmod hE0
    -- 在 ZMod 3 中解 t·c ≡ s，取 t < 3
    obtain ⟨w, hw⟩ : ∃ w : ZMod 3,
        w * ZMod.castHom h3 (ZMod 3) c = ZMod.castHom h3 (ZMod 3) s :=
      ⟨ZMod.castHom h3 (ZMod 3) s * (ZMod.castHom h3 (ZMod 3) c)⁻¹, by
        have hinv : (ZMod.castHom h3 (ZMod 3) c)⁻¹
            * ZMod.castHom h3 (ZMod 3) c = 1 := inv_mul_cancel₀ hφc
        rw [mul_assoc, hinv, mul_one]⟩
    obtain ⟨t, ht⟩ := ZMod.natCast_zmod_surjective w
    have ht3 : t % 3 < 3 := Nat.mod_lt _ (by norm_num)
    refine ⟨n + (t % 3) * k, ?_, ?_, by omega⟩
    · have hform : (Nat.fib (n + (t % 3) * k) : ZMod (3 ^ (i + 1 + 1)))
          = (Nat.fib n : ZMod (3 ^ (i + 1 + 1)))
            + ((t % 3 : ℕ) : ZMod (3 ^ (i + 1 + 1))) * (ε * c) := by
        rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h | h | h <;>
          rw [h]
        · simp
        · simpa using hstep1
        · simpa using hstep2
      have hεeq : ((t % 3 : ℕ) : ZMod (3 ^ (i + 1 + 1))) * (ε * c)
          = ε * s := by
        have hmul : ε * (((t % 3 : ℕ) : ZMod (3 ^ (i + 1 + 1))) * c)
            = ε * s := by
          rw [hε, dd_eps_mul_eq_iff h3]
          simp only [map_mul, map_natCast]
          rw [ZMod.natCast_mod, ht]
          exact hw
        linear_combination hmul
      rw [hform, hεeq, ← hs]
    · -- (n + (t%3)k) % 4 = n % 4（4 ∣ k）
      have h4k : 4 ∣ k := ⟨2 * 3 ^ i, by rw [hk]; ring⟩
      have hmodeq : (n + (t % 3) * k) % 4 = n % 4 :=
        Nat.ModEq.add_left n
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h4k _))
      rw [hmodeq]
      exact hnmod


/-- k_i = 8·3^i 是 mod 3^{i+1} 的周期。 -/
lemma dd_three_isPeriod (i : ℕ) : dd_isPeriod (3 ^ (i + 1)) (8 * 3 ^ i) := by
  obtain ⟨u, v, hu, -, hv⟩ := dd_three_key i
  constructor
  · rw [hu]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr ⟨u, rfl⟩
  · rw [hv]
    have h0 : ((3 ^ (i + 1) : ℕ) : ZMod (3 ^ (i + 1))) = 0 :=
      ZMod.natCast_self _
    calc ((1 + 3 ^ (i + 1) * v : ℕ) : ZMod (3 ^ (i + 1)))
        = 1 + ((3 ^ (i + 1) : ℕ) : ZMod (3 ^ (i + 1)))
            * (v : ZMod (3 ^ (i + 1))) := by
          push_cast
          ring
      _ = 1 := by rw [h0]; simp

/-- Pisano 周期精确值：π(3^{i+1}) = 8·3^i。 -/
lemma dd_three_period_aux (i : ℕ) : dd_period (3 ^ (i + 1)) = 8 * 3 ^ i := by
  have hm : 2 ≤ 3 ^ (i + 1) := by
    have h : 3 ^ 1 ≤ 3 ^ (i + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h
    omega
  set π : ℕ := dd_period (3 ^ (i + 1)) with hπ
  have hπper : dd_isPeriod (3 ^ (i + 1)) π := dd_period_isPeriod hm
  have hπdvd : π ∣ 8 * 3 ^ i := dd_period_dvd hm (dd_three_isPeriod i)
  -- π 也是 mod 3 的周期，故 8 ∣ π
  have h3dvd : 3 ∣ 3 ^ (i + 1) := ⟨3 ^ i, pow_succ' 3 i⟩
  have hπ3 : dd_isPeriod 3 π := by
    constructor
    · have h := congrArg (ZMod.castHom h3dvd (ZMod 3)) hπper.1
      simpa using h
    · have h := congrArg (ZMod.castHom h3dvd (ZMod 3)) hπper.2
      simpa using h
  obtain ⟨d, hd⟩ := dd_eight_dvd_of_isPeriod_three hπ3
  have hdvd : d ∣ 3 ^ i := by
    rw [hd] at hπdvd
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 8)).mp hπdvd
  obtain ⟨s, hs_le, hs⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  suffices hsi : s = i by rw [hd, hs, hsi]
  by_contra hne
  have hslt : s < i := lt_of_le_of_ne hs_le hne
  -- s < i 时 v₃(F_π) = s+1 < i+1，与 F_π ≡ 0 (mod 3^{i+1}) 矛盾
  obtain ⟨u, v, hu, hu3, hv⟩ := dd_three_key s
  have hF0 : (Nat.fib π : ZMod (3 ^ (i + 1))) = 0 := hπper.1
  rw [hd, hs, hu] at hF0
  haveI : NeZero (3 ^ (i + 1)) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hdvdF : 3 ^ (i + 1) ∣ 3 ^ (s + 1) * u :=
    (ZMod.natCast_eq_zero_iff _ _).mp hF0
  have hpow : 3 ^ (i + 1) = 3 ^ (s + 1) * 3 ^ (i - s) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hdvdF
  have hdvd_u : 3 ^ (i - s) ∣ u :=
    (Nat.mul_dvd_mul_iff_left (pow_pos (by norm_num : 0 < 3) _)).mp hdvdF
  apply hu3
  refine dvd_trans ?_ hdvd_u
  exact ⟨3 ^ (i - s - 1), by
    have h : i - s = (i - s - 1) + 1 := by omega
    nth_rewrite 1 [h]
    rw [pow_succ']⟩

/-- 主定理：∀ j ≥ 1，模 3^j 非缺陷。 -/
theorem dd_three_complete : ∀ j, 1 ≤ j → dd_complete (3 ^ j) := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  unfold dd_complete
  apply Set.eq_univ_of_forall
  intro a
  obtain ⟨n, hn, -, -⟩ := dd_three_lift i a
  show a ∈ Set.range fun j => (Nat.fib j : ZMod (3 ^ (i + 1)))
  exact ⟨n, hn⟩

/-- 周期定理：∀ j ≥ 1，π(3^j) = 8·3^{j-1}。 -/
theorem dd_three_period : ∀ j, 1 ≤ j → dd_period (3 ^ j) = 8 * 3 ^ (j - 1) := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [show i + 1 - 1 = i by omega]
  exact dd_three_period_aux i

end DingDefective
