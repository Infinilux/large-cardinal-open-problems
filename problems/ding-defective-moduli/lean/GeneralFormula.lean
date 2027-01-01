/-
原文 §1–§3 一般公式：`problems/ding-defective-moduli/paper/DefectiveModuli.md`。

- 进位串用函数 `c : ℕ → ℕ` 表示（只约束 `j ≤ e` 处，`e = Nat.log m q`
  为 q 的最高位）；`dd_carry m q` 即原文 C(q)，`dd_L m q` 即 L_m(q)。
- 定理 (1) `dd_delta_formula`、等价 1⇔2⇔3 `dd_equiv_123`（不含 Burr 的 4）。
- §3：单数字公式 (5)、每模无穷多满覆盖偏移（m=2 直接由 R₂=univ，
  m≥3 用全 1 数字，不用 Burr）、R₈/R₁₁/R₁₂ 与四个例子。
-/
import DdCommon
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

namespace DingDefective

variable {m : ℕ}

/-- 原文 C(q)：内部进位串，c₀=0、c_j∈{0,1}，且 j<e 时
q_j+c_j=0 ⇒ c_{j+1}=0，q_j+c_j=m ⇒ c_{j+1}=1（中间情形自由）。 -/
def dd_carry (m q : ℕ) : Set (ℕ → ℕ) :=
  {c | c 0 = 0 ∧ (∀ j, c j ≤ 1) ∧ ∀ j < Nat.log m q,
    (digit m q j + c j = 0 → c (j + 1) = 0) ∧
    (digit m q j + c j = m → c (j + 1) = 1)}

/-- 原文 L_m(q) = {Σ_{j=1}^e F_j c_j}（j=0 项因 c₀=0 为零，并入 range）。 -/
def dd_L (m q : ℕ) : Set (ZMod m) :=
  {x | ∃ c ∈ dd_carry m q,
    x = ∑ j ∈ Finset.range (Nat.log m q + 1), (c j : ZMod m) * (Nat.fib j : ZMod m)}

/-- 最高位事实：q>0、m≥2 时 m^e ≤ q < m^(e+1)，e=log。 -/
lemma dd_pow_log_le {q : ℕ} (hq : 0 < q) : m ^ Nat.log m q ≤ q :=
  Nat.pow_log_le_self m (by omega)

lemma dd_lt_pow_log_succ (hm : 2 ≤ m) (q : ℕ) : q < m ^ (Nat.log m q + 1) :=
  Nat.lt_pow_succ_log_self (by omega) q

/-- 最高位数字非零。 -/
lemma dd_digit_log_pos (hm : 2 ≤ m) {q : ℕ} (hq : 0 < q) :
    0 < digit m q (Nat.log m q) := by
  unfold digit
  have h1 : 1 ≤ q / m ^ Nat.log m q :=
    Nat.one_le_div_iff (pow_pos (by omega : 0 < m) _) |>.mpr (dd_pow_log_le hq)
  have h2 : q / m ^ Nat.log m q < m := by
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < m) _), ← pow_succ']
    exact dd_lt_pow_log_succ hm q
  rwa [Nat.mod_eq_of_lt h2]

/-- 高于最高位的数字为零。 -/
lemma dd_digit_eq_zero_of_log_lt (hm : 2 ≤ m) {q j : ℕ} (hj : Nat.log m q < j) :
    digit m q j = 0 := by
  unfold digit
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (dd_lt_pow_log_succ hm q)
    (Nat.pow_le_pow_right (by omega) hj)), Nat.zero_mod]

/-- log 由 m^e ≤ q < m^(e+1) 唯一确定。 -/
lemma dd_log_eq (hm : 2 ≤ m) {q e : ℕ} (h1 : m ^ e ≤ q) (h2 : q < m ^ (e + 1)) :
    Nat.log m q = e :=
  Nat.log_eq_of_pow_le_of_lt_pow h1 h2

/-- 由数字串造数：Σ_{j<N} d_j m^j。 -/
def dd_num (m : ℕ) (d : ℕ → ℕ) (N : ℕ) : ℕ :=
  ∑ j ∈ Finset.range N, d j * m ^ j

lemma dd_num_succ (d : ℕ → ℕ) (N : ℕ) :
    dd_num m d (N + 1) = d 0 + m * dd_num m (fun j => d (j + 1)) N := by
  unfold dd_num
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

/-- 数字提取：d_j<m（j<N）时 dd_num 的第 j 位即 d_j。 -/
lemma dd_digit_num (hm : 2 ≤ m) :
    ∀ (N : ℕ) (d : ℕ → ℕ), (∀ j < N, d j < m) → ∀ j < N,
      digit m (dd_num m d N) j = d j := by
  intro N
  induction N with
  | zero => intro d _ j hj; omega
  | succ N ih =>
    intro d hd j hj
    rw [dd_num_succ]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · rw [digit_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd 0 (by omega))]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [digit_succ, Nat.add_mul_div_left _ _ (by omega : 0 < m),
        Nat.div_eq_of_lt (hd 0 (by omega)), Nat.zero_add]
      exact ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega)) i (by omega)

/-- 数字全 <m 时 dd_num m d N < m^N。 -/
lemma dd_num_lt_pow (hm : 2 ≤ m) :
    ∀ (N : ℕ) (d : ℕ → ℕ), (∀ j < N, d j < m) → dd_num m d N < m ^ N := by
  intro N
  induction N with
  | zero => intro d _; simp [dd_num]
  | succ N ih =>
    intro d hd
    rw [dd_num_succ, pow_succ]
    have h1 := ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (by omega))
    have h2 := hd 0 (by omega)
    have h4 : m * dd_num m (fun j => d (j + 1)) N ≤ m * (m ^ N - 1) :=
      Nat.mul_le_mul_left m (Nat.le_sub_one_of_lt h1)
    have h5 : 1 ≤ m ^ N := Nat.one_le_pow N m (by omega)
    have h6 : m * (m ^ N - 1) = m ^ N * m - m := by
      rw [Nat.mul_sub, mul_comm m (m ^ N), mul_one]
    have h7 : m ≤ m ^ N * m := by
      calc m = 1 * m := (one_mul m).symm
      _ ≤ m ^ N * m := Nat.mul_le_mul_right m h5
    omega

/-- k 加 q 的进位序列：c₀=0，c_{j+1}=1 当且仅当第 j 位和 ≥ m。 -/
def dd_carrySeq (m k q : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if m ≤ digit m k j + digit m q j + dd_carrySeq m k q j then 1 else 0

lemma dd_carrySeq_succ (k q j : ℕ) :
    dd_carrySeq m k q (j + 1)
      = if m ≤ digit m k j + digit m q j + dd_carrySeq m k q j then 1 else 0 := rfl

lemma dd_carrySeq_le_one (k q j : ℕ) : dd_carrySeq m k q j ≤ 1 := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ j => rw [dd_carrySeq_succ]; split <;> omega

/-- 商的进位关系：(k+q)/m^j = k/m^j + q/m^j + c_j。 -/
lemma dd_div_add (hm : 2 ≤ m) (k q j : ℕ) :
    (k + q) / m ^ j = k / m ^ j + q / m ^ j + dd_carrySeq m k q j := by
  induction j with
  | zero => simp [dd_carrySeq]
  | succ j ih =>
    have hstep : ∀ a : ℕ, a / m ^ (j + 1) = (a / m ^ j) / m := by
      intro a
      rw [pow_succ, Nat.div_div_eq_div_mul]
    rw [hstep, hstep, hstep, ih]
    have hk : k / m ^ j = digit m k j + m * (k / m ^ (j + 1)) := by
      have h := Nat.mod_add_div (k / m ^ j) m
      rw [← hstep k] at h
      unfold digit
      exact h.symm
    have hq : q / m ^ j = digit m q j + m * (q / m ^ (j + 1)) := by
      have h := Nat.mod_add_div (q / m ^ j) m
      rw [← hstep q] at h
      unfold digit
      exact h.symm
    rw [hk, hq, dd_carrySeq_succ]
    have hs : digit m k j + digit m q j + dd_carrySeq m k q j < 2 * m := by
      have h1 := digit_lt hm k j
      have h2 := digit_lt hm q j
      have h3 := dd_carrySeq_le_one (m := m) k q j
      omega
    have hdiv : (digit m k j + m * (k / m ^ (j + 1))
        + (digit m q j + m * (q / m ^ (j + 1))) + dd_carrySeq m k q j) / m
        = (digit m k j + digit m q j + dd_carrySeq m k q j) / m
          + (k / m ^ (j + 1) + q / m ^ (j + 1)) := by
      rw [show digit m k j + m * (k / m ^ (j + 1))
            + (digit m q j + m * (q / m ^ (j + 1))) + dd_carrySeq m k q j
          = (digit m k j + digit m q j + dd_carrySeq m k q j)
            + m * (k / m ^ (j + 1) + q / m ^ (j + 1)) by ring,
        Nat.add_mul_div_left _ _ (by omega : 0 < m)]
    rw [hdiv]
    have hdivs : (digit m k j + digit m q j + dd_carrySeq m k q j) / m
        = if m ≤ digit m k j + digit m q j + dd_carrySeq m k q j then 1 else 0 := by
      split_ifs with h
      · exact Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)
      · exact Nat.div_eq_of_lt (by omega)
    rw [hdivs, ← hk, ← hq, ← hstep k, ← hstep q]
    exact Nat.add_comm _ _

/-- 位值同余：digit(k+q) ≡ digit k + digit q + c_j (mod m)。 -/
lemma dd_digit_add_cast (hm : 2 ≤ m) (k q j : ℕ) :
    (digit m (k + q) j : ZMod m)
      = (digit m k j : ZMod m) + (digit m q j : ZMod m)
        + (dd_carrySeq m k q j : ZMod m) := by
  unfold digit
  rw [dd_div_add hm k q j]
  simp only [ZMod.natCast_mod, Nat.cast_add]

/-- 进位恒等式 (3)：N 覆盖 k、q 的位且其后进位为零时
B(k+q) − B(k) = B(q) + Σ_{j<N} F_j c_j。 -/
lemma dd_diff_eq (hm : 2 ≤ m) {k q N : ℕ} (hN : k + q + 2 ≤ N)
    (hc : ∀ j ≥ N, dd_carrySeq m k q j = 0) :
    B m (k + q) - B m k
      = B m q + ∑ j ∈ Finset.range N,
          (dd_carrySeq m k q j : ZMod m) * (Nat.fib j : ZMod m) := by
  have hsum : B m (k + q) = B m k + B m q
      + ∑ j ∈ Finset.range N,
          (dd_carrySeq m k q j : ZMod m) * (Nat.fib j : ZMod m) := by
    unfold B
    rw [Bgen_eq_sum hm 0 (k + q) N hN, Bgen_eq_sum hm 0 k N (by omega),
      Bgen_eq_sum hm 0 q N (by omega), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [dd_digit_add_cast hm k q j]
    simp only [add_zero]
    ring
  rw [hsum]
  ring


/-- Fibonacci 段和：Σ_{i<n} F_{a+i} = F_{a+n+1} − F_{a+1}（ZMod m）。 -/
lemma dd_sum_fib_range (a n : ℕ) :
    (∑ i ∈ Finset.range n, (Nat.fib (a + i) : ZMod m))
      = (Nat.fib (a + n + 1) : ZMod m) - (Nat.fib (a + 1) : ZMod m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := congrArg (fun t : ℕ => (t : ZMod m)) (Nat.fib_add_two (n := a + n))
    push_cast at h
    rw [show a + (n + 1) + 1 = a + n + 2 by omega]
    linear_combination -h

/-- 周期整倍平移：F_{a+nπ} = F_a。 -/
lemma dd_fib_add_mul_period (hm : 2 ≤ m) (a n : ℕ) :
    (Nat.fib (a + n * dd_period m) : ZMod m) = (Nat.fib a : ZMod m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a + (n + 1) * dd_period m = (a + n * dd_period m) + dd_period m by ring,
      dd_fib_add_period hm, ih]

/-- 任一 F_t 的值在任意大指标处重现。 -/
lemma dd_exists_fib_ge (hm : 2 ≤ m) (t E : ℕ) :
    ∃ s ≥ E, (Nat.fib s : ZMod m) = (Nat.fib t : ZMod m) := by
  refine ⟨t + (E + 1) * dd_period m, ?_, dd_fib_add_mul_period hm t (E + 1)⟩
  have hπ := dd_period_pos hm
  have h1 : E + 1 ≤ (E + 1) * dd_period m := Nat.le_mul_of_pos_right _ hπ
  omega

/-- 进位最终为零：j ≥ k+q+3 时 c_j=0。 -/
lemma dd_carrySeq_eventually (hm : 2 ≤ m) (k q : ℕ) :
    ∀ j ≥ k + q + 3, dd_carrySeq m k q j = 0 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    show dd_carrySeq m k q (k + q + 2 + 1) = 0
    rw [dd_carrySeq_succ, digit_eq_zero hm (k := k) (by omega),
      digit_eq_zero hm (k := q) (by omega)]
    have h := dd_carrySeq_le_one (m := m) k q (k + q + 2)
    rw [if_neg (by omega)]
  | succ j hj ih =>
    rw [dd_carrySeq_succ, digit_eq_zero hm (k := k) (by omega),
      digit_eq_zero hm (k := q) (by omega), ih, if_neg (by omega)]

/-- 高于最高位处进位为零则永远为零。 -/
lemma dd_carrySeq_zero_above (hm : 2 ≤ m) {k q j : ℕ} (hj : Nat.log m q < j)
    (hc : dd_carrySeq m k q j = 0) : ∀ i, dd_carrySeq m k q (j + i) = 0 := by
  intro i
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [show j + (i + 1) = (j + i) + 1 by omega, dd_carrySeq_succ,
      dd_digit_eq_zero_of_log_lt hm (by omega : Nat.log m q < j + i), ih]
    have h := digit_lt hm k (j + i)
    rw [if_neg (by omega)]

/-- 构造 k 用的数字串：内部按目标进位选，e 位强制进位，
e<j<h 取 m−1 传播，h 位取 0 终止。 -/
def dd_constrDigit (m q : ℕ) (c : ℕ → ℕ) (h j : ℕ) : ℕ :=
  if j < Nat.log m q then (if c (j + 1) = 1 then m - (digit m q j + c j) else 0)
  else if j = Nat.log m q then m - (digit m q j + c j)
  else if j < h then m - 1 else 0

/-- 构造 k 的目标进位串：内部 c，e+1..h 为 1，其后 0。 -/
def dd_constrCarry (c : ℕ → ℕ) (e h j : ℕ) : ℕ :=
  if j ≤ e then c j else if j ≤ h then 1 else 0

/-- **公式 (1)**：Δ_m(q) = B(q) − F_{e+2} + L_m(q) + R_m（m≥2，q>0）。 -/
theorem dd_delta_formula (hm : 2 ≤ m) {q : ℕ} (hq : 0 < q) :
    Δ m q = {x : ZMod m | ∃ l ∈ dd_L m q, ∃ r ∈ R m,
      x = B m q - (Nat.fib (Nat.log m q + 2) : ZMod m) + l + r} := by
  set e := Nat.log m q with he
  have heq : Nat.log m q = e := rfl
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    set c := dd_carrySeq m k q with hc_def
    set N := k + q + e + 5 with hN_def
    have hN_eq : N = k + q + e + 5 := rfl
    have hdiff := dd_diff_eq hm (k := k) (q := q) (N := N) (by omega)
      (fun j hj => dd_carrySeq_eventually hm k q j (by omega))
    have hsplit : (∑ j ∈ Finset.range N, (c j : ZMod m) * (Nat.fib j : ZMod m))
        = (∑ j ∈ Finset.range (e + 1), (c j : ZMod m) * (Nat.fib j : ZMod m))
          + ∑ i ∈ Finset.range (N - (e + 1)),
              (c (e + 1 + i) : ZMod m) * (Nat.fib (e + 1 + i) : ZMod m) := by
      conv_lhs => rw [show N = (e + 1) + (N - (e + 1)) by omega]
      rw [Finset.sum_range_add]
    have hc_mem : c ∈ dd_carry m q := by
      rw [hc_def]
      refine ⟨rfl, fun j => dd_carrySeq_le_one k q j, fun j hj => ⟨?_, ?_⟩⟩
      · intro hu
        show dd_carrySeq m k q (j + 1) = 0
        rw [dd_carrySeq_succ, if_neg]
        have h := digit_lt hm k j
        omega
      · intro hu
        show dd_carrySeq m k q (j + 1) = 1
        rw [dd_carrySeq_succ, if_pos (by omega)]
    have hupper : ∃ r ∈ R m,
        (∑ i ∈ Finset.range (N - (e + 1)),
            (c (e + 1 + i) : ZMod m) * (Nat.fib (e + 1 + i) : ZMod m))
          = r - (Nat.fib (e + 2) : ZMod m) := by
      rcases Nat.eq_zero_or_pos (c (e + 1)) with hc1 | hc1
      · refine ⟨(Nat.fib (e + 2) : ZMod m), ⟨e + 2, rfl⟩, ?_⟩
        have hz : ∀ i, c (e + 1 + i) = 0 := fun i =>
          dd_carrySeq_zero_above hm (k := k) (q := q) (j := e + 1) (by rw [heq]; omega) hc1 i
        simp [hz]
      · have hc1' : c (e + 1) = 1 := by
          have h : c (e + 1) ≤ 1 := dd_carrySeq_le_one (m := m) k q (e + 1)
          omega
        obtain ⟨h, hhge, hch, hmin⟩ : ∃ h, e + 1 ≤ h ∧ c (h + 1) = 0 ∧
            ∀ j < h, e + 1 ≤ j → c (j + 1) ≠ 0 := by
          have hex : ∃ h, e + 1 ≤ h ∧ c (h + 1) = 0 :=
            ⟨N, by rw [hN_eq]; omega, dd_carrySeq_eventually hm k q (N + 1) (by rw [hN_eq]; omega)⟩
          refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
          intro j hj hjge hcj
          exact Nat.find_min hex hj ⟨hjge, hcj⟩
        have hhN : h + 1 ≤ N := by
          by_contra hcon
          push_neg at hcon
          exact hmin (N - 1) (by rw [hN_eq] at hcon ⊢; omega) (by rw [hN_eq]; omega)
            (by rw [show N - 1 + 1 = N by rw [hN_eq]; omega]
                exact dd_carrySeq_eventually hm k q N (by rw [hN_eq]; omega))
        have hcrun : ∀ j, e + 1 ≤ j → j ≤ h → c j = 1 := by
          intro j hj1 hj2
          by_contra hne
          have hcj : c j = 0 := by
            have h : c j ≤ 1 := dd_carrySeq_le_one (m := m) k q j
            omega
          rcases Nat.eq_or_lt_of_le hj1 with rfl | hlt
          · rw [hc1'] at hcj; exact one_ne_zero hcj
          · exact hmin (j - 1) (by omega) (by omega) (by rwa [show j - 1 + 1 = j by omega])
        refine ⟨(Nat.fib (h + 2) : ZMod m), ⟨h + 2, rfl⟩, ?_⟩
        have htrunc : (∑ i ∈ Finset.range (h - e),
              (c (e + 1 + i) : ZMod m) * (Nat.fib (e + 1 + i) : ZMod m))
            = ∑ i ∈ Finset.range (N - (e + 1)),
              (c (e + 1 + i) : ZMod m) * (Nat.fib (e + 1 + i) : ZMod m) := by
          apply Finset.sum_subset (Finset.range_mono (by
            have h2 : N - (e + 1) = k + q + 4 := by
              rw [hN_eq, show k + q + e + 5 = (k + q + 4) + (e + 1) by ring,
                Nat.add_sub_cancel]
            rw [h2, Nat.sub_le_iff_le_add]
            have hhN' : h ≤ k + q + 4 + e := by
              rw [hN_eq] at hhN
              omega
            exact hhN'))
          intro i hi hi2
          rw [Finset.mem_range] at hi hi2
          have hci : c (e + 1 + i) = 0 := by
            have h1 : e + 1 + i = (h + 1) + (i - (h - e)) := by omega
            rw [h1]
            exact dd_carrySeq_zero_above hm (k := k) (q := q) (j := h + 1)
              (by rw [heq]; omega) hch _
          rw [hci]
          simp
        rw [← htrunc]
        have hterm : ∀ i ∈ Finset.range (h - e),
            (c (e + 1 + i) : ZMod m) * (Nat.fib (e + 1 + i) : ZMod m)
              = (Nat.fib (e + 1 + i) : ZMod m) := by
          intro i hi
          rw [Finset.mem_range] at hi
          rw [hcrun (e + 1 + i) (by omega) (by omega)]
          simp
        rw [Finset.sum_congr rfl hterm, dd_sum_fib_range,
          show e + 1 + (h - e) + 1 = h + 2 by omega,
          show e + 1 + 1 = e + 2 by omega]
    obtain ⟨r, hr, hr_eq⟩ := hupper
    refine ⟨∑ j ∈ Finset.range (e + 1), (c j : ZMod m) * (Nat.fib j : ZMod m),
      ⟨c, hc_mem, by rw [heq]⟩, r, hr, ?_⟩
    show B m (k + q) - B m k = _
    rw [hdiff, hsplit, hr_eq]
    ring
  · rintro ⟨l, hl, r, hr, hx⟩
    obtain ⟨c, hc, hl⟩ := hl
    obtain ⟨t, ht⟩ := hr
    obtain ⟨hc0, hcle, hccon⟩ := hc
    rw [hx, hl, ← ht]
    rw [heq] at hccon ⊢
    obtain ⟨s, hsge, hsfib⟩ := dd_exists_fib_ge hm t (e + 3)
    set h := s - 2 with hh_def
    have hhge : e + 1 ≤ h := by omega
    have hs_eq : s = h + 2 := by omega
    set d := dd_constrDigit m q c h with hd_def
    set c' := dd_constrCarry c e h with hc'_def
    have hd_lt : ∀ j < h + 1, d j < m := by
      intro j hj
      rw [hd_def]
      unfold dd_constrDigit
      rw [heq]
      by_cases hj1 : j < e
      · rw [if_pos hj1]
        by_cases hj2 : c (j + 1) = 1
        · rw [if_pos hj2]
          have hu : 0 < digit m q j + c j := by
            by_contra hcon
            push_neg at hcon
            have h0 : digit m q j + c j = 0 := by omega
            rw [(hccon j hj1).1 h0] at hj2
            exact absurd hj2 (by decide)
          omega
        · rw [if_neg hj2]; omega
      · rw [if_neg hj1]
        by_cases hj2 : j = e
        · subst hj2
          rw [if_pos rfl]
          have hpos := dd_digit_log_pos hm hq
          rw [heq] at hpos
          omega
        · rw [if_neg hj2]
          by_cases hj3 : j < h
          · rw [if_pos hj3]; omega
          · rw [if_neg hj3]; omega
    set k := dd_num m d (h + 1) with hk_def
    have hdigit_k : ∀ j, digit m k j = d j := by
      intro j
      by_cases hj : j < h + 1
      · exact dd_digit_num hm (h + 1) d hd_lt j hj
      · have hdj : d j = 0 := by
          rw [hd_def]
          unfold dd_constrDigit
          rw [heq]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [hdj]
        unfold digit
        rw [Nat.div_eq_of_lt (lt_of_lt_of_le (dd_num_lt_pow hm (h + 1) d hd_lt)
          (Nat.pow_le_pow_right (by omega) (by omega))), Nat.zero_mod]
    have hcarry : ∀ j, dd_carrySeq m k q j = c' j := by
      intro j
      induction j with
      | zero =>
        show (0 : ℕ) = c' 0
        rw [hc'_def]
        unfold dd_constrCarry
        rw [if_pos (Nat.zero_le e), hc0]
      | succ j ih =>
        rw [dd_carrySeq_succ, ih, hdigit_k j, hd_def, hc'_def]
        unfold dd_constrDigit dd_constrCarry
        rw [heq]
        by_cases hj1 : j < e
        · rw [if_pos hj1, if_pos (by omega : j ≤ e), if_pos (by omega : j + 1 ≤ e)]
          by_cases hj2 : c (j + 1) = 1
          · rw [if_pos hj2, if_pos (by
              have hu : 0 < digit m q j + c j := by
                by_contra hcon
                push_neg at hcon
                rw [(hccon j hj1).1 (by omega)] at hj2
                exact absurd hj2 (by decide)
              have h1 := digit_lt hm q j
              have h2 := hcle j
              omega), hj2]
          · have hj2' : c (j + 1) = 0 := by
              have h := hcle (j + 1); omega
            rw [if_neg hj2, if_neg (by
              have hu : digit m q j + c j < m := by
                by_contra hcon
                push_neg at hcon
                have h1 := digit_lt hm q j
                have h2 := hcle j
                rw [(hccon j hj1).2 (by omega)] at hj2'
                exact absurd hj2' (by decide)
              omega), hj2']
        · rw [if_neg hj1]
          by_cases hj2 : j = e
          · subst hj2
            rw [if_pos rfl, if_pos le_rfl, if_neg (by omega : ¬e + 1 ≤ e),
              if_pos (by omega : e + 1 ≤ h), if_pos (by
              have hpos := dd_digit_log_pos hm hq
              rw [heq] at hpos
              have h1 := digit_lt hm q e
              have h2 := hcle e
              omega)]
          · rw [if_neg hj2, if_neg (by omega : ¬j ≤ e)]
            by_cases hj3 : j < h
            · rw [if_pos hj3, if_pos (by omega : j ≤ h),
                if_neg (by omega : ¬j + 1 ≤ e), if_pos (by omega : j + 1 ≤ h),
                dd_digit_eq_zero_of_log_lt hm (by omega : e < j), if_pos (by omega)]
            · rw [if_neg hj3, dd_digit_eq_zero_of_log_lt hm (by omega : e < j)]
              by_cases hj4 : j = h
              · subst hj4
                rw [if_pos le_rfl, if_neg (by omega : ¬h + 1 ≤ e),
                  if_neg (by omega : ¬h + 1 ≤ h), if_neg (by omega)]
              · rw [if_neg (by omega : ¬j ≤ h), if_neg (by omega : ¬j + 1 ≤ e),
                  if_neg (by omega : ¬j + 1 ≤ h), if_neg (by omega)]
    have hdiff := dd_diff_eq hm (k := k) (q := q) (N := k + q + h + 5) (by omega)
      (fun j hj => dd_carrySeq_eventually hm k q j (by omega))
    have hsum : (∑ j ∈ Finset.range (k + q + h + 5),
          (dd_carrySeq m k q j : ZMod m) * (Nat.fib j : ZMod m))
        = (∑ j ∈ Finset.range (e + 1), (c j : ZMod m) * (Nat.fib j : ZMod m))
          + ((Nat.fib (h + 2) : ZMod m) - (Nat.fib (e + 2) : ZMod m)) := by
      have hsplit : (∑ j ∈ Finset.range (k + q + h + 5),
            (dd_carrySeq m k q j : ZMod m) * (Nat.fib j : ZMod m))
          = (∑ j ∈ Finset.range (e + 1),
              (dd_carrySeq m k q j : ZMod m) * (Nat.fib j : ZMod m))
            + ∑ i ∈ Finset.range (k + q + h + 5 - (e + 1)),
                (dd_carrySeq m k q (e + 1 + i) : ZMod m)
                  * (Nat.fib (e + 1 + i) : ZMod m) := by
        conv_lhs => rw [show k + q + h + 5 = (e + 1) + (k + q + h + 5 - (e + 1)) by omega]
        rw [Finset.sum_range_add]
      rw [hsplit]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        rw [hcarry j, hc'_def]
        unfold dd_constrCarry
        rw [if_pos (by omega : j ≤ e)]
      · have htrunc : (∑ i ∈ Finset.range (h - e),
              (dd_carrySeq m k q (e + 1 + i) : ZMod m) * (Nat.fib (e + 1 + i) : ZMod m))
            = ∑ i ∈ Finset.range (k + q + h + 5 - (e + 1)),
              (dd_carrySeq m k q (e + 1 + i) : ZMod m)
                * (Nat.fib (e + 1 + i) : ZMod m) := by
          apply Finset.sum_subset (Finset.range_mono (by omega))
          intro i hi hi2
          rw [Finset.mem_range] at hi hi2
          have hci : dd_carrySeq m k q (e + 1 + i) = 0 := by
            rw [hcarry, hc'_def]
            unfold dd_constrCarry
            rw [if_neg (by omega), if_neg (by omega)]
          rw [hci]
          simp
        rw [← htrunc]
        have hterm : ∀ i ∈ Finset.range (h - e),
            (dd_carrySeq m k q (e + 1 + i) : ZMod m) * (Nat.fib (e + 1 + i) : ZMod m)
              = (Nat.fib (e + 1 + i) : ZMod m) := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hci : dd_carrySeq m k q (e + 1 + i) = 1 := by
            rw [hcarry, hc'_def]
            unfold dd_constrCarry
            rw [if_neg (by omega), if_pos (by omega)]
          rw [hci]
          simp
        rw [Finset.sum_congr rfl hterm, dd_sum_fib_range,
          show e + 1 + (h - e) + 1 = h + 2 by omega,
          show e + 1 + 1 = e + 2 by omega]
    refine ⟨k, ?_⟩
    show B m (k + q) - B m k = _
    rw [hdiff, hsum, ← hs_eq, hsfib]
    ring

/-- L_m(q) 非空（零进位串）。 -/
lemma dd_L_nonempty (hm : 2 ≤ m) (q : ℕ) : (0 : ZMod m) ∈ dd_L m q := by
  refine ⟨fun _ => 0, ⟨rfl, fun _ => Nat.zero_le _, fun j _ => ⟨fun _ => rfl, ?_⟩⟩, ?_⟩
  · intro hu
    dsimp only at hu
    have h := digit_lt hm q j
    omega
  · simp

/-- **等价 1⇔2⇔3**（原文 §1，不含 Burr 的分类 4）。 -/
theorem dd_equiv_123 (hm : 2 ≤ m) :
    ((∀ q, 1 ≤ q → Δ m q = Set.univ) ↔ Δ m 1 = Set.univ)
      ∧ (Δ m 1 = Set.univ ↔ R m = Set.univ) := by
  refine ⟨⟨fun hall => hall 1 le_rfl, fun h1 q hq => ?_⟩, delta_one_eq_univ_iff hm⟩
  have hR : R m = Set.univ := (delta_one_eq_univ_iff hm).mp h1
  rw [dd_delta_formula hm hq]
  apply Set.eq_univ_of_forall
  intro x
  refine ⟨0, dd_L_nonempty hm q,
    x - (B m q - (Nat.fib (Nat.log m q + 2) : ZMod m)), ?_, by ring⟩
  rw [hR]
  exact Set.mem_univ _


/-- B 的有限和表示：k<m^N 时只sum前 N 位。 -/
lemma dd_B_eq_sum (hm : 2 ≤ m) {k N : ℕ} (hk : k < m ^ N) :
    B m k = ∑ j ∈ Finset.range N, (digit m k j : ZMod m) * (Nat.fib j : ZMod m) := by
  unfold B
  rw [Bgen_eq_sum hm 0 k (max N (k + 2)) (le_max_right _ _)]
  simp only [add_zero]
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_left _ _))
  intro j hj hj2
  rw [Finset.mem_range] at hj hj2
  have hd : digit m k j = 0 := by
    unfold digit
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hk
      (Nat.pow_le_pow_right (by omega) (by omega))), Nat.zero_mod]
  rw [hd]
  simp

/-- 单数字的各位。 -/
lemma dd_digit_single (hm : 2 ≤ m) {c e : ℕ} (hcm : c < m) (j : ℕ) :
    digit m (c * m ^ e) j = if j = e then c else 0 := by
  by_cases hj : j = e
  · subst hj
    rw [if_pos rfl]
    unfold digit
    rw [mul_comm c (m ^ j), Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < m) j),
      Nat.mod_eq_of_lt hcm]
  · rw [if_neg hj]
    rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
    · unfold digit
      have h1 : c * m ^ e / m ^ j = c * m ^ (e - j) := by
        conv_lhs => rw [show e = j + (e - j) by omega, pow_add]
        rw [show c * (m ^ j * m ^ (e - j)) = (c * m ^ (e - j)) * m ^ j by ring,
          Nat.mul_div_cancel _ (pow_pos (by omega : 0 < m) j)]
      rw [h1, show e - j = (e - j - 1) + 1 by omega, pow_succ,
        show c * (m ^ (e - j - 1) * m) = (c * m ^ (e - j - 1)) * m by ring,
        Nat.dvd_iff_mod_eq_zero.mp ⟨c * m ^ (e - j - 1), by ring⟩]
    · unfold digit
      have h1 : c * m ^ e < m ^ j := by
        calc c * m ^ e < m * m ^ e :=
              (Nat.mul_lt_mul_right (pow_pos (by omega : 0 < m) e)).mpr hcm
        _ = m ^ (e + 1) := by rw [pow_succ']
        _ ≤ m ^ j := Nat.pow_le_pow_right (by omega) hgt
      rw [Nat.div_eq_of_lt h1, Nat.zero_mod]

/-- **单数字公式 (5)**：Δ_m(c·m^e) = cF_e − F_{e+2} + R_m（1≤c<m）。 -/
theorem dd_single_digit (hm : 2 ≤ m) {c e : ℕ} (hc1 : 1 ≤ c) (hcm : c < m) :
    Δ m (c * m ^ e) = {x : ZMod m | ∃ r ∈ R m,
      x = (c : ZMod m) * (Nat.fib e : ZMod m) - (Nat.fib (e + 2) : ZMod m) + r} := by
  have hq : 0 < c * m ^ e := Nat.mul_pos (by omega) (pow_pos (by omega) e)
  have hlt : c * m ^ e < m ^ (e + 1) := by
    calc c * m ^ e < m * m ^ e := (Nat.mul_lt_mul_right (pow_pos (by omega : 0 < m) e)).mpr hcm
    _ = m ^ (e + 1) := by rw [pow_succ']
  have hlog : Nat.log m (c * m ^ e) = e :=
    dd_log_eq hm (Nat.le_mul_of_pos_left _ (by omega)) hlt
  have hL : dd_L m (c * m ^ e) = {0} := by
    ext l
    constructor
    · rintro ⟨cf, hcf, rfl⟩
      obtain ⟨hc0, -, hccon⟩ := hcf
      have hcf0 : ∀ j ≤ e, cf j = 0 := by
        intro j
        induction j with
        | zero => intro _; exact hc0
        | succ j ih =>
          intro hj
          have hjlt : j < e := by omega
          have h1 := ih (by omega)
          apply (hccon j (by rwa [hlog])).1
          rw [dd_digit_single hm hcm j, if_neg (by omega), h1]
      rw [hlog, Set.mem_singleton_iff]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Finset.mem_range] at hj
      rw [hcf0 j (by omega)]
      simp
    · intro hl
      rw [Set.mem_singleton_iff] at hl
      rw [hl]
      exact dd_L_nonempty hm _
  have hB : B m (c * m ^ e) = (c : ZMod m) * (Nat.fib e : ZMod m) := by
    rw [dd_B_eq_sum hm hlt]
    rw [Finset.sum_eq_single e]
    · rw [dd_digit_single hm hcm e, if_pos rfl]
    · intro j _ hje
      rw [dd_digit_single hm hcm j, if_neg hje]
      simp
    · intro hcon
      rw [Finset.mem_range] at hcon
      omega
  rw [dd_delta_formula hm hq, hlog, hL, hB]
  ext x
  constructor
  · rintro ⟨l, hl, r, hr, rfl⟩
    rw [Set.mem_singleton_iff] at hl
    subst hl
    exact ⟨r, hr, by ring⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨0, rfl, r, hr, by ring⟩

/-- 周期 t 给出 R_m 的有限像表示（有限核查用）。 -/
lemma dd_R_eq_image (hm : 2 ≤ m) {t : ℕ} (ht : 0 < t) (hper : dd_isPeriod m t) :
    R m = ↑((Finset.range t).image fun j => (Nat.fib j : ZMod m)) := by
  have hshift : ∀ a, (Nat.fib (a + t) : ZMod m) = (Nat.fib a : ZMod m) := by
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simpa using hper.1
    · rw [dd_fib_shift m ha t, hper.1, hper.2]
      simp
  have hmul : ∀ a n, (Nat.fib (a + n * t) : ZMod m) = (Nat.fib a : ZMod m) := by
    intro a n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show a + (n + 1) * t = (a + n * t) + t by ring, hshift, ih]
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    rw [Finset.coe_image, Finset.coe_range]
    refine ⟨j % t, Nat.mod_lt j ht, ?_⟩
    have hj : j = j % t + (j / t) * t := by
      rw [mul_comm]
      exact (Nat.mod_add_div j t).symm
    show (Nat.fib (j % t) : ZMod m) = (Nat.fib j : ZMod m)
    have h2 := hmul (j % t) (j / t)
    rw [show j % t + (j / t) * t = j by rw [mul_comm]; exact Nat.mod_add_div j t] at h2
    exact h2.symm
  · intro hx
    rw [Finset.coe_image, Finset.coe_range] at hx
    obtain ⟨j, -, rfl⟩ := hx
    exact ⟨j, rfl⟩

/-- 全 1 数字偏移 q_e = Σ_{j≤e} m^j。 -/
def dd_ones (m e : ℕ) : ℕ := dd_num m (fun _ => 1) (e + 1)

lemma dd_ones_log (hm : 2 ≤ m) (e : ℕ) : Nat.log m (dd_ones m e) = e := by
  apply dd_log_eq hm
  · have h := Finset.single_le_sum (f := fun j => 1 * m ^ j)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))
    simpa [dd_ones, dd_num] using h
  · exact dd_num_lt_pow hm (e + 1) _ (fun j _ => by omega)

lemma dd_ones_strictMono (hm : 2 ≤ m) : StrictMono (dd_ones m) := by
  apply strictMono_nat_of_lt_succ
  intro e
  have h1 : dd_ones m e < m ^ (e + 1) :=
    dd_num_lt_pow hm (e + 1) _ (fun j _ => by omega)
  have h2 := Finset.single_le_sum (f := fun j => 1 * m ^ j)
    (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self (e + 1)))
  have h3 : m ^ (e + 1) ≤ dd_ones m (e + 1) := by simpa [dd_ones, dd_num] using h2
  omega

/-- m≥3、e 足够大时全 1 偏移满覆盖：L_m(q_e)=univ。 -/
lemma dd_ones_full (hm : 3 ≤ m) {e : ℕ} (he : 1 + (m - 2) * dd_period m ≤ e) :
    Δ m (dd_ones m e) = Set.univ := by
  have hm2 : 2 ≤ m := by omega
  have hπ := dd_period_pos hm2
  have hL : dd_L m (dd_ones m e) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    haveI : NeZero m := ⟨by omega⟩
    obtain ⟨t, rfl⟩ := ZMod.natCast_zmod_surjective x
    set t' := t % m with ht'_def
    have ht' : t' < m := Nat.mod_lt t (by omega)
    have hcast : ((t' : ℕ) : ZMod m) = (t : ZMod m) := ZMod.natCast_mod t m
    set S := (Finset.range t').image (fun i => 1 + i * dd_period m) with hS_def
    refine ⟨fun j => if j ∈ S then 1 else 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp [hS_def]
    · intro j
      dsimp only
      split <;> omega
    · intro j hj
      rw [dd_ones_log hm2] at hj
      have hdigit : digit m (dd_ones m e) j = 1 :=
        dd_digit_num hm2 (e + 1) _ (fun j _ => by omega) j (by omega)
      have hc1 : (if j ∈ S then 1 else 0) ≤ 1 := by split <;> omega
      constructor <;> intro hu <;> dsimp only at hu ⊢ <;> omega
    · rw [dd_ones_log hm2]
      have hterm : ∀ j ∈ Finset.range (e + 1),
          ((if j ∈ S then 1 else 0 : ℕ) : ZMod m) * (Nat.fib j : ZMod m)
            = if j ∈ S then (Nat.fib j : ZMod m) else 0 := by
        intro j _
        by_cases hj : j ∈ S <;> simp [hj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem]
      have hSsub : S ⊆ Finset.range (e + 1) := by
        intro j hj
        rw [hS_def, Finset.mem_image] at hj
        obtain ⟨i, hi, rfl⟩ := hj
        rw [Finset.mem_range] at hi ⊢
        have hi2 : i ≤ m - 2 := by omega
        have h3 : i * dd_period m ≤ (m - 2) * dd_period m :=
          Nat.mul_le_mul_right _ hi2
        omega
      rw [Finset.inter_eq_right.mpr hSsub, hS_def,
        Finset.sum_image (by
          intro a _ b _ hab
          dsimp only at hab
          have h1 : a * dd_period m = b * dd_period m := by omega
          exact Nat.mul_right_cancel hπ h1)]
      have hfib : ∀ i ∈ Finset.range t',
          (Nat.fib (1 + i * dd_period m) : ZMod m) = 1 := by
        intro i _
        rw [dd_fib_add_mul_period hm2 1 i]
        simp
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, hcast]
  have hq : 0 < dd_ones m e := by
    have h := Finset.single_le_sum (f := fun j => 1 * m ^ j)
      (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self e))
    simp only [one_mul] at h
    have h2 : 0 < m ^ e := pow_pos (by omega) e
    exact lt_of_lt_of_le h2 (by simpa [dd_ones, dd_num] using h)
  rw [dd_delta_formula hm2 hq]
  apply Set.eq_univ_of_forall
  intro x
  refine ⟨x - (B m (dd_ones m e)
      - (Nat.fib (Nat.log m (dd_ones m e) + 2) : ZMod m)), ?_, 0, ⟨0, by simp⟩, by ring⟩
  rw [hL]
  exact Set.mem_univ _

/-- **每模有无穷多满覆盖偏移**（m=2 直接 R₂=univ，m≥3 全 1 数字；不用 Burr）。 -/
theorem dd_infinite_full (hm : 2 ≤ m) : {q | Δ m q = Set.univ}.Infinite := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm3
  · have hR : R 2 = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      fin_cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    have hall : ∀ q, 1 ≤ q → Δ 2 q = Set.univ :=
      ((dd_equiv_123 (by norm_num)).1).mpr ((delta_one_eq_univ_iff (by norm_num)).mpr hR)
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective
      (f := fun n : ℕ => n + 1) (fun a b hab => by dsimp only at hab; omega))
    rintro _ ⟨n, rfl⟩
    exact hall (n + 1) (by omega)
  · set E := 1 + (m - 2) * dd_period m with hE_def
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective
      (f := fun n : ℕ => dd_ones m (E + n)) ?_)
    · rintro _ ⟨n, rfl⟩
      exact dd_ones_full (by omega) (by omega)
    · intro a b hab
      have h := (dd_ones_strictMono hm).injective hab
      omega

/-- R₈ = {0,1,2,3,5,7}。 -/
theorem dd_R8 : R 8 = {0, 1, 2, 3, 5, 7} := by
  have hfin : (Finset.range 12).image (fun j => (Nat.fib j : ZMod 8))
      = {0, 1, 2, 3, 5, 7} := by decide
  rw [dd_R_eq_image (by norm_num) (t := 12) (by norm_num) (⟨by decide, by decide⟩), hfin]
  simp [Finset.coe_insert, Finset.coe_singleton]

/-- R₁₁ = {0,1,2,3,5,8,10}。 -/
theorem dd_R11 : R 11 = {0, 1, 2, 3, 5, 8, 10} := by
  have hfin : (Finset.range 10).image (fun j => (Nat.fib j : ZMod 11))
      = {0, 1, 2, 3, 5, 8, 10} := by decide
  rw [dd_R_eq_image (by norm_num) (t := 10) (by norm_num) (⟨by decide, by decide⟩), hfin]
  simp [Finset.coe_insert, Finset.coe_singleton]

/-- R₁₂ = {0,1,2,3,4,5,7,8,9,10,11}（即 univ∖{6}）。 -/
theorem dd_R12 : R 12 = {0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11} := by
  have hfin : (Finset.range 24).image (fun j => (Nat.fib j : ZMod 12))
      = {0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11} := by decide
  rw [dd_R_eq_image (by norm_num) (t := 24) (by norm_num) (⟨by decide, by decide⟩), hfin]
  simp [Finset.coe_insert, Finset.coe_singleton]

/-- Δ₁₁(1) = {0,1,2,4,7,9,10}。 -/
theorem dd_delta11_one : Δ 11 1 = {0, 1, 2, 4, 7, 9, 10} := by
  rw [delta_one (by norm_num), dd_R11, B_one (by norm_num)]
  haveI : NeZero 11 := ⟨by norm_num⟩
  ext x
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  have ha : a % 11 < 11 := Nat.mod_lt a (by norm_num)
  rw [← ZMod.natCast_mod a 11]
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    or_and_right, exists_or, exists_eq_left, Set.mem_diff, Set.mem_univ, true_and]
  interval_cases h : a % 11 <;> decide

/-- Δ₁₂(1) = univ ∖ {5}。 -/
theorem dd_delta12_one : Δ 12 1 = Set.univ \ {5} := by
  rw [delta_one (by norm_num), dd_R12, B_one (by norm_num)]
  haveI : NeZero 12 := ⟨by norm_num⟩
  ext x
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  have ha : a % 12 < 12 := Nat.mod_lt a (by norm_num)
  rw [← ZMod.natCast_mod a 12]
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    or_and_right, exists_or, exists_eq_left, Set.mem_diff, Set.mem_univ, true_and]
  interval_cases h : a % 12 <;> decide

/-- Δ₁₂(2) = univ ∖ {5}（单数字公式）。 -/
theorem dd_delta12_two : Δ 12 2 = Set.univ \ {5} := by
  have h := dd_single_digit (m := 12) (c := 2) (e := 0) (by norm_num) (by norm_num)
    (by norm_num)
  simp only [pow_zero, mul_one] at h
  rw [h, dd_R12]
  haveI : NeZero 12 := ⟨by norm_num⟩
  ext x
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  have ha : a % 12 < 12 := Nat.mod_lt a (by norm_num)
  rw [← ZMod.natCast_mod a 12]
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    or_and_right, exists_or, exists_eq_left, Set.mem_diff, Set.mem_univ, true_and]
  interval_cases h : a % 12 <;> decide

/-- L₈(576) = {0,2}。 -/
lemma dd_L8_576 : dd_L 8 576 = {0, 2} := by
  have hlog : Nat.log 8 576 = 3 := by decide
  ext l
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc0, hcle, hccon⟩ := hc
    have hc1 : c 1 = 0 := (hccon 0 (by rw [hlog]; norm_num)).1 (by rw [hc0]; decide)
    have hc2 : c 2 = 0 := by
      have h := (hccon 1 (by rw [hlog]; norm_num)).1
      apply h
      rw [hc1]
      decide
    rw [hlog]
    have hsum : (∑ j ∈ Finset.range (3 + 1), (c j : ZMod 8) * (Nat.fib j : ZMod 8))
        = (c 3 : ZMod 8) * 2 := by
      norm_num [Finset.sum_range_succ, hc0, hc1, hc2, show Nat.fib 3 = 2 from rfl]
    rw [hsum]
    have h3 := hcle 3
    rcases (by omega : c 3 = 0 ∨ c 3 = 1) with h | h <;> simp [h]
  · intro hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact dd_L_nonempty (by norm_num) 576
    · refine ⟨fun j => if j = 3 then 1 else 0, ⟨by simp, fun j => by dsimp only; split <;> omega,
        ?_⟩, ?_⟩
      · intro j hj
        rw [hlog] at hj
        interval_cases j <;> dsimp only <;> constructor <;> intro hu <;> revert hu <;> decide
      · rw [hlog]
        decide

/-- Δ₈(576) = univ ∖ {4}。 -/
theorem dd_delta8_576 : Δ 8 576 = Set.univ \ {4} := by
  have hlog : Nat.log 8 576 = 3 := by decide
  have hB : B 8 576 = 3 := by
    rw [dd_B_eq_sum (by norm_num) (k := 576) (N := 4) (by norm_num)]
    decide
  rw [dd_delta_formula (by norm_num) (by norm_num), hlog, dd_L8_576, hB, dd_R8]
  haveI : NeZero 8 := ⟨by norm_num⟩
  ext x
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  have ha : a % 8 < 8 := Nat.mod_lt a (by norm_num)
  rw [← ZMod.natCast_mod a 8]
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    or_and_right, exists_or, exists_eq_left, Set.mem_diff, Set.mem_univ, true_and]
  interval_cases h : a % 8 <;> decide

/-- L₁₂(143) = {0,1}。 -/
lemma dd_L12_143 : dd_L 12 143 = {0, 1} := by
  have hlog : Nat.log 12 143 = 1 := by decide
  ext l
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hc0, hcle, -⟩ := hc
    rw [hlog]
    have hsum : (∑ j ∈ Finset.range (1 + 1), (c j : ZMod 12) * (Nat.fib j : ZMod 12))
        = (c 1 : ZMod 12) := by
      norm_num [Finset.sum_range_succ, hc0, show Nat.fib 1 = 1 from rfl]
    rw [hsum]
    have h1 := hcle 1
    rcases (by omega : c 1 = 0 ∨ c 1 = 1) with h | h <;> simp [h]
  · intro hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · exact dd_L_nonempty (by norm_num) 143
    · refine ⟨fun j => if j = 1 then 1 else 0, ⟨by simp, fun j => by dsimp only; split <;> omega,
        ?_⟩, ?_⟩
      · intro j hj
        rw [hlog] at hj
        interval_cases j
        dsimp only
        constructor <;> intro hu <;> revert hu <;> decide
      · rw [hlog]
        decide

/-- Δ₁₂(143) = univ（143=12²−1 满覆盖）。 -/
theorem dd_delta12_143 : Δ 12 143 = Set.univ := by
  have hlog : Nat.log 12 143 = 1 := by decide
  have hB : B 12 143 = 11 := by
    rw [dd_B_eq_sum (by norm_num) (k := 143) (N := 2) (by norm_num)]
    decide
  rw [dd_delta_formula (by norm_num) (by norm_num), hlog, dd_L12_143, hB, dd_R12]
  haveI : NeZero 12 := ⟨by norm_num⟩
  ext x
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective x
  have ha : a % 12 < 12 := Nat.mod_lt a (by norm_num)
  rw [← ZMod.natCast_mod a 12]
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    or_and_right, exists_or, exists_eq_left, Set.mem_diff, Set.mem_univ, true_and]
  interval_cases h : a % 12 <;> decide

end DingDefective
