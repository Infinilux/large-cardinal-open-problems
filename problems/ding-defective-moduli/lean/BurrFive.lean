/-
Burr 分类：乘 5 提升（Lemma 3 两种情形）、周期乘 5、小模核查与家族完整性
`6·5^k`、`14·5^k`、`20·5^k`、`3^j·5^k (j ≥ 1)`，及小模缺陷
`8, 12, 18, 21, 28, 49`。
-/
import DdCommon
import BurrThree

namespace DingDefective

/-! ## 快速迭代的 `F_j mod m`（线性时间，供 `decide` 有限核查） -/

/-- 数对 `(F_j mod m, F_{j+1} mod m)` 的线性迭代。 -/
def dd_fibpair (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1 % m)
  | n + 1 => let p := dd_fibpair m n; (p.2, (p.1 + p.2) % m)

/-- 快速版 `dd_fibmod`：与之相等，但 `decide` 时线性时间。 -/
def dd_fibmodFast (m j : ℕ) : ℕ := (dd_fibpair m j).1

lemma dd_fibpair_eq (m j : ℕ) :
    dd_fibpair m j = (Nat.fib j % m, Nat.fib (j + 1) % m) := by
  induction j with
  | zero => simp [dd_fibpair]
  | succ j ih =>
    rw [dd_fibpair, ih]
    simp [Nat.fib_add_two, Nat.add_mod]

lemma dd_fibmodFast_eq (m j : ℕ) : dd_fibmodFast m j = Nat.fib j % m := by
  rw [dd_fibmodFast, dd_fibpair_eq]

lemma dd_fibmodFast_eq_dd_fibmod (m j : ℕ) : dd_fibmodFast m j = dd_fibmod m j := by
  rw [dd_fibmodFast_eq, dd_fibmod_eq]

/-- 周期条件化为快速迭代的有限核查。 -/
lemma dd_isPeriod_iff_fibmodFast {m t : ℕ} :
    dd_isPeriod m t ↔ dd_fibmodFast m t = 0 ∧ dd_fibmodFast m (t + 1) = 1 % m := by
  rw [dd_fibmodFast_eq, dd_fibmodFast_eq]
  constructor
  · intro h
    constructor
    · have := (ZMod.natCast_eq_natCast_iff' (Nat.fib t) 0 m).mp (by simpa using h.1)
      simpa using this
    · have := (ZMod.natCast_eq_natCast_iff' (Nat.fib (t + 1)) 1 m).mp (by simpa using h.2)
      exact this
  · intro h
    constructor
    · have : (Nat.fib t : ZMod m) = ((0 : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa using h.1)
      simpa using this
    · have : (Nat.fib (t + 1) : ZMod m) = ((1 : ℕ) : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h.2
      simpa using this

/-- 由有限核查（是周期 + 更小正数都不是）得周期精确值。 -/
lemma dd_period_eq_of_check {m t : ℕ} (hm : 2 ≤ m) (ht : 0 < t)
    (hper : dd_fibmodFast m t = 0 ∧ dd_fibmodFast m (t + 1) = 1 % m)
    (hmin : ∀ s < t, 0 < s →
      ¬(dd_fibmodFast m s = 0 ∧ dd_fibmodFast m (s + 1) = 1 % m)) :
    dd_period m = t := by
  apply le_antisymm
  · exact dd_period_min hm ht (dd_isPeriod_iff_fibmodFast.mpr hper)
  · by_contra hlt
    exact hmin _ (Nat.lt_of_not_ge hlt) (dd_period_pos hm)
      (dd_isPeriod_iff_fibmodFast.mp (dd_period_isPeriod hm))

/-- 由有限核查（每个剩余都在前 `T` 项出现）得完整。 -/
lemma dd_complete_of_check {m T : ℕ} (hm : 0 < m)
    (h : ∀ a < m, ∃ j < T, dd_fibmodFast m j = a) : dd_complete m := by
  apply Set.eq_univ_of_forall
  intro y
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨Y, rfl⟩ := ZMod.natCast_zmod_surjective y
  obtain ⟨j, _, hj⟩ := h (Y % m) (Nat.mod_lt _ hm)
  refine ⟨j, ?_⟩
  show (Nat.fib j : ZMod m) = (Y : ZMod m)
  rw [ZMod.natCast_eq_natCast_iff', ← dd_fibmodFast_eq, hj]

/-! ## 周期通用引理 -/

/-- 周期平移：`F_{j+t} ≡ F_j (mod m)`。 -/
lemma dd_fib_add_isPeriod {m t : ℕ} (h : dd_isPeriod m t) (j : ℕ) :
    (Nat.fib (j + t) : ZMod m) = (Nat.fib j : ZMod m) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using h.1
  · rw [dd_fib_shift m hj t, h.1, h.2]
    simp

lemma dd_fib_add_mul_isPeriod {m t : ℕ} (h : dd_isPeriod m t) (j q : ℕ) :
    (Nat.fib (j + q * t) : ZMod m) = (Nat.fib j : ZMod m) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show j + (q + 1) * t = (j + q * t) + t by ring, dd_fib_add_isPeriod h, ih]

lemma dd_fib_mod_isPeriod {m t : ℕ} (h : dd_isPeriod m t) (ht : 0 < t) (j : ℕ) :
    (Nat.fib j : ZMod m) = (Nat.fib (j % t) : ZMod m) := by
  conv_lhs => rw [show j = j % t + (j / t) * t by rw [mul_comm]; exact (Nat.mod_add_div j t).symm]
  rw [dd_fib_add_mul_isPeriod h]

lemma dd_isPeriod_mul {m t : ℕ} (h : dd_isPeriod m t) (q : ℕ) :
    dd_isPeriod m (q * t) := by
  constructor
  · have := dd_fib_add_mul_isPeriod h 0 q
    simpa using this
  · have := dd_fib_add_mul_isPeriod h 1 q
    rw [show q * t + 1 = 1 + q * t by ring]
    simpa using this

lemma dd_isPeriod_of_dvd {d m t : ℕ} (hd : d ∣ m) (h : dd_isPeriod m t) :
    dd_isPeriod d t := by
  constructor
  · have h2 := congrArg (ZMod.castHom hd (ZMod d)) h.1
    rwa [map_natCast, map_zero] at h2
  · have h2 := congrArg (ZMod.castHom hd (ZMod d)) h.2
    rwa [map_natCast, map_one] at h2

lemma dd_period_dvd_period_of_dvd {d m : ℕ} (hd2 : 2 ≤ d) (hm2 : 2 ≤ m)
    (hd : d ∣ m) : dd_period d ∣ dd_period m :=
  dd_period_dvd hd2 (dd_isPeriod_of_dvd hd (dd_period_isPeriod hm2))

/-- 周期条件的整除表述。 -/
lemma dd_isPeriod_iff_dvd {m t : ℕ} :
    dd_isPeriod m t ↔ m ∣ Nat.fib t ∧ m ∣ Nat.fib (t + 1) - 1 := by
  have hpos : 0 < Nat.fib (t + 1) := Nat.fib_pos.mpr (by omega)
  constructor
  · intro h
    refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp h.1, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : ((Nat.fib (t + 1) - 1 : ℕ) : ZMod m) = (Nat.fib (t + 1) : ZMod m) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hcast, h.2, sub_self]
  · intro h
    refine ⟨(ZMod.natCast_eq_zero_iff _ _).mpr h.1, ?_⟩
    have h0 : ((Nat.fib (t + 1) - 1 : ℕ) : ZMod m) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h.2
    have hcast : ((Nat.fib (t + 1) - 1 : ℕ) : ZMod m) = (Nat.fib (t + 1) : ZMod m) - 1 := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hcast] at h0
    exact eq_of_sub_eq_zero h0

/-- 互素模：共同周期是乘积的周期。 -/
lemma dd_isPeriod_coprime_mul {m n t : ℕ} (hcop : Nat.Coprime m n)
    (hm : dd_isPeriod m t) (hn : dd_isPeriod n t) : dd_isPeriod (m * n) t := by
  rw [dd_isPeriod_iff_dvd] at hm hn ⊢
  exact ⟨hcop.mul_dvd_of_dvd_of_dvd hm.1 hn.1, hcop.mul_dvd_of_dvd_of_dvd hm.2 hn.2⟩

/-- 数对在相距 `d > 0` 处重复 ⇒ `d` 是周期（Cassini 解线性方程组）。 -/
lemma dd_isPeriod_of_pair_eq {m n d : ℕ} (hd : 0 < d)
    (h1 : (Nat.fib (n + d) : ZMod m) = (Nat.fib n : ZMod m))
    (h2 : (Nat.fib (n + d + 1) : ZMod m) = (Nat.fib (n + 1) : ZMod m)) :
    dd_isPeriod m d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · simpa using h1
    · simpa using h2
  · have e1 : (Nat.fib n : ZMod m) * (Nat.fib (d + 1) : ZMod m)
        + (Nat.fib (n - 1) : ZMod m) * (Nat.fib d : ZMod m)
        = (Nat.fib n : ZMod m) := by
      rw [← dd_fib_shift m hn d]; exact h1
    have e2 : (Nat.fib (n + 1) : ZMod m) * (Nat.fib (d + 1) : ZMod m)
        + (Nat.fib n : ZMod m) * (Nat.fib d : ZMod m)
        = (Nat.fib (n + 1) : ZMod m) := by
      have hshift := dd_fib_shift m (show 1 ≤ n + 1 by omega) d
      rw [show n + 1 - 1 = n by omega, show n + 1 + d = n + d + 1 by ring] at hshift
      rw [← hshift]; exact h2
    have cass := dd_cassini m hn
    have hx : (-1 : ZMod m) ^ n * (Nat.fib d : ZMod m) = 0 := by
      linear_combination (Nat.fib (n + 1) : ZMod m) * e1
        - (Nat.fib n : ZMod m) * e2 - (Nat.fib d : ZMod m) * cass
    have hy : (-1 : ZMod m) ^ n * ((Nat.fib (d + 1) : ZMod m) - 1) = 0 := by
      linear_combination (Nat.fib (n - 1) : ZMod m) * e2
        - (Nat.fib n : ZMod m) * e1 - ((Nat.fib (d + 1) : ZMod m) - 1) * cass
    have hsign : ∀ z : ZMod m, (-1 : ZMod m) ^ n * z = 0 → z = 0 := by
      intro z hz
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_one_pow, one_mul] at hz; exact hz
      · rw [ho.neg_one_pow, neg_one_mul] at hz
        exact neg_eq_zero.mp hz
    exact ⟨hsign _ hx, eq_of_sub_eq_zero (hsign _ hy)⟩

/-- 由有限核查（某剩余在一个周期内缺失）得缺陷。 -/
lemma dd_not_complete_of_check {m t a : ℕ} (hm : 2 ≤ m) (ht : 0 < t)
    (hper : dd_isPeriod m t) (ha : a < m)
    (hmiss : ∀ j < t, dd_fibmodFast m j ≠ a) : ¬dd_complete m := by
  intro hc
  have hmem : (a : ZMod m) ∈ R m := by rw [hc]; exact Set.mem_univ _
  obtain ⟨j, hj⟩ := hmem
  have hmod : (Nat.fib (j % t) : ZMod m) = (a : ZMod m) := by
    rw [← dd_fib_mod_isPeriod hper ht j]; exact hj
  have h2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hmod
  rw [← dd_fibmodFast_eq, Nat.mod_eq_of_lt ha] at h2
  exact hmiss _ (Nat.mod_lt _ ht) h2

/-! ## 小模周期、完整与缺陷（有限核查） -/

lemma dd_period_two : dd_period 2 = 3 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

lemma dd_period_three : dd_period 3 = 8 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

lemma dd_period_four : dd_period 4 = 6 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

lemma dd_period_five : dd_period 5 = 20 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

lemma dd_period_seven : dd_period 7 = 16 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

lemma dd_period_six : dd_period 6 = 24 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

lemma dd_period_fourteen : dd_period 14 = 48 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

lemma dd_period_twenty : dd_period 20 = 60 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 100000 in
lemma dd_period_thirty : dd_period 30 = 120 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

set_option maxRecDepth 100000 in
lemma dd_period_seventy : dd_period 70 = 240 :=
  dd_period_eq_of_check (by norm_num) (by norm_num) (by decide) (by decide)

lemma dd_complete_four : dd_complete 4 :=
  dd_complete_of_check (T := 5) (by norm_num) (by decide)

lemma dd_complete_six : dd_complete 6 :=
  dd_complete_of_check (T := 10) (by norm_num) (by decide)

lemma dd_complete_fourteen : dd_complete 14 :=
  dd_complete_of_check (T := 37) (by norm_num) (by decide)

lemma dd_complete_twenty : dd_complete 20 :=
  dd_complete_of_check (T := 53) (by norm_num) (by decide)

lemma dd_not_complete_eight : ¬dd_complete 8 :=
  dd_not_complete_of_check (t := 12) (a := 4) (by norm_num) (by norm_num)
    (dd_isPeriod_iff_fibmodFast.mpr (by decide)) (by norm_num) (by decide)

lemma dd_not_complete_twelve : ¬dd_complete 12 :=
  dd_not_complete_of_check (t := 24) (a := 6) (by norm_num) (by norm_num)
    (dd_isPeriod_iff_fibmodFast.mpr (by decide)) (by norm_num) (by decide)

lemma dd_not_complete_eighteen : ¬dd_complete 18 :=
  dd_not_complete_of_check (t := 24) (a := 4) (by norm_num) (by norm_num)
    (dd_isPeriod_iff_fibmodFast.mpr (by decide)) (by norm_num) (by decide)

lemma dd_not_complete_twentyone : ¬dd_complete 21 :=
  dd_not_complete_of_check (t := 16) (a := 4) (by norm_num) (by norm_num)
    (dd_isPeriod_iff_fibmodFast.mpr (by decide)) (by norm_num) (by decide)

lemma dd_not_complete_twentyeight : ¬dd_complete 28 :=
  dd_not_complete_of_check (t := 48) (a := 10) (by norm_num) (by norm_num)
    (dd_isPeriod_iff_fibmodFast.mpr (by decide)) (by norm_num) (by decide)

set_option maxRecDepth 100000 in
lemma dd_not_complete_fortynine : ¬dd_complete 49 :=
  dd_not_complete_of_check (t := 112) (a := 4) (by norm_num) (by norm_num)
    (dd_isPeriod_iff_fibmodFast.mpr (by decide)) (by norm_num) (by decide)

theorem dd_defective_small :
    ¬dd_complete 8 ∧ ¬dd_complete 12 ∧ ¬dd_complete 18 ∧
    ¬dd_complete 21 ∧ ¬dd_complete 28 ∧ ¬dd_complete 49 :=
  ⟨dd_not_complete_eight, dd_not_complete_twelve, dd_not_complete_eighteen,
   dd_not_complete_twentyone, dd_not_complete_twentyeight, dd_not_complete_fortynine⟩


/-! ## 五倍恒等式与 `v₅` 递增 -/

/-- 五倍公式（`F_{5k+1}`）的纯代数部分。 -/
lemma dd_fib_five_mul_add_one_aux {R : Type*} [CommRing R]
    {a b c f2 f2' f3 f3' f5' : R}
    (hc : a = b + c) (h2 : f2 = b * c + a * b) (h2' : f2' = b ^ 2 + a ^ 2)
    (h3 : f3 = f2 * c + f2' * b) (h3' : f3' = f2 * b + f2' * a)
    (h5' : f5' = f3 * f2 + f3' * f2') :
    f5' = a ^ 5 + 10 * a ^ 3 * b ^ 2 - 10 * a ^ 2 * b ^ 3 + 10 * a * b ^ 4 - 3 * b ^ 5 := by
  subst hc
  rw [h5', h3, h3', h2, h2']
  ring

/-- 五倍公式（`F_{5k}`，`k` 偶即不变量 `a²-ab-b²=1`）的纯代数部分。 -/
lemma dd_fib_five_mul_aux {R : Type*} [CommRing R]
    {a b c f2 f2' f3 f3' f5 : R}
    (hc : a = b + c) (h2 : f2 = b * c + a * b) (h2' : f2' = b ^ 2 + a ^ 2)
    (h3 : f3 = f2 * c + f2' * b) (h3' : f3' = f2 * b + f2' * a)
    (h5 : f5 = f3 * (f2' - f2) + f3' * f2)
    (hinv : a ^ 2 - a * b - b ^ 2 = 1) :
    f5 = 5 * b * (5 * b ^ 4 + 5 * b ^ 2 + 1) := by
  subst hc
  rw [h5, h3, h3', h2, h2']
  linear_combination (5 * b * c ^ 2 + 5 * b ^ 2 * c + 20 * b ^ 3 + 5 * b) * hinv

/-- 中间恒等式打包：`F_{2k}, F_{2k+1}, F_{3k}, F_{3k+1}` 在 `ZMod n` 中。 -/
lemma dd_fib_intermediate (n k : ℕ) (hk : 1 ≤ k) :
    (Nat.fib (k + 1) : ZMod n)
        = (Nat.fib k : ZMod n) + (Nat.fib (k - 1) : ZMod n)
    ∧ (Nat.fib (2 * k) : ZMod n)
        = (Nat.fib k : ZMod n) * (Nat.fib (k - 1) : ZMod n)
          + (Nat.fib (k + 1) : ZMod n) * (Nat.fib k : ZMod n)
    ∧ (Nat.fib (2 * k + 1) : ZMod n)
        = (Nat.fib k : ZMod n) ^ 2 + (Nat.fib (k + 1) : ZMod n) ^ 2
    ∧ (Nat.fib (3 * k) : ZMod n)
        = (Nat.fib (2 * k) : ZMod n) * (Nat.fib (k - 1) : ZMod n)
          + (Nat.fib (2 * k + 1) : ZMod n) * (Nat.fib k : ZMod n)
    ∧ (Nat.fib (3 * k + 1) : ZMod n)
        = (Nat.fib (2 * k) : ZMod n) * (Nat.fib k : ZMod n)
          + (Nat.fib (2 * k + 1) : ZMod n) * (Nat.fib (k + 1) : ZMod n) := by
  have hkm1 : k - 1 + 1 = k := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := congrArg (fun x : ℕ => (x : ZMod n)) (Nat.fib_add_two (n := k - 1))
    rw [show k - 1 + 2 = k + 1 by omega, hkm1] at h
    push_cast at h
    rw [h]; ring
  · have h := dd_fib_add n k (k - 1)
    rw [show k + (k - 1) + 1 = 2 * k by omega, hkm1] at h
    exact h
  · have h := dd_fib_add n k k
    rw [show k + k + 1 = 2 * k + 1 by ring] at h
    rw [h]; ring
  · have h := dd_fib_add n (2 * k) (k - 1)
    rw [show 2 * k + (k - 1) + 1 = 3 * k by omega, hkm1,
      show 2 * k + 1 = 2 * k + 1 from rfl] at h
    exact h
  · have h := dd_fib_add n (2 * k) k
    rw [show 2 * k + k + 1 = 3 * k + 1 by ring] at h
    exact h

lemma dd_fib_five_mul_add_one_zmod (n k : ℕ) (hk : 1 ≤ k) :
    (Nat.fib (5 * k + 1) : ZMod n)
      = (Nat.fib (k + 1) : ZMod n) ^ 5
        + 10 * (Nat.fib (k + 1) : ZMod n) ^ 3 * (Nat.fib k : ZMod n) ^ 2
        - 10 * (Nat.fib (k + 1) : ZMod n) ^ 2 * (Nat.fib k : ZMod n) ^ 3
        + 10 * (Nat.fib (k + 1) : ZMod n) * (Nat.fib k : ZMod n) ^ 4
        - 3 * (Nat.fib k : ZMod n) ^ 5 := by
  obtain ⟨hc, h2, h2', h3, h3'⟩ := dd_fib_intermediate n k hk
  have h5' : (Nat.fib (5 * k + 1) : ZMod n)
      = (Nat.fib (3 * k) : ZMod n) * (Nat.fib (2 * k) : ZMod n)
        + (Nat.fib (3 * k + 1) : ZMod n) * (Nat.fib (2 * k + 1) : ZMod n) := by
    have h := dd_fib_add n (3 * k) (2 * k)
    rw [show 3 * k + 2 * k + 1 = 5 * k + 1 by ring] at h
    exact h
  exact dd_fib_five_mul_add_one_aux hc h2 h2' h3 h3' h5'

lemma dd_fib_five_mul_zmod (n k : ℕ) (hk : 1 ≤ k) (heven : Even k) :
    (Nat.fib (5 * k) : ZMod n)
      = 5 * (Nat.fib k : ZMod n)
        * (5 * (Nat.fib k : ZMod n) ^ 4 + 5 * (Nat.fib k : ZMod n) ^ 2 + 1) := by
  obtain ⟨hc, h2, h2', h3, h3'⟩ := dd_fib_intermediate n k hk
  have h5 : (Nat.fib (5 * k) : ZMod n)
      = (Nat.fib (3 * k) : ZMod n)
          * ((Nat.fib (2 * k + 1) : ZMod n) - (Nat.fib (2 * k) : ZMod n))
        + (Nat.fib (3 * k + 1) : ZMod n) * (Nat.fib (2 * k) : ZMod n) := by
    have h := dd_fib_add n (3 * k) (2 * k - 1)
    rw [show 3 * k + (2 * k - 1) + 1 = 5 * k by omega,
      show 2 * k - 1 + 1 = 2 * k by omega] at h
    have hsub : (Nat.fib (2 * k - 1) : ZMod n)
        = (Nat.fib (2 * k + 1) : ZMod n) - (Nat.fib (2 * k) : ZMod n) := by
      have hrec := congrArg (fun x : ℕ => (x : ZMod n)) (Nat.fib_add_two (n := 2 * k - 1))
      rw [show 2 * k - 1 + 2 = 2 * k + 1 by omega,
        show 2 * k - 1 + 1 = 2 * k by omega] at hrec
      push_cast at hrec
      linear_combination -hrec
    rw [hsub] at h
    exact h
  have hinv : (Nat.fib (k + 1) : ZMod n) ^ 2
      - (Nat.fib (k + 1) : ZMod n) * (Nat.fib k : ZMod n)
      - (Nat.fib k : ZMod n) ^ 2 = 1 := by
    have h0 := dd_invariant n k
    have hodd : Odd (k + 1) := heven.add_one
    rw [hodd.neg_one_pow] at h0
    linear_combination -h0
  exact dd_fib_five_mul_aux hc h2 h2' h3 h3' h5 hinv

/-- 自然数版五倍恒等式（`t` 偶）：`F_{5t} = 5 F_t (5F_t⁴ + 5F_t² + 1)`。 -/
lemma dd_fib_five_mul_nat {t : ℕ} (ht : Even t) :
    Nat.fib (5 * t) = 5 * Nat.fib t * (5 * (Nat.fib t) ^ 4 + 5 * (Nat.fib t) ^ 2 + 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · simp
  · set L := Nat.fib (5 * t) with hL
    set Rr := 5 * Nat.fib t * (5 * (Nat.fib t) ^ 4 + 5 * (Nat.fib t) ^ 2 + 1) with hRr
    have h := dd_fib_five_mul_zmod (L + Rr + 1) t htpos ht
    have h2 : (L : ZMod (L + Rr + 1)) = (Rr : ZMod (L + Rr + 1)) := by
      show (L : ZMod (L + Rr + 1))
        = ((5 * Nat.fib t * (5 * (Nat.fib t) ^ 4 + 5 * (Nat.fib t) ^ 2 + 1) : ℕ)
          : ZMod (L + Rr + 1))
      rw [hL, h]
      push_cast
      ring
    have h3 := (ZMod.natCast_eq_natCast_iff' L Rr (L + Rr + 1)).mp h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact h3

/-- `v₅` 恰增 1 的可用形式：`5^{s+1} ∤ F_t ⇒ 5^{s+2} ∤ F_{5t}`（`t` 偶）。 -/
lemma dd_not_dvd_fib_five_mul {t s : ℕ} (ht : Even t)
    (h : ¬5 ^ (s + 1) ∣ Nat.fib t) : ¬5 ^ (s + 2) ∣ Nat.fib (5 * t) := by
  rw [dd_fib_five_mul_nat ht]
  intro hdvd
  set Q := 5 * (Nat.fib t) ^ 4 + 5 * (Nat.fib t) ^ 2 + 1 with hQ
  have hQ5 : ¬5 ∣ Q := by
    intro hd
    obtain ⟨c, hc⟩ := hd
    have : Q = 5 * ((Nat.fib t) ^ 4 + (Nat.fib t) ^ 2) + 1 := by rw [hQ]; ring
    omega
  have hcop : Nat.Coprime (5 ^ (s + 1)) Q :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hQ5).pow_left (s + 1)
  have hdvd' : 5 ^ (s + 1) ∣ Nat.fib t * Q := by
    have h1 : 5 ^ (s + 1) * 5 ∣ (Nat.fib t * Q) * 5 := by
      have e1 : 5 ^ (s + 2) = 5 ^ (s + 1) * 5 := by rw [pow_succ]
      have e2 : 5 * Nat.fib t * Q = (Nat.fib t * Q) * 5 := by ring
      rwa [e1, e2] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_right (by norm_num) h1
  exact h (Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd')

/-- `5 ∤ t ⇒ 5 ∤ F_t`（模 5 周期 20 有限核查）。 -/
lemma dd_not_five_dvd_fib {t : ℕ} (h : ¬5 ∣ t) : ¬5 ∣ Nat.fib t := by
  intro hdvd
  have hper : dd_isPeriod 5 20 := by
    have := dd_period_isPeriod (m := 5) (by norm_num)
    rwa [dd_period_five] at this
  have h0 : (Nat.fib (t % 20) : ZMod 5) = 0 := by
    rw [← dd_fib_mod_isPeriod hper (by norm_num) t]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hcheck : ∀ r ∈ Finset.range 20,
      r = 0 ∨ r = 5 ∨ r = 10 ∨ r = 15 ∨ dd_fibmodFast 5 r ≠ 0 := by decide
  have hr := hcheck (t % 20) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
  have hmod : dd_fibmodFast 5 (t % 20) = 0 := by
    rw [dd_fibmodFast_eq]
    have := (ZMod.natCast_eq_natCast_iff' (Nat.fib (t % 20)) 0 5).mp (by simpa using h0)
    simpa using this
  rcases hr with hr | hr | hr | hr | hne
  · exact h (by omega)
  · exact h (by omega)
  · exact h (by omega)
  · exact h (by omega)
  · exact hne hmod

/-! ## 纤维论证与乘 5 提升 -/

/-- 核：`ZMod (5m) → ZMod m` 的核恰为 `m` 的倍数（`i < 5`）。 -/
lemma dd_exists_mul_of_cast_eq_zero {m : ℕ} (hm : 0 < m) {z : ZMod (5 * m)}
    (hz : ZMod.castHom (dvd_mul_left m 5) (ZMod m) z = 0) :
    ∃ i < 5, z = ((m * i : ℕ) : ZMod (5 * m)) := by
  haveI : NeZero (5 * m) := ⟨Nat.mul_ne_zero (by norm_num) (by omega)⟩
  obtain ⟨Z, rfl⟩ := ZMod.natCast_zmod_surjective z
  rw [map_natCast] at hz
  obtain ⟨q, rfl⟩ := (ZMod.natCast_eq_zero_iff Z m).mp hz
  refine ⟨q % 5, Nat.mod_lt _ (by norm_num), ?_⟩
  rw [ZMod.natCast_eq_natCast_iff']
  have hsplit : m * q = m * (q % 5) + (5 * m) * (q / 5) := by
    conv_lhs => rw [show q = 5 * (q / 5) + q % 5 from (Nat.div_add_mod q 5).symm]
    ring
  rw [hsplit, Nat.add_mul_mod_self_left]

/-- 纤维论证：若 `F_{n₀+sk}`（`s < 5`）在 `ZMod (5m)` 中两两不同，
则 `m` 完整推出 `5m` 完整。 -/
lemma dd_complete_five_mul_of_distinct {m k : ℕ} (hm : 2 ≤ m)
    (hc : dd_complete m) (hkper : dd_isPeriod m k)
    (hdist : ∀ n0 s t, s < 5 → t < 5 → s ≠ t →
      (Nat.fib (n0 + s * k) : ZMod (5 * m)) ≠ (Nat.fib (n0 + t * k) : ZMod (5 * m))) :
    dd_complete (5 * m) := by
  apply Set.eq_univ_of_forall
  intro y
  have hybar : ZMod.castHom (dvd_mul_left m 5) (ZMod m) y ∈ R m := by
    rw [hc]; exact Set.mem_univ _
  obtain ⟨n0, hn0⟩ := hybar
  have hn0' : (Nat.fib n0 : ZMod m)
      = ZMod.castHom (dvd_mul_left m 5) (ZMod m) y := hn0
  have hex : ∀ t : Fin 5, ∃ i, i < 5 ∧
      (Nat.fib (n0 + t.val * k) : ZMod (5 * m)) = y + ((m * i : ℕ) : ZMod (5 * m)) := by
    intro t
    have hcast : ZMod.castHom (dvd_mul_left m 5) (ZMod m)
        ((Nat.fib (n0 + t.val * k) : ZMod (5 * m)) - y) = 0 := by
      rw [map_sub, map_natCast, dd_fib_add_mul_isPeriod hkper n0 t.val, hn0', sub_self]
    obtain ⟨i, hi, hzi⟩ := dd_exists_mul_of_cast_eq_zero (by omega) hcast
    exact ⟨i, hi, by linear_combination hzi⟩
  choose idx hidx using hex
  set f : Fin 5 → Fin 5 := fun t => ⟨idx t, (hidx t).1⟩ with hf
  have hinj : Function.Injective f := by
    intro s t hst
    by_contra hne
    have hidxeq : idx s = idx t := by
      have := congrArg Fin.val hst
      simpa [hf] using this
    have hveq : (Nat.fib (n0 + s.val * k) : ZMod (5 * m))
        = (Nat.fib (n0 + t.val * k) : ZMod (5 * m)) := by
      rw [(hidx s).2, (hidx t).2, hidxeq]
    exact hdist n0 s.val t.val s.isLt t.isLt (fun h => hne (Fin.ext h)) hveq
  obtain ⟨t, ht⟩ := Finite.injective_iff_surjective.mp hinj 0
  have hidx0 : idx t = 0 := by
    have := congrArg Fin.val ht
    simpa [hf] using this
  refine ⟨n0 + t.val * k, ?_⟩
  show (Nat.fib (n0 + t.val * k) : ZMod (5 * m)) = y
  rw [(hidx t).2, hidx0]
  simp

/-- Burr Lemma 3 情形 (a)：`4 ∣ π(m)`、`5 ∤ π(m)/4` 时乘 5 保持完整
（五值在模 5 下已两两不同；`5 ∤ m` 其实多余）。 -/
lemma dd_complete_five_mul_case_a {m : ℕ} (hm : 2 ≤ m) (hc : dd_complete m)
    (h4 : 4 ∣ dd_period m) (h5 : ¬5 ∣ dd_period m / 4) : dd_complete (5 * m) := by
  apply dd_complete_five_mul_of_distinct hm hc (dd_period_isPeriod hm)
  intro n0 s t hs ht hst heq
  set k := dd_period m with hk
  obtain ⟨u, hu⟩ := h4
  have hu5 : ¬5 ∣ u := by
    have : k / 4 = u := by rw [hu]; exact Nat.mul_div_cancel_left u (by norm_num)
    rwa [this] at h5
  have hk20 : k % 20 = 4 ∨ k % 20 = 8 ∨ k % 20 = 12 ∨ k % 20 = 16 := by
    have h1 : k % 20 = 4 * (u % 5) := by rw [hu]; omega
    have h2 : u % 5 = 1 ∨ u % 5 = 2 ∨ u % 5 = 3 ∨ u % 5 = 4 := by omega
    omega
  have hper5 : dd_isPeriod 5 20 := by
    have h := dd_period_isPeriod (m := 5) (by norm_num)
    rwa [dd_period_five] at h
  have hcast : (Nat.fib (n0 + s * k) : ZMod 5) = (Nat.fib (n0 + t * k) : ZMod 5) := by
    have h2 := congrArg (ZMod.castHom (dvd_mul_right 5 m) (ZMod 5)) heq
    rwa [map_natCast, map_natCast] at h2
  rw [dd_fib_mod_isPeriod hper5 (by norm_num) (n0 + s * k),
    dd_fib_mod_isPeriod hper5 (by norm_num) (n0 + t * k)] at hcast
  have hmod : dd_fibmodFast 5 ((n0 % 20 + s * (k % 20)) % 20)
      = dd_fibmodFast 5 ((n0 % 20 + t * (k % 20)) % 20) := by
    have e1 : (n0 + s * k) % 20 = (n0 % 20 + s * (k % 20)) % 20 :=
      Nat.ModEq.add (Nat.mod_modEq n0 20).symm (Nat.ModEq.mul_left s (Nat.mod_modEq k 20).symm)
    have e2 : (n0 + t * k) % 20 = (n0 % 20 + t * (k % 20)) % 20 :=
      Nat.ModEq.add (Nat.mod_modEq n0 20).symm (Nat.ModEq.mul_left t (Nat.mod_modEq k 20).symm)
    rw [e1, e2] at hcast
    have h3 := (ZMod.natCast_eq_natCast_iff' _ _ 5).mp hcast
    rwa [← dd_fibmodFast_eq, ← dd_fibmodFast_eq] at h3
  have hcheck : ∀ r ∈ Finset.range 20, ∀ w ∈ Finset.range 20,
      (w = 4 ∨ w = 8 ∨ w = 12 ∨ w = 16) →
      ∀ s ∈ Finset.range 5, ∀ t ∈ Finset.range 5, s ≠ t →
      dd_fibmodFast 5 ((r + s * w) % 20) ≠ dd_fibmodFast 5 ((r + t * w) % 20) := by
    decide
  exact hcheck (n0 % 20) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))
    (k % 20) (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))) hk20
    s (Finset.mem_range.mpr hs) t (Finset.mem_range.mpr ht) hst hmod

/-- 周期乘 5：`5 ∣ m`、`k = π(m)` 偶、`5m ∤ F_k` 时 `π(5m) = 5k`。 -/
lemma dd_period_five_mul {m k : ℕ} (hm : 2 ≤ m) (h5m : 5 ∣ m)
    (hk : dd_period m = k) (hkeven : Even k) (hnot : ¬5 * m ∣ Nat.fib k) :
    dd_period (5 * m) = 5 * k := by
  have hkpos : 0 < k := hk ▸ dd_period_pos hm
  have hkper : dd_isPeriod m k := hk ▸ dd_period_isPeriod hm
  -- `5k` 是模 `5m` 的周期
  have hisper : dd_isPeriod (5 * m) (5 * k) := by
    set x : ZMod (5 * m) := ((m : ℕ) : ZMod (5 * m)) with hx
    have hx2 : x ^ 2 = 0 := by
      rw [hx, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      obtain ⟨c, hc⟩ := h5m
      exact ⟨c, by rw [hc]; ring⟩
    have h5x : (5 : ZMod (5 * m)) * x = 0 := by
      have e : (5 : ZMod (5 * m)) * x = ((5 * m : ℕ) : ZMod (5 * m)) := by
        rw [hx]; push_cast; ring
      rw [e]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
    -- `F_k = xβ`，`F_{k+1} = 1 + xα`（在 `ZMod (5m)` 中）
    obtain ⟨β, _, hβ⟩ := dd_exists_mul_of_cast_eq_zero (m := m) (by omega)
      (z := (Nat.fib k : ZMod (5 * m))) (by rw [map_natCast]; exact hkper.1)
    obtain ⟨α, _, hα⟩ := dd_exists_mul_of_cast_eq_zero (m := m) (by omega)
      (z := (Nat.fib (k + 1) : ZMod (5 * m)) - 1)
      (by rw [map_sub, map_natCast, map_one, hkper.2, sub_self])
    have hb : (Nat.fib k : ZMod (5 * m)) = x * (β : ZMod (5 * m)) := by
      rw [hβ, hx]; push_cast; ring
    have ha : (Nat.fib (k + 1) : ZMod (5 * m)) = 1 + x * (α : ZMod (5 * m)) := by
      have : (Nat.fib (k + 1) : ZMod (5 * m)) - 1 = x * (α : ZMod (5 * m)) := by
        rw [hα, hx]; push_cast; ring
      linear_combination this
    constructor
    · rw [dd_fib_five_mul_zmod (5 * m) k hkpos hkeven]
      linear_combination
        (5 * (5 * (Nat.fib k : ZMod (5 * m)) ^ 4
          + 5 * (Nat.fib k : ZMod (5 * m)) ^ 2 + 1)) * hb
        + ((β : ZMod (5 * m))
          * (5 * (Nat.fib k : ZMod (5 * m)) ^ 4
            + 5 * (Nat.fib k : ZMod (5 * m)) ^ 2 + 1)) * h5x
    · have hb2 : (Nat.fib k : ZMod (5 * m)) ^ 2 = 0 := by
        rw [hb]; linear_combination ((β : ZMod (5 * m)) ^ 2) * hx2
      have ha5 : (Nat.fib (k + 1) : ZMod (5 * m)) ^ 5 = 1 := by
        rw [ha]
        linear_combination (α : ZMod (5 * m)) * h5x
          + ((α : ZMod (5 * m)) ^ 2
            * (10 + 10 * (x * (α : ZMod (5 * m)))
              + 5 * (x * (α : ZMod (5 * m))) ^ 2
              + (x * (α : ZMod (5 * m))) ^ 3)) * hx2
      rw [dd_fib_five_mul_add_one_zmod (5 * m) k hkpos]
      linear_combination ha5
        + (10 * (Nat.fib (k + 1) : ZMod (5 * m)) ^ 3
          - 10 * (Nat.fib (k + 1) : ZMod (5 * m)) ^ 2 * (Nat.fib k : ZMod (5 * m))
          + 10 * (Nat.fib (k + 1) : ZMod (5 * m)) * (Nat.fib k : ZMod (5 * m)) ^ 2
          - 3 * (Nat.fib k : ZMod (5 * m)) ^ 3) * hb2
  -- 最小性：`π(5m)` 是 `k` 的倍数、整除 `5k`、且不等于 `k`
  have hPper : dd_isPeriod (5 * m) (dd_period (5 * m)) :=
    dd_period_isPeriod (by omega)
  have hdvd1 : dd_period (5 * m) ∣ 5 * k := dd_period_dvd (by omega) hisper
  have hdvd2 : k ∣ dd_period (5 * m) := by
    have h := dd_period_dvd hm (dd_isPeriod_of_dvd (dvd_mul_left m 5) hPper)
    rwa [hk] at h
  obtain ⟨d, hd⟩ := hdvd2
  have hd5 : d ∣ 5 := by
    rw [hd, mul_comm 5 k] at hdvd1
    exact Nat.dvd_of_mul_dvd_mul_left hkpos hdvd1
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd5 with rfl | rfl
  · exfalso
    rw [hd, mul_one] at hPper
    exact hnot (dd_isPeriod_iff_dvd.mp hPper).1
  · rw [hd, mul_comm]

/-- Burr Lemma 3 情形 (b)：`5 ∣ m` 且 `π(5m) = 5π(m)` 时乘 5 保持完整。
五值两两不同由不变量线性方程（系数 `a - 2b ≢ 0 (mod 5)`）与数对两两不同推出。 -/
lemma dd_complete_five_mul_case_b {m : ℕ} (hm : 2 ≤ m) (h5m : 5 ∣ m)
    (hc : dd_complete m) (hper5 : dd_period (5 * m) = 5 * dd_period m) :
    dd_complete (5 * m) := by
  set k := dd_period m with hk
  have hkpos : 0 < k := dd_period_pos hm
  have hkper : dd_isPeriod m k := dd_period_isPeriod hm
  have h20 : 20 ∣ k := by
    have h := dd_period_dvd_period_of_dvd (m := m) (by norm_num) hm h5m
    rwa [dd_period_five] at h
  obtain ⟨c, hc20⟩ := h20
  have hkeven : Even k := ⟨10 * c, by omega⟩
  have hper5mod : dd_isPeriod 5 20 := by
    have h := dd_period_isPeriod (m := 5) (by norm_num)
    rwa [dd_period_five] at h
  -- 关键：`s < t < 5` 时五值不同
  have key : ∀ n0 s t, s < t → t < 5 →
      (Nat.fib (n0 + s * k) : ZMod (5 * m)) ≠ (Nat.fib (n0 + t * k) : ZMod (5 * m)) := by
    intro n0 s t hst ht heq
    -- 不变量给出 `(y_s - y_t)(x_s - y_s - y_t) = 0`
    have hinvs := dd_invariant (5 * m) (n0 + s * k)
    have hinvt := dd_invariant (5 * m) (n0 + t * k)
    have hexp : (-1 : ZMod (5 * m)) ^ (n0 + s * k + 1) = (-1 : ZMod (5 * m)) ^ (n0 + 1) := by
      rw [show n0 + s * k + 1 = (n0 + 1) + s * k by ring, pow_add,
        (hkeven.mul_left s).neg_one_pow, mul_one]
    have hexp' : (-1 : ZMod (5 * m)) ^ (n0 + t * k + 1) = (-1 : ZMod (5 * m)) ^ (n0 + 1) := by
      rw [show n0 + t * k + 1 = (n0 + 1) + t * k by ring, pow_add,
        (hkeven.mul_left t).neg_one_pow, mul_one]
    rw [hexp] at hinvs
    rw [hexp', ← heq] at hinvt
    have hprod : ((Nat.fib (n0 + s * k + 1) : ZMod (5 * m))
          - (Nat.fib (n0 + t * k + 1) : ZMod (5 * m)))
        * ((Nat.fib (n0 + s * k) : ZMod (5 * m))
          - (Nat.fib (n0 + s * k + 1) : ZMod (5 * m))
          - (Nat.fib (n0 + t * k + 1) : ZMod (5 * m))) = 0 := by
      linear_combination hinvs - hinvt
    -- 第二个因子模 5 非零：`a - 2b ≢ 0 (mod 5)`
    have hW5 : (Nat.fib n0 : ZMod 5) - 2 * (Nat.fib (n0 + 1) : ZMod 5) ≠ 0 := by
      intro hzero
      have ha : (Nat.fib n0 : ZMod 5) = 2 * (Nat.fib (n0 + 1) : ZMod 5) :=
        eq_of_sub_eq_zero hzero
      have hinv5 := dd_invariant 5 n0
      rw [ha] at hinv5
      have h5zero : (5 : ZMod 5) = 0 := by decide
      have hcontra : (-1 : ZMod 5) ^ (n0 + 1) = 0 := by
        linear_combination -hinv5
          + ((Nat.fib (n0 + 1) : ZMod 5) ^ 2) * h5zero
      rcases Nat.even_or_odd (n0 + 1) with he | ho
      · rw [he.neg_one_pow] at hcontra
        exact (by decide : (1 : ZMod 5) ≠ 0) hcontra
      · rw [ho.neg_one_pow] at hcontra
        exact (by decide : (-1 : ZMod 5) ≠ 0) hcontra
    have hcastW : ZMod.castHom (dvd_mul_right 5 m) (ZMod 5)
        ((Nat.fib (n0 + s * k) : ZMod (5 * m))
          - (Nat.fib (n0 + s * k + 1) : ZMod (5 * m))
          - (Nat.fib (n0 + t * k + 1) : ZMod (5 * m)))
        = (Nat.fib n0 : ZMod 5) - 2 * (Nat.fib (n0 + 1) : ZMod 5) := by
      have e1 : (Nat.fib (n0 + s * k) : ZMod 5) = (Nat.fib n0 : ZMod 5) := by
        have h := dd_fib_add_mul_isPeriod hper5mod n0 (s * c)
        rwa [show n0 + s * c * 20 = n0 + s * k by rw [hc20]; ring] at h
      have e2 : (Nat.fib (n0 + s * k + 1) : ZMod 5) = (Nat.fib (n0 + 1) : ZMod 5) := by
        have h := dd_fib_add_mul_isPeriod hper5mod (n0 + 1) (s * c)
        rwa [show n0 + 1 + s * c * 20 = n0 + s * k + 1 by rw [hc20]; ring] at h
      have e3 : (Nat.fib (n0 + t * k + 1) : ZMod 5) = (Nat.fib (n0 + 1) : ZMod 5) := by
        have h := dd_fib_add_mul_isPeriod hper5mod (n0 + 1) (t * c)
        rwa [show n0 + 1 + t * c * 20 = n0 + t * k + 1 by rw [hc20]; ring] at h
      rw [map_sub, map_sub, map_natCast, map_natCast, map_natCast, e1, e2, e3]
      ring
    -- 第一个因子是 `m` 的倍数；乘积为零且第二因子模 5 非零 ⇒ 第一因子为零
    have hcastd : ZMod.castHom (dvd_mul_left m 5) (ZMod m)
        ((Nat.fib (n0 + s * k + 1) : ZMod (5 * m))
          - (Nat.fib (n0 + t * k + 1) : ZMod (5 * m))) = 0 := by
      have e1 : (Nat.fib (n0 + s * k + 1) : ZMod m) = (Nat.fib (n0 + 1) : ZMod m) := by
        have h := dd_fib_add_mul_isPeriod hkper (n0 + 1) s
        rwa [show n0 + 1 + s * k = n0 + s * k + 1 by ring] at h
      have e2 : (Nat.fib (n0 + t * k + 1) : ZMod m) = (Nat.fib (n0 + 1) : ZMod m) := by
        have h := dd_fib_add_mul_isPeriod hkper (n0 + 1) t
        rwa [show n0 + 1 + t * k = n0 + t * k + 1 by ring] at h
      rw [map_sub, map_natCast, map_natCast, e1, e2, sub_self]
    obtain ⟨j, hj, hjd⟩ := dd_exists_mul_of_cast_eq_zero (by omega) hcastd
    haveI : NeZero (5 * m) := ⟨Nat.mul_ne_zero (by norm_num) (by omega)⟩
    obtain ⟨w, hw⟩ := ZMod.natCast_zmod_surjective
      ((Nat.fib (n0 + s * k) : ZMod (5 * m))
        - (Nat.fib (n0 + s * k + 1) : ZMod (5 * m))
        - (Nat.fib (n0 + t * k + 1) : ZMod (5 * m)))
    have hw5 : ¬5 ∣ w := by
      intro hdvd
      apply hW5
      rw [← hcastW, ← hw, map_natCast]
      exact (ZMod.natCast_eq_zero_iff w 5).mpr hdvd
    have hj0 : j = 0 := by
      have h0 : ((m * j * w : ℕ) : ZMod (5 * m)) = 0 := by
        have hcastmul : ((m * j * w : ℕ) : ZMod (5 * m))
            = ((m * j : ℕ) : ZMod (5 * m)) * ((w : ℕ) : ZMod (5 * m)) := by
          push_cast; ring
        rw [hcastmul, ← hjd, hw]
        exact hprod
      have hdvd : 5 * m ∣ m * j * w := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hdvd' : 5 ∣ j * w := by
        apply Nat.dvd_of_mul_dvd_mul_left (k := m) (by omega)
        convert hdvd using 1 <;> ring
      rcases (Nat.Prime.dvd_mul (by decide : Nat.Prime 5)).mp hdvd' with h | h
      · omega
      · exact absurd h hw5
    have hy : (Nat.fib (n0 + s * k + 1) : ZMod (5 * m))
        = (Nat.fib (n0 + t * k + 1) : ZMod (5 * m)) := by
      rw [hj0] at hjd
      simp at hjd
      exact eq_of_sub_eq_zero hjd
    -- 数对重复 ⇒ `(t-s)k` 是模 `5m` 的周期，与 `π(5m) = 5k` 矛盾
    have hdpos : 0 < (t - s) * k := Nat.mul_pos (by omega) hkpos
    have hpair : dd_isPeriod (5 * m) ((t - s) * k) := by
      apply dd_isPeriod_of_pair_eq hdpos (n := n0 + s * k)
      · have hsum : s * k + (t - s) * k = t * k := by
          rw [← Nat.add_mul]; congr 1; omega
        have e : n0 + s * k + (t - s) * k = n0 + t * k := by omega
        rw [e]; exact heq.symm
      · have hsum : s * k + (t - s) * k = t * k := by
          rw [← Nat.add_mul]; congr 1; omega
        have e : n0 + s * k + (t - s) * k + 1 = n0 + t * k + 1 := by omega
        rw [e]; exact hy.symm
    have hdvd : 5 * k ∣ (t - s) * k := by
      have h := dd_period_dvd (m := 5 * m) (by omega) hpair
      rwa [hper5] at h
    have h5dvd : 5 ∣ t - s := Nat.dvd_of_mul_dvd_mul_right hkpos hdvd
    omega
  apply dd_complete_five_mul_of_distinct hm hc hkper
  intro n0 s t hs ht hst
  rcases lt_or_gt_of_ne hst with h | h
  · exact key n0 s t h ht
  · exact fun heq => key n0 t s h hs heq.symm

/-- 归纳步打包：完整 + 周期乘 5 + `v₅` 递增同步维护。 -/
lemma dd_step_five {m k s : ℕ} (hm : 2 ≤ m) (h5m : 5 ∣ m) (hc : dd_complete m)
    (hk : dd_period m = k) (hkeven : Even k)
    (hnot : ¬5 ^ (s + 1) ∣ Nat.fib k) (h5s : 5 ^ (s + 1) ∣ 5 * m) :
    dd_complete (5 * m) ∧ dd_period (5 * m) = 5 * k
      ∧ ¬5 ^ (s + 2) ∣ Nat.fib (5 * k) := by
  have hnot' : ¬5 * m ∣ Nat.fib k := fun hd => hnot (dvd_trans h5s hd)
  have hper : dd_period (5 * m) = 5 * k :=
    dd_period_five_mul hm h5m hk hkeven hnot'
  refine ⟨dd_complete_five_mul_case_b hm h5m hc (by rw [hper, hk]), hper,
    dd_not_dvd_fib_five_mul hkeven hnot⟩

/-! ## 家族完整性：完整、周期精确值、`v₅` 下界同步归纳 -/

lemma dd_family_six (k : ℕ) :
    dd_complete (6 * 5 ^ k) ∧ dd_period (6 * 5 ^ k) = 24 * 5 ^ k
      ∧ ¬5 ^ (k + 1) ∣ Nat.fib (24 * 5 ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simpa using dd_complete_six, by simpa using dd_period_six, ?_⟩
    simpa using dd_not_five_dvd_fib (t := 24) (by norm_num)
  | succ k ih =>
    rcases k with _ | n
    · -- 首步 `6 → 30` 用情形 (a)
      refine ⟨?_, ?_, ?_⟩
      · have h := dd_complete_five_mul_case_a (m := 6) (by norm_num) dd_complete_six
          (by rw [dd_period_six]; norm_num) (by rw [dd_period_six]; norm_num)
        convert h using 2
      · have h := dd_period_thirty
        convert h using 2
      · have h := dd_not_dvd_fib_five_mul (t := 24) (s := 0) ⟨12, rfl⟩
          (by simpa using dd_not_five_dvd_fib (t := 24) (by norm_num))
        convert h using 2 <;> ring
    · -- 其后用归纳步打包
      obtain ⟨hc, hper, hnot⟩ := ih
      obtain ⟨h1, h2, h3⟩ := dd_step_five (m := 6 * 5 ^ (n + 1))
        (k := 24 * 5 ^ (n + 1)) (s := n + 1)
        (by have h1 : 1 ≤ 5 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num); omega) ⟨6 * 5 ^ n, by ring⟩ hc hper ⟨12 * 5 ^ (n + 1), by ring⟩
        hnot ⟨6, by ring⟩
      refine ⟨?_, ?_, ?_⟩
      · rwa [show 6 * 5 ^ (n + 1 + 1) = 5 * (6 * 5 ^ (n + 1)) by ring]
      · rw [show 6 * 5 ^ (n + 1 + 1) = 5 * (6 * 5 ^ (n + 1)) by ring,
          show 24 * 5 ^ (n + 1 + 1) = 5 * (24 * 5 ^ (n + 1)) by ring]
        exact h2
      · rwa [show 24 * 5 ^ (n + 1 + 1) = 5 * (24 * 5 ^ (n + 1)) by ring]

theorem dd_complete_six_mul_pow_five (k : ℕ) : dd_complete (6 * 5 ^ k) :=
  (dd_family_six k).1

lemma dd_family_fourteen (k : ℕ) :
    dd_complete (14 * 5 ^ k) ∧ dd_period (14 * 5 ^ k) = 48 * 5 ^ k
      ∧ ¬5 ^ (k + 1) ∣ Nat.fib (48 * 5 ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simpa using dd_complete_fourteen, by simpa using dd_period_fourteen, ?_⟩
    simpa using dd_not_five_dvd_fib (t := 48) (by norm_num)
  | succ k ih =>
    rcases k with _ | n
    · refine ⟨?_, ?_, ?_⟩
      · have h := dd_complete_five_mul_case_a (m := 14) (by norm_num) dd_complete_fourteen
          (by rw [dd_period_fourteen]; norm_num) (by rw [dd_period_fourteen]; norm_num)
        convert h using 2
      · have h := dd_period_seventy
        convert h using 2
      · have h := dd_not_dvd_fib_five_mul (t := 48) (s := 0) ⟨24, rfl⟩
          (by simpa using dd_not_five_dvd_fib (t := 48) (by norm_num))
        convert h using 2 <;> ring
    · obtain ⟨hc, hper, hnot⟩ := ih
      obtain ⟨h1, h2, h3⟩ := dd_step_five (m := 14 * 5 ^ (n + 1))
        (k := 48 * 5 ^ (n + 1)) (s := n + 1)
        (by have h1 : 1 ≤ 5 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num); omega) ⟨14 * 5 ^ n, by ring⟩ hc hper ⟨24 * 5 ^ (n + 1), by ring⟩
        hnot ⟨14, by ring⟩
      refine ⟨?_, ?_, ?_⟩
      · rwa [show 14 * 5 ^ (n + 1 + 1) = 5 * (14 * 5 ^ (n + 1)) by ring]
      · rw [show 14 * 5 ^ (n + 1 + 1) = 5 * (14 * 5 ^ (n + 1)) by ring,
          show 48 * 5 ^ (n + 1 + 1) = 5 * (48 * 5 ^ (n + 1)) by ring]
        exact h2
      · rwa [show 48 * 5 ^ (n + 1 + 1) = 5 * (48 * 5 ^ (n + 1)) by ring]

theorem dd_complete_fourteen_mul_pow_five (k : ℕ) : dd_complete (14 * 5 ^ k) :=
  (dd_family_fourteen k).1

lemma dd_family_twenty (k : ℕ) :
    dd_complete (20 * 5 ^ k) ∧ dd_period (20 * 5 ^ k) = 60 * 5 ^ k
      ∧ ¬5 ^ (k + 2) ∣ Nat.fib (60 * 5 ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simpa using dd_complete_twenty, by simpa using dd_period_twenty, ?_⟩
    intro hdvd
    have hcheck : dd_fibmodFast 25 60 ≠ 0 := by decide
    apply hcheck
    rw [dd_fibmodFast_eq]
    exact Nat.dvd_iff_mod_eq_zero.mp (by simpa using hdvd)
  | succ k ih =>
    obtain ⟨hc, hper, hnot⟩ := ih
    obtain ⟨h1, h2, h3⟩ := dd_step_five (m := 20 * 5 ^ k)
      (k := 60 * 5 ^ k) (s := k + 1)
      (by have h1 : 1 ≤ 5 ^ k := Nat.one_le_pow _ _ (by norm_num); omega) ⟨4 * 5 ^ k, by ring⟩ hc hper ⟨30 * 5 ^ k, by ring⟩
      hnot ⟨4, by ring⟩
    refine ⟨?_, ?_, ?_⟩
    · rwa [show 20 * 5 ^ (k + 1) = 5 * (20 * 5 ^ k) by ring]
    · rw [show 20 * 5 ^ (k + 1) = 5 * (20 * 5 ^ k) by ring,
        show 60 * 5 ^ (k + 1) = 5 * (60 * 5 ^ k) by ring]
      exact h2
    · rwa [show 60 * 5 ^ (k + 1) = 5 * (60 * 5 ^ k) by ring]

theorem dd_complete_twenty_mul_pow_five (k : ℕ) : dd_complete (20 * 5 ^ k) :=
  (dd_family_twenty k).1

/-- `5 ∤ a · 3^e`（`a ∈ {2, 8}` 时用）。 -/
lemma dd_not_five_dvd_mul_pow_three {a e : ℕ} (ha : Nat.Coprime 5 a) :
    ¬5 ∣ a * 3 ^ e :=
  (by decide : Nat.Prime 5).coprime_iff_not_dvd.mp
    (ha.mul_right ((by decide : Nat.Coprime 5 3).pow_right e))

lemma dd_family_three_pow {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    dd_complete (3 ^ j * 5 ^ k) ∧ dd_period (3 ^ j * 5 ^ k) = 8 * 3 ^ (j - 1) * 5 ^ k
      ∧ ¬5 ^ (k + 1) ∣ Nat.fib (8 * 3 ^ (j - 1) * 5 ^ k) := by
  have h3j : 2 ≤ 3 ^ j := by
    have h : 3 ^ 1 ≤ 3 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    simp at h; omega
  induction k with
  | zero =>
    refine ⟨by simpa using dd_three_complete j hj,
      by simpa using dd_three_period j hj, ?_⟩
    have h := dd_not_five_dvd_fib
      (t := 8 * 3 ^ (j - 1)) (dd_not_five_dvd_mul_pow_three (by decide))
    simpa using h
  | succ k ih =>
    rcases k with _ | n
    · -- 首步 `3^j → 3^j·5` 用情形 (a)；周期由互素模 lcm 论证
      refine ⟨?_, ?_, ?_⟩
      · have h := dd_complete_five_mul_case_a (m := 3 ^ j) h3j
          (dd_three_complete j hj)
          (by rw [dd_three_period j hj]; exact ⟨2 * 3 ^ (j - 1), by ring⟩)
          (by
            have hdiv : 8 * 3 ^ (j - 1) / 4 = 2 * 3 ^ (j - 1) := by omega
            rw [dd_three_period j hj, hdiv]
            exact dd_not_five_dvd_mul_pow_three (by decide))
        rwa [show 3 ^ j * 5 ^ (0 + 1) = 5 * 3 ^ j by ring]
      · have hper20 : dd_isPeriod 5 20 := by
          have h := dd_period_isPeriod (m := 5) (by norm_num)
          rwa [dd_period_five] at h
        have hisper : dd_isPeriod (3 ^ j * 5) (40 * 3 ^ (j - 1)) := by
          apply dd_isPeriod_coprime_mul
            ((by decide : Nat.Coprime 3 5).pow_left j)
          · have h := dd_isPeriod_mul (dd_period_isPeriod h3j) 5
            rw [dd_three_period j hj] at h
            rwa [show 40 * 3 ^ (j - 1) = 5 * (8 * 3 ^ (j - 1)) by ring]
          · have h := dd_isPeriod_mul hper20 (2 * 3 ^ (j - 1))
            rwa [show 40 * 3 ^ (j - 1) = 2 * 3 ^ (j - 1) * 20 by ring]
        have hdvd : 40 * 3 ^ (j - 1) ∣ dd_period (3 ^ j * 5) := by
          have h1 : 8 * 3 ^ (j - 1) ∣ dd_period (3 ^ j * 5) := by
            have h := dd_period_dvd_period_of_dvd h3j (le_trans h3j (Nat.le_mul_of_pos_right _ (by norm_num)))
              (dvd_mul_right (3 ^ j) 5)
            rwa [dd_three_period j hj] at h
          have h2 : 20 ∣ dd_period (3 ^ j * 5) := by
            have h := dd_period_dvd_period_of_dvd (m := 3 ^ j * 5) (by norm_num)
              (le_trans h3j (Nat.le_mul_of_pos_right _ (by norm_num)))
              (dvd_mul_left 5 (3 ^ j))
            rwa [dd_period_five] at h
          obtain ⟨q, hq⟩ := h1
          have h5q : 5 ∣ q := by
            have h3 : 5 ∣ 2 * 3 ^ (j - 1) * q := by
              rw [hq] at h2
              obtain ⟨r, hr⟩ := h2
              exact ⟨r, Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4)
                (calc 4 * (2 * 3 ^ (j - 1) * q) = 8 * 3 ^ (j - 1) * q := by ring
                  _ = 20 * r := hr
                  _ = 4 * (5 * r) := by ring)⟩
            exact Nat.Coprime.dvd_of_dvd_mul_left
              ((by decide : Nat.Coprime 5 2).mul_right
                ((by decide : Nat.Coprime 5 3).pow_right (j - 1))) h3
          obtain ⟨r, rfl⟩ := h5q
          exact ⟨r, by rw [hq]; ring⟩
        have hle : dd_period (3 ^ j * 5) ≤ 40 * 3 ^ (j - 1) :=
          dd_period_min (le_trans h3j (Nat.le_mul_of_pos_right _ (by norm_num))) (Nat.mul_pos (by norm_num) (pow_pos (by norm_num) _)) hisper
        have heq : dd_period (3 ^ j * 5) = 40 * 3 ^ (j - 1) :=
          le_antisymm hle (Nat.le_of_dvd (dd_period_pos (le_trans h3j (Nat.le_mul_of_pos_right _ (by norm_num)))) hdvd)
        rw [show 3 ^ j * 5 ^ (0 + 1) = 3 ^ j * 5 by ring,
          show 8 * 3 ^ (j - 1) * 5 ^ (0 + 1) = 40 * 3 ^ (j - 1) by ring]
        exact heq
      · have hnot8 : ¬5 ∣ Nat.fib (8 * 3 ^ (j - 1)) :=
          dd_not_five_dvd_fib (dd_not_five_dvd_mul_pow_three (by decide))
        have h := dd_not_dvd_fib_five_mul (t := 8 * 3 ^ (j - 1)) (s := 0)
          ⟨4 * 3 ^ (j - 1), by ring⟩ (by simpa using hnot8)
        have heqidx : 8 * 3 ^ (j - 1) * 5 ^ (0 + 1) = 5 * (8 * 3 ^ (j - 1)) := by ring
        rwa [heqidx]
    · obtain ⟨hc, hper, hnot⟩ := ih
      obtain ⟨h1, h2, h3⟩ := dd_step_five (m := 3 ^ j * 5 ^ (n + 1))
        (k := 8 * 3 ^ (j - 1) * 5 ^ (n + 1)) (s := n + 1)
        (le_trans h3j (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))) ⟨3 ^ j * 5 ^ n, by ring⟩ hc hper
        ⟨4 * 3 ^ (j - 1) * 5 ^ (n + 1), by ring⟩ hnot ⟨3 ^ j, by ring⟩
      refine ⟨?_, ?_, ?_⟩
      · rwa [show 3 ^ j * 5 ^ (n + 1 + 1) = 5 * (3 ^ j * 5 ^ (n + 1)) by ring]
      · rw [show 3 ^ j * 5 ^ (n + 1 + 1) = 5 * (3 ^ j * 5 ^ (n + 1)) by ring,
          show 8 * 3 ^ (j - 1) * 5 ^ (n + 1 + 1)
            = 5 * (8 * 3 ^ (j - 1) * 5 ^ (n + 1)) by ring]
        exact h2
      · rwa [show 8 * 3 ^ (j - 1) * 5 ^ (n + 1 + 1)
          = 5 * (8 * 3 ^ (j - 1) * 5 ^ (n + 1)) by ring]

theorem dd_complete_three_pow_mul_pow_five {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    dd_complete (3 ^ j * 5 ^ k) :=
  (dd_family_three_pow hj k).1

end DingDefective
