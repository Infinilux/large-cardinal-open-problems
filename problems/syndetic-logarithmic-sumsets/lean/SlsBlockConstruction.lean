import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 分块删一的确定性构造（原文 §3）

形式化范围：原文 §3 的确定性块构造。原文在正整数上分块
`I_j = {jq+1, …, (j+1)q}`，每块独立均匀删去一点 `Z_j`，
`A = ℕ ∖ {Z_j}`。此处整体平移到 0 起的自然数：块为
`[qj, qj+q)`，第 `j` 块删去 `qj + z j`（`z j < q` 为块内偏移），
`A = {n | n % q ≠ z (n / q)}`。对任意删点选择 `z` 证明原文 §3
的确定性结论：每整块恰保留 `q-1` 点；无三连删（2-syndetic）；
任意长 `N` 区间内保留点数与 `pN`（`p = 1 - 1/q`）偏差至多 2
（原文界 `2q` 的加强），从而保留比例与 `p` 差至多 `2/N`，
即下 Banach 密度为 `p` 的定量形式；以及估计 (3) 的确定性计数版：
每块避开有限集 `F` 的删点偏移恰有 `q - h_j` 个，
`∏_j (1 - h_j/q) ≤ p^{|F|}`（Bernoulli 不等式一步）。

未做部分：概率空间、块间独立性与 (3) 左端的概率等式本身
（此处只形式化其逐块计数与乘积界）；§2 的 DMS 概率估计引用；
§4 的 Borel–Cantelli 与对数界；§5 的局部极小值构造；
下 Banach 密度的 liminf 定义本身（以偏差界代替）。
-/

namespace Sls

variable {q : ℕ} {z : ℕ → ℕ}

/-- 第 `j` 块删去的点：块内偏移 `z j`。 -/
def sls_omit (q : ℕ) (z : ℕ → ℕ) (j : ℕ) : ℕ := q * j + z j

/-- `n` 被保留：其块内余数不等于该块删点偏移。 -/
abbrev sls_mem (q : ℕ) (z : ℕ → ℕ) (n : ℕ) : Prop := n % q ≠ z (n / q)

/-- 保留集 `A`。 -/
def sls_A (q : ℕ) (z : ℕ → ℕ) : Set ℕ := {n | sls_mem q z n}

theorem sls_omit_div (hz : ∀ j, z j < q) (j : ℕ) : sls_omit q z j / q = j := by
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (hz j)
  unfold sls_omit
  rw [Nat.add_comm (q * j) (z j), Nat.add_mul_div_left _ _ hq,
    Nat.div_eq_of_lt (hz j), zero_add]

theorem sls_omit_mod (hz : ∀ j, z j < q) (j : ℕ) : sls_omit q z j % q = z j := by
  unfold sls_omit
  rw [show q * j + z j = z j + q * j from by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hz j)]

/-- 删点本身不被保留。 -/
theorem sls_omit_not_mem (hz : ∀ j, z j < q) (j : ℕ) :
    ¬ sls_mem q z (sls_omit q z j) := by
  simp [sls_omit_div hz j, sls_omit_mod hz j]

theorem sls_mod_eq_of_not_mem {n : ℕ} (h : ¬ sls_mem q z n) :
    n % q = z (n / q) :=
  not_ne_iff.mp h

/-- 被删的点必是其所在块的删点。 -/
theorem sls_eq_omit_of_not_mem {n : ℕ} (h : ¬ sls_mem q z n) :
    n = sls_omit q z (n / q) := by
  calc n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    _ = q * (n / q) + z (n / q) := by rw [sls_mod_eq_of_not_mem h]
    _ = sls_omit q z (n / q) := rfl

/-- 每整块恰保留 `q - 1` 点。 -/
theorem sls_block_card (hq : 1 ≤ q) (hz : ∀ j, z j < q) (j : ℕ) :
    ((Finset.Ico (q * j) (q * j + q)).filter (sls_mem q z)).card = q - 1 := by
  have hnot : (Finset.Ico (q * j) (q * j + q)).filter (fun n => ¬ sls_mem q z n)
      = {sls_omit q z j} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hlo, hhi⟩, hx⟩
      have hxq : x / q = j := by
        by_contra hne
        have h1 : q * (x / q) ≤ x := Nat.mul_div_le x q
        have h2 : x < q * (x / q) + q := by
          have hd := Nat.div_add_mod x q
          have hm := Nat.mod_lt x (by omega : 0 < q)
          omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hlt' : x / q + 1 ≤ j := by omega
          have h3 : q * (x / q + 1) ≤ q * j := Nat.mul_le_mul_left q hlt'
          have h4 : q * (x / q + 1) = q * (x / q) + q := by ring
          omega
        · have hgt' : j + 1 ≤ x / q := by omega
          have h3 : q * (j + 1) ≤ q * (x / q) := Nat.mul_le_mul_left q hgt'
          have h4 : q * (j + 1) = q * j + q := by ring
          omega
      rw [sls_eq_omit_of_not_mem hx, hxq]
    · rintro rfl
      have hz' := hz j
      refine ⟨⟨?_, ?_⟩, sls_omit_not_mem hz j⟩ <;> unfold sls_omit <;> omega
  have hsum := Finset.card_filter_add_card_filter_not
    (s := Finset.Ico (q * j) (q * j + q)) (sls_mem q z)
  rw [hnot, Finset.card_singleton, Nat.card_Ico] at hsum
  omega

/-- 相邻两点同被删时必跨块（`q ≥ 2` 时同块余数不同）。 -/
theorem sls_div_lt_of_not_mem (hq : 2 ≤ q) {n : ℕ}
    (h1 : ¬ sls_mem q z n) (h2 : ¬ sls_mem q z (n + 1)) :
    n / q < (n + 1) / q := by
  rcases lt_or_eq_of_le (Nat.div_le_div_right (Nat.le_succ n)) with h | h
  · exact h
  · exfalso
    have hr1 := sls_mod_eq_of_not_mem h1
    have hr2 := sls_mod_eq_of_not_mem h2
    rw [← h] at hr2
    have hdvd : q ∣ 1 := by
      have hmod : n + 1 ≡ n [MOD q] := hr2.trans hr1.symm
      have hd := (Nat.modEq_iff_dvd' (Nat.le_succ n)).mp hmod.symm
      simpa using hd
    have hle := Nat.le_of_dvd Nat.one_pos hdvd
    omega

/-- 无三连删：任意三个连续整数至少一个在 `A` 中（2-syndetic）。 -/
theorem sls_no_three_consecutive (hq : 2 ≤ q) (n : ℕ) :
    n ∈ sls_A q z ∨ n + 1 ∈ sls_A q z ∨ n + 2 ∈ sls_A q z := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := sls_div_lt_of_not_mem hq h1 h2
  have e2 : (n + 1) / q < (n + 2) / q :=
    sls_div_lt_of_not_mem hq (n := n + 1) h2
      (by rwa [show n + 1 + 1 = n + 2 from by omega])
  have hup : (n + 2) / q ≤ n / q + 1 := by
    by_contra hc
    push Not at hc
    have hc' : n / q + 2 ≤ (n + 2) / q := by omega
    have h1' : q * (n / q + 2) ≤ q * ((n + 2) / q) := Nat.mul_le_mul_left q hc'
    have h2' : q * ((n + 2) / q) ≤ n + 2 := Nat.mul_div_le _ _
    have h3' : q * (n / q + 2) = q * (n / q) + 2 * q := by ring
    have h4' : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
    have h5' : n % q < q := Nat.mod_lt n (by omega)
    omega
  omega

/-- 长 `N` 区间 `[a, a+N)` 内删去点数。 -/
def sls_omit_count (q : ℕ) (z : ℕ → ℕ) (a N : ℕ) : ℕ :=
  ((Finset.Ico a (a + N)).filter (fun n => ¬ sls_mem q z n)).card

/-- 长 `N` 区间 `[a, a+N)` 内保留点数。 -/
def sls_retain_count (q : ℕ) (z : ℕ → ℕ) (a N : ℕ) : ℕ :=
  ((Finset.Ico a (a + N)).filter (sls_mem q z)).card

theorem sls_div_add_le (hq : 1 ≤ q) (a N : ℕ) :
    (a + N) / q ≤ a / q + N / q + 1 := by
  by_contra hc
  push Not at hc
  have hc' : a / q + N / q + 2 ≤ (a + N) / q := by omega
  have h1 : q * (a / q + N / q + 2) ≤ q * ((a + N) / q) :=
    Nat.mul_le_mul_left q hc'
  have h2 : q * ((a + N) / q) ≤ a + N := Nat.mul_div_le _ _
  have h3 : q * (a / q + N / q + 2) = q * (a / q) + q * (N / q) + 2 * q := by ring
  have ha : a = q * (a / q) + a % q := (Nat.div_add_mod a q).symm
  have hN : N = q * (N / q) + N % q := (Nat.div_add_mod N q).symm
  have ha' : a % q < q := Nat.mod_lt a (by omega)
  have hN' : N % q < q := Nat.mod_lt N (by omega)
  omega

theorem sls_le_div_add (hq : 1 ≤ q) (a N : ℕ) :
    a / q + N / q ≤ (a + N) / q := by
  by_contra hc
  push Not at hc
  have hc' : (a + N) / q + 1 ≤ a / q + N / q := by omega
  have h1 : q * ((a + N) / q + 1) ≤ q * (a / q + N / q) :=
    Nat.mul_le_mul_left q hc'
  have h2 : q * (a / q) ≤ a := Nat.mul_div_le _ _
  have h3 : q * (N / q) ≤ N := Nat.mul_div_le _ _
  have h4 : q * (a / q + N / q) = q * (a / q) + q * (N / q) := by ring
  have h5 : q * ((a + N) / q + 1) = q * ((a + N) / q) + q := by ring
  have h6 : a + N = q * ((a + N) / q) + (a + N) % q :=
    (Nat.div_add_mod _ _).symm
  have h7 : (a + N) % q < q := Nat.mod_lt _ (by omega)
  omega

/-- 区间内删点至多 `N/q + 2` 个：删点按所在块单射。 -/
theorem sls_omit_count_le (hq : 1 ≤ q) (a N : ℕ) :
    sls_omit_count q z a N ≤ N / q + 2 := by
  have hcard : sls_omit_count q z a N
      ≤ (Finset.Ico (a / q) ((a + N) / q + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun n => n / q)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Ico] at hx ⊢
      obtain ⟨⟨hlo, hhi⟩, -⟩ := hx
      exact ⟨Nat.div_le_div_right hlo,
        by have h : x / q ≤ (a + N) / q := Nat.div_le_div_right (by omega); omega⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Ico] at hx hy
      dsimp only at hxy
      rw [sls_eq_omit_of_not_mem hx.2, sls_eq_omit_of_not_mem hy.2, hxy]
  rw [Nat.card_Ico] at hcard
  have hdiv := sls_div_add_le hq a N
  generalize a / q = A at hcard hdiv
  generalize N / q = B at hdiv ⊢
  generalize (a + N) / q = E at hcard hdiv
  omega

/-- 区间内删点至少 `N/q - 1` 个：整块的删点都在区间内。 -/
theorem sls_le_omit_count (hq : 1 ≤ q) (hz : ∀ j, z j < q) (a N : ℕ) :
    N / q ≤ sls_omit_count q z a N + 1 := by
  have hcard : (Finset.Ico (a / q + 1) ((a + N) / q)).card
      ≤ sls_omit_count q z a N := by
    apply Finset.card_le_card_of_injOn (sls_omit q z)
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      obtain ⟨hj1, hj2⟩ := hj
      simp only [Finset.mem_coe, Finset.mem_filter,
        Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, sls_omit_not_mem hz j⟩
      · have h1 : q * (a / q + 1) ≤ q * j := Nat.mul_le_mul_left q hj1
        have h2 : q * (a / q + 1) = q * (a / q) + q := by ring
        have h3 : a = q * (a / q) + a % q := (Nat.div_add_mod a q).symm
        have h4 : a % q < q := Nat.mod_lt a (by omega)
        unfold sls_omit
        omega
      · have hj2' : j + 1 ≤ (a + N) / q := by omega
        have h1 : q * (j + 1) ≤ q * ((a + N) / q) := Nat.mul_le_mul_left q hj2'
        have h2 : q * ((a + N) / q) ≤ a + N := Nat.mul_div_le _ _
        have h3 : q * (j + 1) = q * j + q := by ring
        have h4 := hz j
        unfold sls_omit
        omega
    · intro i _ j _ hij
      have h := congrArg (· / q) hij
      rwa [sls_omit_div hz, sls_omit_div hz] at h
  rw [Nat.card_Ico] at hcard
  have hdiv := sls_le_div_add hq a N
  omega

theorem sls_retain_add_omit (a N : ℕ) :
    sls_retain_count q z a N + sls_omit_count q z a N = N := by
  have h := Finset.card_filter_add_card_filter_not
    (s := Finset.Ico a (a + N)) (sls_mem q z)
  rw [Nat.card_Ico] at h
  unfold sls_retain_count sls_omit_count
  omega

/-- 偏差界：任意长 `N` 区间保留点数与 `pN`（`p = 1 - 1/q`）差至多 2。 -/
theorem sls_discrepancy (hq : 1 ≤ q) (hz : ∀ j, z j < q) (a N : ℕ) :
    |(sls_retain_count q z a N : ℚ) - (1 - 1 / (q : ℚ)) * N| ≤ 2 := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q from hq)
  have hm1 : (sls_omit_count q z a N : ℚ) ≤ ((N / q : ℕ) : ℚ) + 2 := by
    exact_mod_cast sls_omit_count_le hq a N
  have hm2 : ((N / q : ℕ) : ℚ) ≤ sls_omit_count q z a N + 1 := by
    exact_mod_cast sls_le_omit_count hq hz a N
  have hsum : (sls_retain_count q z a N : ℚ) + sls_omit_count q z a N = N := by
    exact_mod_cast sls_retain_add_omit a N
  have hle : ((N / q : ℕ) : ℚ) ≤ N / q := by
    rw [le_div_iff₀ hq0, mul_comm]
    exact_mod_cast Nat.mul_div_le N q
  have hlt : (N : ℚ) / q < ((N / q : ℕ) : ℚ) + 1 := by
    rw [div_lt_iff₀ hq0, mul_comm]
    have h : N < q * (N / q + 1) := by
      have h1 : N = q * (N / q) + N % q := (Nat.div_add_mod N q).symm
      have h2 : N % q < q := Nat.mod_lt N (by omega)
      have h3 : q * (N / q + 1) = q * (N / q) + q := by ring
      omega
    exact_mod_cast h
  have heq : (sls_retain_count q z a N : ℚ) - (1 - 1 / (q : ℚ)) * N
      = N / q - sls_omit_count q z a N := by
    have hq' : (q : ℚ) ≠ 0 := ne_of_gt hq0
    have hr : (sls_retain_count q z a N : ℚ)
        = N - sls_omit_count q z a N := by linarith
    rw [hr]
    field_simp
    ring
  rw [heq, abs_le]
  constructor <;> linarith

/-- 保留比例与 `p` 差至多 `2/N`：下 Banach 密度为 `p` 的定量形式。 -/
theorem sls_density_bound (hq : 1 ≤ q) (hz : ∀ j, z j < q) (a N : ℕ)
    (hN : 1 ≤ N) :
    |(sls_retain_count q z a N : ℚ) / N - (1 - 1 / (q : ℚ))| ≤ 2 / N := by
  have hN0 : (0 : ℚ) < N := by exact_mod_cast (show 0 < N from hN)
  have h := sls_discrepancy hq hz a N
  have heq : (sls_retain_count q z a N : ℚ) / N - (1 - 1 / (q : ℚ))
      = ((sls_retain_count q z a N : ℚ) - (1 - 1 / (q : ℚ)) * N) / N := by
    have hN' : (N : ℚ) ≠ 0 := ne_of_gt hN0
    field_simp
  rw [heq, abs_div, abs_of_pos hN0, div_le_iff₀ hN0,
    div_mul_cancel₀ _ (ne_of_gt hN0)]
  exact h

/-- Bernoulli 不等式一步：`1 - h/q ≤ (1 - 1/q)^h`。 -/
theorem sls_bernoulli (hq : 1 ≤ q) (h : ℕ) :
    1 - (h : ℚ) / q ≤ (1 - 1 / (q : ℚ)) ^ h := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q from hq)
  have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast hq
  have hle : (1 : ℚ) / q ≤ 1 := by
    rw [div_le_one hq0]
    exact hq1
  have hbern := one_add_mul_sub_le_pow (a := 1 - 1 / (q : ℚ)) (by linarith) h
  have heq : (1 : ℚ) + h * ((1 - 1 / (q : ℚ)) - 1) = 1 - h / q := by
    have hq' : (q : ℚ) ≠ 0 := ne_of_gt hq0
    field_simp
    ring
  rwa [heq] at hbern

/-- 有限集在单块内的点至多 `q` 个。 -/
theorem sls_fiber_card_le (hq : 1 ≤ q) (F : Finset ℕ) (j : ℕ) :
    (F.filter (fun x => x / q = j)).card ≤ q := by
  have hsub : F.filter (fun x => x / q = j) ⊆ Finset.Ico (q * j) (q * j + q) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    obtain ⟨-, hxj⟩ := hx
    constructor
    · have h := Nat.mul_div_le x q
      rwa [hxj] at h
    · have h1 : x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
      have h2 : x % q < q := Nat.mod_lt x (by omega)
      rw [hxj] at h1
      omega
  have h := Finset.card_le_card hsub
  rw [Nat.card_Ico] at h
  omega

/-- 第 `j` 块避开 `F` 的删点偏移恰有 `q - h_j` 个，
`h_j = |F ∩ I_j|`。 -/
theorem sls_block_choices (hq : 1 ≤ q) (F : Finset ℕ) (j : ℕ) :
    ((Finset.range q).filter
      (fun c => ∀ x ∈ F, x / q = j → x % q ≠ c)).card
      = q - (F.filter (fun x => x / q = j)).card := by
  set G := (F.filter (fun x => x / q = j)).image (fun x => x % q) with hG
  have hfilter : (Finset.range q).filter
        (fun c => ∀ x ∈ F, x / q = j → x % q ≠ c)
      = Finset.range q \ G := by
    ext c
    simp only [hG, Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff,
      Finset.mem_image]
    constructor
    · rintro ⟨hc, hallow⟩
      refine ⟨hc, ?_⟩
      rintro ⟨x, ⟨hxF, hxj⟩, rfl⟩
      exact hallow x hxF hxj rfl
    · rintro ⟨hc, hnot⟩
      exact ⟨hc, fun x hxF hxj hxc => hnot ⟨x, ⟨hxF, hxj⟩, hxc⟩⟩
  have hGcard : G.card = (F.filter (fun x => x / q = j)).card := by
    rw [hG]
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
    dsimp only at hxy
    have h1 : x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
    have h2 : y = q * (y / q) + y % q := (Nat.div_add_mod y q).symm
    rw [hx.2, hxy] at h1
    rw [hy.2] at h2
    omega
  have hGsub : G ⊆ Finset.range q := by
    intro c hc
    simp only [hG, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
      at hc ⊢
    obtain ⟨x, -, rfl⟩ := hc
    exact Nat.mod_lt x (by omega)
  rw [hfilter, Finset.card_sdiff, Finset.inter_eq_left.mpr hGsub,
    Finset.card_range, hGcard]

/-- 估计 (3) 的确定性乘积界：`∏_j (1 - h_j/q) ≤ p^{|F|}`，
乘积 over 与 `F` 相交的块。 -/
theorem sls_prod_bound (hq : 1 ≤ q) (F : Finset ℕ) :
    ∏ j ∈ F.image (fun x => x / q),
        (1 - ((F.filter (fun x => x / q = j)).card : ℚ) / q)
      ≤ (1 - 1 / (q : ℚ)) ^ F.card := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q from hq)
  calc ∏ j ∈ F.image (fun x => x / q),
          (1 - ((F.filter (fun x => x / q = j)).card : ℚ) / q)
      ≤ ∏ j ∈ F.image (fun x => x / q),
          (1 - 1 / (q : ℚ)) ^ (F.filter (fun x => x / q = j)).card := by
        apply Finset.prod_le_prod₀
        · intro j _
          have hle : ((F.filter (fun x => x / q = j)).card : ℚ) ≤ q := by
            exact_mod_cast sls_fiber_card_le hq F j
          have hdiv : ((F.filter (fun x => x / q = j)).card : ℚ) / q ≤ 1 := by
            rw [div_le_one hq0]
            exact hle
          linarith
        · intro j _
          exact sls_bernoulli hq _
    _ = (1 - 1 / (q : ℚ)) ^ ∑ j ∈ F.image (fun x => x / q),
          (F.filter (fun x => x / q = j)).card :=
        Finset.prod_pow_eq_pow_sum _ _ _
    _ = (1 - 1 / (q : ℚ)) ^ F.card := by
        congr 1
        exact (Finset.card_eq_sum_card_image (fun x => x / q) F).symm

end Sls
