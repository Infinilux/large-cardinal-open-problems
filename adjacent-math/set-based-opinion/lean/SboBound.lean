/-
  集合型置信意见动力学：带初始直径的统一终止界
  （原文 NoUniformTerminationBound.md §2）。

  覆盖范围：n ≥ 2 个 agent、意见在 ℝ^d（d ≥ 1，欧氏范数以
  sbo_norm z = √(Σ_c (z c)^2) 显式写出）、信任关系由对称集合 O 给出
  （j 信任 i 当且仅当 x i - x j ∈ O）、半径 R > 0 的开球含于 O、
  无顽固 agent、每轮更新为信任者（含自身）的算术平均、
  初始两两欧氏距离 ≤ D。结论：存在终止时刻 T，
  (T:ℝ) ≤ 2·d·D·(n-1)·√d/(δ·R) + (n-1) + 1，
  其中 δ = (2n)^{-(n-1)}/(2n-1)（下文写等价式 (1/(2n))^{n-1}/(2n-1)），
  且 ∀ t ≥ T 状态下一步不变。

  路线（原文 §2）：每坐标排序势函数 F = Σ w_i y_i（w_i = (2n)^{-i}，
  y 升序）；前缀亏空 ≥ 0、被边跨越的前缀亏空 ≥ δ；Abel 求和得
  F 增量 ≥ δ·（任一信任边的该坐标差）；非团连通分支
  （等价地存在 a~b、b~c、a≁c 的三元组）轮数
  ≤ 2dD(n-1)√d/(δR)；完全分支轮（信任关系传递）每轮使不同意见数
  至少减一，至多 n-1 轮。

  说明：sbo_pot 用 Tuple.sort 排序实数，实数线性序不可计算，
  故该定义为 noncomputable（Mathlib 定义所迫）；证明中其余选择
  均在命题层使用经典逻辑。
-/
import Mathlib.Tactic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset

/-- 欧氏范数（显式式）。 -/
noncomputable def sbo_norm {d : ℕ} (z : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ c, (z c) ^ 2)

/-- 排序势函数的权 w_i = (2n)^{-i}。 -/
noncomputable def sbo_w (n i : ℕ) : ℝ := (1 / (2 * n : ℝ)) ^ i

/-- 前缀权和 S_k = Σ_{i<k} w_i。 -/
noncomputable def sbo_S (n k : ℕ) : ℝ := ∑ i ∈ range k, sbo_w n i

/-- δ = w_{n-1}/(2n-1) = (2n)^{-(n-1)}/(2n-1)。 -/
noncomputable def sbo_delta (n : ℕ) : ℝ :=
  sbo_w n (n - 1) / (2 * n - 1 : ℝ)

/-- 单坐标排序势函数 F(y) = Σ_i w_i y_{(i)}（y 升序重排）。
    Tuple.sort 依赖实数线性序，故 noncomputable。 -/
noncomputable def sbo_pot {n : ℕ} (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, sbo_w n i * y (Tuple.sort y i)

/-! ## 通用引理 -/

/-- 严格单调的 Fin 映射满足 i ≤ e i（计数论证）。 -/
theorem sbo_le_of_strictMono {k n : ℕ} {e : Fin k → Fin n} (he : StrictMono e)
    (i : Fin k) : (i : ℕ) ≤ (e i : ℕ) := by
  have h1 : (Finset.Iic i).card ≤ (Finset.Iic (e i)).card := by
    apply Finset.card_le_card_of_injOn e
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_Iic] at ha ⊢
      exact he.monotone ha
    · exact he.injective.injOn
  simp only [Fin.card_Iic] at h1
  omega

/-- 底数在 [0,1] 时幂反单调。 -/
theorem sbo_pow_anti {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {a b : ℕ} (h : a ≤ b) :
    r ^ b ≤ r ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  have hk : ∀ k : ℕ, r ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc r ^ k * r ≤ 1 * 1 := by
            apply mul_le_mul ih h1 h0 (by linarith [pow_nonneg h0 k])
        _ = 1 := one_mul 1
  calc r ^ a * r ^ k ≤ r ^ a * 1 :=
        mul_le_mul_of_nonneg_left (hk k) (pow_nonneg h0 a)
    _ = r ^ a := mul_one _

/-- 子集权和不超过同基数前缀权和（权递减）。 -/
theorem sbo_subset_sum_le {n : ℕ} (hn : 2 ≤ n) (s : Finset (Fin n)) :
    ∑ i ∈ s, sbo_w n i ≤ sbo_S n s.card := by
  set e := s.orderEmbOfFin rfl with he
  have hsum : ∑ i ∈ s, sbo_w n i = ∑ k : Fin s.card, sbo_w n (e k) := by
    have h := Finset.sum_image (s := (Finset.univ : Finset (Fin s.card)))
      (f := fun i : Fin n => sbo_w n (i : ℕ)) (g := e) (fun a _ b _ h => e.injective h)
    rw [Finset.image_orderEmbOfFin_univ s rfl] at h
    exact h
  rw [hsum, sbo_S, Finset.sum_range]
  apply Finset.sum_le_sum
  intro k _
  unfold sbo_w
  apply sbo_pow_anti (by positivity)
  · rw [div_le_one (by positivity : (0:ℝ) < 2 * n)]
    exact_mod_cast (by omega : 1 ≤ 2 * n)
  · exact sbo_le_of_strictMono e.strictMono k

/-- Abel 求和：Σ a_k z_k = (Σ a_k) z_{n-1} - Σ_{m=1}^{n-1} (Σ_{k<m} a_k)(z_m - z_{m-1})。 -/
theorem sbo_abel (a z : ℕ → ℝ) : ∀ n, 1 ≤ n →
    ∑ k ∈ range n, a k * z k =
      (∑ k ∈ range n, a k) * z (n - 1) -
        ∑ m ∈ range (n - 1), (∑ k ∈ range (m + 1), a k) * (z (m + 1) - z m) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h := ih hn
      rw [Finset.sum_range_succ, h]
      have h1 : n + 1 - 1 = n := by omega
      rw [h1]
      have h2 : n - 1 + 1 = n := by omega
      have hsum : (∑ m ∈ range n, (∑ k ∈ range (m + 1), a k) * (z (m + 1) - z m)) =
          (∑ m ∈ range (n - 1), (∑ k ∈ range (m + 1), a k) * (z (m + 1) - z m)) +
            (∑ k ∈ range n, a k) * (z n - z (n - 1)) := by
        conv_lhs => rw [← h2]
        rw [Finset.sum_range_succ, h2]
      rw [hsum, Finset.sum_range_succ]
      ring

/-- 几何权和的闭式：S_k·(1-r) = 1 - r^k，r = 1/(2n)。 -/
theorem sbo_S_mul {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    sbo_S n k * (1 - 1 / (2 * n : ℝ)) = 1 - sbo_w n k := by
  have hr : (1 / (2 * n : ℝ)) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (by positivity : (2 * n : ℝ) ≠ 0)]
    have : (2 : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : 2 ≤ 2 * n)
    linarith
  have h := geom_sum_mul (1 / (2 * n : ℝ)) k
  unfold sbo_S sbo_w
  have : (∑ i ∈ range k, (1 / (2 * n : ℝ)) ^ i) * (1 - 1 / (2 * n : ℝ)) =
      -((∑ i ∈ range k, (1 / (2 * n : ℝ)) ^ i) * ((1 / (2 * n : ℝ)) - 1)) := by ring
  rw [this, h]; ring

/-- 权和非负且 S 单调。 -/
theorem sbo_S_mono {n : ℕ} {a b : ℕ} (h : a ≤ b) : sbo_S n a ≤ sbo_S n b := by
  unfold sbo_S
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
  intro i _ _
  unfold sbo_w; positivity

theorem sbo_w_pos {n : ℕ} (hn : 2 ≤ n) (i : ℕ) : 0 < sbo_w n i := by
  unfold sbo_w; positivity

/-- 关键几何估计：(1-1/n)S_n + (1/n)S_{m-1} + δ ≤ S_m（1 ≤ m ≤ n-1）。 -/
theorem sbo_geom_key {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ n - 1) :
    (1 - 1 / n : ℝ) * sbo_S n n + (1 / n) * sbo_S n (m - 1) + sbo_delta n ≤ sbo_S n m := by
  set r : ℝ := 1 / (2 * n) with hr
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hrpos : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one (by positivity : (0:ℝ) < 2 * n)]
    linarith
  have h1r : (0:ℝ) < 1 - r := by
    have : r < 1 := by
      rw [hr, div_lt_one (by positivity : (0:ℝ) < 2 * n)]; linarith
    linarith
  -- 两边乘 (1-r) 后用闭式
  suffices h : ((1 - 1 / n : ℝ) * sbo_S n n + (1 / n) * sbo_S n (m - 1) + sbo_delta n)
      * (1 - r) ≤ sbo_S n m * (1 - r) by
    exact le_of_mul_le_mul_right h h1r
  have e1 := sbo_S_mul hn n
  have e2 := sbo_S_mul hn (m - 1)
  have e3 := sbo_S_mul hn m
  -- δ(1-r) = r^n
  have hδ : sbo_delta n * (1 - r) = r ^ n := by
    unfold sbo_delta sbo_w
    rw [hr]
    have hne : (2 * (n : ℝ) - 1) ≠ 0 := by linarith
    have hpow : (1 / (2 * (n : ℝ))) ^ (n - 1) = (2 * n) * (1 / (2 * (n : ℝ))) ^ n := by
      have hstep : (1 / (2 * (n : ℝ))) ^ n =
          (1 / (2 * (n : ℝ))) ^ (n - 1) * (1 / (2 * (n : ℝ))) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      rw [hstep]; field_simp
    rw [hpow]
    field_simp
  -- r^{m-1} = 2n·r^m
  have hrm : sbo_w n (m - 1) = 2 * n * sbo_w n m := by
    unfold sbo_w
    have hstep : (1 / (2 * (n : ℝ))) ^ m =
        (1 / (2 * (n : ℝ))) ^ (m - 1) * (1 / (2 * (n : ℝ))) := by
      rw [← pow_succ, Nat.sub_add_cancel hm1]
    rw [hstep]; field_simp
  have hle : r ^ n ≤ r ^ m := sbo_pow_anti hrpos.le hr1 (by omega)
  have hdiv : r ^ n / n ≤ r ^ m := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
    nlinarith [hle, pow_pos hrpos m, hnR]
  have hw : sbo_w n m = r ^ m := rfl
  have hwn : sbo_w n n = r ^ n := rfl
  have c1 : ((1 - 1 / n : ℝ) * sbo_S n n) * (1 - r) = (1 - 1 / n) * (1 - r ^ n) := by
    have : sbo_S n n * (1 - r) = 1 - r ^ n := by rw [hr]; exact e1
    calc ((1 - 1 / n : ℝ) * sbo_S n n) * (1 - r)
        = (1 - 1 / n) * (sbo_S n n * (1 - r)) := by ring
      _ = (1 - 1 / n) * (1 - r ^ n) := by rw [this]
  have c2 : ((1 / n : ℝ) * sbo_S n (m - 1)) * (1 - r) =
      (1 / n) * (1 - sbo_w n (m - 1)) := by
    have : sbo_S n (m - 1) * (1 - r) = 1 - sbo_w n (m - 1) := by rw [hr]; exact e2
    calc ((1 / n : ℝ) * sbo_S n (m - 1)) * (1 - r)
        = (1 / n) * (sbo_S n (m - 1) * (1 - r)) := by ring
      _ = (1 / n) * (1 - sbo_w n (m - 1)) := by rw [this]
  have c3 : sbo_S n m * (1 - r) = 1 - r ^ m := by rw [hr]; exact e3
  have c4 : (1 / n : ℝ) * sbo_w n (m - 1) = 2 * r ^ m := by
    rw [hrm, hw]; field_simp
  have hexp : ((1 - 1 / n : ℝ) * sbo_S n n + (1 / n) * sbo_S n (m - 1) + sbo_delta n)
      * (1 - r) =
      (1 - 1 / n) * (1 - r ^ n) + (1 / n) * (1 - sbo_w n (m - 1)) + r ^ n := by
    rw [add_mul, add_mul, c1, c2, hδ]
  rw [hexp, c3]
  have hexp2 : (1 - 1 / n : ℝ) * (1 - r ^ n) = 1 - r ^ n - 1 / n + r ^ n / n := by
    field_simp; ring
  have hexp3 : (1 / n : ℝ) * (1 - sbo_w n (m - 1)) = 1 / n - 2 * r ^ m := by
    rw [mul_sub, c4]; ring
  rw [hexp2, hexp3]
  linarith [hdiv]

/-- 前缀亏空引理：A 为行随机平均矩阵（非零元 ≥ 1/n、对角非零、
    支集对称），tw 为权 w 的重排，U 为真非空子集。则
    Σ_{i∈U} v_i ≤ S_{|U|}，且有边跨越 U 时亏空至少 δ，
    其中 v_i = Σ_j tw_j A_{ji}。 -/
theorem sbo_prefix {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Fin n → ℝ}
    {tw : Fin n → ℝ} {τ : Equiv.Perm (Fin n)}
    (htw : ∀ j, tw j = sbo_w n (τ j))
    (hA0 : ∀ j i, 0 ≤ A j i) (hArow : ∀ j, ∑ i, A j i = 1)
    (hAmin : ∀ j i, A j i = 0 ∨ 1 / (n : ℝ) ≤ A j i)
    (hAdiag : ∀ j, A j j ≠ 0)
    (hAsym : ∀ j i, A j i ≠ 0 → A i j ≠ 0)
    (U : Finset (Fin n)) (hU0 : 0 < U.card) (hUn : U.card < n) :
    (∑ i ∈ U, ∑ j, tw j * A j i) ≤ sbo_S n U.card -
      (if ∃ p ∈ U, ∃ q ∉ U, A p q ≠ 0 then sbo_delta n else 0) := by
  classical
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  -- a_j = 行 j 落在 U 内的质量
  set a : Fin n → ℝ := fun j => ∑ i ∈ U, A j i with ha
  have hP : (∑ i ∈ U, ∑ j, tw j * A j i) = ∑ j, tw j * a j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  have htwpos : ∀ j, 0 < tw j := fun j => htw j ▸ sbo_w_pos hn _
  have hsumtw : ∑ j, tw j = sbo_S n n := by
    have h1 : ∑ j, tw j = ∑ i : Fin n, sbo_w n i := by
      simp_rw [htw]
      exact Equiv.sum_comp τ (fun i : Fin n => sbo_w n i)
    rw [h1, sbo_S, Finset.sum_range]
  have hsubset : ∀ s : Finset (Fin n), ∑ j ∈ s, tw j ≤ sbo_S n s.card := by
    intro s
    have h1 : ∑ j ∈ s, tw j = ∑ i ∈ s.image τ, sbo_w n i := by
      rw [Finset.sum_image (fun x _ y _ h => τ.injective h)]
      apply Finset.sum_congr rfl
      intro j _
      exact htw j
    rw [h1]
    have h2 := sbo_subset_sum_le hn (s.image τ)
    rwa [Finset.card_image_of_injective _ τ.injective] at h2
  have ha1 : ∀ j, (∀ i ∉ U, A j i = 0) → a j = 1 := by
    intro j hj
    have : a j = ∑ i, A j i :=
      Finset.sum_subset (Finset.subset_univ U) (fun i _ hi => hj i hi)
    rw [this, hArow]
  have ha0 : ∀ j, (∀ i ∈ U, A j i = 0) → a j = 0 := by
    intro j hj
    exact Finset.sum_eq_zero hj
  have hale : ∀ j, a j ≤ 1 := by
    intro j
    calc a j ≤ ∑ i, A j i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
            (fun i _ _ => hA0 j i)
      _ = 1 := hArow j
  by_cases hcross : ∃ p ∈ U, ∃ q ∉ U, A p q ≠ 0
  · rw [if_pos hcross]
    obtain ⟨p, hpU, q, hqU, hpq⟩ := hcross
    -- H = 支集含于 U 的行
    set H : Finset (Fin n) := Finset.univ.filter (fun j => ∀ i ∉ U, A j i = 0) with hH
    have hHsub : H ⊆ U := by
      intro j hj
      by_contra hjU
      have hjH : ∀ i ∉ U, A j i = 0 := by
        simpa [hH] using hj
      exact hAdiag j (hjH j hjU)
    have hpH : p ∉ H := by
      simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
      exact ⟨q, hqU, hpq⟩
    have hHcard : H.card ≤ U.card - 1 := by
      have hlt : H.card < U.card :=
        Finset.card_lt_card ⟨hHsub, fun hsub => hpH (hsub hpU)⟩
      omega
    -- 每行 a_j 的上界
    have habound : ∀ j, tw j * a j ≤
        (if j ∈ H then tw j else tw j * (1 - 1 / n)) := by
      intro j
      by_cases hj : j ∈ H
      · rw [if_pos hj]
        have hjH : ∀ i ∉ U, A j i = 0 := by simpa [hH] using hj
        rw [ha1 j hjH, mul_one]
      · rw [if_neg hj]
        have hex : ∃ i ∉ U, A j i ≠ 0 := by
          by_contra hcon
          push_neg at hcon
          exact hj (by rw [hH]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcon⟩)
        obtain ⟨i, hiU, hiA⟩ := hex
        have hAi : 1 / (n : ℝ) ≤ A j i := by
          rcases hAmin j i with h | h
          · exact absurd h hiA
          · exact h
        have hcompl : 1 / (n : ℝ) ≤ ∑ i ∈ Uᶜ, A j i :=
          le_trans hAi (Finset.single_le_sum (fun i _ => hA0 j i)
            (Finset.mem_compl.mpr hiU))
        have hsplit : a j + ∑ i ∈ Uᶜ, A j i = 1 := by
          have h := Finset.sum_add_sum_compl U (A j)
          rw [hArow] at h
          exact h
        have haj : a j ≤ 1 - 1 / n := by linarith
        exact mul_le_mul_of_nonneg_left haj (htwpos j).le
    have hPle : ∑ j, tw j * a j ≤
        (1 - 1 / n : ℝ) * sbo_S n n + (1 / n) * sbo_S n (U.card - 1) := by
      have h1 : ∑ j, tw j * a j ≤ ∑ j, (if j ∈ H then tw j else tw j * (1 - 1 / n)) :=
        Finset.sum_le_sum fun j _ => habound j
      have h2 : ∑ j, (if j ∈ H then tw j else tw j * (1 - 1 / n)) =
          (1 - 1 / n : ℝ) * (∑ j, tw j) + (1 / n) * (∑ j ∈ H, tw j) := by
        rw [← Finset.sum_add_sum_compl H
          (fun j => if j ∈ H then tw j else tw j * (1 - 1 / n))]
        have e1 : ∑ j ∈ H, (if j ∈ H then tw j else tw j * (1 - 1 / n)) =
            ∑ j ∈ H, tw j :=
          Finset.sum_congr rfl fun j hj => if_pos hj
        have e2 : ∑ j ∈ Hᶜ, (if j ∈ H then tw j else tw j * (1 - 1 / n)) =
            (1 - 1 / n : ℝ) * ∑ j ∈ Hᶜ, tw j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [if_neg (Finset.mem_compl.mp hj)]; ring
        have e3 : ∑ j ∈ Hᶜ, tw j = (∑ j, tw j) - ∑ j ∈ H, tw j := by
          have h := Finset.sum_add_sum_compl H tw
          linarith
        rw [e1, e2, e3]
        field_simp
        ring
      have h3 : (1 / n : ℝ) * (∑ j ∈ H, tw j) ≤ (1 / n) * sbo_S n (U.card - 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans (hsubset H) (sbo_S_mono hHcard)
      rw [hsumtw] at h2
      linarith [h1, h2.le, h3]
    have hgeom := sbo_geom_key hn hU0 (by omega : U.card ≤ n - 1)
    rw [hP]
    linarith [hPle, hgeom]
  · rw [if_neg hcross, sub_zero, hP]
    push_neg at hcross
    have hPU : ∑ j, tw j * a j = ∑ j ∈ U, tw j := by
      rw [← Finset.sum_add_sum_compl U (fun j => tw j * a j)]
      have e1 : ∑ j ∈ U, tw j * a j = ∑ j ∈ U, tw j := by
        apply Finset.sum_congr rfl
        intro j hj
        have : a j = 1 := ha1 j (fun i hi => by
          by_contra hne
          exact hne (hcross j hj i hi))
        rw [this, mul_one]
      have e2 : ∑ j ∈ Uᶜ, tw j * a j = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjU : j ∉ U := Finset.mem_compl.mp hj
        have : a j = 0 := ha0 j (fun i hi => by
          by_contra hne
          exact hAsym j i hne (hcross i hi j hjU))
        rw [this, mul_zero]
      rw [e1, e2, add_zero]
    rw [hPU]
    exact hsubset U

/-- 伸缩求和。 -/
theorem sbo_telescop {G : Type*} [AddCommGroup G] (z : ℕ → G) {a b : ℕ} (h : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, (z (m + 1) - z m) = z b - z a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    simp [this]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with hlt | hge
    · have hab : a ≤ b := by omega
      rw [Finset.sum_Ico_succ_top hab, ih hab]
      abel
    · have : a = b + 1 := by omega
      simp [this]

/-- 单坐标势函数增量：F 不减，且对任一信任边 p~q，
    F 增量 ≥ δ·|y_p - y_q|（原文 Abel 求和论证）。 -/
theorem sbo_pot_step {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Fin n → ℝ}
    (hA0 : ∀ j i, 0 ≤ A j i) (hArow : ∀ j, ∑ i, A j i = 1)
    (hAmin : ∀ j i, A j i = 0 ∨ 1 / (n : ℝ) ≤ A j i)
    (hAdiag : ∀ j, A j j ≠ 0)
    (hAsym : ∀ j i, A j i ≠ 0 → A i j ≠ 0)
    (y : Fin n → ℝ) :
    0 ≤ sbo_pot (fun j => ∑ i, A j i * y i) - sbo_pot y ∧
    ∀ p q, A p q ≠ 0 →
      sbo_delta n * |y p - y q| ≤ sbo_pot (fun j => ∑ i, A j i * y i) - sbo_pot y := by
  classical
  set y' : Fin n → ℝ := fun j => ∑ i, A j i * y i with hy'
  set σ : Equiv.Perm (Fin n) := Tuple.sort y with hσ
  set τs : Equiv.Perm (Fin n) := Tuple.sort y' with hτs
  -- 新排序赋予旧行 j 的权 tw_j，及 v_i = Σ_j tw_j A_{ji}
  set tw : Fin n → ℝ := fun j => sbo_w n (τs.symm j) with htwdef
  set v : Fin n → ℝ := fun i => ∑ j, tw j * A j i with hvdef
  -- 排序后的旧值 z 与系数 u（延拓到 ℕ）
  set z : ℕ → ℝ := fun k => if h : k < n then y (σ ⟨k, h⟩) else 0 with hzdef
  set u : ℕ → ℝ := fun k => if h : k < n then v (σ ⟨k, h⟩) else 0 with hudef
  have hzlt : ∀ k (h : k < n), z k = y (σ ⟨k, h⟩) := fun k h => dif_pos h
  have hult : ∀ k (h : k < n), u k = v (σ ⟨k, h⟩) := fun k h => dif_pos h
  have hmono : Monotone (y ∘ σ) := Tuple.monotone_sort y
  have hgap : ∀ m, m + 1 < n → 0 ≤ z (m + 1) - z m := by
    intro m hm
    rw [hzlt _ hm, hzlt _ (by omega)]
    have hle : (⟨m, by omega⟩ : Fin n) ≤ ⟨m + 1, hm⟩ := by
      simp [Fin.mk_le_mk]
    have := hmono hle
    simp only [Function.comp_apply] at this
    linarith
  -- F(y) 与 F(y') 的展开
  have hF : sbo_pot y = ∑ k ∈ range n, sbo_w n k * z k := by
    unfold sbo_pot
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [hzlt k k.2]
  have hF' : sbo_pot y' = ∑ k ∈ range n, u k * z k := by
    have step1 : sbo_pot y' = ∑ j, tw j * y' j := by
      unfold sbo_pot
      have h : ∀ k : Fin n, sbo_w n k * y' (τs k) = tw (τs k) * y' (τs k) := by
        intro k
        congr 1
        simp [htwdef]
      rw [Finset.sum_congr rfl (fun k _ => h k)]
      exact Equiv.sum_comp τs (fun j => tw j * y' j)
    have step2 : ∑ j, tw j * y' j = ∑ i, v i * y i := by
      have e1 : ∀ j, tw j * y' j = ∑ i, tw j * (A j i * y i) := by
        intro j
        simp only [hy']
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun j _ => e1 j), Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hvdef]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have step3 : ∑ i, v i * y i = ∑ k ∈ range n, u k * z k := by
      have h : ∑ i, v i * y i = ∑ k : Fin n, v (σ k) * y (σ k) :=
        (Equiv.sum_comp σ (fun i => v i * y i)).symm
      rw [h, Finset.sum_range]
      apply Finset.sum_congr rfl
      intro k _
      rw [hult k k.2, hzlt k k.2]
    rw [step1, step2, step3]
  -- 系数总和相等
  have htotal : ∑ k ∈ range n, u k = ∑ k ∈ range n, sbo_w n k := by
    have h1 : ∑ k ∈ range n, u k = ∑ i, v i := by
      have h : ∑ i, v i = ∑ k : Fin n, v (σ k) :=
        (Equiv.sum_comp σ v).symm
      rw [h, Finset.sum_range]
      apply Finset.sum_congr rfl
      intro k _
      rw [hult k k.2]
    have h2 : ∑ i, v i = ∑ j, tw j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, hArow j, mul_one]
    have h3 : ∑ j, tw j = ∑ k ∈ range n, sbo_w n k := by
      have h : ∑ j, tw j = ∑ k : Fin n, sbo_w n k := by
        have heq : ∀ j, tw j = sbo_w n (τs.symm j) := fun j => rfl
        simp_rw [heq]
        exact Equiv.sum_comp τs.symm (fun k : Fin n => sbo_w n k)
      rw [h, Finset.sum_range]
    rw [h1, h2, h3]
  -- 前缀亏空 D_m = Σ_{k<m}(w_k - u_k)
  set Dd : ℕ → ℝ := fun m => ∑ k ∈ range m, (sbo_w n k - u k) with hDd
  have hdef : ∀ m, 1 ≤ m → m ≤ n - 1 → 0 ≤ Dd m ∧
      ∀ p q, A p q ≠ 0 → (σ.symm p : ℕ) < m → m ≤ (σ.symm q : ℕ) →
        sbo_delta n ≤ Dd m := by
    intro m hm1 hmn
    have hmn' : m < n := by omega
    -- U = 旧排序前 m 个 agent
    set U : Finset (Fin n) :=
      Finset.univ.image (fun k : Fin m => σ ⟨k, lt_of_lt_of_le k.2 (by omega)⟩) with hUdef
    have hUcard : U.card = m := by
      rw [hUdef, Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h1 : (⟨a, lt_of_lt_of_le a.2 (by omega)⟩ : Fin n) =
            ⟨b, lt_of_lt_of_le b.2 (by omega)⟩ := σ.injective hab
        exact Fin.ext (by simpa using congrArg Fin.val h1)
    have hUmem : ∀ i, i ∈ U ↔ (σ.symm i : ℕ) < m := by
      intro i
      constructor
      · intro hi
        simp only [hUdef, Finset.mem_image, Finset.mem_univ, true_and] at hi
        obtain ⟨k, hk⟩ := hi
        have : σ.symm i = ⟨k, lt_of_lt_of_le k.2 (by omega)⟩ := by
          rw [← hk]; simp
        rw [this]; exact k.2
      · intro hi
        simp only [hUdef, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨⟨σ.symm i, hi⟩, ?_⟩
        have : (⟨(⟨σ.symm i, hi⟩ : Fin m), lt_of_lt_of_le hi (by omega)⟩ : Fin n) =
            σ.symm i := Fin.eta _ _
        rw [this]
        exact σ.apply_symm_apply i
    have hsumU : ∑ i ∈ U, v i = ∑ k ∈ range m, u k := by
      rw [hUdef, Finset.sum_image]
      · rw [Finset.sum_range]
        apply Finset.sum_congr rfl
        intro k _
        rw [hult k (by omega : k.1 < n)]
      · intro a _ b _ hab
        have h1 : (⟨a, lt_of_lt_of_le a.2 (by omega)⟩ : Fin n) =
            ⟨b, lt_of_lt_of_le b.2 (by omega)⟩ := σ.injective hab
        exact Fin.ext (by simpa using congrArg Fin.val h1)
    have hpre := sbo_prefix hn (A := A) (tw := tw) (τ := τs.symm)
      (fun j => rfl) hA0 hArow hAmin hAdiag hAsym U
      (by rw [hUcard]; omega) (by rw [hUcard]; omega)
    rw [hUcard] at hpre
    have hsumv : (∑ i ∈ U, ∑ j, tw j * A j i) = ∑ k ∈ range m, u k := hsumU
    rw [hsumv] at hpre
    have hDd_eq : Dd m = sbo_S n m - ∑ k ∈ range m, u k := by
      rw [hDd]
      simp only []
      rw [Finset.sum_sub_distrib]
      rfl
    constructor
    · by_cases hc : ∃ p ∈ U, ∃ q ∉ U, A p q ≠ 0
      · rw [if_pos hc] at hpre
        have hδ : 0 ≤ sbo_delta n := by
          unfold sbo_delta
          apply div_nonneg (sbo_w_pos hn _).le
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        rw [hDd_eq]; linarith
      · rw [if_neg hc, sub_zero] at hpre
        rw [hDd_eq]; linarith
    · intro p q hpq hpm hmq
      have hpU : p ∈ U := (hUmem p).mpr hpm
      have hqU : q ∉ U := fun h => by
        have := (hUmem q).mp h
        omega
      rw [if_pos ⟨p, hpU, q, hqU, hpq⟩] at hpre
      rw [hDd_eq]; linarith
  -- Abel 求和给出增量展开
  have hinc : sbo_pot y' - sbo_pot y =
      ∑ m ∈ range (n - 1), Dd (m + 1) * (z (m + 1) - z m) := by
    have habel := sbo_abel (fun k => sbo_w n k - u k) z n (by omega)
    have hsum0 : ∑ k ∈ range n, (sbo_w n k - u k) = 0 := by
      rw [Finset.sum_sub_distrib, ← htotal, sub_self]
    rw [hsum0, zero_mul, zero_sub] at habel
    rw [hF', hF]
    have hdiff : (∑ k ∈ range n, u k * z k) - ∑ k ∈ range n, sbo_w n k * z k =
        -∑ k ∈ range n, (sbo_w n k - u k) * z k := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hdiff, habel, neg_neg]
  have hterm : ∀ m ∈ range (n - 1), 0 ≤ Dd (m + 1) * (z (m + 1) - z m) := by
    intro m hm
    rw [Finset.mem_range] at hm
    exact mul_nonneg (hdef (m + 1) (by omega) (by omega)).1
      (hgap m (by omega))
  constructor
  · rw [hinc]
    exact Finset.sum_nonneg hterm
  · -- 边下界：先证秩小到秩大方向
    have hedge : ∀ p q, A p q ≠ 0 → (σ.symm p : ℕ) ≤ (σ.symm q : ℕ) →
        sbo_delta n * (y q - y p) ≤ sbo_pot y' - sbo_pot y := by
      intro p q hpq hrank
      set rp := (σ.symm p : ℕ) with hrp
      set rq := (σ.symm q : ℕ) with hrq
      have hrpn : rp < n := (σ.symm p).2
      have hrqn : rq < n := (σ.symm q).2
      have hzrp : z rp = y p := by
        rw [hzlt rp hrpn]
        congr 1
        have : (⟨rp, hrpn⟩ : Fin n) = σ.symm p := Fin.eta _ _
        rw [this]
        exact σ.apply_symm_apply p
      have hzrq : z rq = y q := by
        rw [hzlt rq hrqn]
        congr 1
        have : (⟨rq, hrqn⟩ : Fin n) = σ.symm q := Fin.eta _ _
        rw [this]
        exact σ.apply_symm_apply q
      calc sbo_delta n * (y q - y p)
          = ∑ m ∈ Finset.Ico rp rq, sbo_delta n * (z (m + 1) - z m) := by
            rw [← Finset.mul_sum, sbo_telescop z hrank, hzrp, hzrq]
        _ ≤ ∑ m ∈ Finset.Ico rp rq, Dd (m + 1) * (z (m + 1) - z m) := by
            apply Finset.sum_le_sum
            intro m hm
            rw [Finset.mem_Ico] at hm
            have hD : sbo_delta n ≤ Dd (m + 1) :=
              (hdef (m + 1) (by omega) (by omega)).2 p q hpq (by omega) (by omega)
            exact mul_le_mul_of_nonneg_right hD (hgap m (by omega))
        _ ≤ ∑ m ∈ range (n - 1), Dd (m + 1) * (z (m + 1) - z m) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro m hm
              rw [Finset.mem_Ico] at hm
              rw [Finset.mem_range]
              omega
            · intro m hm _
              exact hterm m hm
        _ = sbo_pot y' - sbo_pot y := hinc.symm
    intro p q hpq
    rcases le_total (σ.symm p : ℕ) (σ.symm q : ℕ) with h | h
    · have hle := hedge p q hpq h
      have hgap' : 0 ≤ y q - y p := by
        have hmono' := hmono (show σ.symm p ≤ σ.symm q from h)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono'
        linarith
      rw [abs_of_nonpos (by linarith : y p - y q ≤ 0), neg_sub]
      exact hle
    · have hle := hedge q p (hAsym p q hpq) h
      have hgap' : 0 ≤ y p - y q := by
        have hmono' := hmono (show σ.symm q ≤ σ.symm p from h)
        simp only [Function.comp_apply, Equiv.apply_symm_apply] at hmono'
        linarith
      rw [abs_of_nonneg hgap']
      exact hle

/-! ## 动力学定义 -/

open Classical

/-- j 信任 i：x i - x j ∈ O。 -/
def sbo_trust {n d : ℕ} (O : Set (Fin d → ℝ)) (x : Fin n → Fin d → ℝ)
    (j i : Fin n) : Prop :=
  x i - x j ∈ O

/-- 一轮更新：信任者（含自身）算术平均。信任谓词不可判定，
    故 noncomputable（经典逻辑）。 -/
noncomputable def sbo_step {n d : ℕ} (O : Set (Fin d → ℝ))
    (x : Fin n → Fin d → ℝ) (j : Fin n) : Fin d → ℝ :=
  ((Finset.univ.filter (sbo_trust O x j)).card : ℝ)⁻¹ •
    ∑ i ∈ Finset.univ.filter (sbo_trust O x j), x i

/-- 平均矩阵 A_{ji}。 -/
noncomputable def sbo_A {n d : ℕ} (O : Set (Fin d → ℝ))
    (x : Fin n → Fin d → ℝ) (j i : Fin n) : ℝ :=
  if sbo_trust O x j i then
    ((Finset.univ.filter (sbo_trust O x j)).card : ℝ)⁻¹
  else 0

/-- 总势函数 Φ = Σ_c F_c。 -/
noncomputable def sbo_Phi {n d : ℕ} (x : Fin n → Fin d → ℝ) : ℝ :=
  ∑ c, sbo_pot (fun i => x i c)

/-- 不同意见数。 -/
noncomputable def sbo_K {n d : ℕ} (x : Fin n → Fin d → ℝ) : ℕ :=
  (Finset.univ.image x).card

/-- 非团连通分支的存在等价于存在 a~b、b~c、a≁c。 -/
def sbo_bad {n d : ℕ} (O : Set (Fin d → ℝ)) (x : Fin n → Fin d → ℝ) : Prop :=
  ∃ a b c, sbo_trust O x a b ∧ sbo_trust O x b c ∧ ¬ sbo_trust O x a c

variable {n d : ℕ} {O : Set (Fin d → ℝ)} {R : ℝ} {x : Fin n → Fin d → ℝ}

theorem sbo_norm_zero : sbo_norm (0 : Fin d → ℝ) = 0 := by
  simp [sbo_norm]

theorem sbo_trust_self (hOball : ∀ z, sbo_norm z < R → z ∈ O) (hR : 0 < R)
    (j : Fin n) : sbo_trust O x j j := by
  have h : x j - x j = 0 := sub_self _
  unfold sbo_trust
  rw [h]
  exact hOball 0 (by rw [sbo_norm_zero]; exact hR)

theorem sbo_trust_symm (hOsym : ∀ z ∈ O, -z ∈ O) {j i : Fin n}
    (h : sbo_trust O x j i) : sbo_trust O x i j := by
  have h2 := hOsym _ h
  rwa [neg_sub] at h2

theorem sbo_neighbors_card_pos (hOball : ∀ z, sbo_norm z < R → z ∈ O)
    (hR : 0 < R) (j : Fin n) :
    0 < (Finset.univ.filter (sbo_trust O x j)).card :=
  Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, sbo_trust_self hOball hR j⟩⟩

theorem sbo_A_nonneg (j i : Fin n) : 0 ≤ sbo_A O x j i := by
  unfold sbo_A
  split_ifs
  · positivity
  · exact le_refl 0

theorem sbo_A_row (hOball : ∀ z, sbo_norm z < R → z ∈ O) (hR : 0 < R)
    (j : Fin n) : ∑ i, sbo_A O x j i = 1 := by
  unfold sbo_A
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by
    exact_mod_cast (sbo_neighbors_card_pos hOball hR j).ne')

theorem sbo_A_min (hOball : ∀ z, sbo_norm z < R → z ∈ O) (hR : 0 < R)
    (j i : Fin n) : sbo_A O x j i = 0 ∨ 1 / (n : ℝ) ≤ sbo_A O x j i := by
  unfold sbo_A
  by_cases h : sbo_trust O x j i
  · rw [if_pos h]
    right
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le
    · exact_mod_cast sbo_neighbors_card_pos hOball hR j
    · have hle : (Finset.univ.filter (sbo_trust O x j)).card ≤ n := by
        calc _ ≤ Finset.univ.card := Finset.card_filter_le _ _
          _ = n := Finset.card_fin n
      exact_mod_cast hle
  · rw [if_neg h]; exact Or.inl rfl

theorem sbo_A_diag (hOball : ∀ z, sbo_norm z < R → z ∈ O) (hR : 0 < R)
    (j : Fin n) : sbo_A O x j j ≠ 0 := by
  unfold sbo_A
  rw [if_pos (sbo_trust_self hOball hR j)]
  exact inv_ne_zero (by
    exact_mod_cast (sbo_neighbors_card_pos hOball hR j).ne')

theorem sbo_A_symm (hOsym : ∀ z ∈ O, -z ∈ O) {j i : Fin n}
    (h : sbo_A O x j i ≠ 0) : sbo_A O x i j ≠ 0 := by
  have ht : sbo_trust O x j i := by
    by_contra hcon
    exact h (by unfold sbo_A; rw [if_neg hcon])
  have ht2 := sbo_trust_symm hOsym ht
  unfold sbo_A
  rw [if_pos ht2]
  exact inv_ne_zero (by
    have hpos : 0 < (Finset.univ.filter (sbo_trust O x i)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ht2⟩⟩
    exact_mod_cast hpos.ne')

theorem sbo_step_coord (j : Fin n) (c : Fin d) :
    sbo_step O x j c = ∑ i, sbo_A O x j i * x i c := by
  unfold sbo_step sbo_A
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  have hRHS : (∑ i, (if sbo_trust O x j i then
        ((Finset.univ.filter (sbo_trust O x j)).card : ℝ)⁻¹ else 0) * x i c) =
      ∑ i, if sbo_trust O x j i then
        ((Finset.univ.filter (sbo_trust O x j)).card : ℝ)⁻¹ * x i c else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : sbo_trust O x j i <;> simp [h]
  rw [hRHS, Finset.sum_filter]

theorem sbo_step_eq_of_neighbor_eq {i j : Fin n}
    (h : ∀ k, sbo_trust O x i k ↔ sbo_trust O x j k) :
    sbo_step O x i = sbo_step O x j := by
  unfold sbo_step
  have hfilter : Finset.univ.filter (sbo_trust O x i) =
      Finset.univ.filter (sbo_trust O x j) :=
    Finset.filter_congr (fun k _ => h k)
  rw [hfilter]

theorem sbo_step_eq_of_eq {i j : Fin n} (h : x i = x j) :
    sbo_step O x i = sbo_step O x j := by
  apply sbo_step_eq_of_neighbor_eq
  intro k
  unfold sbo_trust
  rw [h]

/-- 总势函数一步增量：非负，且 ≥ δ·任一信任边的任一坐标差。 -/
theorem sbo_Phi_step (hn : 2 ≤ n) (hOsym : ∀ z ∈ O, -z ∈ O)
    (hOball : ∀ z, sbo_norm z < R → z ∈ O) (hR : 0 < R) :
    0 ≤ sbo_Phi (sbo_step O x) - sbo_Phi x ∧
    ∀ p q, sbo_trust O x p q → ∀ c,
      sbo_delta n * |x p c - x q c| ≤ sbo_Phi (sbo_step O x) - sbo_Phi x := by
  have hcoord : ∀ c, 0 ≤ sbo_pot (fun i => sbo_step O x i c) -
        sbo_pot (fun i => x i c) ∧
      ∀ p q, sbo_trust O x p q →
        sbo_delta n * |x p c - x q c| ≤
          sbo_pot (fun i => sbo_step O x i c) - sbo_pot (fun i => x i c) := by
    intro c
    have hfun : (fun i => sbo_step O x i c) =
        fun j => ∑ i, sbo_A O x j i * x i c :=
      funext fun j => sbo_step_coord j c
    rw [hfun]
    have hApq : ∀ p q, sbo_trust O x p q → sbo_A O x p q ≠ 0 := by
      intro p q hpq
      unfold sbo_A
      rw [if_pos hpq]
      exact inv_ne_zero (by
        have hpos : 0 < (Finset.univ.filter (sbo_trust O x p)).card :=
          Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpq⟩⟩
        exact_mod_cast hpos.ne')
    have h := sbo_pot_step hn (A := sbo_A O x)
      (fun j i => sbo_A_nonneg j i) (fun j => sbo_A_row hOball hR j)
      (fun j i => sbo_A_min hOball hR j i) (fun j => sbo_A_diag hOball hR j)
      (fun j i hij => sbo_A_symm hOsym hij) (fun i => x i c)
    exact ⟨h.1, fun p q hpq => h.2 p q (hApq p q hpq)⟩
  have hdiff : sbo_Phi (sbo_step O x) - sbo_Phi x =
      ∑ c, (sbo_pot (fun i => sbo_step O x i c) - sbo_pot (fun i => x i c)) := by
    unfold sbo_Phi
    rw [← Finset.sum_sub_distrib]
  constructor
  · rw [hdiff]
    exact Finset.sum_nonneg fun c _ => (hcoord c).1
  · intro p q hpq c
    rw [hdiff]
    exact le_trans ((hcoord c).2 p q hpq)
      (Finset.single_le_sum (fun c' _ => (hcoord c').1) (Finset.mem_univ c))

/-- 坐标绝对值不超过欧氏范数。 -/
theorem sbo_abs_le_norm (z : Fin d → ℝ) (c : Fin d) : |z c| ≤ sbo_norm z := by
  unfold sbo_norm
  apply Real.le_sqrt_of_sq_le
  calc |z c| ^ 2 = (z c) ^ 2 := sq_abs _
    _ ≤ ∑ c', (z c') ^ 2 :=
        Finset.single_le_sum (fun c' _ => sq_nonneg _) (Finset.mem_univ c)

/-- 某坐标至少达到范数的 1/√d。 -/
theorem sbo_exists_coord (hd : 1 ≤ d) (z : Fin d → ℝ) :
    ∃ c, sbo_norm z ≤ Real.sqrt d * |z c| := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => |z c|)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  refine ⟨c, ?_⟩
  have hsum : ∑ c', (z c') ^ 2 ≤ d * (z c) ^ 2 := by
    calc ∑ c', (z c') ^ 2 ≤ ∑ _c' : Fin d, (z c) ^ 2 := by
          apply Finset.sum_le_sum
          intro c' _
          have h := hc c' (Finset.mem_univ c')
          have h2 : |z c'| ^ 2 ≤ |z c| ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h 2
          rwa [sq_abs, sq_abs] at h2
      _ = d * (z c) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc sbo_norm z = Real.sqrt (∑ c', (z c') ^ 2) := rfl
    _ ≤ Real.sqrt (d * (z c) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * |z c| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- 非团分支轮的势增量下界 δR/((n-1)√d)。 -/
theorem sbo_bad_inc (hn : 2 ≤ n) (hd : 1 ≤ d) (hOsym : ∀ z ∈ O, -z ∈ O)
    (hOball : ∀ z, sbo_norm z < R → z ∈ O) (hR : 0 < R)
    (hbad : sbo_bad O x) :
    sbo_delta n * R / (((n : ℝ) - 1) * Real.sqrt d) ≤
      sbo_Phi (sbo_step O x) - sbo_Phi x := by
  obtain ⟨a, b, c, hab, hbc, hac⟩ := hbad
  -- a,b,c 两两不同，故 n ≥ 3
  have hself := sbo_trust_self (x := x) hOball hR
  have hac' : a ≠ c := fun h => hac (by rw [h]; exact hself c)
  have hab' : a ≠ b := fun h => hac (by rw [h]; exact hbc)
  have hbc' : b ≠ c := fun h => hac (by rw [← h]; exact hab)
  have hn3 : 3 ≤ n := by
    have hcard : ({a, b, c} : Finset (Fin n)).card ≤ n := by
      calc _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := Finset.card_fin n
    have h3 : ({a, b, c} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_singleton]
      · simp [hbc']
      · simp [hab', hac']
    omega
  -- ‖x c - x a‖ ≥ R
  have hnorm : R ≤ sbo_norm (x c - x a) := by
    by_contra h
    push_neg at h
    exact hac (hOball _ h)
  obtain ⟨k, hk⟩ := sbo_exists_coord hd (x c - x a)
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  -- 两条边中一条坐标差 ≥ R/(2√d)
  have htri : |(x c - x a) k| ≤ |(x b - x a) k| + |(x c - x b) k| := by
    have heq : (x c - x a) k = (x b - x a) k + (x c - x b) k := by
      simp only [Pi.sub_apply]; ring
    rw [heq]
    exact abs_add_le _ _
  have hbig : R / (2 * Real.sqrt d) ≤ |(x b - x a) k| ∨
      R / (2 * Real.sqrt d) ≤ |(x c - x b) k| := by
    by_contra h
    push_neg at h
    have h1 : R ≤ Real.sqrt d * (|(x b - x a) k| + |(x c - x b) k|) :=
      le_trans hnorm (le_trans hk (by
        apply mul_le_mul_of_nonneg_left htri hsqrt.le))
    have h2 : Real.sqrt d * (|(x b - x a) k| + |(x c - x b) k|) < R := by
      have hsum : |(x b - x a) k| + |(x c - x b) k| < R / Real.sqrt d := by
        have e : R / (2 * Real.sqrt d) + R / (2 * Real.sqrt d) = R / Real.sqrt d := by
          field_simp
          norm_num
        linarith [h.1, h.2, e.le]
      calc Real.sqrt d * (|(x b - x a) k| + |(x c - x b) k|)
          < Real.sqrt d * (R / Real.sqrt d) :=
            mul_lt_mul_of_pos_left hsum hsqrt
        _ = R := by field_simp
    linarith
  have hδ : 0 < sbo_delta n := by
    unfold sbo_delta
    apply div_pos (sbo_w_pos hn _)
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hPhi := (sbo_Phi_step (x := x) hn hOsym hOball hR).2
  have hedge : sbo_delta n * (R / (2 * Real.sqrt d)) ≤
      sbo_Phi (sbo_step O x) - sbo_Phi x := by
    rcases hbig with h | h
    · have h1 := hPhi a b hab k
      have heq : |x a k - x b k| = |(x b - x a) k| := by
        simp [Pi.sub_apply, abs_sub_comm]
      rw [heq] at h1
      exact le_trans (mul_le_mul_of_nonneg_left h hδ.le) h1
    · have h1 := hPhi b c hbc k
      have heq : |x b k - x c k| = |(x c - x b) k| := by
        simp [Pi.sub_apply, abs_sub_comm]
      rw [heq] at h1
      exact le_trans (mul_le_mul_of_nonneg_left h hδ.le) h1
  -- R/(2√d) ≥ R/((n-1)√d)（n ≥ 3）
  have hfrac : sbo_delta n * R / (((n : ℝ) - 1) * Real.sqrt d) ≤
      sbo_delta n * (R / (2 * Real.sqrt d)) := by
    conv_rhs => rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ sbo_delta n * R)
    · exact mul_pos (by norm_num) hsqrt
    · have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have : (2 : ℝ) ≤ (n : ℝ) - 1 := by linarith
      calc 2 * Real.sqrt d ≤ ((n : ℝ) - 1) * Real.sqrt d :=
            mul_le_mul_of_nonneg_right this hsqrt.le
        _ = ((n : ℝ) - 1) * Real.sqrt d := rfl
  exact le_trans hfrac hedge

/-- 不同意见数不超过 n。 -/
theorem sbo_K_le : sbo_K x ≤ n := by
  unfold sbo_K
  calc (Finset.univ.image x).card ≤ Finset.univ.card :=
        Finset.card_image_le
    _ = n := Finset.card_fin n

theorem sbo_K_pos (hn : 0 < n) : 0 < sbo_K x := by
  unfold sbo_K
  apply Finset.card_pos.mpr
  exact ⟨x ⟨0, hn⟩, Finset.mem_image.mpr ⟨⟨0, hn⟩, Finset.mem_univ _, rfl⟩⟩

/-- 不同意见数不增；完全分支（非 bad）非终止轮严格减少。 -/
theorem sbo_K_step (hOsym : ∀ z ∈ O, -z ∈ O)
    (hOball : ∀ z, sbo_norm z < R → z ∈ O) (hR : 0 < R) :
    sbo_K (sbo_step O x) ≤ sbo_K x ∧
    (¬ sbo_bad O x → sbo_step O x ≠ x →
      sbo_K (sbo_step O x) < sbo_K x) := by
  classical
  -- f 把旧意见值送到其更新值（等意见者更新相同，故良定义）
  set f : (Fin d → ℝ) → (Fin d → ℝ) := fun v =>
    if h : v ∈ Finset.univ.image x then
      sbo_step O x (Classical.choose (Finset.mem_image.mp h))
    else 0 with hfdef
  have hf : ∀ i, f (x i) = sbo_step O x i := by
    intro i
    have hmem : x i ∈ Finset.univ.image x :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hfdef]
    simp only []
    rw [dif_pos hmem]
    obtain ⟨-, hi'⟩ := Classical.choose_spec (Finset.mem_image.mp hmem)
    exact sbo_step_eq_of_eq hi'
  have hmaps : Set.MapsTo f (Finset.univ.image x) (Finset.univ.image (sbo_step O x)) := by
    intro v hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (by exact hv)
    rw [hf i]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hsurj : Set.SurjOn f (Finset.univ.image x)
      (Finset.univ.image (sbo_step O x)) := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (by exact hw)
    exact ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, hf i⟩
  have hle : sbo_K (sbo_step O x) ≤ sbo_K x :=
    Finset.card_le_card_of_surjOn f hsurj
  refine ⟨hle, ?_⟩
  intro hgood hne
  by_contra hnot
  push_neg at hnot
  have heq : sbo_K x ≤ sbo_K (sbo_step O x) := hnot
  have hinj : Set.InjOn f (Finset.univ.image x) :=
    Finset.injOn_of_surjOn_of_card_le f hmaps hsurj heq
  -- 某 agent 意见改变
  obtain ⟨i, hi⟩ : ∃ i, sbo_step O x i ≠ x i := by
    by_contra h
    push_neg at h
    exact hne (funext h)
  -- 它有意见不同的信任者
  obtain ⟨j, hij, hjx⟩ : ∃ j, sbo_trust O x i j ∧ x j ≠ x i := by
    by_contra h
    push_neg at h
    apply hi
    funext c
    rw [sbo_step_coord]
    have hterm : ∀ j, sbo_A O x i j * x j c = sbo_A O x i j * x i c := by
      intro j
      by_cases ht : sbo_trust O x i j
      · rw [h j ht]
      · have hA : sbo_A O x i j = 0 := by
          unfold sbo_A; rw [if_neg ht]
        rw [hA, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_mul,
      sbo_A_row hOball hR i, one_mul]
  -- 完全分支中 i、j 邻居集相同，更新相同
  have hstepij : sbo_step O x j = sbo_step O x i := by
    apply sbo_step_eq_of_neighbor_eq
    intro k
    constructor
    · intro hjk
      by_contra hik
      exact hgood ⟨i, j, k, hij, hjk, hik⟩
    · intro hik
      by_contra hjk
      exact hgood ⟨j, i, k, sbo_trust_symm hOsym hij, hik, hjk⟩
  have hfeq : f (x i) = f (x j) := by rw [hf i, hf j, hstepij]
  have hmem_i : x i ∈ (Finset.univ.image x : Finset (Fin d → ℝ)) :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hmem_j : x j ∈ (Finset.univ.image x : Finset (Fin d → ℝ)) :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have := hinj hmem_i hmem_j hfeq
  exact hjx this.symm

theorem sbo_delta_pos (hn : 2 ≤ n) : 0 < sbo_delta n := by
  unfold sbo_delta
  apply div_pos (sbo_w_pos hn _)
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- 权和 S_n ≤ 2（原文：sum of weights is less than 2）。 -/
theorem sbo_S_le_two (hn : 2 ≤ n) : sbo_S n n ≤ 2 := by
  have hmul := sbo_S_mul hn n
  have hSnn : 0 ≤ sbo_S n n := by
    unfold sbo_S
    exact Finset.sum_nonneg fun i _ => (sbo_w_pos hn i).le
  have hr : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hw : 0 ≤ sbo_w n n := (sbo_w_pos hn n).le
  nlinarith [hmul, hSnn, hr, hw]

/-- 势函数落在 [S_n·L, S_n·U]。 -/
theorem sbo_pot_mem (hn : 2 ≤ n) {y : Fin n → ℝ} {L U : ℝ}
    (h : ∀ i, L ≤ y i ∧ y i ≤ U) :
    sbo_S n n * L ≤ sbo_pot y ∧ sbo_pot y ≤ sbo_S n n * U := by
  have hsumw : ∑ i : Fin n, sbo_w n i = sbo_S n n := by
    rw [sbo_S, Finset.sum_range]
  constructor
  · calc sbo_S n n * L = ∑ i : Fin n, sbo_w n i * L := by
          rw [← hsumw, Finset.sum_mul]
      _ ≤ sbo_pot y := by
          unfold sbo_pot
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (h _).1 (sbo_w_pos hn i).le
  · calc sbo_pot y ≤ ∑ i : Fin n, sbo_w n i * U := by
          unfold sbo_pot
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (h _).2 (sbo_w_pos hn i).le
      _ = sbo_S n n * U := by rw [← Finset.sum_mul, hsumw]

/-- 坐标区间在更新下不变。 -/
theorem sbo_step_mem (hOball : ∀ z, sbo_norm z < R → z ∈ O) (hR : 0 < R)
    {L U : Fin d → ℝ}
    (h : ∀ i c, L c ≤ x i c ∧ x i c ≤ U c) :
    ∀ j c, L c ≤ sbo_step O x j c ∧ sbo_step O x j c ≤ U c := by
  intro j c
  rw [sbo_step_coord]
  constructor
  · calc L c = ∑ i, sbo_A O x j i * L c := by
          rw [← Finset.sum_mul, sbo_A_row hOball hR j, one_mul]
      _ ≤ ∑ i, sbo_A O x j i * x i c :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (h i c).1 (sbo_A_nonneg j i)
  · calc ∑ i, sbo_A O x j i * x i c ≤ ∑ i, sbo_A O x j i * U c :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (h i c).2 (sbo_A_nonneg j i)
      _ = U c := by
          rw [← Finset.sum_mul, sbo_A_row hOball hR j, one_mul]

/-- 轨道：seq 0 = x0，seq (t+1) = step (seq t)。 -/
noncomputable def sbo_seq {n d : ℕ} (O : Set (Fin d → ℝ))
    (x0 : Fin n → Fin d → ℝ) : ℕ → Fin n → Fin d → ℝ
  | 0 => x0
  | t + 1 => sbo_step O (sbo_seq O x0 t)

/-- **主定理（原文 §2）**：带初始直径 D 的统一终止界。
    n ≥ 2、d ≥ 1、O 对称、半径 R > 0 开球含于 O、无顽固 agent、
    初始两两欧氏距离 ≤ D。则存在终止时刻 T，
    T ≤ 2dD(n-1)√d/(δR) + (n-1) + 1，δ = (2n)^{-(n-1)}/(2n-1)，
    且此后状态恒定。 -/
theorem sbo_uniform_bound {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {O : Set (Fin d → ℝ)} {R D : ℝ} (hR : 0 < R)
    (hOsym : ∀ z ∈ O, -z ∈ O)
    (hOball : ∀ z, sbo_norm z < R → z ∈ O)
    (x0 : Fin n → Fin d → ℝ)
    (hD : ∀ i j, sbo_norm (x0 i - x0 j) ≤ D) :
    ∃ T : ℕ, (T : ℝ) ≤ 2 * d * D * ((n : ℝ) - 1) * Real.sqrt d /
        (sbo_delta n * R) + ((n : ℝ) - 1) + 1 ∧
      ∀ t ≥ T, sbo_step O (sbo_seq O x0 t) = sbo_seq O x0 t := by
  classical
  set seq : ℕ → Fin n → Fin d → ℝ := sbo_seq O x0 with hseqdef
  have hseq_succ : ∀ t, seq (t + 1) = sbo_step O (seq t) := fun t => rfl
  have hδ : 0 < sbo_delta n := sbo_delta_pos hn
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hD0 : 0 ≤ D := by
    have h := hD ⟨0, by omega⟩ ⟨0, by omega⟩
    rwa [sub_self, sbo_norm_zero] at h
  set Bnd : ℝ := 2 * d * D * ((n : ℝ) - 1) * Real.sqrt d / (sbo_delta n * R)
    with hBnddef
  have hBnd0 : 0 ≤ Bnd := by
    rw [hBnddef]
    apply div_nonneg _ (mul_nonneg hδ.le hR.le)
    apply mul_nonneg _ hsqrt.le
    apply mul_nonneg _ (by linarith : (0:ℝ) ≤ (n : ℝ) - 1)
    apply mul_nonneg _ hD0
    positivity
  -- 初始坐标区间 [L_c, U_c]，宽度 ≤ D
  set L : Fin d → ℝ := fun c =>
    (Finset.univ.image (fun i => x0 i c)).min'
      (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _) with hLdef
  set U : Fin d → ℝ := fun c =>
    (Finset.univ.image (fun i => x0 i c)).max'
      (Finset.Nonempty.image ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ _) with hUdef
  have hmem0 : ∀ (i : Fin n) (c : Fin d), L c ≤ x0 i c ∧ x0 i c ≤ U c := by
    intro i c
    constructor
    · show (Finset.univ.image (fun i : Fin n => x0 i c)).min' _ ≤ x0 i c
      exact Finset.min'_le (Finset.univ.image (fun i : Fin n => x0 i c)) (x0 i c) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · show x0 i c ≤ (Finset.univ.image (fun i : Fin n => x0 i c)).max' _
      exact Finset.le_max' (Finset.univ.image (fun i : Fin n => x0 i c)) (x0 i c) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hwidth : ∀ c, U c - L c ≤ D := by
    intro c
    have hUmem : U c ∈ Finset.univ.image (fun i => x0 i c) :=
      Finset.max'_mem _ _
    have hLmem : L c ∈ Finset.univ.image (fun i => x0 i c) :=
      Finset.min'_mem _ _
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hUmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hLmem
    rw [← hi, ← hj]
    calc x0 i c - x0 j c ≤ |x0 i c - x0 j c| := le_abs_self _
      _ = |(x0 i - x0 j) c| := by simp [Pi.sub_apply]
      _ ≤ sbo_norm (x0 i - x0 j) := sbo_abs_le_norm _ c
      _ ≤ D := hD i j
  -- 区间不变性
  have hmem : ∀ t i c, L c ≤ seq t i c ∧ seq t i c ≤ U c := by
    intro t
    induction t with
    | zero => exact fun i c => hmem0 i c
    | succ t ih =>
      intro j c
      rw [hseq_succ]
      exact sbo_step_mem hOball hR (fun i c => ih i c) j c
  -- 总势增量 ≤ 2dD
  have hPhi_bound : ∀ t, sbo_Phi (seq t) - sbo_Phi (seq 0) ≤ 2 * d * D := by
    intro t
    have hupper : sbo_Phi (seq t) ≤ ∑ c, sbo_S n n * U c := by
      unfold sbo_Phi
      apply Finset.sum_le_sum
      intro c _
      exact (sbo_pot_mem hn (fun i => hmem t i c)).2
    have hlower : ∑ c, sbo_S n n * L c ≤ sbo_Phi (seq 0) := by
      unfold sbo_Phi
      apply Finset.sum_le_sum
      intro c _
      exact (sbo_pot_mem hn (fun i => hmem 0 i c)).1
    have hS2 : sbo_S n n ≤ 2 := sbo_S_le_two hn
    have hS0 : 0 ≤ sbo_S n n := by
      unfold sbo_S
      exact Finset.sum_nonneg fun i _ => (sbo_w_pos hn i).le
    have hsum : (∑ c, sbo_S n n * U c) - ∑ c, sbo_S n n * L c ≤ 2 * d * D := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ c, (sbo_S n n * U c - sbo_S n n * L c)
          ≤ ∑ _c : Fin d, 2 * D := by
            apply Finset.sum_le_sum
            intro c _
            have hw := hwidth c
            have hLU : L c ≤ U c := le_trans (hmem0 ⟨0, by omega⟩ c).1
              (hmem0 ⟨0, by omega⟩ c).2
            nlinarith [hS2, hS0, hw, hD0, sub_nonneg.mpr hLU]
        _ = 2 * d * D := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    linarith
  -- 计数：H 轮内必有终止轮
  set H : ℕ := ⌊Bnd⌋₊ + (n - 1) + 1 with hHdef
  obtain ⟨s, hsH, hsstat⟩ : ∃ s < H, sbo_step O (seq s) = seq s := by
    by_contra hcon
    push_neg at hcon
    -- hcon : ∀ s < H, step (seq s) ≠ seq s
    set BadSet : Finset ℕ := (range H).filter (fun t => sbo_bad O (seq t)) with hBaddef
    set GoodSet : Finset ℕ := (range H).filter (fun t => ¬ sbo_bad O (seq t))
      with hGooddef
    have hcard : BadSet.card + GoodSet.card = H := by
      have h := Finset.card_filter_add_card_filter_not (s := range H)
        (fun t => sbo_bad O (seq t))
      rwa [Finset.card_range] at h
    -- 好轮 ≤ n-1：K 伸缩
    have hgood : GoodSet.card ≤ n - 1 := by
      have hterm_nonneg : ∀ t ∈ range H,
          (0 : ℤ) ≤ (sbo_K (seq t) : ℤ) - sbo_K (seq (t + 1)) := by
        intro t _
        rw [hseq_succ]
        have h := (sbo_K_step (x := seq t) hOsym hOball hR).1
        have h' : (sbo_K (sbo_step O (seq t)) : ℤ) ≤ sbo_K (seq t) := by
          exact_mod_cast h
        linarith
      have hsum_le : (GoodSet.card : ℤ) ≤
          ∑ t ∈ range H, ((sbo_K (seq t) : ℤ) - sbo_K (seq (t + 1))) := by
        calc (GoodSet.card : ℤ) = ∑ _t ∈ GoodSet, (1 : ℤ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          _ ≤ ∑ t ∈ GoodSet, ((sbo_K (seq t) : ℤ) - sbo_K (seq (t + 1))) := by
              apply Finset.sum_le_sum
              intro t ht
              rw [hGooddef, Finset.mem_filter, Finset.mem_range] at ht
              rw [hseq_succ]
              have hdrop := (sbo_K_step (x := seq t) hOsym hOball hR).2
                ht.2 (hcon t ht.1)
              have h' : (sbo_K (sbo_step O (seq t)) : ℤ) + 1 ≤ sbo_K (seq t) := by
                have : sbo_K (sbo_step O (seq t)) + 1 ≤ sbo_K (seq t) := hdrop
                exact_mod_cast this
              linarith
          _ ≤ ∑ t ∈ range H, ((sbo_K (seq t) : ℤ) - sbo_K (seq (t + 1))) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _)
                (fun t ht _ => hterm_nonneg t ht)
      have htelescop : ∑ t ∈ range H, ((sbo_K (seq t) : ℤ) - sbo_K (seq (t + 1))) =
          (sbo_K (seq 0) : ℤ) - sbo_K (seq H) := by
        have h := sbo_telescop (fun t => (sbo_K (seq t) : ℤ))
          (a := 0) (b := H) (Nat.zero_le H)
        rw [Nat.Ico_zero_eq_range] at h
        have hcongr : ∀ t ∈ range H,
            ((sbo_K (seq t) : ℤ) - sbo_K (seq (t + 1))) =
            -((sbo_K (seq (t + 1)) : ℤ) - sbo_K (seq t)) := fun t _ => by ring
        have h' : ∑ t ∈ range H, ((sbo_K (seq (t + 1)) : ℤ) - sbo_K (seq t)) =
            (sbo_K (seq H) : ℤ) - sbo_K (seq 0) := h
        rw [Finset.sum_congr rfl hcongr, Finset.sum_neg_distrib, h']
        ring
      have hK0 : sbo_K (seq 0) ≤ n := sbo_K_le
      have hKH : 1 ≤ sbo_K (seq H) := sbo_K_pos (by omega)
      have hle : (GoodSet.card : ℤ) ≤ (n : ℤ) - 1 := by
        rw [htelescop] at hsum_le
        have h1 : (sbo_K (seq 0) : ℤ) ≤ n := by exact_mod_cast hK0
        have h2 : (1 : ℤ) ≤ sbo_K (seq H) := by exact_mod_cast hKH
        linarith
      have hle' : GoodSet.card + 1 ≤ n := by
        have : (GoodSet.card : ℤ) + 1 ≤ n := by linarith
        exact_mod_cast this
      omega
    -- 坏轮 ≤ Bnd：势伸缩
    have hbad : (BadSet.card : ℝ) ≤ Bnd := by
      set ε : ℝ := sbo_delta n * R / (((n : ℝ) - 1) * Real.sqrt d) with hεdef
      have hε : 0 < ε := by
        rw [hεdef]
        apply div_pos (mul_pos hδ hR)
        apply mul_pos _ hsqrt
        linarith
      have hterm_nonneg : ∀ t ∈ range H,
          0 ≤ sbo_Phi (seq (t + 1)) - sbo_Phi (seq t) := by
        intro t _
        rw [hseq_succ]
        exact (sbo_Phi_step (x := seq t) hn hOsym hOball hR).1
      have hsum_le : (BadSet.card : ℝ) * ε ≤ 2 * d * D := by
        calc (BadSet.card : ℝ) * ε = ∑ _t ∈ BadSet, ε := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ t ∈ BadSet, (sbo_Phi (seq (t + 1)) - sbo_Phi (seq t)) := by
              apply Finset.sum_le_sum
              intro t ht
              rw [hBaddef, Finset.mem_filter] at ht
              rw [hseq_succ]
              exact sbo_bad_inc (x := seq t) hn hd hOsym hOball hR ht.2
          _ ≤ ∑ t ∈ range H, (sbo_Phi (seq (t + 1)) - sbo_Phi (seq t)) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _)
                (fun t ht _ => hterm_nonneg t ht)
          _ = sbo_Phi (seq H) - sbo_Phi (seq 0) := by
              have h := sbo_telescop (fun t => sbo_Phi (seq t))
                (a := 0) (b := H) (Nat.zero_le H)
              rwa [Nat.Ico_zero_eq_range] at h
          _ ≤ 2 * d * D := hPhi_bound H
      have hBε : Bnd * ε = 2 * d * D := by
        rw [hBnddef, hεdef]
        field_simp [hδ.ne', hR.ne', hsqrt.ne',
          show ((n : ℝ) - 1) ≠ 0 by linarith]
      have hle : (BadSet.card : ℝ) * ε ≤ Bnd * ε := by
        rw [hBε]; exact hsum_le
      exact le_of_mul_le_mul_right hle hε
    -- 合并计数得矛盾
    have hHreal : (H : ℝ) = ⌊Bnd⌋₊ + ((n : ℝ) - 1) + 1 := by
      rw [hHdef]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      ring
    have hfloor : Bnd < ⌊Bnd⌋₊ + 1 := Nat.lt_floor_add_one Bnd
    have hgoodR : (GoodSet.card : ℝ) ≤ (n : ℝ) - 1 := by
      have h : GoodSet.card ≤ n - 1 := hgood
      have h' : (GoodSet.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
      rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
    have hcardR : (BadSet.card : ℝ) + GoodSet.card = H := by
      exact_mod_cast hcard
    linarith [hbad, hgoodR, hcardR, hHreal, hfloor]
  refine ⟨s, ?_, ?_⟩
  · -- s ≤ Bnd + (n-1) ≤ Bnd + (n-1) + 1
    have hsle : s ≤ ⌊Bnd⌋₊ + (n - 1) := by
      rw [hHdef] at hsH
      omega
    have hfloor_le : (⌊Bnd⌋₊ : ℝ) ≤ Bnd := Nat.floor_le hBnd0
    have hsR : (s : ℝ) ≤ ⌊Bnd⌋₊ + ((n : ℝ) - 1) := by
      have h : (s : ℝ) ≤ ((⌊Bnd⌋₊ + (n - 1) : ℕ) : ℝ) := by exact_mod_cast hsle
      rwa [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h
    rw [hBnddef] at hfloor_le ⊢
    linarith
  · -- 终止后恒定
    intro t ht
    have hconst : seq t = seq s := by
      induction t, ht using Nat.le_induction with
      | base => rfl
      | succ t ht ih =>
        rw [hseq_succ, ih, hsstat]
    rw [hconst, hsstat]
