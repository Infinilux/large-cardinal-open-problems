/-
整题补齐：`problems/gamified-katotov-tukey-zf/paper/GamifiedKatetovTukeyInZF.md`
的游戏化 Katětov（LT）部分。已有 `TukeySeparation.lean` 覆盖 §2 的 Tukey
分离与 §3 的 Tukey 等价；本文件补齐其余全部结论：

* §1–§2：游戏化序 `≤°_LT` 的编码（固定有限输出反链 Δ 与标号 a、
  `𝒥*`-branching 树、所有无限枝输出落在目标集），以及
  `Fin ≡°_LT Fin ⊗ Fin`（两方向）；
* §4 引理 1：对每个 `g : ω → ω` 存在 `H_g ∈ ℋ` 使 `g⁻¹[H_g] ∉ 𝒲`
  （原文的 ZF 统一规则在 Lean 经典逻辑中以存在形式陈述，证明路线与原文
  相同：无穷纤维 / `E_C` 分支 / 解析估计排除 / 区间块构造）；
* §5：`ℋ ≰°_LT 𝒲`（剪枝树 S、良基标号 ν、critical 节点、对角集 H）。

合起来即原文结论框的四个断言（见文末 `gk_main`）。§6 的无选择性说明与
先案范围是元层面的讨论，不形式化。无 sorry、无额外公理。
-/
import Mathlib.Tactic
import TukeySeparation

namespace GamifiedKatetov

open TukeySeparation

attribute [local instance] Classical.propDecidable

/-! ## §1：游戏化 Katětov 序的编码 -/

/-- 无限枝在长度 `n` 处的前缀。 -/
def gk_take {γ : Type*} (x : ℕ → γ) (n : ℕ) : List γ := (List.range n).map x

theorem gk_take_succ {γ : Type*} (x : ℕ → γ) (n : ℕ) :
    gk_take x (n + 1) = gk_take x n ++ [x n] := by
  simp [gk_take, List.range_succ]

theorem gk_take_prefix {γ : Type*} (x : ℕ → γ) {m n : ℕ} (h : m ≤ n) :
    gk_take x m <+: gk_take x n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  refine ⟨(List.range k).map (fun i => x (m + i)), ?_⟩
  simp [gk_take, List.range_add, List.map_append, List.map_map]

/-- 节点 `s` 在树 `T` 中的即时后继索引集。 -/
def gk_succ {γ : Type*} (T : Set (List γ)) (s : List γ) : Set γ :=
  {n | s ++ [n] ∈ T}

/-- `𝒥*`-branching 树：非空（根在内）、前缀闭合、每节点后继集属于对偶滤子。 -/
def gk_tree {γ : Type*} (Jdual : Set γ → Prop) (T : Set (List γ)) : Prop :=
  [] ∈ T ∧ (∀ s ∈ T, ∀ t, t <+: s → t ∈ T) ∧ ∀ s ∈ T, Jdual (gk_succ T s)

/-- `ℐ ≤°_LT 𝒥`：固定反链 Δ 与标号 a（部分连续函数 Φ），对每个
    `A ∈ ℐ*` 有一棵 `𝒥*`-branching 树，所有无限枝都延伸某个 `d ∈ Δ`
    且输出 `a d ∈ A`。输出基底为 `β`，分支字母表为 `γ`（原文 §1：
    其他明确可数基底可用固定双射与 ω 互换）。 -/
def gk_ltLE {β γ : Type*} (Idual : Set β → Prop) (Jdual : Set γ → Prop) : Prop :=
  ∃ (Δ : Set (List γ)) (a : List γ → β),
    (∀ d ∈ Δ, ∀ e ∈ Δ, d <+: e → d = e) ∧
    ∀ A : Set β, Idual A → ∃ T : Set (List γ), gk_tree Jdual T ∧
      ∀ x : ℕ → γ, (∀ n, gk_take x n ∈ T) →
        ∃ n, gk_take x n ∈ Δ ∧ a (gk_take x n) ∈ A

/-- 对偶滤子 `Fin*`：余有限集。 -/
def gk_finDual (A : Set ℕ) : Prop := Aᶜ.Finite

/-- 对偶滤子 `(Fin ⊗ Fin)*`。 -/
def gk_prodDual (A : Set (ℕ × ℕ)) : Prop :=
  {i | {j | (i, j) ∉ A}.Infinite}.Finite

/-- 对偶滤子 `ℋ*`。 -/
def gk_hDual (A : Set ℕ) : Prop := Summable (Aᶜ.indicator hWeight)

/-- 对偶滤子 `𝒲*`。 -/
def gk_wDual (A : Set ℕ) : Prop := Summable (Aᶜ.indicator wWeight)

/-- 由节点序列（每步添一个数字）得到无限枝。 -/
theorem gk_branch_of_seq {γ : Type*} (t : ℕ → List γ) (d : ℕ → γ)
    (h : ∀ k, t (k + 1) = t k ++ [d k]) :
    ∃ x : ℕ → γ, ∀ k, gk_take x ((t 0).length + k) = t k := by
  classical
  refine ⟨fun i => if hi : i < (t 0).length then (t 0).get ⟨i, hi⟩
    else d (i - (t 0).length), fun k => ?_⟩
  induction k with
  | zero =>
    simp only [Nat.add_zero]
    apply List.ext_getElem
    · simp [gk_take]
    · intro i hi1 hi2
      simp only [gk_take, List.length_map, List.length_range] at hi1
      simp [gk_take, hi1]
  | succ k ih =>
    have e : (t 0).length + (k + 1) = ((t 0).length + k) + 1 := by omega
    rw [e, gk_take_succ, ih, h k]
    congr 1
    simp

/-- 每个节点都能延伸为无限枝（后继集非空时）。 -/
theorem gk_exists_branch {γ : Type*} [Nonempty γ] {T : Set (List γ)}
    (hpre : ∀ s ∈ T, ∀ t, t <+: s → t ∈ T)
    (hne : ∀ s ∈ T, (gk_succ T s).Nonempty)
    {s : List γ} (hs : s ∈ T) :
    ∃ x : ℕ → γ, (∀ n, gk_take x n ∈ T) ∧ gk_take x s.length = s := by
  classical
  -- 确定性地取后继：`next t` 为任一使 `t ++ [next t] ∈ T` 的索引。
  set next : List γ → γ := fun t =>
    if h : (gk_succ T t).Nonempty then Classical.choose h else Classical.arbitrary γ
    with hnext
  have hnext_spec : ∀ t ∈ T, t ++ [next t] ∈ T := by
    intro t ht
    have h := hne t ht
    simp only [hnext, dif_pos h]
    exact Classical.choose_spec h
  -- 节点序列。
  set node : ℕ → List γ := fun k => Nat.rec s (fun _ u => u ++ [next u]) k with hnode
  have node_zero : node 0 = s := rfl
  have node_succ : ∀ k, node (k + 1) = node k ++ [next (node k)] := fun k => rfl
  have node_mem : ∀ k, node k ∈ T := by
    intro k
    induction k with
    | zero => exact hs
    | succ k ih => rw [node_succ]; exact hnext_spec _ ih
  obtain ⟨x, hx⟩ := gk_branch_of_seq node (fun k => next (node k)) node_succ
  refine ⟨x, fun n => ?_, ?_⟩
  · by_cases hn : n ≤ s.length
    · have h1 : gk_take x n <+: s := by
        have h2 := gk_take_prefix x hn
        rwa [show gk_take x s.length = s from by
          have := hx 0; simpa [node_zero] using this] at h2
      exact hpre s hs _ h1
    · have h2 := hx (n - s.length)
      rw [node_zero, show s.length + (n - s.length) = n by omega] at h2
      rw [h2]
      exact node_mem _
  · have := hx 0
    simpa [node_zero] using this

/-! ## §2：`Fin ≡°_LT Fin ⊗ Fin` -/

/-- 余有限集属于 `(Fin ⊗ Fin)*`。 -/
theorem gk_prodDual_of_finite_compl {B : Set (ℕ × ℕ)} (h : Bᶜ.Finite) :
    gk_prodDual B := by
  apply Set.Finite.subset (Set.finite_empty)
  intro i hi
  simp only [Set.mem_setOf_eq] at hi
  exfalso
  apply hi
  apply Set.Finite.subset (h.image Prod.snd)
  intro j hj
  simp only [Set.mem_setOf_eq] at hj
  exact ⟨(i, j), hj, rfl⟩

/-- `Fin ⊗ Fin ≤°_LT Fin`：输出函数 `Φ(x) = (x 0, x 1)`。 -/
theorem gk_ltLE_prod_fin : gk_ltLE gk_prodDual gk_finDual := by
  refine ⟨{s | s.length = 2}, fun s => match s with | [i, j] => (i, j) | _ => (0, 0),
    ?_, ?_⟩
  · intro d hd e he hpre
    simp only [Set.mem_setOf_eq] at hd he
    exact hpre.eq_of_length_le (by omega)
  · intro A hA
    -- `E = {i | Aᵢ 余有限}` 余有限。
    set E : Set ℕ := {i | {j | (i, j) ∉ A}.Finite} with hE
    have hEcompl : Eᶜ.Finite := hA
    set T : Set (List ℕ) :=
      {s | (∀ i r, s = i :: r → i ∈ E) ∧ (∀ i j r, s = i :: j :: r → (i, j) ∈ A)} with hT
    refine ⟨T, ⟨by simp [hT], ?_, ?_⟩, ?_⟩
    · -- 前缀闭合
      rintro s ⟨hs1, hs2⟩ t ⟨l, rfl⟩
      constructor
      · intro i r ht
        apply hs1 i (r ++ l)
        rw [ht]; simp
      · intro i j r ht
        apply hs2 i j (r ++ l)
        rw [ht]; simp
    · -- 后继集余有限
      rintro s ⟨hs1, hs2⟩
      match s with
      | [] =>
        have : gk_succ T [] = E := by
          ext n
          simp [gk_succ, hT]
        rw [this]; exact hEcompl
      | [i] =>
        have hi : i ∈ E := hs1 i [] rfl
        have : gk_succ T [i] = {j | (i, j) ∈ A} := by
          ext j
          simp only [gk_succ, hT, Set.mem_setOf_eq, List.singleton_append]
          aesop
        rw [this]
        show {j | (i, j) ∈ A}ᶜ.Finite
        have : {j | (i, j) ∈ A}ᶜ = {j | (i, j) ∉ A} := by ext j; simp
        rw [this]; exact hi
      | i :: j :: r =>
        have hij : (i, j) ∈ A := hs2 i j r rfl
        have hi : i ∈ E := hs1 i (j :: r) rfl
        have : gk_succ T (i :: j :: r) = Set.univ := by
          ext n
          simp [gk_succ, hT, hi, hij]
        rw [this]; simp [gk_finDual]
    · -- 无限枝输出落在 A
      intro x hx
      refine ⟨2, by simp [gk_take], ?_⟩
      have h2 := hx 2
      have htake : gk_take x 2 = [x 0, x 1] := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, gk_take_succ]
        simp [gk_take]
      rw [htake] at h2
      simp only [hT, Set.mem_setOf_eq] at h2
      rw [htake]
      exact h2.2 (x 0) (x 1) [] rfl

/-- `Fin ≤°_LT Fin ⊗ Fin`：一次询问，固定双射 `p = Nat.pairEquiv`。 -/
theorem gk_ltLE_fin_prod : gk_ltLE gk_finDual gk_prodDual := by
  refine ⟨{s | s.length = 1},
    fun s => match s with | [p] => Nat.pairEquiv p | _ => 0, ?_, ?_⟩
  · intro d hd e he hpre
    simp only [Set.mem_setOf_eq] at hd he
    exact hpre.eq_of_length_le (by omega)
  · intro A hA
    set T : Set (List (ℕ × ℕ)) :=
      {s | ∀ p r, s = p :: r → Nat.pairEquiv p ∈ A} with hT
    refine ⟨T, ⟨by simp [hT], ?_, ?_⟩, ?_⟩
    · rintro s hs t ⟨l, rfl⟩ p r ht
      exact hs p (r ++ l) (by rw [ht]; simp)
    · rintro s hs
      match s with
      | [] =>
        have : gk_succ T [] = Nat.pairEquiv ⁻¹' A := by
          ext p
          simp only [gk_succ, hT, Set.mem_setOf_eq, List.nil_append, Set.mem_preimage]
          aesop
        rw [this]
        apply gk_prodDual_of_finite_compl
        have : (Nat.pairEquiv ⁻¹' A)ᶜ = Nat.pairEquiv ⁻¹' Aᶜ := by
          ext p; simp
        rw [this]
        exact hA.preimage Nat.pairEquiv.injective.injOn
      | p :: r =>
        have hp : Nat.pairEquiv p ∈ A := hs p r rfl
        have : gk_succ T (p :: r) = Set.univ := by
          ext q
          simp only [gk_succ, hT, Set.mem_setOf_eq, Set.mem_univ, iff_true]
          aesop
        rw [this]
        apply gk_prodDual_of_finite_compl
        simp
    · intro x hx
      refine ⟨1, by simp [gk_take], ?_⟩
      have h1 := hx 1
      have htake : gk_take x 1 = [x 0] := by simp [gk_take]
      rw [htake] at h1
      simp only [hT, Set.mem_setOf_eq] at h1
      rw [htake]
      exact h1 (x 0) [] rfl

/-- §2 游戏化等价：`Fin ≡°_LT Fin ⊗ Fin`。 -/
theorem gk_lt_equiv_fin_prod :
    gk_ltLE gk_prodDual gk_finDual ∧ gk_ltLE gk_finDual gk_prodDual :=
  ⟨gk_ltLE_prod_fin, gk_ltLE_fin_prod⟩

/-! ## §4：引理 1（从任意标签映射提取反例） -/

/-- `h ≤ w` 逐点。 -/
theorem gk_hWeight_le_wWeight (n : ℕ) : hWeight n ≤ wWeight n := by
  unfold hWeight wWeight
  apply one_div_le_one_div_of_le (by exact_mod_cast ceil_sqrt_pos n)
  have h := ceil_sqrt_le n
  have h' : (Nat.ceil (Real.sqrt ((n : ℝ) + 1)) : ℝ) ≤ (n : ℝ) + 1 := by
    have : ((Nat.ceil (Real.sqrt ((n : ℝ) + 1)) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    linarith
  exact h'

/-- 调和级数发散：`h` 在全集上不可和。 -/
theorem gk_not_summable_h_univ : ¬ Summable (Set.univ.indicator hWeight) := by
  intro hsum
  obtain ⟨m, -, hm⟩ := exists_block_sum_ge 0 (∑' i, Set.univ.indicator hWeight i + 1)
  have hle := finset_sum_le_tsum_indicator (fun i => (hWeight_pos i).le) hsum
    (s := Finset.Ico 0 m) (by simp)
  linarith

/-- `w` 在全集上不可和。 -/
theorem gk_not_summable_w_univ : ¬ Summable (Set.univ.indicator wWeight) := by
  intro hsum
  apply gk_not_summable_h_univ
  apply Summable.of_nonneg_of_le _ _ hsum
  · intro i
    exact Set.indicator_nonneg (fun j _ => (hWeight_pos j).le) i
  · intro i
    by_cases hi : i ∈ (Set.univ : Set ℕ) <;> simp [Set.indicator, hi, gk_hWeight_le_wWeight i]

/-- 子集上的指示函数可和性遗传（非负权重）。 -/
theorem gk_summable_indicator_subset {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {A B : Set ℕ} (hAB : A ⊆ B) (hB : Summable (B.indicator f)) :
    Summable (A.indicator f) := by
  apply Summable.of_nonneg_of_le _ _ hB
  · intro i; exact Set.indicator_nonneg (fun j _ => hf j) i
  · intro i
    by_cases hi : i ∈ A
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (hAB hi)]
    · rw [Set.indicator_of_notMem hi]
      exact Set.indicator_nonneg (fun j _ => hf j) i

/-- 有限集上指示函数可和（非负权重）。 -/
theorem gk_summable_indicator_finite {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {A : Set ℕ} (hA : A.Finite) : Summable (A.indicator f) := by
  apply summable_indicator_of_finset_le hf (C := ∑ i ∈ hA.toFinset, f i)
  intro s hs
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hf i)
  intro i hi
  simp only [Set.Finite.mem_toFinset]
  exact hs hi

/-- 两集并的指示函数可和（非负权重）。 -/
theorem gk_summable_indicator_union {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {A B : Set ℕ} (hA : Summable (A.indicator f)) (hB : Summable (B.indicator f)) :
    Summable ((A ∪ B).indicator f) := by
  apply Summable.of_nonneg_of_le _ _ (hA.add hB)
  · intro i; exact Set.indicator_nonneg (fun j _ => hf j) i
  · intro i
    by_cases hi : i ∈ A ∪ B
    · rw [Set.indicator_of_mem hi]
      rcases hi with hi | hi
      · rw [Set.indicator_of_mem hi]
        have := Set.indicator_nonneg (fun j _ => hf j) (s := B) i
        linarith
      · rw [Set.indicator_of_mem hi]
        have := Set.indicator_nonneg (fun j _ => hf j) (s := A) i
        linarith
    · rw [Set.indicator_of_notMem hi]
      have h1 := Set.indicator_nonneg (fun j _ => hf j) (s := A) i
      have h2 := Set.indicator_nonneg (fun j _ => hf j) (s := B) i
      linarith

/-- 不可和 ⇒ 有限部分和无界（非负权重）。 -/
theorem gk_exists_finset_sum_gt {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {A : Set ℕ} (hA : ¬ Summable (A.indicator f)) (C : ℝ) :
    ∃ s : Finset ℕ, (s : Set ℕ) ⊆ A ∧ C < ∑ i ∈ s, f i := by
  by_contra h
  push_neg at h
  exact hA (summable_indicator_of_finset_le hf h)

/-- 去掉有限初始段不改变不可和性。 -/
theorem gk_not_summable_diff_Iio {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {A : Set ℕ} (hA : ¬ Summable (A.indicator f)) (L : ℕ) :
    ¬ Summable ((A \ Set.Iio L).indicator f) := by
  intro hdiff
  apply hA
  have heq : A = (A ∩ Set.Iio L) ∪ (A \ Set.Iio L) := by
    ext i
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_union, Set.mem_diff]
    tauto
  rw [heq]
  apply gk_summable_indicator_union hf _ hdiff
  apply gk_summable_indicator_finite hf
  exact (Set.finite_Iio L).subset Set.inter_subset_right

/-- 调和部分和的粗界：`∑_{j<M} h j ≤ 2√M`（原文用 `O(log M)`，此处够用）。 -/
theorem gk_harmonic_le (M : ℕ) :
    ∑ j ∈ Finset.range M, hWeight j ≤ 2 * Real.sqrt M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have hstep : hWeight M ≤ 2 * (Real.sqrt (M + 1) - Real.sqrt M) := by
      set a := Real.sqrt ((M : ℝ) + 1) with ha
      set b := Real.sqrt (M : ℝ) with hb
      have ha2 : a ^ 2 = (M : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hb2 : b ^ 2 = (M : ℝ) := Real.sq_sqrt (Nat.cast_nonneg M)
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb0 : 0 ≤ b := Real.sqrt_nonneg _
      have hab : (a - b) * (a + b) = 1 := by nlinarith [ha2, hb2]
      have hle : a + b ≤ 2 * ((M : ℝ) + 1) := by
        have h1 : a ≤ (M : ℝ) + 1 := by
          nlinarith [ha2, ha0, (Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ)), sq_nonneg (a - ((M : ℝ) + 1)),
            mul_pos (show (0:ℝ) < a + ((M : ℝ) + 1) by linarith [ha0, (Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ))])
              (show (0:ℝ) < (M : ℝ) + 1 by positivity)]
        have h2 : b ≤ (M : ℝ) + 1 := by
          nlinarith [hb2, hb0, (Nat.cast_nonneg M : (0:ℝ) ≤ (M:ℝ)), sq_nonneg (b - ((M : ℝ) + 1))]
        linarith
      have hdiff : 0 ≤ a - b := by
        nlinarith [ha2, hb2, ha0, hb0, sq_nonneg (a - b)]
      unfold hWeight
      rw [div_le_iff₀ (by positivity : (0:ℝ) < (M : ℝ) + 1)]
      have hmul := mul_le_mul_of_nonneg_left hle hdiff
      rw [hab] at hmul
      push_cast
      nlinarith [hmul]
    have hcast : ((M + 1 : ℕ) : ℝ) = (M : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith [ih, hstep]

/-- `∑_{k<K} 2/(k+1)² ≤ 4`（裂项）。 -/
theorem gk_sum_two_div_sq_le (K : ℕ) :
    ∑ k ∈ Finset.range K, 2 / ((k : ℝ) + 1) ^ 2 ≤ 4 := by
  have hterm : ∀ k : ℕ, 2 / ((k : ℝ) + 1) ^ 2 ≤ 4 / ((k : ℝ) + 1) - 4 / ((k : ℝ) + 2) := by
    intro k
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    rw [div_sub_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hk]
  calc ∑ k ∈ Finset.range K, 2 / ((k : ℝ) + 1) ^ 2
      ≤ ∑ k ∈ Finset.range K, (4 / ((k : ℝ) + 1) - 4 / ((k : ℝ) + 2)) :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = 4 / ((0 : ℕ) + 1 : ℝ) - 4 / ((K : ℝ) + 1) := by
        rw [← Finset.sum_range_sub' (fun k : ℕ => 4 / ((k : ℝ) + 1)) K]
        apply Finset.sum_congr rfl
        intro k _
        push_cast
        ring_nf
    _ ≤ 4 := by
        have : (0:ℝ) ≤ 4 / ((K : ℝ) + 1) := by positivity
        norm_num
        linarith

/-- §4 引理 1：对每个 `g : ω → ω` 存在 `H_g ∈ ℋ` 使 `g⁻¹[H_g] ∉ 𝒲`。
    证明按原文三分支：无穷纤维、`E_C` 分支、解析估计排除后区间块构造。 -/
theorem gk_lemma1 (g : ℕ → ℕ) :
    ∃ H : Set ℕ, Summable (H.indicator hWeight) ∧
      ¬ Summable ((g ⁻¹' H).indicator wWeight) := by
  by_cases hfib : ∃ j, ¬ Summable ((g ⁻¹' {j}).indicator wWeight)
  · obtain ⟨j, hj⟩ := hfib
    exact ⟨{j}, gk_summable_indicator_finite (fun i => (hWeight_pos i).le)
      (Set.finite_singleton j), hj⟩
  push_neg at hfib
  -- `v j = ∑_{g i = j} w i`（原文 (4) 前的定义）。
  set v : ℕ → ℝ := fun j => ∑' i, (g ⁻¹' {j}).indicator wWeight i with hv
  have hv_nonneg : ∀ j, 0 ≤ v j := fun j =>
    tsum_nonneg fun i => Set.indicator_nonneg (fun k _ => (wWeight_pos k).le) i
  -- `w` 在 `g⁻¹H` 可和 ⇒ `v` 在 `H` 可和（非负可数求和重排）。
  have htransfer : ∀ H : Set ℕ, Summable ((g ⁻¹' H).indicator wWeight) →
      Summable (H.indicator v) := by
    intro H hH
    apply summable_indicator_of_finset_le hv_nonneg
      (C := ∑' i, (g ⁻¹' H).indicator wWeight i)
    intro s hs
    have heq : ∑ j ∈ s, v j
        = ∑' i, ∑ j ∈ s, (g ⁻¹' {j}).indicator wWeight i := by
      rw [Summable.tsum_finsetSum (fun j _ => hfib j)]
    rw [heq]
    refine (summable_sum (fun j _ => hfib j)).tsum_le_tsum ?_ hH
    · intro i
      have hinner : ∑ j ∈ s, (g ⁻¹' {j}).indicator wWeight i
          = if g i ∈ s then wWeight i else 0 := by
        by_cases hgi : g i ∈ s
        · rw [if_pos hgi, Finset.sum_eq_single (g i)]
          · rw [Set.indicator_of_mem (by simp)]
          · intro j _ hj
            rw [Set.indicator_of_notMem]
            simp only [Set.mem_preimage, Set.mem_singleton_iff]
            exact fun h => hj h.symm
          · intro h; exact absurd hgi h
        · rw [if_neg hgi]
          apply Finset.sum_eq_zero
          intro j hj
          rw [Set.indicator_of_notMem]
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          intro h
          apply hgi
          rw [h]; exact hj
      rw [hinner]
      by_cases hgi : g i ∈ s
      · rw [if_pos hgi, Set.indicator_of_mem (show i ∈ g ⁻¹' H from hs hgi)]
      · rw [if_neg hgi]
        exact Set.indicator_nonneg (fun k _ => (wWeight_pos k).le) i
  set E : ℕ → Set ℕ := fun C => {j | (C : ℝ) * hWeight j < v j} with hE
  by_cases hcase : ∃ C ≥ 1, Summable ((E C).indicator hWeight) ∧
      ¬ Summable ((E C).indicator v)
  · obtain ⟨C, -, h1, h2⟩ := hcase
    exact ⟨E C, h1, fun h => h2 (htransfer _ h)⟩
  -- 否则每个 `E_C` 的 `h` 权重和无穷（解析估计）。
  have hE_not : ∀ C ≥ 1, ¬ Summable ((E C).indicator hWeight) := by
    intro C hC hsum
    have hvsum : Summable ((E C).indicator v) := by
      by_contra h
      exact hcase ⟨C, hC, hsum, h⟩
    set V := ∑' j, (E C).indicator v j with hVdef
    have hV : 0 ≤ V := tsum_nonneg fun j =>
      Set.indicator_nonneg (fun k _ => hv_nonneg k) j
    -- 原文估计：`N/⌈√N⌉ ≤ V_C + C(1+log(C⌈√N⌉))`，此处用粗界 `2C√(C⌈√N⌉)`。
    have hbound : ∀ N : ℕ, 1 ≤ N →
        (N : ℝ) / (Nat.ceil (Real.sqrt (N : ℝ)) : ℝ)
          ≤ V + (C : ℝ) * (2 * Real.sqrt ((C : ℝ) * Nat.ceil (Real.sqrt (N : ℝ)))) := by
      intro N hN
      set q := Nat.ceil (Real.sqrt (N : ℝ)) with hq
      have hqpos : 0 < q := Nat.ceil_pos.mpr
        (Real.sqrt_pos.mpr (by exact_mod_cast hN))
      have hw_lower : ∀ i < N, 1 / (q : ℝ) ≤ wWeight i := by
        intro i hi
        unfold wWeight
        apply one_div_le_one_div_of_le (by exact_mod_cast ceil_sqrt_pos i)
        have hle : Nat.ceil (Real.sqrt ((i : ℝ) + 1)) ≤ q := by
          apply Nat.ceil_mono
          apply Real.sqrt_le_sqrt
          have h : (i : ℝ) + 1 ≤ (N : ℝ) := by
            have h' : i + 1 ≤ N := hi
            exact_mod_cast h'
          linarith
        exact_mod_cast hle
      have hLHS : (N : ℝ) / (q : ℝ) ≤ ∑ i ∈ Finset.range N, wWeight i := by
        have h := Finset.card_nsmul_le_sum (Finset.range N) wWeight (1 / (q : ℝ))
          (fun i hi => hw_lower i (Finset.mem_range.mp hi))
        simp only [Finset.card_range, nsmul_eq_mul] at h
        rwa [div_eq_mul_one_div]
      have hdecomp : ∑ i ∈ Finset.range N, wWeight i
          ≤ ∑ j ∈ (Finset.range N).image g, v j := by
        classical
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range N)
          (t := (Finset.range N).image g) (g := g)
          (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩) wWeight]
        apply Finset.sum_le_sum
        intro j _
        exact finset_sum_le_tsum_indicator (fun i => (wWeight_pos i).le) (hfib j)
          (by intro i hi
              simp only [Finset.mem_filter, Finset.mem_coe, Set.mem_preimage,
                Set.mem_singleton_iff] at hi ⊢
              exact hi.2)
      have hsplit : ∑ j ∈ (Finset.range N).image g, v j
          = (∑ j ∈ ((Finset.range N).image g).filter (· ∈ E C), v j)
            + ∑ j ∈ ((Finset.range N).image g).filter (· ∉ E C), v j :=
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
      have hpart1 : ∑ j ∈ ((Finset.range N).image g).filter (· ∈ E C), v j ≤ V :=
        finset_sum_le_tsum_indicator hv_nonneg hvsum
          (by intro j hj; exact (Finset.mem_filter.mp hj).2)
      have hpart2 : ∑ j ∈ ((Finset.range N).image g).filter (· ∉ E C), v j
          ≤ (C : ℝ) * (2 * Real.sqrt ((C : ℝ) * q)) := by
        have hsub : ((Finset.range N).image g).filter (· ∉ E C)
            ⊆ Finset.range (C * q) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range] at hj ⊢
          obtain ⟨⟨i, hiN, rfl⟩, hjE⟩ := hj
          simp only [hE, Set.mem_setOf_eq, not_lt] at hjE
          have hwi : wWeight i ≤ v (g i) := by
            have h := finset_sum_le_tsum_indicator (fun i => (wWeight_pos i).le)
              (hfib (g i)) (s := {i}) (by
                intro a ha
                simp only [Finset.mem_singleton, Finset.mem_coe, Set.mem_preimage,
                  Set.mem_singleton_iff] at ha ⊢
                rw [ha])
            simpa using h
          have h1 : (1 : ℝ) / q ≤ (C : ℝ) / ((g i : ℝ) + 1) := by
            have h2 := hw_lower i hiN
            unfold hWeight at hjE
            rw [mul_one_div] at hjE
            linarith [h2, hwi, hjE]
          rw [div_le_div_iff₀ (by exact_mod_cast hqpos) (by positivity)] at h1
          have h2 : g i + 1 ≤ C * q := by
            have hcast : ((g i + 1 : ℕ) : ℝ) ≤ ((C * q : ℕ) : ℝ) := by
              push_cast
              push_cast at h1
              nlinarith [h1]
            exact_mod_cast hcast
          omega
        calc ∑ j ∈ ((Finset.range N).image g).filter (· ∉ E C), v j
            ≤ ∑ j ∈ ((Finset.range N).image g).filter (· ∉ E C), (C : ℝ) * hWeight j := by
              apply Finset.sum_le_sum
              intro j hj
              have hjE := (Finset.mem_filter.mp hj).2
              simp only [hE, Set.mem_setOf_eq, not_lt] at hjE
              exact hjE
          _ ≤ ∑ j ∈ Finset.range (C * q), (C : ℝ) * hWeight j :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun j _ _ => mul_nonneg (by exact_mod_cast Nat.zero_le C)
                  (hWeight_pos j).le)
          _ = (C : ℝ) * ∑ j ∈ Finset.range (C * q), hWeight j := by
              rw [Finset.mul_sum]
          _ ≤ (C : ℝ) * (2 * Real.sqrt ((C : ℝ) * q)) := by
              apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast Nat.zero_le C)
              have h := gk_harmonic_le (C * q)
              have e : ((C * q : ℕ) : ℝ) = (C : ℝ) * q := by push_cast; ring
              rwa [e] at h
      rw [hsplit] at hdecomp
      linarith [hLHS, hdecomp, hpart1, hpart2]
    -- 取 `N = t⁴`，左边 `Ω(t²)`、右边 `O(t)`，矛盾。
    obtain ⟨t, ht⟩ := exists_nat_gt (V + 2 * C * Real.sqrt C + 1)
    have ht1 : 1 ≤ t := by
      by_contra h
      push_neg at h
      interval_cases t
      simp only [Nat.cast_zero] at ht
      nlinarith [hV, Real.sqrt_nonneg (C : ℝ),
        mul_nonneg (show (0:ℝ) ≤ 2 * C by positivity) (Real.sqrt_nonneg (C : ℝ))]
    have hN := hbound (t ^ 4) (Nat.one_le_pow 4 t ht1)
    have hceil : Nat.ceil (Real.sqrt ((t ^ 4 : ℕ) : ℝ)) = t ^ 2 := by
      have e : ((t ^ 4 : ℕ) : ℝ) = ((t : ℝ) ^ 2) ^ 2 := by push_cast; ring
      have e2 : ((t : ℝ) ^ 2) = ((t ^ 2 : ℕ) : ℝ) := by push_cast; ring
      rw [e, Real.sqrt_sq (by positivity), e2, Nat.ceil_natCast]
    rw [hceil] at hN
    have hsqrt : Real.sqrt ((C : ℝ) * ((t ^ 2 : ℕ) : ℝ)) = Real.sqrt C * t := by
      have e : ((t ^ 2 : ℕ) : ℝ) = (t : ℝ) ^ 2 := by push_cast; ring
      rw [e, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hsqrt] at hN
    have hLHS : ((t ^ 4 : ℕ) : ℝ) / ((t ^ 2 : ℕ) : ℝ) = (t : ℝ) ^ 2 := by
      push_cast
      field_simp
    rw [hLHS] at hN
    have ht' : V + 2 * C * Real.sqrt C + 1 < (t : ℝ) := ht
    have htpos : (0 : ℝ) < t := by exact_mod_cast ht1
    nlinarith [hN, ht', hV, Real.sqrt_nonneg (C : ℝ),
      mul_lt_mul_of_pos_left ht' htpos,
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ t by exact_mod_cast ht1) hV]
  -- 区间块：`H_k = E_{(k+1)²} ∩ [L_k, R_k]`，`h` 和约 `(k+1)⁻²`、`v` 和 `≥ 1`。
  have hblock : ∀ (m L : ℕ), 1 ≤ m → m ^ 2 ≤ L →
      ∃ R, L < R ∧
        1 / ((m : ℝ) ^ 2) ≤ ∑ j ∈ (Finset.Ico L R).filter (· ∈ E (m ^ 2)), hWeight j ∧
        ∑ j ∈ (Finset.Ico L R).filter (· ∈ E (m ^ 2)), hWeight j ≤ 2 / ((m : ℝ) ^ 2) := by
    intro m L hm hL
    have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
    have hnot := gk_not_summable_diff_Iio (fun i => (hWeight_pos i).le)
      (hE_not (m ^ 2) hm2) L
    obtain ⟨s, hs_sub, hs_sum⟩ := gk_exists_finset_sum_gt
      (fun i => (hWeight_pos i).le) hnot (1 / ((m : ℝ) ^ 2))
    obtain ⟨R0, hR0⟩ : ∃ R0, L < R0 ∧ 1 / ((m : ℝ) ^ 2) ≤
        ∑ j ∈ (Finset.Ico L R0).filter (· ∈ E (m ^ 2)), hWeight j := by
      refine ⟨max (s.sup id + 1) (L + 1), by omega, le_trans hs_sum.le ?_⟩
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (hWeight_pos i).le)
      intro j hj
      have hjA := hs_sub hj
      simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨?_, ?_⟩, hjA.1⟩
      · by_contra h
        exact hjA.2 (by simp only [Set.mem_Iio]; omega)
      · have hle : j ≤ s.sup id := Finset.le_sup (f := id) hj
        omega
    have hex : ∃ R, L < R ∧ 1 / ((m : ℝ) ^ 2) ≤
        ∑ j ∈ (Finset.Ico L R).filter (· ∈ E (m ^ 2)), hWeight j := ⟨R0, hR0⟩
    set R := Nat.find hex with hRdef
    obtain ⟨hLR, hRsum⟩ := Nat.find_spec hex
    refine ⟨R, hLR, hRsum, ?_⟩
    have hhead : ∑ j ∈ (Finset.Ico L (R - 1)).filter (· ∈ E (m ^ 2)), hWeight j
        < 1 / ((m : ℝ) ^ 2) := by
      by_cases hcase : R - 1 = L
      · rw [hcase]
        simp only [Finset.Ico_self, Finset.filter_empty, Finset.sum_empty]
        positivity
      · have hmin := Nat.find_min hex (show R - 1 < R by omega)
        have hL' : L < R - 1 := by omega
        exact not_le.mp (not_and.mp hmin hL')
    have hsplit : ∑ j ∈ (Finset.Ico L R).filter (· ∈ E (m ^ 2)), hWeight j
        ≤ (∑ j ∈ (Finset.Ico L (R - 1)).filter (· ∈ E (m ^ 2)), hWeight j)
          + hWeight (R - 1) := by
      have hR1 : R - 1 + 1 = R := by omega
      conv_lhs => rw [← hR1]
      rw [Nat.Ico_succ_right_eq_insert_Ico (by omega : L ≤ R - 1), Finset.filter_insert]
      by_cases hmem : R - 1 ∈ E (m ^ 2)
      · rw [if_pos hmem, Finset.sum_insert (by
          simp only [Finset.mem_filter, Finset.mem_Ico]
          omega)]
        linarith [le_refl (∑ j ∈ (Finset.Ico L (R - 1)).filter (· ∈ E (m ^ 2)), hWeight j)]
      · rw [if_neg hmem]
        have := (hWeight_pos (R - 1)).le
        linarith
    have hlast : hWeight (R - 1) ≤ 1 / ((m : ℝ) ^ 2) := by
      unfold hWeight
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : ((m : ℝ) ^ 2) ≤ ((R - 1 : ℕ) : ℝ) + 1 := by
        have h : ((m ^ 2 : ℕ) : ℝ) ≤ ((R - 1 + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m ^ 2 ≤ R - 1 + 1)
        push_cast at h
        push_cast
        nlinarith [h]
      nlinarith [hcast]
    have e : (2 : ℝ) / ((m : ℝ) ^ 2) = 1 / ((m : ℝ) ^ 2) + 1 / ((m : ℝ) ^ 2) := by ring
    rw [e]
    linarith [hsplit, hhead.le, hlast]
  choose F hF using fun k L => hblock (k + 1) (max ((k + 1) ^ 2) L)
    (Nat.succ_pos k) (le_max_left _ _)
  set Rseq : ℕ → ℕ := fun k => Nat.rec 0 (fun k prev => F k prev) k with hRseq
  have Rseq_succ : ∀ k, Rseq (k + 1) = F k (Rseq k) := fun k => rfl
  set Lk : ℕ → ℕ := fun k => max ((k + 1) ^ 2) (Rseq k) with hLk
  set Hk : ℕ → Finset ℕ := fun k =>
    (Finset.Ico (Lk k) (Rseq (k + 1))).filter (· ∈ E ((k + 1) ^ 2)) with hHk
  have hRseq_strict : StrictMono Rseq := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [Rseq_succ]
    have h := (hF k (Rseq k)).1
    have hle : Rseq k ≤ Lk k := le_max_right _ _
    omega
  have hHk_hsum : ∀ (k : ℕ), 1 / (((k : ℝ) + 1) ^ 2) ≤ ∑ j ∈ Hk k, hWeight j ∧
      ∑ j ∈ Hk k, hWeight j ≤ 2 / (((k : ℝ) + 1) ^ 2) := by
    intro k
    have h := (hF k (Rseq k)).2
    push_cast at h
    exact h
  have hHk_vsum : ∀ (k : ℕ), 1 ≤ ∑ j ∈ Hk k, v j := by
    intro k
    have hterm : ∀ j ∈ Hk k, ((k : ℝ) + 1) ^ 2 * hWeight j ≤ v j := by
      intro j hj
      have hjE : j ∈ E ((k + 1) ^ 2) := (Finset.mem_filter.mp hj).2
      simp only [hE, Set.mem_setOf_eq] at hjE
      have e : (((k + 1) ^ 2 : ℕ) : ℝ) = ((k : ℝ) + 1) ^ 2 := by push_cast; ring
      rw [e] at hjE
      exact hjE.le
    calc (1 : ℝ) = ((k : ℝ) + 1) ^ 2 * (1 / (((k : ℝ) + 1) ^ 2)) := by field_simp
      _ ≤ ((k : ℝ) + 1) ^ 2 * ∑ j ∈ Hk k, hWeight j :=
          mul_le_mul_of_nonneg_left (hHk_hsum k).1 (by positivity)
      _ = ∑ j ∈ Hk k, ((k : ℝ) + 1) ^ 2 * hWeight j := by rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Hk k, v j := Finset.sum_le_sum hterm
  have hHk_disj : Pairwise (Function.onFun Disjoint Hk) := by
    intro k k' hkk'
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj hj'
    simp only [hHk, Finset.mem_filter, Finset.mem_Ico] at hj hj'
    rcases lt_or_gt_of_ne hkk' with h | h
    · have h1 : Rseq (k + 1) ≤ Rseq k' := hRseq_strict.monotone h
      have h2 : Rseq k' ≤ Lk k' := le_max_right _ _
      omega
    · have h1 : Rseq (k' + 1) ≤ Rseq k := hRseq_strict.monotone h
      have h2 : Rseq k ≤ Lk k := le_max_right _ _
      omega
  have hcover : ∀ s : Finset ℕ, (s : Set ℕ) ⊆ ⋃ k, (Hk k : Set ℕ) →
      ∃ K, s ⊆ (Finset.range K).biUnion Hk := by
    intro s
    induction s using Finset.induction with
    | empty => intro _; exact ⟨0, by simp⟩
    | insert j s hj ih =>
      intro hs
      have hjH : j ∈ ⋃ k, (Hk k : Set ℕ) := hs (by simp)
      simp only [Set.mem_iUnion, Finset.mem_coe] at hjH
      obtain ⟨k, hk⟩ := hjH
      obtain ⟨K, hK⟩ := ih (fun i hi => hs (Finset.mem_coe.mpr
        (Finset.mem_insert_of_mem (Finset.mem_coe.mp hi))))
      refine ⟨max K (k + 1), ?_⟩
      intro i hi
      simp only [Finset.mem_biUnion, Finset.mem_range]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨k, by omega, hk⟩
      · obtain ⟨k', hk', hi'⟩ := Finset.mem_biUnion.mp (hK hi)
        have hk'K : k' < K := Finset.mem_range.mp hk'
        exact ⟨k', by omega, hi'⟩
  refine ⟨⋃ k, (Hk k : Set ℕ), ?_, ?_⟩
  · apply summable_indicator_of_finset_le (fun i => (hWeight_pos i).le) (C := 4)
    intro s hs
    obtain ⟨K, hK⟩ := hcover s hs
    calc ∑ j ∈ s, hWeight j
        ≤ ∑ j ∈ (Finset.range K).biUnion Hk, hWeight j :=
          Finset.sum_le_sum_of_subset_of_nonneg hK
            (fun i _ _ => (hWeight_pos i).le)
      _ = ∑ k ∈ Finset.range K, ∑ j ∈ Hk k, hWeight j :=
          Finset.sum_biUnion (fun k _ k' _ hkk' => hHk_disj hkk')
      _ ≤ ∑ k ∈ Finset.range K, 2 / (((k : ℝ) + 1) ^ 2) :=
          Finset.sum_le_sum fun k _ => (hHk_hsum k).2
      _ ≤ 4 := gk_sum_two_div_sq_le K
  · intro hsum
    have hvsum := htransfer _ hsum
    obtain ⟨K, hK⟩ := exists_nat_gt (∑' j, (⋃ k, (Hk k : Set ℕ)).indicator v j)
    have hle : (K : ℝ) ≤ ∑' j, (⋃ k, (Hk k : Set ℕ)).indicator v j := by
      calc (K : ℝ) = ∑ k ∈ Finset.range K, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range K, ∑ j ∈ Hk k, v j :=
            Finset.sum_le_sum fun k _ => hHk_vsum k
        _ = ∑ j ∈ (Finset.range K).biUnion Hk, v j :=
            (Finset.sum_biUnion (fun k _ k' _ hkk' => hHk_disj hkk')).symm
        _ ≤ ∑' j, (⋃ k, (Hk k : Set ℕ)).indicator v j :=
            finset_sum_le_tsum_indicator hv_nonneg hvsum (by
              intro j hj
              simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range] at hj
              obtain ⟨k, -, hjk⟩ := hj
              exact Set.mem_iUnion.mpr ⟨k, Finset.mem_coe.mpr hjk⟩)
    linarith

/-! ## §5：`ℋ ≰°_LT 𝒲`（critical 节点论证） -/

theorem gk_not_lt_h_w : ¬ gk_ltLE gk_hDual gk_wDual := by
  rintro ⟨Δ, a, hΔanti, htrees⟩
  -- `𝒲*` 是滤子：交封闭、成员非空；正集与滤子集必交。
  have hwDual_inter : ∀ {A B : Set ℕ}, gk_wDual A → gk_wDual B →
      gk_wDual (A ∩ B) := by
    intro A B hA hB
    unfold gk_wDual at *
    rw [Set.compl_inter]
    exact gk_summable_indicator_union (fun i => (wWeight_pos i).le) hA hB
  have hwDual_nonempty : ∀ {A : Set ℕ}, gk_wDual A → A.Nonempty := by
    intro A hA
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    exact gk_not_summable_w_univ (by simpa [gk_wDual] using hA)
  have hmeet : ∀ {P A : Set ℕ}, ¬ Summable (P.indicator wWeight) → gk_wDual A →
      (P ∩ A).Nonempty := by
    intro P A hP hA
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hP
    apply gk_summable_indicator_subset (fun i => (wWeight_pos i).le) _ hA
    intro i hi
    by_contra hiA
    rw [Set.mem_compl_iff, not_not] at hiA
    have hmem : i ∈ P ∩ A := ⟨hi, hiA⟩
    rw [h] at hmem
    exact hmem
  -- 对目标 `ω` 取见证树 `T₀`，剪掉 Δ 节点的严格后代得 `S`。
  obtain ⟨T0, hT0tree, hT0branch⟩ := htrees Set.univ (by
    unfold gk_hDual
    simp only [Set.compl_univ]
    exact gk_summable_indicator_finite (fun i => (hWeight_pos i).le)
      Set.finite_empty)
  set S : Set (List ℕ) := {s ∈ T0 | ¬ ∃ d ∈ Δ, d <+: s ∧ d ≠ s} with hS
  have hrootS : ([] : List ℕ) ∈ S := by
    refine ⟨hT0tree.1, ?_⟩
    rintro ⟨d, -, hdpre, hdne⟩
    exact hdne (List.eq_nil_of_prefix_nil hdpre)
  have hS_pre : ∀ s ∈ S, ∀ t, t <+: s → t ∈ S := by
    intro s hs t ht
    refine ⟨hT0tree.2.1 s hs.1 t ht, fun ⟨d, hdΔ, hdpre, hdne⟩ =>
      hs.2 ⟨d, hdΔ, hdpre.trans ht, ?_⟩⟩
    intro hdeq
    apply hdne
    apply hdpre.eq_of_length_le
    have h1 := ht.length_le
    have h2 : d.length = s.length := by rw [hdeq]
    omega
  have hS_succ : ∀ s ∈ S, s ∉ Δ → gk_wDual (gk_succ S s) := by
    intro s hs hsΔ
    have heq : gk_succ S s = gk_succ T0 s := by
      ext n
      constructor
      · intro hn; exact hn.1
      · intro hn
        refine ⟨hn, fun ⟨d, hdΔ, hdpre, hdne⟩ => ?_⟩
        by_cases hlen : d.length ≤ s.length
        · apply hs.2
          refine ⟨d, hdΔ, ?_, fun hdeq => hsΔ (by rw [← hdeq]; exact hdΔ)⟩
          have htake : d = s.take d.length :=
            (List.prefix_iff_eq_take.mp hdpre).trans
              (List.take_append_of_le_length hlen)
          rw [htake]
          exact List.take_prefix _ _
        · have hlen2 : d.length = (s ++ [n]).length := by
            have h1 := hdpre.length_le
            simp only [List.length_append, List.length_singleton] at h1 ⊢
            omega
          exact hdne (hdpre.eq_of_length_le (by omega))
    rw [heq]
    exact hT0tree.2.2 s hs.1
  -- `S` 无无限枝，故子节点关系良基。
  have hS_no_branch : ∀ x : ℕ → ℕ, ¬ ∀ n, gk_take x n ∈ S := by
    intro x hx
    obtain ⟨m, hmΔ, -⟩ := hT0branch x (fun n => (hx n).1)
    have h1 := hx (m + 1)
    apply h1.2
    refine ⟨gk_take x m, hmΔ, gk_take_prefix x (by omega), fun heq => ?_⟩
    have hlen := congrArg List.length heq
    simp only [gk_take, List.length_map, List.length_range] at hlen
    omega
  set r : {s // s ∈ S} → {s // s ∈ S} → Prop :=
    fun t s => ∃ n, t.1 = s.1 ++ [n] with hr
  have hwf : WellFounded r := by
    constructor
    intro s
    by_contra hacc
    have hstep : ∀ t : {s // s ∈ S}, ¬ Acc r t → ∃ u, r u t ∧ ¬ Acc r u := by
      intro t ht
      by_contra h
      push_neg at h
      exact ht ⟨t, fun u hu => h u hu⟩
    choose next hnext using fun t (ht : ¬ Acc r t) => hstep t ht
    set seq : ℕ → Σ' t : {s // s ∈ S}, ¬ Acc r t := fun k =>
      Nat.rec ⟨s, hacc⟩ (fun _ u => ⟨next u.1 u.2, (hnext u.1 u.2).2⟩) k with hseq
    have hchild : ∀ k, ∃ n, (seq (k + 1)).1.1 = (seq k).1.1 ++ [n] := fun k =>
      (hnext (seq k).1 (seq k).2).1
    choose d hd using hchild
    obtain ⟨x, hx⟩ := gk_branch_of_seq (fun k => (seq k).1.1) d hd
    apply hS_no_branch x
    intro n
    by_cases hn : n ≤ ((seq 0).1.1).length
    · have h1 : gk_take x n <+: (seq 0).1.1 := by
        have h2 := gk_take_prefix x hn
        rwa [show gk_take x ((seq 0).1.1).length = (seq 0).1.1 from by
          have h3 := hx 0
          simpa using h3] at h2
      exact hS_pre _ (seq 0).1.2 _ h1
    · have h2 := hx (n - ((seq 0).1.1).length)
      rw [show ((seq 0).1.1).length + (n - ((seq 0).1.1).length) = n by omega] at h2
      rw [h2]
      exact (seq _).1.2
  -- 良基递归标号 `ν`：叶标输出，非叶标最小的正纤维标号，否则 `⊥`。
  set F : (s : {s // s ∈ S}) → ((t : {s // s ∈ S}) → r t s → Option ℕ) → Option ℕ :=
    fun s ih =>
      if s.1 ∈ Δ then some (a s.1)
      else if h : ∃ c, ¬ Summable
          ({n | ∃ h : s.1 ++ [n] ∈ S,
            ih ⟨s.1 ++ [n], h⟩ ⟨n, rfl⟩ = some c}.indicator wWeight)
        then some (Nat.find h) else none with hF
  set ν : {s // s ∈ S} → Option ℕ := hwf.fix F with hνdef
  set P : {s // s ∈ S} → ℕ → Set ℕ := fun s c =>
    {n | ∃ h : s.1 ++ [n] ∈ S, ν ⟨s.1 ++ [n], h⟩ = some c} with hP
  set botset : {s // s ∈ S} → Set ℕ := fun s =>
    {n | ∃ h : s.1 ++ [n] ∈ S, ν ⟨s.1 ++ [n], h⟩ = none} with hbotset
  have hν_unfold : ∀ s : {s // s ∈ S}, ν s =
      if s.1 ∈ Δ then some (a s.1)
      else if h : ∃ c, ¬ Summable ((P s c).indicator wWeight)
        then some (Nat.find h) else none := by
    intro s
    have heq : ν s = F s (fun t _ => ν t) := WellFounded.fix_eq hwf F s
    rw [heq]
  have hν_leaf : ∀ s : {s // s ∈ S}, s.1 ∈ Δ → ν s = some (a s.1) := by
    intro s hs
    rw [hν_unfold s, if_pos hs]
  have hν_none_of : ∀ s : {s // s ∈ S}, s.1 ∉ Δ →
      (∀ c, Summable ((P s c).indicator wWeight)) → ν s = none := by
    intro s hsΔ hPsum
    rw [hν_unfold s, if_neg hsΔ, dif_neg]
    push_neg
    exact hPsum
  have hP_of_ν_some : ∀ (s : {s // s ∈ S}) (c : ℕ), s.1 ∉ Δ → ν s = some c →
      ¬ Summable ((P s c).indicator wWeight) := by
    intro s c hsΔ hν
    by_contra hsum
    have hex : ∃ c', ¬ Summable ((P s c').indicator wWeight) := by
      by_contra h
      push_neg at h
      rw [hν_none_of s hsΔ h] at hν
      exact absurd hν.symm (Option.some_ne_none c)
    rw [hν_unfold s, if_neg hsΔ, dif_pos hex] at hν
    have hc : c = Nat.find hex := (Option.some.inj hν).symm
    subst hc
    exact Nat.find_spec hex hsum
  have hP_of_ν_none : ∀ (s : {s // s ∈ S}) (c : ℕ), ν s = none →
      Summable ((P s c).indicator wWeight) := by
    intro s c hν
    by_contra hsum
    have hsΔ : s.1 ∉ Δ := by
      intro hs
      rw [hν_leaf s hs] at hν
      exact absurd hν (Option.some_ne_none _)
    rw [hν_unfold s, if_neg hsΔ, dif_pos ⟨c, hsum⟩] at hν
    exact absurd hν (Option.some_ne_none _)
  have hnotΔ_of_ν_none : ∀ s : {s // s ∈ S}, ν s = none → s.1 ∉ Δ := by
    intro s hν hs
    rw [hν_leaf s hs] at hν
    exact absurd hν (Option.some_ne_none _)
  -- critical 节点：标 `⊥` 且 `⊥`-后继集属于 `𝒲`。
  set crit : {s // s ∈ S} → Prop := fun s =>
    ν s = none ∧ Summable ((botset s).indicator wWeight) with hcrit
  -- 沿同标记下降到叶。
  have hdesc_some : ∀ (T : Set (List ℕ)), gk_tree gk_wDual T →
      ∀ s : {s // s ∈ S}, s.1 ∈ T → ∀ c, ν s = some c →
      ∃ d ∈ Δ, d ∈ T ∧ a d = c ∧ s.1 <+: d := by
    intro T hT s
    induction s using WellFounded.induction hwf with
    | _ s ih =>
      intro hsT c hν
      by_cases hsΔ : s.1 ∈ Δ
      · refine ⟨s.1, hsΔ, hsT, ?_, List.prefix_rfl⟩
        have h := hν_leaf s hsΔ
        rw [hν] at h
        exact (Option.some.inj h).symm
      · have hP : ¬ Summable ((P s c).indicator wWeight) :=
          hP_of_ν_some s c hsΔ hν
        have hsuccR : gk_wDual (gk_succ S s.1 ∩ gk_succ T s.1) :=
          hwDual_inter (hS_succ s.1 s.2 hsΔ) (hT.2.2 s.1 hsT)
        obtain ⟨n, hnP, hnS, hnT⟩ := hmeet hP hsuccR
        obtain ⟨hchildS, hνchild⟩ := hnP
        obtain ⟨d, hdΔ, hdT, had, hpre⟩ :=
          ih ⟨s.1 ++ [n], hchildS⟩ ⟨n, rfl⟩ hnT c hνchild
        exact ⟨d, hdΔ, hdT, had, List.IsPrefix.trans (⟨[n], rfl⟩ : s.1 <+: s.1 ++ [n]) hpre⟩
  -- 沿 `⊥` 下降到 critical 节点。
  have hdesc_crit : ∀ (T : Set (List ℕ)), gk_tree gk_wDual T →
      ∀ s : {s // s ∈ S}, s.1 ∈ T → ν s = none →
      ∃ t : {s // s ∈ S}, t.1 ∈ T ∧ s.1 <+: t.1 ∧ crit t := by
    intro T hT s
    induction s using WellFounded.induction hwf with
    | _ s ih =>
      intro hsT hν
      by_cases hcrits : crit s
      · exact ⟨s, hsT, List.prefix_rfl, hcrits⟩
      · have hbot : ¬ Summable ((botset s).indicator wWeight) :=
          fun h => hcrits ⟨hν, h⟩
        have hsuccR : gk_wDual (gk_succ S s.1 ∩ gk_succ T s.1) :=
          hwDual_inter (hS_succ s.1 s.2 (hnotΔ_of_ν_none s hν)) (hT.2.2 s.1 hsT)
        obtain ⟨n, hnbot, hnS, hnT⟩ := hmeet hbot hsuccR
        obtain ⟨hchildS, hνchild⟩ := hnbot
        obtain ⟨t, htT, hpre, hcritt⟩ :=
          ih ⟨s.1 ++ [n], hchildS⟩ ⟨n, rfl⟩ hnT hνchild
        exact ⟨t, htT, List.IsPrefix.trans (⟨[n], rfl⟩ : s.1 <+: s.1 ++ [n]) hpre, hcritt⟩
  -- 叶延伸为无限枝，与目标集矛盾（反链保证输出唯一）。
  have hcontra : ∀ (T : Set (List ℕ)), gk_tree gk_wDual T →
      ∀ d ∈ Δ, d ∈ T → ∀ A : Set ℕ, a d ∉ A →
      ¬ (∀ x, (∀ n, gk_take x n ∈ T) →
        ∃ n, gk_take x n ∈ Δ ∧ a (gk_take x n) ∈ A) := by
    intro T hT d hdΔ hdT A hadA hbranch
    obtain ⟨x, hxT, hxd⟩ := gk_exists_branch hT.2.1
      (fun s hs => hwDual_nonempty (hT.2.2 s hs)) hdT
    obtain ⟨n, hnΔ, hnA⟩ := hbranch x hxT
    have heq : gk_take x n = d := by
      rcases le_total n d.length with h | h
      · have hpre : gk_take x n <+: d := by
          have h2 := gk_take_prefix x h
          rwa [hxd] at h2
        exact hΔanti _ hnΔ _ hdΔ hpre
      · have hpre : d <+: gk_take x n := by
          have h2 := gk_take_prefix x h
          rwa [hxd] at h2
        exact (hΔanti _ hdΔ _ hnΔ hpre).symm
    rw [heq] at hnA
    exact hadA hnA
  -- 根标记分两种情形。
  by_cases hroot : ∃ c, ν ⟨[], hrootS⟩ = some c
  · obtain ⟨c, hc⟩ := hroot
    obtain ⟨T, hT, hbranch⟩ := htrees (Set.univ \ {c}) (by
      have heq : (Set.univ \ {c})ᶜ = {c} := by ext i; simp
      unfold gk_hDual
      rw [heq]
      exact gk_summable_indicator_finite (fun i => (hWeight_pos i).le)
        (Set.finite_singleton c))
    obtain ⟨d, hdΔ, hdT, had, -⟩ := hdesc_some T hT ⟨[], hrootS⟩ hT.1 c hc
    exact hcontra T hT d hdΔ hdT _ (by rw [had]; simp) hbranch
  have hroot_none : ν ⟨[], hrootS⟩ = none := by
    cases h : ν ⟨[], hrootS⟩ with
    | none => rfl
    | some c => exact absurd ⟨c, h⟩ hroot
  -- critical 节点的标签函数与引理 1 反例集。
  set Dset : {s // s ∈ S} → Set ℕ := fun s =>
    {n | ∃ h : s.1 ++ [n] ∈ S, ν ⟨s.1 ++ [n], h⟩ ≠ none} with hDset
  set gfun : {s // s ∈ S} → ℕ → ℕ := fun s n =>
    if h : s.1 ++ [n] ∈ S then (ν ⟨s.1 ++ [n], h⟩).getD 0 else 0 with hgfun
  have hgfun_of_mem : ∀ (s : {s // s ∈ S}) (n c : ℕ),
      n ∈ P s c → gfun s n = c := by
    intro s n c hn
    obtain ⟨h, hν⟩ := hn
    simp only [hgfun, dif_pos h, hν, Option.getD_some]
  have hDset_compl : ∀ s : {s // s ∈ S}, crit s →
      Summable (((Dset s)ᶜ).indicator wWeight) := by
    intro s hs
    apply gk_summable_indicator_subset (fun i => (wWeight_pos i).le)
      (B := (gk_succ S s.1)ᶜ ∪ botset s)
    · intro n hn
      by_cases hsucc : n ∈ gk_succ S s.1
      · right
        refine ⟨hsucc, ?_⟩
        by_contra hν
        exact hn ⟨hsucc, hν⟩
      · left
        exact hsucc
    · apply gk_summable_indicator_union (fun i => (wWeight_pos i).le) _ hs.2
      exact hS_succ s.1 s.2 (hnotΔ_of_ν_none s hs.1)
  -- 每个节点赋一个 `ℋ` 集（critical 时为引理 1 的反例）。
  choose Hfun hHfun_h hHfun_w using fun s : {s // s ∈ S} => gk_lemma1 (gfun s)
  -- 编码节点序列与对角集 `H`。
  set Aseq : ℕ → Set ℕ := fun m =>
    match Encodable.decode m with
    | some s => if h : s ∈ S then Hfun ⟨s, h⟩ else ∅
    | none => ∅ with hAseq
  have hAseq_summable : ∀ m, Summable ((Aseq m).indicator hWeight) := by
    intro m
    simp only [hAseq]
    cases hdec : Encodable.decode (α := List ℕ) m with
    | none =>
      dsimp only
      exact gk_summable_indicator_finite (fun i => (hWeight_pos i).le)
        Set.finite_empty
    | some s =>
      dsimp only
      by_cases hs : s ∈ S
      · rw [dif_pos hs]; exact hHfun_h ⟨s, hs⟩
      · rw [dif_neg hs]
        exact gk_summable_indicator_finite (fun i => (hWeight_pos i).le)
          Set.finite_empty
  have hAseq_encode : ∀ s : {s // s ∈ S},
      Aseq (Encodable.encode s.1) = Hfun s := by
    intro s
    simp only [hAseq, Encodable.encodek, dif_pos s.2]
  -- 尾部截断点 `N_m`。
  have hNseq_exists : ∀ m, ∃ N, ∀ s : Finset ℕ, (s : Set ℕ) ⊆ Aseq m \ Set.Iio N →
      ∑ j ∈ s, hWeight j < (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    have hf : Summable ((Aseq m).indicator hWeight) := hAseq_summable m
    have htend := tendsto_sum_nat_add ((Aseq m).indicator hWeight)
    have hev : ∀ᶠ N in Filter.atTop,
        ∑' i, (Aseq m).indicator hWeight (i + N) < (1 / 2 : ℝ) ^ (m + 1) :=
      htend.eventually (gt_mem_nhds (by positivity))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    refine ⟨N, fun s hs => ?_⟩
    have hsum_eq : ∑ j ∈ s, hWeight j
        = ∑ k ∈ s.image (· - N), (Aseq m).indicator hWeight (k + N) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro j hj
        have hjA : j ∈ Aseq m := (hs hj).1
        have hjN : N ≤ j := by
          have h := (hs hj).2
          simp only [Set.mem_Iio, not_lt] at h
          exact h
        rw [Nat.sub_add_cancel hjN, Set.indicator_of_mem hjA]
      · intro x hx y hy hxy
        have hxN : N ≤ x := by
          have h := (hs hx).2
          simp only [Set.mem_Iio, not_lt] at h
          exact h
        have hyN : N ≤ y := by
          have h := (hs hy).2
          simp only [Set.mem_Iio, not_lt] at h
          exact h
        simp only [] at hxy
        omega
    rw [hsum_eq]
    apply lt_of_le_of_lt _ (hN N le_rfl)
    exact ((summable_nat_add_iff N).mpr hf).sum_le_tsum _
      (fun i _ => Set.indicator_nonneg (fun k _ => (hWeight_pos k).le) _)
  choose Nseq hNseq using hNseq_exists
  set Hdiag : Set ℕ := ⋃ m, (Aseq m \ Set.Iio (Nseq m)) with hHdiag
  have hHdiag_summable : Summable (Hdiag.indicator hWeight) := by
    apply summable_indicator_of_finset_le (fun i => (hWeight_pos i).le) (C := 1)
    intro s hs
    have hcover : ∃ M, ∀ j ∈ s, ∃ m < M, j ∈ Aseq m \ Set.Iio (Nseq m) := by
      induction s using Finset.induction with
      | empty => exact ⟨0, by simp⟩
      | insert j s hj ih =>
        have hjH : j ∈ Hdiag := hs (by simp)
        simp only [hHdiag, Set.mem_iUnion] at hjH
        obtain ⟨m, hm⟩ := hjH
        obtain ⟨M, hM⟩ := ih (fun i hi => hs (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_coe.mp hi))))
        refine ⟨max M (m + 1), fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨m, by omega, hm⟩
        · obtain ⟨m', hm', hi'⟩ := hM i hi
          exact ⟨m', by omega, hi'⟩
    obtain ⟨M, hM⟩ := hcover
    calc ∑ j ∈ s, hWeight j
        ≤ ∑ j ∈ s, ∑ m ∈ Finset.range M,
            (Aseq m \ Set.Iio (Nseq m)).indicator hWeight j := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨m, hmM, hjm⟩ := hM j hj
          calc hWeight j = (Aseq m \ Set.Iio (Nseq m)).indicator hWeight j :=
                (Set.indicator_of_mem hjm hWeight).symm
            _ ≤ ∑ m' ∈ Finset.range M,
                  (Aseq m' \ Set.Iio (Nseq m')).indicator hWeight j :=
                Finset.single_le_sum
                  (fun m' _ => Set.indicator_nonneg
                    (fun k _ => (hWeight_pos k).le) j)
                  (Finset.mem_range.mpr hmM)
      _ = ∑ m ∈ Finset.range M, ∑ j ∈ s,
            (Aseq m \ Set.Iio (Nseq m)).indicator hWeight j := Finset.sum_comm
      _ ≤ ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) := by
          apply Finset.sum_le_sum
          intro m _
          have heq : ∑ j ∈ s, (Aseq m \ Set.Iio (Nseq m)).indicator hWeight j
              = ∑ j ∈ s.filter (· ∈ Aseq m \ Set.Iio (Nseq m)), hWeight j := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ Aseq m \ Set.Iio (Nseq m) <;>
              simp [Set.indicator, hj]
          rw [heq]
          exact (hNseq m _ (fun j hj => (Finset.mem_filter.mp hj).2)).le
      _ ≤ 1 := by
          have hsum : Summable (fun m => (1 / 2 : ℝ) ^ (m + 1)) := by
            have h := summable_geometric_two
            exact (summable_nat_add_iff 1).mpr h
          have hle := hsum.sum_le_tsum (Finset.range M)
            (fun i _ => by positivity)
          have htsum : ∑' m, (1 / 2 : ℝ) ^ (m + 1) = 1 := by
            have h : (fun m => (1 / 2 : ℝ) ^ (m + 1))
                = fun m => (1 / 2) * (1 / 2) ^ m := by
              funext m; ring
            rw [h, tsum_mul_left, tsum_geometric_two]
            norm_num
          rwa [htsum] at hle
  have hAseq_diff_finite : ∀ m, (Aseq m \ Hdiag).Finite := by
    intro m
    apply Set.Finite.subset (Set.finite_Iio (Nseq m))
    intro j hj
    by_contra hjN
    simp only [Set.mem_Iio, not_lt] at hjN
    exact hj.2 (Set.mem_iUnion.mpr ⟨m, hj.1, by
      simp only [Set.mem_Iio, not_lt]; exact hjN⟩)
  -- critical 节点处 `Q_s ∉ 𝒲`。
  have hQ_not : ∀ s : {s // s ∈ S}, crit s →
      ¬ Summable (({n ∈ Dset s | gfun s n ∈ Hdiag}).indicator wWeight) := by
    intro s hs hQ
    apply hHfun_w s
    -- `g_s⁻¹[H_s] ⊆ Q_s ∪ (D_s)ᶜ ∪ g_s⁻¹[H_s \ H]`
    have hFfin : (Hfun s \ Hdiag).Finite := by
      have h := hAseq_diff_finite (Encodable.encode s.1)
      rwa [hAseq_encode s] at h
    have hpre_fin : Summable ((gfun s ⁻¹' (Hfun s \ Hdiag)).indicator wWeight) := by
      apply gk_summable_indicator_subset (fun i => (wWeight_pos i).le)
        (B := (Dset s)ᶜ ∪ ⋃ c ∈ Hfun s \ Hdiag, P s c)
      · intro n hn
        by_cases hnD : n ∈ Dset s
        · right
          obtain ⟨h, hν⟩ := hnD
          cases hν' : ν ⟨s.1 ++ [n], h⟩ with
          | none => exact absurd hν' hν
          | some c =>
            have hgc : gfun s n = c := hgfun_of_mem s n c ⟨h, hν'⟩
            exact Set.mem_biUnion (hgc ▸ hn) ⟨h, hν'⟩
        · left; exact hnD
      · apply gk_summable_indicator_union (fun i => (wWeight_pos i).le)
          (hDset_compl s hs)
        -- 有限并
        obtain ⟨t, ht⟩ := hFfin.exists_finset_coe
        rw [← ht]
        clear ht
        induction t using Finset.induction with
        | empty => simp [gk_summable_indicator_finite
            (fun i => (wWeight_pos i).le) Set.finite_empty]
        | insert c t hc ih =>
          rw [Finset.coe_insert, Set.biUnion_insert]
          exact gk_summable_indicator_union (fun i => (wWeight_pos i).le)
            (hP_of_ν_none s c hs.1) ih
    apply gk_summable_indicator_subset (fun i => (wWeight_pos i).le)
      (B := {n ∈ Dset s | gfun s n ∈ Hdiag} ∪ (Dset s)ᶜ
        ∪ gfun s ⁻¹' (Hfun s \ Hdiag))
    · intro n hn
      by_cases hnD : n ∈ Dset s
      · by_cases hnH : gfun s n ∈ Hdiag
        · left; left; exact ⟨hnD, hnH⟩
        · right; exact ⟨hn, hnH⟩
      · left; right; exact hnD
    · exact gk_summable_indicator_union (fun i => (wWeight_pos i).le)
        (gk_summable_indicator_union (fun i => (wWeight_pos i).le) hQ
          (hDset_compl s hs)) hpre_fin
  -- 对目标 `ω ∖ H` 取树，下降到 critical 节点后与 `Q_s` 相交，矛盾。
  obtain ⟨T, hT, hbranch⟩ := htrees (Set.univ \ Hdiag) (by
    have heq : (Set.univ \ Hdiag)ᶜ = Hdiag := by ext i; simp
    unfold gk_hDual
    rw [heq]
    exact hHdiag_summable)
  obtain ⟨t, htT, -, hcritt⟩ := hdesc_crit T hT ⟨[], hrootS⟩ hT.1 hroot_none
  have hsuccR : gk_wDual (gk_succ S t.1 ∩ gk_succ T t.1) :=
    hwDual_inter (hS_succ t.1 t.2 (hnotΔ_of_ν_none t hcritt.1)) (hT.2.2 t.1 htT)
  obtain ⟨n, hnQ, hnS, hnT⟩ := hmeet (hQ_not t hcritt) hsuccR
  obtain ⟨hnD, hnH⟩ := hnQ
  obtain ⟨hchildS, hνchild⟩ := hnD
  cases hν' : ν ⟨t.1 ++ [n], hchildS⟩ with
  | none => exact absurd hν' hνchild
  | some c =>
    have hgc : gfun t n = c := hgfun_of_mem t n c ⟨hchildS, hν'⟩
    obtain ⟨d, hdΔ, hdT, had, -⟩ :=
      hdesc_some T hT ⟨t.1 ++ [n], hchildS⟩ hnT c hν'
    exact hcontra T hT d hdΔ hdT _ (by
      rw [had]
      simp only [Set.mem_diff, Set.mem_univ, true_and, not_not]
      rw [← hgc]
      exact hnH) hbranch

/-- 原文结论框：两对理想的游戏化序与 Tukey 序不可比。 -/
theorem gk_main :
    (gk_ltLE gk_prodDual gk_finDual ∧ gk_ltLE gk_finDual gk_prodDual) ∧
    ¬ TukeyLE ProdIdeal FinIdeal ∧
    (TukeyLE (SummableIdeal hWeight) (SummableIdeal wWeight) ∧
      TukeyLE (SummableIdeal wWeight) (SummableIdeal hWeight)) ∧
    ¬ gk_ltLE gk_hDual gk_wDual :=
  ⟨gk_lt_equiv_fin_prod, not_tukeyLE_prodIdeal_finIdeal, tukey_equiv_h_w,
    gk_not_lt_h_w⟩

end GamifiedKatetov
