import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# 超立方体上普通警察数下界的组合核心

形式化范围：原文 `AttackingCopRatiosDense.md` §1 中 `c(A_m) ≥ m`
（`A_m = Q_{2m-2}`）的直接证明核心，即原文给出的盗贼策略两步：
初始位置落在所有警察闭邻域之外；以及不变量「盗贼回合后与每名警察
距离至少 2」在警察移动后可恢复。原文计数：距离 1 的警察恰覆盖盗贼
一个邻居，距离 2 的恰覆盖两个，更远的不覆盖，故 `k ≤ d/2` 名警察
至多覆盖 `2k-1 < d` 个邻居，未覆盖邻居即逃逸落点。

未做：游戏语义与警察数 `c(G)`、`cc(G)` 本身的定义；引用结论
（Das–Gahlawat 的攻击上界、原文 Theorem 3.8 的 `B_r` 族、Observation
1.1）；§2 单点粘合引理；§3 比值稠密性。本文件只证上述策略的
组合/度量事实，不冒充 `c(A_m) = m` 本身。
-/

namespace Acr

variable {d k : ℕ}

/-- 超立方体顶点间的汉明距离：坐标不同的位置数。 -/
def acr_dist (x y : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ y i).card

/-- 翻转第 `i` 个坐标，即超立方体中沿该坐标的邻居。 -/
def acr_flip (x : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update x i (!x i)

/-- `x` 的全部邻居。 -/
def acr_nbhd (x : Fin d → Bool) : Finset (Fin d → Bool) :=
  Finset.univ.image (acr_flip x)

theorem acr_dist_symm (x y : Fin d → Bool) : acr_dist x y = acr_dist y x := by
  unfold acr_dist
  congr 1
  ext i
  simp [ne_comm]

theorem acr_dist_self (x : Fin d → Bool) : acr_dist x x = 0 := by
  simp [acr_dist]

theorem acr_dist_eq_zero {x y : Fin d → Bool} : acr_dist x y = 0 ↔ x = y := by
  unfold acr_dist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hi
    exact h (Finset.mem_univ i) hi
  · intro h i _ hi
    exact hi (by rw [h])

/-- 翻转一个坐标后，与 `y` 的差异集如何变化：差异位置被消除，
非差异位置被加入。这是原文坐标描述的全部内容。 -/
theorem acr_dist_flip {x y : Fin d → Bool} {i : Fin d} :
    acr_dist (acr_flip x i) y =
      if x i ≠ y i then acr_dist x y - 1 else acr_dist x y + 1 := by
  unfold acr_dist acr_flip
  by_cases hi : x i ≠ y i
  · rw [if_pos hi]
    have hset : (Finset.univ.filter fun j => Function.update x i (!x i) j ≠ y j)
        = (Finset.univ.filter fun j => x j ≠ y j).erase i := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          ne_eq, not_true_eq_false, false_and, iff_false]
        cases hx : x j <;> cases hy : y j <;> simp [Function.update_self, hx, hy] at hi ⊢
      · simp [hj, Function.update_of_ne hj]
    rw [hset, Finset.card_erase_of_mem]
    simp [hi]
  · rw [if_neg hi]
    have hset : (Finset.univ.filter fun j => Function.update x i (!x i) j ≠ y j)
        = insert i (Finset.univ.filter fun j => x j ≠ y j) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_filter, or_true, iff_true]
        cases hx : x j <;> cases hy : y j <;> simp [Function.update_self, hx, hy] at hi ⊢
      · simp [hj, Function.update_of_ne hj]
    rw [hset, Finset.card_insert_of_notMem]
    simp [hi]

theorem acr_dist_flip_self (x : Fin d → Bool) (i : Fin d) :
    acr_dist (acr_flip x i) x = 1 := by
  rw [acr_dist_flip]
  simp [acr_dist_self]

theorem acr_flip_ne_self (x : Fin d → Bool) (i : Fin d) : acr_flip x i ≠ x := by
  intro h
  have := congrFun h i
  simp [acr_flip] at this

/-- 邻居数恰为维数 `d`：翻转坐标互不相同。 -/
theorem acr_card_nbhd (x : Fin d → Bool) : (acr_nbhd x).card = d := by
  unfold acr_nbhd
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    by_contra hne
    have h := congrFun hij i
    simp [acr_flip, Function.update_self, Function.update_of_ne hne] at h

/-- 闭邻域基数 `d + 1`：自身加全部邻居。 -/
theorem acr_card_closed (y : Fin d → Bool) :
    (Finset.univ.filter fun z => acr_dist z y ≤ 1).card = d + 1 := by
  have hset : (Finset.univ.filter fun z => acr_dist z y ≤ 1)
      = insert y (acr_nbhd y) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hz
      by_cases h0 : acr_dist z y = 0
      · exact Or.inl (acr_dist_eq_zero.mp h0)
      · right
        have h1 : acr_dist z y = 1 := by omega
        -- 差异集为单点 `{i}`，则 `z` 是翻转 `y` 第 `i` 坐标的邻居
        unfold acr_dist at h1
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
        have hzi : z i ≠ y i := by
          have : i ∈ Finset.univ.filter (fun j => z j ≠ y j) := by rw [hi]; simp
          simpa using this
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj
          cases hz' : z j <;> cases hy : y j <;> simp [acr_flip, hz', hy] at hzi ⊢
        · have hzj : z j = y j := by
            by_contra hne
            have hmem : j ∈ Finset.univ.filter (fun t => z t ≠ y t) := by
              simp [hne]
            rw [hi] at hmem
            simp at hmem
            exact hj hmem
          simp [acr_flip, Function.update_of_ne hj, hzj]
    · rintro (rfl | hz)
      · simp [acr_dist_self]
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
        rw [acr_dist_flip_self]
  rw [hset, Finset.card_insert_of_notMem, acr_card_nbhd]
  intro hy
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hy
  exact acr_flip_ne_self y i hi

/-- 原文关键不等式 `(d/2)(d+1) < 2^d`（`d ≥ 2`）的整数形式，
归纳步即原文 `(d+2)(d+3) < 4d(d+1)` 的同类估计。 -/
theorem acr_ineq : ∀ d : ℕ, 2 ≤ d → d * (d + 1) < 2 ^ (d + 1) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) * (n + 1 + 1) ≤ 2 * (n * (n + 1)) := by nlinarith
    calc (n + 1) * (n + 1 + 1) ≤ 2 * (n * (n + 1)) := h1
      _ < 2 * 2 ^ (n + 1) := by omega
      _ = 2 ^ (n + 1 + 1) := by rw [pow_succ]; ring

/-- 初始位置：`k(d+1) < 2^d` 时存在与每名警察距离至少 2 的顶点，
因每名警察的闭邻域只有 `d + 1` 个顶点。 -/
theorem acr_exists_start {c : Fin k → Fin d → Bool}
    (h : k * (d + 1) < 2 ^ d) :
    ∃ x, ∀ j, 2 ≤ acr_dist x (c j) := by
  have hcard : (Finset.univ.biUnion fun j =>
      Finset.univ.filter fun z => acr_dist z (c j) ≤ 1).card < 2 ^ d := by
    refine lt_of_le_of_lt (Finset.card_biUnion_le) ?_
    simp only [acr_card_closed, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact h
  have huniv : (Finset.univ : Finset (Fin d → Bool)).card = 2 ^ d := by simp
  obtain ⟨x, -, hx⟩ : ∃ x ∈ (Finset.univ : Finset (Fin d → Bool)),
      x ∉ Finset.univ.biUnion (fun j =>
        Finset.univ.filter fun z => acr_dist z (c j) ≤ 1) := by
    by_contra hcon
    push Not at hcon
    have hsub : (Finset.univ : Finset (Fin d → Bool)) ⊆
        Finset.univ.biUnion (fun j =>
          Finset.univ.filter fun z => acr_dist z (c j) ≤ 1) :=
      fun z hz => hcon z hz
    have := Finset.card_le_card hsub
    omega
  refine ⟨x, fun j => ?_⟩
  by_contra hj
  push Not at hj
  exact hx (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩⟩)

/-- 覆盖计数：与盗贼距离至少 1 的警察，其闭邻域至多覆盖盗贼的
两个邻居；距离恰 1 时至多覆盖一个（原文：恰一、恰二、更远为零，
此处只需上界）。被覆盖邻居的翻转坐标必在差异集内。 -/
theorem acr_cover_card_le {x y : Fin d → Bool} (h : 1 ≤ acr_dist x y) :
    ((acr_nbhd x).filter fun z => acr_dist z y ≤ 1).card ≤
      if acr_dist x y = 1 then 1 else 2 := by
  by_cases h3 : 3 ≤ acr_dist x y
  · rw [if_neg (by omega)]
    have hempty : (acr_nbhd x).filter (fun z => acr_dist z y ≤ 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      rw [acr_dist_flip]
      split <;> omega
    rw [hempty]
    simp
  · -- 差异集基数即距离，被覆盖邻居的坐标都在差异集内
    have hsub : (acr_nbhd x).filter (fun z => acr_dist z y ≤ 1) ⊆
        (Finset.univ.filter fun i => x i ≠ y i).image (acr_flip x) := by
      intro z hz
      obtain ⟨hz_nb, hz_cov⟩ := Finset.mem_filter.mp hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz_nb
      refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hi
      rw [acr_dist_flip, if_neg (by simp [hi])] at hz_cov
      omega
    have hle : ((acr_nbhd x).filter fun z => acr_dist z y ≤ 1).card
        ≤ acr_dist x y :=
      le_trans (Finset.card_le_card hsub) Finset.card_image_le
    split <;> omega

/-- 逃逸一步：`2k ≤ d` 且警察尚未抓获（无人与盗贼同点）时，
盗贼可停留或走一步，使与每名警察距离至少 2。无相邻警察时停留；
有相邻警察时，覆盖邻居总数至多 `2k - 1 < d`，取未覆盖邻居。 -/
theorem acr_evasion_step {c : Fin k → Fin d → Bool} {x : Fin d → Bool}
    (hk : 2 * k ≤ d) (hcap : ∀ j, c j ≠ x) :
    ∃ z, acr_dist z x ≤ 1 ∧ ∀ j, 2 ≤ acr_dist z (c j) := by
  by_cases hadj : ∃ j, acr_dist x (c j) = 1
  · obtain ⟨j₀, hj₀⟩ := hadj
    -- 每名警察覆盖的邻居集
    set f : Fin k → ℕ := fun j =>
      ((acr_nbhd x).filter fun z => acr_dist z (c j) ≤ 1).card with hf
    have hdist1 : ∀ j, 1 ≤ acr_dist x (c j) := by
      intro j
      rcases Nat.eq_zero_or_pos (acr_dist x (c j)) with h0 | hpos
      · exfalso
        exact hcap j (acr_dist_eq_zero.mp h0).symm
      · exact hpos
    have hf_le : ∀ j, f j ≤ 2 := by
      intro j
      show ((acr_nbhd x).filter fun z => acr_dist z (c j) ≤ 1).card ≤ 2
      have := acr_cover_card_le (hdist1 j)
      split at this <;> omega
    have hf_j₀ : f j₀ ≤ 1 := by
      have := acr_cover_card_le (hdist1 j₀)
      rwa [if_pos hj₀] at this
    have hsum : ∑ j, f j ≤ 2 * k - 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j₀)
      have herase : ∑ j ∈ Finset.univ.erase j₀, f j
          ≤ ∑ _j ∈ Finset.univ.erase j₀, 2 :=
        Finset.sum_le_sum fun j _ => hf_le j
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul] at herase
      have hk1 : 1 ≤ k := Fin.pos j₀
      omega
    -- 被覆盖邻居的并集基数小于邻居总数
    have hunion : (Finset.univ.biUnion fun j =>
        (acr_nbhd x).filter fun z => acr_dist z (c j) ≤ 1).card < d := by
      refine lt_of_le_of_lt (Finset.card_biUnion_le) ?_
      have hsum' : ∑ j, ((acr_nbhd x).filter
          fun z => acr_dist z (c j) ≤ 1).card ≤ 2 * k - 1 := hsum
      have hk1 : 1 ≤ k := Fin.pos j₀
      omega
    obtain ⟨z, hz_nb, hz_not⟩ : ∃ z ∈ acr_nbhd x, z ∉
        Finset.univ.biUnion (fun j =>
          (acr_nbhd x).filter fun z => acr_dist z (c j) ≤ 1) := by
      by_contra hcon
      push Not at hcon
      have hsub : acr_nbhd x ⊆ Finset.univ.biUnion (fun j =>
          (acr_nbhd x).filter fun z => acr_dist z (c j) ≤ 1) :=
        fun z hz => hcon z hz
      have := Finset.card_le_card hsub
      rw [acr_card_nbhd] at this
      omega
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz_nb
    refine ⟨acr_flip x i, by rw [acr_dist_flip_self], fun j => ?_⟩
    by_contra hj
    push Not at hj
    exact hz_not (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨hz_nb, by omega⟩⟩)
  · -- 无相邻警察且无人同点：停留即保持不变量
    push Not at hadj
    refine ⟨x, by simp [acr_dist_self], fun j => ?_⟩
    rcases Nat.lt_or_ge (acr_dist x (c j)) 2 with hlt | hge
    · interval_cases h : acr_dist x (c j)
      · exact absurd (acr_dist_eq_zero.mp h).symm (hcap j)
      · exact absurd h (hadj j)
    · exact hge

/-- 原文参数：`m ≥ 2`、`d = 2m - 2`、`k = m - 1` 名警察。
初始位置存在，且每一步都可恢复距离至少 2 的不变量——
这正是原文 `c(A_m) ≥ m` 的策略内容（游戏语义本身未形式化）。 -/
theorem acr_hypercube_lower_core {m : ℕ} (hm : 2 ≤ m)
    (c : Fin (m - 1) → Fin (2 * m - 2) → Bool) :
    (∃ x, ∀ j, 2 ≤ acr_dist x (c j)) ∧
    ∀ x, (∀ j, c j ≠ x) →
      ∃ z, acr_dist z x ≤ 1 ∧ ∀ j, 2 ≤ acr_dist z (c j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  constructor
  · apply acr_exists_start
    have hineq := acr_ineq (2 * (n + 2) - 2) (by omega)
    -- `2 * ((m-1) * (d+1)) = d * (d+1) < 2 * 2^d`
    have h2 : 2 * ((n + 2 - 1) * (2 * (n + 2) - 2 + 1))
        = (2 * (n + 2) - 2) * (2 * (n + 2) - 2 + 1) := by
      have e1 : n + 2 - 1 = n + 1 := by omega
      have e2 : 2 * (n + 2) - 2 = 2 * n + 2 := by omega
      rw [e1, e2]; ring
    have hpow : 2 ^ (2 * (n + 2) - 2 + 1) = 2 * 2 ^ (2 * (n + 2) - 2) := by
      rw [pow_succ]; ring
    omega
  · intro x hcap
    exact acr_evasion_step (by omega) hcap

end Acr
