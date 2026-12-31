import MathlibEnv.SlBlocks

/-!
# 强 Lubell 界整题形式化（主模块）

原文 `adjacent-math/strong-lubell-2-plus-1/paper/StrongLubell2Plus1.md`
全部结论：`n ≥ 4` 时合法族（不含 `∅`、`[n]`，无诱导 `2+1`）
Lubell 值最大值恰为 `1 + 1/C(n,2)`（`sl_main`：上界、达到、
等号分类——至多置换与取补只能是原文 §4 的族 `F_*`，此处写成
存在二元集 `D` 使 `F = F_*(D)` 或 `F` 为 `F_*(D)` 的补族）。
仓库原有 `AntichainBlocks.lean` 只形式化 §1 第一段，本次为新做整题：
`SlNumeric`（§2 数值界）、`SlBlocks`（§1 块结构与 LYM 估计 (1)）、
本模块（§2–§3 段/边界记账、§4 达到族、§5 等号分类）。
无 sorry、无自定义公理。
-/


/-!
# 强 Lubell 界：记账、达到族与等号分类

原文 §2–§5：段/边界记账给出上界 `1 + 1/C(n,2)`，族 `F_*` 达到，
等号时（至多置换与取补）只能是 `F_*`。
-/

namespace Sl

open Finset

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- 边界权 `w(r) = 1/C(n,r)`。 -/
def sl_w (n r : ℕ) : ℚ := (n.choose r : ℚ)⁻¹

theorem sl_w_pos {r : ℕ} (hr : r ≤ n) : 0 < sl_w n r := by
  unfold sl_w
  exact inv_pos.mpr (by exact_mod_cast Nat.choose_pos hr)

theorem sl_w_le_inv_n {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ n - 1) :
    sl_w n r ≤ 1 / n := by
  unfold sl_w
  rw [one_div]
  gcongr
  · exact_mod_cast (by omega : 0 < n)
  · exact_mod_cast sl_le_choose_of_mem h1 h2

theorem sl_w_le_choose_two {r : ℕ} (h1 : 2 ≤ r) (h2 : r ≤ n - 2) :
    sl_w n r ≤ (n.choose 2 : ℚ)⁻¹ := by
  unfold sl_w
  gcongr
  · exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  · exact_mod_cast sl_choose_two_le h1 h2

theorem sl_w_eq_inv_n_iff {r : ℕ} (hn : 4 ≤ n) (h1 : 1 ≤ r)
    (h2 : r ≤ n - 1) (h : sl_w n r = 1 / n) : r = 1 ∨ r = n - 1 := by
  by_contra hne
  push Not at hne
  have hlt : sl_w n r < 1 / n := by
    unfold sl_w
    rw [one_div]
    gcongr
    exact_mod_cast sl_lt_choose_of_mem hn (by omega) (by omega)
  rw [h] at hlt
  exact lt_irrefl _ hlt

theorem sl_w_eq_choose_two_iff {r : ℕ} (h1 : 2 ≤ r) (h2 : r ≤ n - 2)
    (h : sl_w n r = (n.choose 2 : ℚ)⁻¹) : r = 2 ∨ r = n - 2 := by
  by_contra hne
  push Not at hne
  have hlt : sl_w n r < (n.choose 2 : ℚ)⁻¹ := by
    unfold sl_w
    gcongr
    · exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
    · exact_mod_cast sl_choose_two_lt (by omega) (by omega)
  rw [h] at hlt
  exact lt_irrefl _ hlt

/-- 允许的边界秩：不在任何非单点块区间内部。 -/
def sl_R (F : Finset (Finset (Fin n))) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter
    (fun r => ∀ B ∈ sl_nb F, ¬ (sl_a B < r ∧ r < sl_b B))

/-- 空隙单位：不被任何非单点块区间覆盖的单位 `[k,k+1]`。 -/
def sl_G (F : Finset (Finset (Fin n))) : Finset ℕ :=
  (Finset.range n).filter
    (fun k => ∀ B ∈ sl_nb F, ¬ (sl_a B ≤ k ∧ k < sl_b B))

theorem sl_mem_R {r : ℕ} :
    r ∈ sl_R F ↔ 1 ≤ r ∧ r ≤ n - 1 ∧
      ∀ B ∈ sl_nb F, ¬ (sl_a B < r ∧ r < sl_b B) := by
  simp [sl_R, and_assoc]

theorem sl_mem_G {k : ℕ} :
    k ∈ sl_G F ↔ k < n ∧
      ∀ B ∈ sl_nb F, ¬ (sl_a B ≤ k ∧ k < sl_b B) := by
  simp [sl_G]

/-- 长度恒等式：块区间长度和加空隙单位数等于 `n`。 -/
theorem sl_length_identity (hF : sl_legal F) :
    (∑ B ∈ sl_nb F, sl_m B) + #(sl_G F) = n := by
  classical
  set covered := (sl_nb F).biUnion (fun B => Finset.Ico (sl_a B) (sl_b B))
  have hdisj : (sl_nb F : Set (Finset (Finset (Fin n)))).PairwiseDisjoint
      (fun B => Finset.Ico (sl_a B) (sl_b B)) := by
    intro B hB C hC hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk hkC
    simp only [Finset.mem_Ico] at hk hkC
    rcases sl_interval_order hF (Finset.mem_coe.mp hB) (Finset.mem_coe.mp hC)
      hne with h | h <;> omega
  have hcard : #covered = ∑ B ∈ sl_nb F, sl_m B := by
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro B hB
    rw [Nat.card_Ico]
    rfl
  have hunion : covered ∪ sl_G F = Finset.range n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range]
    constructor
    · rintro (hk | hk)
      · simp only [covered, Finset.mem_biUnion, Finset.mem_Ico] at hk
        obtain ⟨B, hB, -, hk2⟩ := hk
        have := sl_b_le_n (B := B)
        omega
      · exact (sl_mem_G.mp hk).1
    · intro hk
      by_cases hcov : ∃ B ∈ sl_nb F, sl_a B ≤ k ∧ k < sl_b B
      · left
        simp only [covered, Finset.mem_biUnion, Finset.mem_Ico]
        obtain ⟨B, hB, h1, h2⟩ := hcov
        exact ⟨B, hB, h1, h2⟩
      · right
        rw [sl_mem_G]
        refine ⟨hk, fun B hB h => hcov ⟨B, hB, h⟩⟩
  have hdisj2 : Disjoint covered (sl_G F) := by
    rw [Finset.disjoint_left]
    intro k hk hkG
    simp only [covered, Finset.mem_biUnion, Finset.mem_Ico] at hk
    obtain ⟨B, hB, h1, h2⟩ := hk
    exact (sl_mem_G.mp hkG).2 B hB ⟨h1, h2⟩
  have := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_range, hcard] at this
  omega

/-- 边界分解：允许边界恰是非单点块右端点与空隙单位右端点。 -/
theorem sl_R_decomp (hF : sl_legal F) :
    ∑ r ∈ sl_R F, sl_w n r
      = (∑ B ∈ (sl_nb F).filter (fun B => sl_b B < n), sl_w n (sl_b B))
        + ∑ k ∈ (sl_G F).filter (fun k => k + 1 < n), sl_w n (k + 1) := by
  classical
  have hset : sl_R F
      = ((sl_nb F).filter (fun B => sl_b B < n)).image sl_b
        ∪ ((sl_G F).filter (fun k => k + 1 < n)).image (· + 1) := by
    ext r
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hr
      obtain ⟨hr1, hr2, hr3⟩ := sl_mem_R.mp hr
      by_cases hex : ∃ B ∈ sl_nb F, sl_b B = r
      · left
        obtain ⟨B, hB, rfl⟩ := hex
        exact ⟨B, ⟨hB, by omega⟩, rfl⟩
      · right
        refine ⟨r - 1, ⟨?_, by omega⟩, by omega⟩
        rw [sl_mem_G]
        refine ⟨by omega, fun B hB h => ?_⟩
        obtain ⟨h1, h2⟩ := h
        by_cases hbr : sl_b B = r
        · exact hex ⟨B, hB, hbr⟩
        · exact hr3 B hB ⟨by omega, by omega⟩
    · rintro (⟨B, ⟨hB, hb⟩, rfl⟩ | ⟨k, ⟨hk, hk1⟩, rfl⟩)
      · rw [sl_mem_R]
        have hm := sl_two_le_m hF hB
        have ham := sl_a_add_m hF hB
        refine ⟨by omega, by omega, fun C hC h => ?_⟩
        obtain ⟨h1, h2⟩ := h
        by_cases hBC : B = C
        · subst hBC; omega
        · rcases sl_interval_order hF hB hC hBC with h' | h' <;>
            have hmC := sl_two_le_m hF hC <;>
            have hamC := sl_a_add_m hF hC <;> omega
      · rw [sl_mem_R]
        refine ⟨by omega, by omega, fun B hB h => ?_⟩
        obtain ⟨h1, h2⟩ := h
        exact (sl_mem_G.mp hk).2 B hB ⟨by omega, by omega⟩
  have hdisj : Disjoint (((sl_nb F).filter (fun B => sl_b B < n)).image sl_b)
      (((sl_G F).filter (fun k => k + 1 < n)).image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    obtain ⟨B, hBf, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨hB, hb⟩ := Finset.mem_filter.mp hBf
    obtain ⟨k, hkf, hk2⟩ := Finset.mem_image.mp hr2
    obtain ⟨hk, hk1⟩ := Finset.mem_filter.mp hkf
    have hm := sl_two_le_m hF hB
    have ham := sl_a_add_m hF hB
    exact (sl_mem_G.mp hk).2 B hB ⟨by omega, by omega⟩
  rw [hset, Finset.sum_union hdisj]
  congr 1
  · apply Finset.sum_image
    intro B hB C hC h
    simp only [Finset.mem_coe, Finset.mem_filter] at hB hC
    by_contra hne
    rcases sl_interval_order hF hB.1 hC.1 hne with h' | h' <;>
      have hmB := sl_two_le_m hF hB.1 <;>
      have hamB := sl_a_add_m hF hB.1 <;>
      have hmC := sl_two_le_m hF hC.1 <;>
      have hamC := sl_a_add_m hF hC.1 <;> omega
  · apply Finset.sum_image
    intro a _ b _ h
    change a + 1 = b + 1 at h
    omega

/-- Lubell 值按非单点块与单点块分解。 -/
theorem sl_lubell_split (hF : sl_legal F) :
    sl_lubell F = (∑ B ∈ sl_nb F, sl_contrib n B)
      + ∑ B ∈ sl_sb F, sl_contrib n B := by
  rw [sl_lubell_eq_sum_blocks hF]
  have h := Finset.sum_filter_add_sum_filter_not (sl_blocks F)
    (fun B => 2 ≤ #B) (fun B => sl_contrib n B)
  rw [show (∑ B ∈ sl_blocks F, ∑ X ∈ B, (n.choose #X : ℚ)⁻¹)
      = ∑ B ∈ sl_blocks F, sl_contrib n B from rfl, ← h]
  congr 1
  · apply Finset.sum_congr _ (fun B _ => rfl)
    ext B
    simp only [Finset.mem_filter, sl_mem_sb, not_le]
    constructor
    · rintro ⟨hB, hcard⟩
      have hne := sl_block_nonempty hB
      exact ⟨hB, by
        have : 0 < #B := Finset.card_pos.mpr hne
        omega⟩
    · rintro ⟨hB, hcard⟩
      exact ⟨hB, by omega⟩

/-- 单点块的秩。 -/
def sl_rank (B : Finset (Finset (Fin n))) : ℕ := #(B.sup id)

theorem sl_sb_exists {B : Finset (Finset (Fin n))} (hB : B ∈ sl_sb F) :
    ∃ S ∈ F, B = {S} ∧ sl_rank B = #S := by
  obtain ⟨hBbl, hBcard⟩ := sl_mem_sb.mp hB
  obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hBcard
  refine ⟨S, sl_block_subset hBbl (by rw [hS]; simp), hS, ?_⟩
  unfold sl_rank
  rw [hS, Finset.sup_singleton]
  rfl

theorem sl_contrib_sb {B : Finset (Finset (Fin n))} (hB : B ∈ sl_sb F) :
    sl_contrib n B = sl_w n (sl_rank B) := by
  obtain ⟨S, -, rfl, hrank⟩ := sl_sb_exists hB
  unfold sl_contrib sl_w
  rw [hrank]
  simp

theorem sl_rank_injOn (hF : sl_legal F) :
    Set.InjOn (sl_rank (n := n)) ↑(sl_sb F) := by
  intro B hB C hC h
  have hBbl := (sl_mem_sb.mp (Finset.mem_coe.mp hB)).1
  have hCbl := (sl_mem_sb.mp (Finset.mem_coe.mp hC)).1
  obtain ⟨S, hSF, rfl, hrS⟩ := sl_sb_exists (Finset.mem_coe.mp hB)
  obtain ⟨T, hTF, rfl, hrT⟩ := sl_sb_exists (Finset.mem_coe.mp hC)
  rw [hrS, hrT] at h
  by_contra hne
  rcases sl_blocks_order hF hBbl hCbl hne with hord | hord
  · have := Finset.card_lt_card (hord S (by simp) T (by simp))
    omega
  · have := Finset.card_lt_card (hord S (by simp) T (by simp))
    omega

/-- 成员所在块等于包含它的块。 -/
theorem sl_block_eq_of_mem_block (hF : sl_legal F)
    {B : Finset (Finset (Fin n))} (hB : B ∈ sl_blocks F)
    {S : Finset (Fin n)} (hS : S ∈ B) (hSF : S ∈ F) :
    sl_block F S = B := by
  obtain ⟨A, hA, rfl⟩ := sl_mem_blocks.mp hB
  exact sl_block_eq_of_mem hF hA hS

/-- 单点块秩落在允许边界集内。 -/
theorem sl_rank_mem_R (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_sb F) : sl_rank B ∈ sl_R F := by
  obtain ⟨S, hSF, rfl, hrS⟩ := sl_sb_exists hB
  rw [hrS, sl_mem_R]
  have hS0 : S ≠ ∅ := fun h => hF.empty_not_mem (h ▸ hSF)
  have hSu : S ≠ Finset.univ := fun h => hF.univ_not_mem (h ▸ hSF)
  have hcard1 : 1 ≤ #S := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
  have hcard2 : #S ≤ n - 1 := by
    have hle : #S ≤ n := by
      calc #S ≤ #Finset.univ := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    by_contra h
    push Not at h
    have : #S = n := by omega
    have : S = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [this]; simp
    exact hSu this
  refine ⟨hcard1, hcard2, fun C hC h => ?_⟩
  obtain ⟨h1, h2⟩ := h
  have hne : sl_block F S ≠ C := by
    intro he
    have hScard : #C = 1 := by
      rw [← he, sl_block_eq_of_mem_block hF (sl_mem_sb.mp hB).1 (by simp) hSF]
      simp
    have := (sl_mem_nb.mp hC).2
    omega
  rcases sl_rank_not_interior hF hC hSF hne with h' | h' <;> omega

/-- 单点块贡献和不超过允许边界权和。 -/
theorem sl_sb_sum_le (hF : sl_legal F) :
    ∑ B ∈ sl_sb F, sl_contrib n B ≤ ∑ r ∈ sl_R F, sl_w n r := by
  calc ∑ B ∈ sl_sb F, sl_contrib n B
      = ∑ B ∈ sl_sb F, sl_w n (sl_rank B) :=
        Finset.sum_congr rfl (fun B hB => sl_contrib_sb hB)
    _ = ∑ r ∈ (sl_sb F).image sl_rank, sl_w n r :=
        (Finset.sum_image (fun B hB C hC h =>
          sl_rank_injOn hF (Finset.mem_coe.mpr hB)
            (Finset.mem_coe.mpr hC) h)).symm
    _ ≤ ∑ r ∈ sl_R F, sl_w n r := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro r hr
          obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hr
          exact sl_rank_mem_R hF hB
        · intro r hr _
          exact (sl_w_pos (by
            have := sl_mem_R.mp hr
            omega)).le

/-- 达到族 `F_*`（原文 §4）。 -/
def sl_star (D : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  D.image (fun x => {x}) ∪ {D} ∪ (Finset.univ \ D).image
    (fun i => Finset.univ \ {i})

theorem sl_mem_star {D X : Finset (Fin n)} :
    X ∈ sl_star D ↔ (∃ x ∈ D, X = {x}) ∨ X = D ∨
      ∃ i ∉ D, X = Finset.univ \ {i} := by
  simp [sl_star]
  aesop

theorem sl_star_card {D X : Finset (Fin n)} (hD : #D = 2) (hn : 4 ≤ n)
    (hX : X ∈ sl_star D) : #X = 1 ∨ #X = 2 ∨ #X = n - 1 := by
  rcases sl_mem_star.mp hX with ⟨x, -, rfl⟩ | rfl | ⟨i, -, rfl⟩
  · left; simp
  · right; left; exact hD
  · right; right
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp

/-- `F_*` 中不可比的两个成员只能同为单点集或同为余单点集。 -/
theorem sl_star_incomp_card {D X Y : Finset (Fin n)} (hD : #D = 2)
    (hn : 4 ≤ n) (hX : X ∈ sl_star D) (hY : Y ∈ sl_star D)
    (hinc : sl_incomp X Y) :
    (#X = 1 ∧ #Y = 1) ∨ (#X = n - 1 ∧ #Y = n - 1) := by
  rcases sl_mem_star.mp hX with ⟨x, hxD, rfl⟩ | rfl | ⟨i, hiD, rfl⟩ <;>
    rcases sl_mem_star.mp hY with ⟨y, hyD, rfl⟩ | rfl | ⟨j, hjD, rfl⟩
  · left; simp
  · exfalso; exact hinc.1 (by simp [hxD])
  · exfalso
    apply hinc.1
    intro z hz
    simp only [Finset.mem_singleton] at hz
    subst hz
    have hzj : z ≠ j := fun h => hjD (h ▸ hxD)
    simp [hzj]
  · exfalso; exact hinc.2 (by simp [hyD])
  · exfalso; exact hinc.1 (Finset.Subset.refl _)
  · exfalso
    apply hinc.1
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
      true_and]
    exact fun h => hjD (h ▸ hz)
  · exfalso
    apply hinc.2
    intro z hz
    simp only [Finset.mem_singleton] at hz
    subst hz
    have hzi : z ≠ i := fun h => hiD (h ▸ hyD)
    simp [hzi]
  · exfalso
    apply hinc.2
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
      true_and]
    exact fun h => hiD (h ▸ hz)
  · right
    constructor <;>
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)] <;> simp

theorem sl_star_legal {D : Finset (Fin n)} (hD : #D = 2) (hn : 4 ≤ n) :
    sl_legal (sl_star D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := sl_star_card hD hn h
    simp at this
    omega
  · intro h
    have := sl_star_card hD hn h
    simp at this
    omega
  · intro A hA B hB C hC hAB hinc
    obtain ⟨hCA, hCB⟩ := hinc
    have hcard := Finset.card_lt_card hAB
    rcases sl_star_incomp_card hD hn hC hA hCA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases sl_star_incomp_card hD hn hC hB hCB with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      omega

theorem sl_star_lubell {D : Finset (Fin n)} (hD : #D = 2) (hn : 4 ≤ n) :
    sl_lubell (sl_star D) = 1 + (n.choose 2 : ℚ)⁻¹ := by
  have hdisj1 : Disjoint (D.image (fun x => {x}) ∪ {D})
      ((Finset.univ \ D).image (fun i => Finset.univ \ {i})) := by
    rw [Finset.disjoint_left]
    intro X hX hX2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hX2
    have hcard : #(Finset.univ \ {i}) = n - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
    rcases Finset.mem_union.mp hX with hX | hX
    · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hX
      rw [← hx] at hcard
      simp at hcard
      omega
    · rw [Finset.mem_singleton] at hX
      rw [hX, hD] at hcard
      omega
  have hdisj2 : Disjoint (D.image (fun x => {x})) ({D} : Finset (Finset (Fin n))) := by
    rw [Finset.disjoint_left]
    intro X hX hX2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hX
    rw [Finset.mem_singleton] at hX2
    have : #({x} : Finset (Fin n)) = #D := by rw [hX2]
    simp [hD] at this
  unfold sl_lubell sl_star
  rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2,
    Finset.sum_image (fun x _ y _ h => by simpa using h),
    Finset.sum_image (fun i _ j _ h => by
      have h' : Finset.univ \ {i} = Finset.univ \ {j} := h
      by_contra hne
      have : i ∈ Finset.univ \ {j} := by simp [hne]
      rw [← h'] at this
      simp at this)]
  have h1 : ∑ x ∈ D, (n.choose #({x} : Finset (Fin n)) : ℚ)⁻¹ = 2 / n := by
    rw [Finset.sum_congr rfl (g := fun _ => (n : ℚ)⁻¹) ?_]
    · rw [Finset.sum_const, hD, nsmul_eq_mul]
      field_simp
      ring
    · intro x _
      simp
  have h2 : ∑ i ∈ Finset.univ \ D,
      (n.choose #(Finset.univ \ {i}) : ℚ)⁻¹ = (n - 2 : ℚ) / n := by
    rw [Finset.sum_congr rfl (g := fun _ => (n : ℚ)⁻¹) ?_]
    · rw [Finset.sum_const, nsmul_eq_mul,
        Finset.card_sdiff_of_subset (Finset.subset_univ D)]
      simp only [Finset.card_univ, Fintype.card_fin, hD]
      rw [Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast
      field_simp
    · intro i _
      have hcard : #(Finset.univ \ {i}) = n - 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
      rw [hcard, Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right]
  rw [h1, h2]
  simp [hD]
  field_simp
  ring

/-- 非左端点块的段记账：`W + w(b) ≤ m/n`（原文 (4)），
例外只有 `n = 4` 的中间段 `[1,3]`。 -/
theorem sl_piece_le (hF : sl_legal F) (hn : 4 ≤ n)
    {B : Finset (Finset (Fin n))} (hB : B ∈ sl_nb F)
    (ha : sl_a B ≠ 0) (hexc : ¬ (n = 4 ∧ sl_a B = 1 ∧ sl_b B = 3)) :
    sl_W n B + (if sl_b B < n then sl_w n (sl_b B) else 0)
      ≤ sl_m B / n := by
  have hm := sl_two_le_m hF hB
  have ham := sl_a_add_m hF hB
  have hb_le : sl_b B ≤ n := sl_b_le_n
  rcases eq_or_ne (sl_b B) n with hb | hb
  · rw [if_neg (by omega), add_zero]
    exact sl_W_le_right hF hB hb (by omega)
  · have hb1 : sl_b B ≤ n - 1 := by omega
    rw [if_pos (by omega)]
    have hn5 : 5 ≤ n := by
      by_contra h
      push Not at h
      interval_cases n
      exact hexc ⟨rfl, by omega, by omega⟩
    have hW := sl_W_le_mid hF hB hn5 (by omega) hb1
    have hw : sl_w n (sl_b B) ≤ 1 / n :=
      sl_w_le_inv_n (by omega) hb1
    have h1 : (1 : ℚ) / n ≤ sl_m B / (2 * n) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hm' : (2 : ℚ) ≤ sl_m B := by exact_mod_cast hm
      nlinarith [hm']
    have he : (sl_m B : ℚ) / (2 * n) + sl_m B / (2 * n) = sl_m B / n := by
      field_simp
      ring
    linarith [hW, hw, h1, he]

/-- 上界与等号分类（原文定理 + §5）。 -/
theorem sl_bound_eq (hn : 4 ≤ n) (hF : sl_legal F) :
    sl_lubell F ≤ 1 + (n.choose 2 : ℚ)⁻¹ ∧
    (sl_lubell F = 1 + (n.choose 2 : ℚ)⁻¹ →
      ∃ D : Finset (Fin n), #D = 2 ∧
        (F = sl_star D ∨
          F = (sl_star D).image (fun X => Finset.univ \ X))) := by
  classical
  have htarget_pos : 0 < (n.choose 2 : ℚ)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n))
  have hsplit := sl_lubell_split hF
  have hNB_le : ∑ B ∈ sl_nb F, sl_contrib n B
      ≤ ∑ B ∈ sl_nb F, sl_W n B :=
    Finset.sum_le_sum (fun B hB => sl_contrib_le_W hF hB)
  have hSB_le := sl_sb_sum_le hF
  have hR := sl_R_decomp hF
  have hlen := sl_length_identity hF
  have hbudget : (∑ B ∈ sl_nb F, (sl_m B : ℚ) / n)
      + (∑ _k ∈ sl_G F, (1 : ℚ) / n) = 1 := by
    rw [← Finset.sum_div, Finset.sum_const, nsmul_eq_mul]
    have h := congrArg (Nat.cast (R := ℚ)) hlen
    push_cast at h
    field_simp
    linarith [h]
  by_cases hexc : ∃ B ∈ sl_nb F, n = 4 ∧ sl_a B = 1 ∧ sl_b B = 3
  · -- 例外情形：`n = 4`，中间段 `[1,3]`，总和 `≤ 5/6 < 7/6`
    obtain ⟨B, hB, hn4, haB, hbB⟩ := hexc
    subst hn4
    have hmB := sl_two_le_m hF hB
    have hamB := sl_a_add_m hF hB
    have hmB' : sl_m B = 2 := by omega
    have hNB_eq : sl_nb F = {B} := by
      ext C
      simp only [Finset.mem_singleton]
      constructor
      · intro hC
        by_contra hne
        rcases sl_interval_order hF hC hB hne with h | h <;>
          have hmC := sl_two_le_m hF hC <;>
          have hamC := sl_a_add_m hF hC <;>
          have hbC := sl_b_le_n (B := C) <;> omega
      · intro h
        rw [h]; exact hB
    have hW : sl_W 4 B ≤ 1 / 3 := by
      apply sl_W_le_of_forall hmB
      intro j hj hjm
      have hj1 : j = 1 := by omega
      subst hj1
      unfold sl_ratio
      rw [haB, hmB', show (4 : ℕ).choose 2 = 6 from rfl]
      norm_num
    have hRsub : sl_R F ⊆ {1, 3} := by
      intro r hr
      obtain ⟨hr1, hr2, hr3⟩ := sl_mem_R.mp hr
      have := hr3 B hB
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hRsum : ∑ r ∈ sl_R F, sl_w 4 r ≤ 1 / 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hRsub
        (fun r hr _ => (sl_w_pos (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          omega)).le)).trans_eq ?_
      rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 3)]
      norm_num [sl_w]
    have hbound : sl_lubell F ≤ 5 / 6 := by
      have hNBsum : ∑ C ∈ sl_nb F, sl_W 4 C = sl_W 4 B := by
        rw [hNB_eq, Finset.sum_singleton]
      linarith [hsplit, hNB_le, hSB_le, hW, hRsum, hNBsum]
    constructor
    · norm_num at hbound ⊢
      linarith [hbound]
    · intro heq
      norm_num at heq
      linarith [hbound, heq]
  · push Not at hexc
    by_cases hB0 : ∃ B0 ∈ sl_nb F, sl_a B0 = 0
    · obtain ⟨B0, hB0, ha0⟩ := hB0
      have hm0 := sl_two_le_m hF hB0
      have ham0 := sl_a_add_m hF hB0
      have hb0_le : sl_b B0 ≤ n := sl_b_le_n
      have huniq : ∀ B ∈ sl_nb F, sl_a B = 0 → B = B0 := by
        intro B hB haB
        by_contra hne
        rcases sl_interval_order hF hB hB0 hne with h | h <;>
          have hmB := sl_two_le_m hF hB <;>
          have hamB := sl_a_add_m hF hB <;> omega
      -- 段记账总和 `P`（首段右边界单独计）
      set P : ℚ := (∑ B ∈ sl_nb F,
          (sl_W n B + (if B = B0 then 0
            else if sl_b B < n then sl_w n (sl_b B) else 0)))
        + ∑ k ∈ sl_G F, (if k + 1 < n then sl_w n (k + 1) else 0) with hPdef
      have hpiece : ∀ B ∈ sl_nb F,
          sl_W n B + (if B = B0 then 0
            else if sl_b B < n then sl_w n (sl_b B) else 0)
            ≤ sl_m B / n := by
        intro B hB
        by_cases hBB : B = B0
        · subst hBB
          rw [if_pos rfl, add_zero]
          exact sl_W_le_left hF hB ha0 (by omega)
        · rw [if_neg hBB]
          exact sl_piece_le hF hn hB
            (fun ha => hBB (huniq B hB ha)) (fun h => hexc B hB h.1 h.2.1 h.2.2)
      have hgap : ∀ k ∈ sl_G F,
          (if k + 1 < n then sl_w n (k + 1) else 0) ≤ 1 / n := by
        intro k hk
        by_cases h : k + 1 < n
        · rw [if_pos h]
          exact sl_w_le_inv_n (by omega) (by omega)
        · rw [if_neg h]
          positivity
      have hP_le : P ≤ 1 := by
        have h1 := Finset.sum_le_sum hpiece
        have h2 := Finset.sum_le_sum hgap
        rw [hPdef]
        linarith [h1, h2, hbudget]
      have hsum_eq : (∑ B ∈ sl_nb F, sl_W n B) + ∑ r ∈ sl_R F, sl_w n r
          = P + (if sl_b B0 < n then sl_w n (sl_b B0) else 0) := by
        have eG : ∑ k ∈ sl_G F, (if k + 1 < n then sl_w n (k + 1) else 0)
            = ∑ k ∈ (sl_G F).filter (fun k => k + 1 < n), sl_w n (k + 1) :=
          (Finset.sum_filter _ _).symm
        have eB : ∑ B ∈ (sl_nb F).filter (fun B => sl_b B < n), sl_w n (sl_b B)
            = ∑ B ∈ sl_nb F, (if sl_b B < n then sl_w n (sl_b B) else 0) :=
          Finset.sum_filter _ _
        have eP : ∀ B ∈ sl_nb F,
            sl_W n B + (if B = B0 then 0
              else if sl_b B < n then sl_w n (sl_b B) else 0)
            = (sl_W n B + (if sl_b B < n then sl_w n (sl_b B) else 0))
              - (if B = B0 then (if sl_b B < n then sl_w n (sl_b B) else 0)
                  else 0) := by
          intro B _
          by_cases h : B = B0
          · subst h; simp
          · simp [h]
        have eIte : ∑ B ∈ sl_nb F,
            (if B = B0 then (if sl_b B < n then sl_w n (sl_b B) else 0) else 0)
            = if sl_b B0 < n then sl_w n (sl_b B0) else 0 := by
          rw [Finset.sum_ite_eq' (sl_nb F) B0
            (fun B => if sl_b B < n then sl_w n (sl_b B) else 0)]
          simp [hB0]
        rw [hR, hPdef, Finset.sum_congr rfl eP, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, eIte, eG, ← eB]
        ring
      have hbound : sl_lubell F
          ≤ P + (if sl_b B0 < n then sl_w n (sl_b B0) else 0) := by
        linarith [hsplit, hNB_le, hSB_le, hsum_eq]
      rcases (by omega : sl_b B0 ≤ n - 2 ∨ sl_b B0 = n - 1 ∨ sl_b B0 = n)
        with hb0 | hb0 | hb0
      · -- 主情形：首段右边界是额外项
        have hb0pos : 2 ≤ sl_b B0 := by omega
        have hextra_le : sl_w n (sl_b B0) ≤ (n.choose 2 : ℚ)⁻¹ :=
          sl_w_le_choose_two hb0pos hb0
        have hif : (if sl_b B0 < n then sl_w n (sl_b B0) else 0)
            = sl_w n (sl_b B0) := if_pos (by omega)
        constructor
        · rw [hif] at hbound
          linarith [hbound, hP_le, hextra_le]
        · intro heq
          rw [hif] at hbound
          have hextra_eq : sl_w n (sl_b B0) = (n.choose 2 : ℚ)⁻¹ := by
            linarith [hbound, hP_le, hextra_le, heq]
          have hP_eq : P = 1 := by
            linarith [hbound, hP_le, hextra_eq, heq]
          have hNBcontrib_eq : ∑ B ∈ sl_nb F, sl_contrib n B
              = ∑ B ∈ sl_nb F, sl_W n B := by
            linarith [hsplit, hNB_le, hSB_le, hsum_eq, hP_eq, heq,
              hextra_eq, hif]
          have hSB_eq : ∑ B ∈ sl_sb F, sl_contrib n B
              = ∑ r ∈ sl_R F, sl_w n r := by
            linarith [hsplit, hNB_le, hSB_le, hsum_eq, hP_eq, heq,
              hextra_eq, hif]
          have hcontrib_eq : ∀ B ∈ sl_nb F, sl_contrib n B = sl_W n B :=
            (Finset.sum_eq_sum_iff_of_le
              (fun B hB => sl_contrib_le_W hF hB)).mp hNBcontrib_eq
          -- 逐段等号
          have hpiece_sum_eq : ∑ B ∈ sl_nb F,
              (sl_W n B + (if B = B0 then 0
                else if sl_b B < n then sl_w n (sl_b B) else 0))
              = ∑ B ∈ sl_nb F, (sl_m B : ℚ) / n := by
            have h1 := Finset.sum_le_sum hpiece
            have h2 := Finset.sum_le_sum hgap
            rw [hPdef] at hP_eq
            linarith [h1, h2, hbudget, hP_eq]
          have hgap_sum_eq : ∑ k ∈ sl_G F,
              (if k + 1 < n then sl_w n (k + 1) else 0)
              = ∑ _k ∈ sl_G F, (1 : ℚ) / n := by
            have h1 := Finset.sum_le_sum hpiece
            have h2 := Finset.sum_le_sum hgap
            rw [hPdef] at hP_eq
            linarith [h1, h2, hbudget, hP_eq]
          have hpiece_eq : ∀ B ∈ sl_nb F,
              sl_W n B + (if B = B0 then 0
                else if sl_b B < n then sl_w n (sl_b B) else 0)
              = sl_m B / n :=
            (Finset.sum_eq_sum_iff_of_le hpiece).mp hpiece_sum_eq
          have hgap_eq : ∀ k ∈ sl_G F,
              (if k + 1 < n then sl_w n (k + 1) else 0) = 1 / n :=
            (Finset.sum_eq_sum_iff_of_le hgap).mp hgap_sum_eq
          have hp : sl_b B0 = 2 ∨ sl_b B0 = n - 2 :=
            sl_w_eq_choose_two_iff hb0pos hb0 hextra_eq
          -- 空隙为空
          have hG_empty : sl_G F = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro k hk
            have hkG := sl_mem_G.mp hk
            have hkeq := hgap_eq k hk
            have hk1 : k + 1 < n := by
              by_contra h
              rw [if_neg h] at hkeq
              have : (0 : ℚ) < 1 / n := by positivity
              linarith
            rw [if_pos hk1] at hkeq
            rcases sl_w_eq_inv_n_iff hn (by omega) (by omega) hkeq with
              h | h
            · -- `k = 0` 被首段覆盖
              have hk0 : k = 0 := by omega
              subst hk0
              exact hkG.2 B0 hB0 ⟨by omega, by omega⟩
            · -- `k = n - 2`，则单位 `n - 1` 被某块覆盖且覆盖 `k`
              have hkn : k = n - 2 := by omega
              have hnotG : n - 1 ∉ sl_G F := by
                intro hmem
                have := hgap_eq (n - 1) hmem
                rw [if_neg (by omega)] at this
                have : (0 : ℚ) < 1 / n := by positivity
                linarith
              have hcov : ∃ C ∈ sl_nb F, sl_a C ≤ n - 1 ∧ n - 1 < sl_b C := by
                by_contra hcon
                push Not at hcon
                exact hnotG (sl_mem_G.mpr ⟨by omega, fun C hC h => by
                  have := hcon C hC h.1
                  omega⟩)
              obtain ⟨C, hC, haC, hbC⟩ := hcov
              have hbCn : sl_b C = n := by
                have := sl_b_le_n (B := C)
                omega
              have hmC := sl_two_le_m hF hC
              have hamC := sl_a_add_m hF hC
              exact hkG.2 C hC ⟨by omega, by omega⟩
          have hcover : ∀ k, k < n →
              ∃ B ∈ sl_nb F, sl_a B ≤ k ∧ k < sl_b B := by
            intro k hk
            by_contra hcon
            push Not at hcon
            have : k ∈ sl_G F :=
              sl_mem_G.mpr ⟨hk, fun B hB h => by
                have := hcon B hB h.1
                omega⟩
            rw [hG_empty] at this
            simp at this
          -- 无中间块：`B ≠ B0` 蕴含 `b B = n`
          have hno_mid : ∀ B ∈ sl_nb F, B ≠ B0 → sl_b B = n := by
            intro B hB hne
            by_contra hbne
            have hbB : sl_b B < n := by
              have := sl_b_le_n (B := B)
              omega
            have haB : 1 ≤ sl_a B := by
              by_contra h
              push Not at h
              exact hne (huniq B hB (by omega))
            have hmB := sl_two_le_m hF hB
            have hamB := sl_a_add_m hF hB
            have hpeq := hpiece_eq B hB
            rw [if_neg hne, if_pos hbB] at hpeq
            have hn5 : 5 ≤ n := by
              by_contra h
              push Not at h
              exact hexc B hB (by omega) (by omega) (by omega)
            have hW := sl_W_le_mid hF hB hn5 haB (by omega)
            have hw : sl_w n (sl_b B) ≤ 1 / n :=
              sl_w_le_inv_n (by omega) (by omega)
            have hm2 : sl_m B = 2 := by
              have hle : (sl_m B : ℚ) / n ≤ sl_m B / (2 * n) + 1 / n := by
                linarith [hpeq, hW, hw]
              have he : (sl_m B : ℚ) / n
                  = sl_m B / (2 * n) + sl_m B / (2 * n) := by
                field_simp
                ring
              have hle2 : (sl_m B : ℚ) / (2 * n) ≤ 1 / n := by
                linarith [hle, he]
              rw [div_le_div_iff₀ (by positivity) (by positivity)] at hle2
              have hmB' : (2 : ℚ) ≤ sl_m B := by exact_mod_cast hmB
              have hn' : (0 : ℚ) < n := by positivity
              have : (sl_m B : ℚ) ≤ 2 := by nlinarith [hle2, hn']
              have : sl_m B ≤ 2 := by exact_mod_cast this
              omega
            have hw_eq : sl_w n (sl_b B) = 1 / n := by
              have hW' : sl_W n B ≤ 1 / n := by
                rw [hm2] at hW
                have he : ((2 : ℕ) : ℚ) / (2 * n) = 1 / n := by
                  push_cast
                  field_simp
                rw [he] at hW
                exact hW
              rw [hm2] at hpeq
              have he : ((2 : ℕ) : ℚ) / n = 1 / n + 1 / n := by
                field_simp
                ring
              linarith [hpeq, hW', hw, he]
            rcases sl_w_eq_inv_n_iff hn (by omega) (by omega) hw_eq with
              h | h
            · omega
            · -- `b B = n - 1`，单位 `n - 1` 的覆盖块与 `B` 区间冲突
              have hbBn : sl_b B = n - 1 := h
              obtain ⟨C, hC, haC, hbC⟩ := hcover (n - 1) (by omega)
              have hbCn : sl_b C = n := by
                have := sl_b_le_n (B := C)
                omega
              have hmC := sl_two_le_m hF hC
              have hamC := sl_a_add_m hF hC
              have hneBC : B ≠ C := fun he => by
                rw [he, hbCn] at hbBn
                omega
              rcases sl_interval_order hF hB hC hneBC with h' | h' <;> omega
          -- 第二块 `C`：`[p, n]`
          obtain ⟨C, hC, haC, hbC⟩ := hcover (sl_b B0) (by omega)
          have hCne : C ≠ B0 := fun he => by
            rw [he] at hbC
            omega
          have hbCn : sl_b C = n := hno_mid C hC hCne
          have haCp : sl_a C = sl_b B0 := by
            rcases sl_interval_order hF hB0 hC (Ne.symm hCne) with h | h
            · omega
            · omega
          have hmC := sl_two_le_m hF hC
          have hamC := sl_a_add_m hF hC
          have hNB_eq : sl_nb F = {B0, C} := by
            ext D
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hD
              by_cases hD0 : D = B0
              · exact Or.inl hD0
              · right
                have hbDn : sl_b D = n := hno_mid D hD hD0
                by_contra hne
                have hmD := sl_two_le_m hF hD
                have hamD := sl_a_add_m hF hD
                rcases sl_interval_order hF hD hC hne with h | h <;> omega
            · rintro (rfl | rfl)
              · exact hB0
              · exact hC
          have hR_eq : sl_R F = {sl_b B0} := by
            ext r
            simp only [Finset.mem_singleton]
            constructor
            · intro hr
              obtain ⟨hr1, hr2, hr3⟩ := sl_mem_R.mp hr
              have h1 := hr3 B0 hB0
              have h2 := hr3 C hC
              omega
            · intro hr
              subst hr
              rw [sl_mem_R]
              refine ⟨by omega, by omega, fun D hD h => ?_⟩
              rw [hNB_eq] at hD
              simp only [Finset.mem_insert, Finset.mem_singleton] at hD
              rcases hD with rfl | rfl <;> omega
          -- 单点块秩像等于 `R`，取出秩 `p` 的单点成员 `S`
          have himage_eq : (sl_sb F).image sl_rank = sl_R F := by
            have hsub : (sl_sb F).image sl_rank ⊆ sl_R F := by
              intro r hr
              obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hr
              exact sl_rank_mem_R hF hB
            have hsum : ∑ r ∈ (sl_sb F).image sl_rank, sl_w n r
                = ∑ r ∈ sl_R F, sl_w n r := by
              rw [Finset.sum_image (fun B hB C hC h =>
                sl_rank_injOn hF (Finset.mem_coe.mpr hB)
                  (Finset.mem_coe.mpr hC) h),
                ← Finset.sum_congr rfl (fun B hB => sl_contrib_sb hB)]
              exact hSB_eq
            by_contra hne
            obtain ⟨r, hrR, hrI⟩ : ∃ r ∈ sl_R F, r ∉ (sl_sb F).image sl_rank := by
              by_contra hcon
              push Not at hcon
              exact hne (Finset.Subset.antisymm hsub hcon)
            have hsdiff := Finset.sum_sdiff hsub (f := sl_w n)
            have hpos : 0 < ∑ x ∈ sl_R F \ (sl_sb F).image sl_rank,
                sl_w n x := by
              refine lt_of_lt_of_le (sl_w_pos (n := n) (r := r) (by
                have := sl_mem_R.mp hrR; omega)) ?_
              exact Finset.single_le_sum (f := sl_w n)
                (fun x hx => (sl_w_pos (n := n) (r := x) (by
                  have hxR : x ∈ sl_R F := (Finset.mem_sdiff.mp hx).1
                  have := sl_mem_R.mp hxR; omega)).le)
                (Finset.mem_sdiff.mpr ⟨hrR, hrI⟩)
            linarith [hsdiff, hpos, hsum]
          have hmem_image : sl_b B0 ∈ (sl_sb F).image sl_rank := by
            rw [himage_eq, hR_eq]
            simp
          obtain ⟨SB, hSB, hrankSB⟩ := Finset.mem_image.mp hmem_image
          obtain ⟨S, hSF, rfl, hrS⟩ := sl_sb_exists hSB
          have hScard : #S = sl_b B0 := by
            rw [← hrS, hrankSB]
          -- `F = B0 ∪ C ∪ {S}`
          have hF_eq : F = B0 ∪ C ∪ {S} := by
            ext X
            simp only [Finset.mem_union, Finset.mem_singleton]
            constructor
            · intro hX
              have hbl : sl_block F X ∈ sl_blocks F := by
                rw [sl_mem_blocks]
                exact ⟨X, hX, rfl⟩
              by_cases hnb : sl_block F X ∈ sl_nb F
              · rw [hNB_eq] at hnb
                simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
                rcases hnb with h | h
                · left; left
                  have : X ∈ sl_block F X := sl_mem_block_self hX
                  rwa [h] at this
                · left; right
                  have : X ∈ sl_block F X := sl_mem_block_self hX
                  rwa [h] at this
              · right
                have hsb : sl_block F X ∈ sl_sb F := by
                  rw [sl_mem_sb]
                  refine ⟨hbl, ?_⟩
                  have hne := sl_block_nonempty hbl
                  have hcard : 0 < #(sl_block F X) :=
                    Finset.card_pos.mpr hne
                  by_contra h
                  exact hnb (sl_mem_nb.mpr ⟨hbl, by omega⟩)
                have hrankX : sl_rank (sl_block F X) = #X := by
                  have hXmem : X ∈ sl_block F X := sl_mem_block_self hX
                  obtain ⟨T, -, hT, hrT⟩ := sl_sb_exists hsb
                  rw [hT] at hXmem
                  simp only [Finset.mem_singleton] at hXmem
                  rw [hrT, ← hXmem]
                have hrank_eq : sl_rank (sl_block F X) = sl_rank {S} := by
                  have h1 : sl_rank (sl_block F X) ∈ sl_R F :=
                    sl_rank_mem_R hF hsb
                  rw [hR_eq] at h1
                  simp only [Finset.mem_singleton] at h1
                  rw [h1, hrankSB]
                have hblock_eq : sl_block F X = {S} :=
                  sl_rank_injOn hF (Finset.mem_coe.mpr hsb)
                    (Finset.mem_coe.mpr hSB) hrank_eq
                have : X ∈ sl_block F X := sl_mem_block_self hX
                rw [hblock_eq] at this
                simpa using this
            · rintro ((h | h) | rfl)
              · exact sl_block_subset (sl_mem_nb.mp hB0).1 h
              · exact sl_block_subset (sl_mem_nb.mp hC).1 h
              · exact hSF
          -- 两块等号结构
          have hB0_contrib : sl_contrib n B0 = sl_m B0 / n := by
            have h1 := hcontrib_eq B0 hB0
            have h2 := hpiece_eq B0 hB0
            rw [if_pos rfl, add_zero] at h2
            rw [h1, h2]
          have hC_contrib : sl_contrib n C = sl_m C / n := by
            have h1 := hcontrib_eq C hC
            have h2 := hpiece_eq C hC
            rw [if_neg hCne, if_neg (by omega : ¬ sl_b C < n), add_zero] at h2
            rw [h1, h2]
          have hm0_eq : sl_m B0 = sl_b B0 := by omega
          obtain ⟨hB0_eq, -⟩ := sl_eq_singletons_of_contrib hF hB0 ha0
            (by omega) (by omega) hB0_contrib
          obtain ⟨hC_eq, -⟩ := sl_eq_co_singletons_of_contrib hF hC hbCn
            (by omega) (by omega) hC_contrib
          set D := sl_U B0 with hDdef
          have hDcard : #D = sl_b B0 := rfl
          have hS_eq : S = D := by
            have hsub : D ⊆ S := by
              intro x hx
              have hxB0 : ({x} : Finset (Fin n)) ∈ B0 := by
                rw [hB0_eq]
                exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
              have hne : B0 ≠ sl_block F S := by
                intro he
                have : S ∈ B0 := by
                  have hSmem : S ∈ sl_block F S := sl_mem_block_self hSF
                  rwa [← he] at hSmem
                rw [hB0_eq] at this
                obtain ⟨y, -, hy⟩ := Finset.mem_image.mp this
                have : #S = 1 := by rw [← hy]; simp
                omega
              have hSbl : sl_block F S ∈ sl_blocks F := by
                rw [sl_mem_blocks]
                exact ⟨S, hSF, rfl⟩
              rcases sl_blocks_order hF (sl_mem_nb.mp hB0).1 hSbl hne with
                hord | hord
              · have := hord {x} hxB0 S (sl_mem_block_self hSF)
                exact this.subset (by simp)
              · have := hord {x} hxB0 S (sl_mem_block_self hSF)
                have hcard := Finset.card_lt_card this
                simp only [Finset.card_singleton] at hcard
                omega
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [hScard, hDcard])).symm
          have hIC : sl_I C = D := by
            have hsub : D ⊆ sl_I C := by
              apply sl_subset_I
              intro Y hY
              have hne : sl_block F S ≠ C := by
                intro he
                have : S ∈ C := by
                  have hSmem : S ∈ sl_block F S := sl_mem_block_self hSF
                  rwa [he] at hSmem
                rw [hC_eq] at this
                obtain ⟨i, -, hi⟩ := Finset.mem_image.mp this
                have hcard : #S = n - 1 := by
                  rw [← hi, Finset.card_sdiff_of_subset
                    (Finset.subset_univ _)]; simp
                omega
              have hSbl : sl_block F S ∈ sl_blocks F := by
                rw [sl_mem_blocks]
                exact ⟨S, hSF, rfl⟩
              have hYcard : #Y = n - 1 := by
                have hY' : Y ∈ (Finset.univ \ sl_I C).image
                    (fun i => Finset.univ \ {i}) := hC_eq ▸ hY
                obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hY'
                rw [← hi, Finset.card_sdiff_of_subset
                  (Finset.subset_univ _)]; simp
              rcases sl_blocks_order hF hSbl (sl_mem_nb.mp hC).1 hne with
                hord | hord
              · have := hord S (sl_mem_block_self hSF) Y hY
                rw [hS_eq] at this
                exact this.subset
              · have := hord S (sl_mem_block_self hSF) Y hY
                have hcard := Finset.card_lt_card this
                rw [hScard, hYcard] at hcard
                omega
            exact (Finset.eq_of_subset_of_card_le hsub (by
              show #(sl_I C) ≤ #D
              rw [hDcard]
              exact le_of_eq haCp)).symm
          rcases hp with hp | hp
          · refine ⟨D, by omega, Or.inl ?_⟩
            rw [hF_eq, hB0_eq, hC_eq, hIC, hS_eq]
            ext X
            simp [sl_star]
          · refine ⟨Finset.univ \ D, ?_, Or.inr ?_⟩
            · rw [Finset.card_sdiff_of_subset (Finset.subset_univ D)]
              simp [hDcard, hp]
              omega
            · have hcomp : ∀ Y : Finset (Fin n),
                  Finset.univ \ (Finset.univ \ Y) = Y := by
                intro Y
                ext x
                simp
              have hunivD : Finset.univ \ (Finset.univ \ D) = D := hcomp D
              rw [hF_eq, hB0_eq, hC_eq, hIC, hS_eq]
              ext X
              simp only [Finset.mem_union, Finset.mem_singleton,
                Finset.mem_image, sl_mem_star]
              constructor
              · rintro ((⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩) | rfl)
                · refine ⟨Finset.univ \ {x}, ?_, ?_⟩
                  · right; right
                    exact ⟨x, by simp [hx], rfl⟩
                  · rw [hcomp]
                · refine ⟨{i}, ?_, ?_⟩
                  · left
                    exact ⟨i, hi, rfl⟩
                  · rfl
                · refine ⟨Finset.univ \ D, ?_, ?_⟩
                  · right; left; rfl
                  · exact hunivD
              · rintro ⟨Y, hY, rfl⟩
                rcases hY with ⟨x, hx, rfl⟩ | rfl | ⟨i, hi, rfl⟩
                · left; right
                  exact ⟨x, hx, rfl⟩
                · right
                  exact hunivD
                · left; left
                  refine ⟨i, ?_, ?_⟩
                  · simpa using hi
                  · rw [hcomp]
      · -- `b B0 = n - 1`：末空隙单位的预算付额外边界，总和 `≤ 1`
        have hgap_le : ∑ k ∈ sl_G F,
            (if k + 1 < n then sl_w n (k + 1) else 0)
            ≤ (∑ _k ∈ sl_G F, (1 : ℚ) / n) - 1 / n := by
          have hmem : n - 1 ∈ sl_G F := by
            rw [sl_mem_G]
            refine ⟨by omega, fun C hC h => ?_⟩
            obtain ⟨h1, h2⟩ := h
            have hbCn : sl_b C = n := by
              have := sl_b_le_n (B := C)
              omega
            have hmC := sl_two_le_m hF hC
            have hamC := sl_a_add_m hF hC
            by_cases hC0 : C = B0
            · subst hC0; omega
            · rcases sl_interval_order hF hB0 hC (Ne.symm hC0) with
                h' | h' <;> omega
          have hterm : ∀ k ∈ sl_G F,
              (if k + 1 < n then sl_w n (k + 1) else 0)
              ≤ (1 : ℚ) / n - (if k = n - 1 then (1 : ℚ) / n else 0) := by
            intro k hk
            by_cases hk1 : k = n - 1
            · subst hk1
              rw [if_neg (by omega), if_pos rfl]
              simp
            · rw [if_neg hk1, sub_zero]
              exact hgap k hk
          refine (Finset.sum_le_sum hterm).trans_eq ?_
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (sl_G F) (n - 1)
            (fun _ => (1 : ℚ) / n)]
          simp [hmem]
        have hP_le' : P ≤ 1 - 1 / n := by
          have h1 := Finset.sum_le_sum hpiece
          rw [hPdef]
          linarith [h1, hgap_le, hbudget]
        have hextra : (if sl_b B0 < n then sl_w n (sl_b B0) else 0)
            = 1 / n := by
          rw [if_pos (by omega), hb0]
          unfold sl_w
          rw [Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right,
            one_div]
        constructor
        · rw [hextra] at hbound
          linarith [hbound, hP_le', htarget_pos]
        · intro heq
          rw [hextra] at hbound
          linarith [hbound, hP_le', htarget_pos, heq]
      · -- `b B0 = n`：无额外边界，总和 `≤ 1`
        have hextra : (if sl_b B0 < n then sl_w n (sl_b B0) else 0) = 0 :=
          if_neg (by omega)
        constructor
        · rw [hextra] at hbound
          linarith [hbound, hP_le, htarget_pos]
        · intro heq
          rw [hextra] at hbound
          linarith [hbound, hP_le, htarget_pos, heq]
    · -- 无左端点块：总和 `≤ 1`
      have hpiece : ∀ B ∈ sl_nb F,
          sl_W n B + (if sl_b B < n then sl_w n (sl_b B) else 0)
            ≤ sl_m B / n := by
        intro B hB
        exact sl_piece_le hF hn hB
          (fun ha => hB0 ⟨B, hB, ha⟩)
          (fun h => hexc B hB h.1 h.2.1 h.2.2)
      have hgap : ∀ k ∈ sl_G F,
          (if k + 1 < n then sl_w n (k + 1) else 0) ≤ 1 / n := by
        intro k _
        by_cases h : k + 1 < n
        · rw [if_pos h]
          exact sl_w_le_inv_n (by omega) (by omega)
        · rw [if_neg h]
          positivity
      have hsum_eq : (∑ B ∈ sl_nb F, sl_W n B) + ∑ r ∈ sl_R F, sl_w n r
          = (∑ B ∈ sl_nb F,
              (sl_W n B + (if sl_b B < n then sl_w n (sl_b B) else 0)))
            + ∑ k ∈ sl_G F, (if k + 1 < n then sl_w n (k + 1) else 0) := by
        have eG : ∑ k ∈ sl_G F, (if k + 1 < n then sl_w n (k + 1) else 0)
            = ∑ k ∈ (sl_G F).filter (fun k => k + 1 < n), sl_w n (k + 1) :=
          (Finset.sum_filter _ _).symm
        have eB : ∑ B ∈ (sl_nb F).filter (fun B => sl_b B < n), sl_w n (sl_b B)
            = ∑ B ∈ sl_nb F, (if sl_b B < n then sl_w n (sl_b B) else 0) :=
          Finset.sum_filter _ _
        rw [hR, Finset.sum_add_distrib, ← eB, ← eG]
        ring
      have hbound : sl_lubell F ≤ 1 := by
        have h1 := Finset.sum_le_sum hpiece
        have h2 := Finset.sum_le_sum hgap
        linarith [hsplit, hNB_le, hSB_le, hsum_eq, h1, h2, hbudget]
      constructor
      · linarith [hbound, htarget_pos]
      · intro heq
        linarith [hbound, htarget_pos, heq]

/-- 主定理：最大值、达到、等号分类（原文定理 + §4 + §5）。 -/
theorem sl_main (hn : 4 ≤ n) :
    (∀ F : Finset (Finset (Fin n)), sl_legal F →
      sl_lubell F ≤ 1 + (n.choose 2 : ℚ)⁻¹) ∧
    (∃ F : Finset (Finset (Fin n)), sl_legal F ∧
      sl_lubell F = 1 + (n.choose 2 : ℚ)⁻¹) ∧
    (∀ F : Finset (Finset (Fin n)), sl_legal F →
      sl_lubell F = 1 + (n.choose 2 : ℚ)⁻¹ →
      ∃ D : Finset (Fin n), #D = 2 ∧
        (F = sl_star D ∨
          F = (sl_star D).image (fun X => Finset.univ \ X))) := by
  refine ⟨fun F hF => (sl_bound_eq hn hF).1, ?_,
    fun F hF heq => (sl_bound_eq hn hF).2 heq⟩
  refine ⟨sl_star {⟨0, by omega⟩, ⟨1, by omega⟩}, ?_, ?_⟩
  · apply sl_star_legal _ hn
    rw [Finset.card_pair]
    simp
  · apply sl_star_lubell _ hn
    rw [Finset.card_pair]
    simp

end Sl
