/-
  网格概率度量维数：期望恒等式与退化棋盘（路径，原文 Proof IV）。
  路径上顶点/边分辨的非分辨集恰为空集与内部单点集；
  混合分辨恰为含两端点。计数代入 pdimOf 得闭式。
-/
import GpdDefs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Finset Polynomial
open scoped Classical

namespace Gpd

/-- 生成多项式系数即对应大小的集合数。 -/
theorem coeff_genPoly {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (j : ℕ) :
    (genPoly F).coeff j = ((F.filter fun S => S.card = j).card : ℤ) := by
  have h1 : (genPoly F).coeff j = ((F.filter fun S => j = S.card).card : ℤ) := by
    simp [genPoly, finsetSum_coeff]
  rw [h1]
  congr 2
  ext S
  simp [eq_comm]

/-- 计数形式的 pdim 与多项式形式 L 一致。 -/
theorem pdimOf_eq_Lpoly {α : Type*} [Fintype α] [DecidableEq α]
    (P : Finset α → Prop) (Q : Polynomial ℤ)
    (h : genPoly (Finset.univ.filter P) = Q) :
    pdimOf (resCount P) (Fintype.card α) = Lpoly (Fintype.card α) Q := by
  classical
  unfold pdimOf Lpoly
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcnt : (resCount P j : ℚ) = (Q.coeff j : ℚ) := by
    rw [← h, coeff_genPoly]
    congr 1
    unfold resCount
    congr 1
    ext S
    simp [and_comm]
  rw [hcnt]

/-! ## 路径分辨刻画 -/

/-- 绝对值相等给出中点方程（顶点情形）。 -/
private lemma mid_eq_of_abs_eq {w u v : ℕ}
    (h : |(w : ℚ) - u| = |(w : ℚ) - v|) (hne : u ≠ v) : 2 * w = u + v := by
  rcases abs_eq_abs.mp h with h1 | h1
  · exact absurd (by
        have e : (u : ℚ) = v := by linarith
        exact_mod_cast e : u = v) hne
  · have : (2 * w : ℚ) = u + v := by push_cast; linarith
    exact_mod_cast this

/-- 路径顶点分辨：非空且非内部单点。 -/
theorem pvRes_iff {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) :
    pvRes S ↔ S.Nonempty ∧ ¬ ∃ w : Fin n, 0 < w.val ∧ w.val < n - 1 ∧ S = {w} := by
  constructor
  · intro hS
    constructor
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨w, hw, -⟩ := hS ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      rw [hempty] at hw
      exact Finset.notMem_empty w hw
    · rintro ⟨w, hw0, hw1, rfl⟩
      obtain ⟨x, hx, hdist⟩ := hS ⟨w.val - 1, by omega⟩ ⟨w.val + 1, by omega⟩
        (by simp only [ne_eq, Fin.mk.injEq]; omega)
      rw [Finset.mem_singleton] at hx
      rw [hx] at hdist
      apply hdist
      have e1 : ((w.val - 1 : ℕ) : ℚ) = w.val - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      simp only [e1, Nat.cast_add, Nat.cast_one]
      rw [show (w.val : ℚ) - (w.val - 1) = 1 by ring,
        show (w.val : ℚ) - (w.val + 1) = -1 by ring]
      norm_num
  · rintro ⟨hne, hsing⟩ u v huv
    by_contra hcon
    push_neg at hcon
    obtain ⟨w₀, hw₀⟩ := hne
    have hmid : ∀ w ∈ S, 2 * w.val = u.val + v.val := fun w hw =>
      mid_eq_of_abs_eq (hcon w hw) (fun e => huv (Fin.ext e))
    have hSeq : S = {w₀} := by
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro hw
        apply Fin.ext
        have := hmid w hw
        have := hmid w₀ hw₀
        omega
      · rintro rfl; exact hw₀
    apply hsing
    have h0 := hmid w₀ hw₀
    have hu := u.isLt
    have hv := v.isLt
    have huv' : u.val ≠ v.val := fun e => huv (Fin.ext e)
    exact ⟨w₀, by omega, by omega, hSeq⟩

/-- 路径边分辨（n ≥ 3）：非空且非内部单点。 -/
theorem peRes_iff {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    peRes S ↔ S.Nonempty ∧ ¬ ∃ w : Fin n, 0 < w.val ∧ w.val < n - 1 ∧ S = {w} := by
  constructor
  · intro hS
    constructor
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      obtain ⟨w, hw, -⟩ := hS ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)
      rw [hempty] at hw
      exact Finset.notMem_empty w hw
    · rintro ⟨w, hw0, hw1, rfl⟩
      obtain ⟨x, hx, hdist⟩ := hS ⟨w.val - 1, by omega⟩ ⟨w.val, by omega⟩
        (by simp only [ne_eq, Fin.mk.injEq]; omega)
      rw [Finset.mem_singleton] at hx
      rw [hx] at hdist
      apply hdist
      have e1 : ((w.val - 1 : ℕ) : ℚ) = w.val - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      simp only [e1]
      rw [show (w.val : ℚ) - (w.val - 1 + 1 / 2) = 1 / 2 by ring,
        show (w.val : ℚ) - (w.val + 1 / 2) = -1 / 2 by ring]
      norm_num
  · rintro ⟨hne, hsing⟩ i j hij
    by_contra hcon
    push_neg at hcon
    obtain ⟨w₀, hw₀⟩ := hne
    have hmid : ∀ w ∈ S, 2 * w.val = i.val + j.val + 1 := by
      intro w hw
      have h := hcon w hw
      rcases abs_eq_abs.mp h with h1 | h1
      · exfalso; apply hij; apply Fin.ext
        have : (i.val : ℚ) = j.val := by linarith
        exact_mod_cast this
      · have : (2 * w.val : ℚ) = i.val + j.val + 1 := by push_cast; linarith
        exact_mod_cast this
    have hSeq : S = {w₀} := by
      ext w
      simp only [Finset.mem_singleton]
      constructor
      · intro hw
        apply Fin.ext
        have := hmid w hw
        have := hmid w₀ hw₀
        omega
      · rintro rfl; exact hw₀
    apply hsing
    have h0 := hmid w₀ hw₀
    have hi := i.isLt
    have hj := j.isLt
    have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
    exact ⟨w₀, by omega, by omega, hSeq⟩

/-- n = 2 时只有一条边，边分辨恒真。 -/
theorem peRes_two (S : Finset (Fin 2)) : peRes S := by
  intro i j hij
  exact absurd (Fin.ext (by omega : i.val = j.val)) hij

/-- 路径混合分辨：恰含两端点。 -/
theorem pmRes_iff {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n)) :
    pmRes S ↔ (⟨0, by omega⟩ : Fin n) ∈ S ∧ (⟨n - 1, by omega⟩ : Fin n) ∈ S := by
  constructor
  · intro hS
    constructor
    · obtain ⟨w, hw, hdist⟩ := hS.2.2 ⟨1, by omega⟩ ⟨0, by omega⟩
      have hw0 : w.val = 0 := by
        by_contra hc
        apply hdist
        have hw1 : (1 : ℚ) ≤ w.val := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
        show |(w.val : ℚ) - 1| = |(w.val : ℚ) - (0 + 1 / 2)| - 1 / 2
        rw [abs_of_nonneg (by linarith : (0 : ℚ) ≤ w.val - 1),
          abs_of_nonneg (by norm_num; linarith : (0 : ℚ) ≤ w.val - (0 + 1 / 2))]
        ring
      have : w = ⟨0, by omega⟩ := Fin.ext hw0
      rwa [this] at hw
    · obtain ⟨w, hw, hdist⟩ := hS.2.2 ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩
      have hwn : w.val = n - 1 := by
        by_contra hc
        apply hdist
        have hle : w.val ≤ n - 2 := by have := w.isLt; omega
        have e1 : ((n - 2 : ℕ) : ℚ) = n - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        simp only [e1]
        rw [abs_of_nonpos (by
              have : (w.val : ℚ) ≤ n - 2 := by exact_mod_cast hle
              linarith),
          abs_of_nonpos (by
              have : (w.val : ℚ) ≤ n - 2 := by exact_mod_cast hle
              linarith)]
        ring
      have : w = ⟨n - 1, by omega⟩ := Fin.ext hwn
      rwa [this] at hw
  · rintro ⟨h0, hn1⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      refine ⟨⟨0, by omega⟩, h0, ?_⟩
      simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (show (0 : ℚ) ≤ u.val from Nat.cast_nonneg _)]
      exact fun e => huv (Fin.ext (by exact_mod_cast e))
    · intro i j hij
      refine ⟨⟨0, by omega⟩, h0, ?_⟩
      simp only [Nat.cast_zero, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      exact fun e => hij (Fin.ext (by
        have : (i.val : ℚ) = j.val := by linarith
        exact_mod_cast this))
    · intro u i
      by_cases hui : u.val = i.val
      · refine ⟨⟨n - 1, by omega⟩, hn1, ?_⟩
        have e1 : ((n - 1 : ℕ) : ℚ) = n - 1 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hi : i.val ≤ n - 2 := by have := i.isLt; omega
        simp only [e1]
        rw [abs_of_nonneg (by
              have h1 : (u.val : ℚ) ≤ n - 2 := by exact_mod_cast hui ▸ hi
              have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
              linarith),
          abs_of_nonneg (by
              have h1 : (i.val : ℚ) ≤ n - 2 := by exact_mod_cast hi
              have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
              linarith)]
        have hui' : (u.val : ℚ) = i.val := by exact_mod_cast hui
        linarith
      · refine ⟨⟨0, by omega⟩, h0, ?_⟩
        simp only [Nat.cast_zero, zero_sub, abs_neg,
          abs_of_nonneg (show (0 : ℚ) ≤ u.val from Nat.cast_nonneg _),
          abs_of_nonneg (show (0 : ℚ) ≤ i.val + 1 / 2 by positivity)]
        exact fun e => hui (by
          have : (u.val : ℚ) = i.val := by linarith
          exact_mod_cast this)

/-! ## 计数：空集与内部单点为仅有非分辨集 -/

/-- 满足路径刻画的谓词：大小 0 的分辨集数为 0。 -/
private lemma cnt_zero_of_char {n : ℕ} {P : Finset (Fin n) → Prop}
    (hP : ∀ S, P S ↔ S.Nonempty ∧ ¬ ∃ w : Fin n, 0 < w.val ∧ w.val < n - 1 ∧ S = {w}) :
    resCount P 0 = 0 := by
  classical
  unfold resCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ ⟨hPS, hcard⟩
  rw [Finset.card_eq_zero] at hcard
  subst hcard
  exact ((hP ∅).mp hPS).1.ne_empty rfl

/-- 满足路径刻画的谓词：大小 1 的分辨集恰为两端点单点。 -/
private lemma cnt_one_of_char {n : ℕ} (hn : 2 ≤ n) {P : Finset (Fin n) → Prop}
    (hP : ∀ S, P S ↔ S.Nonempty ∧ ¬ ∃ w : Fin n, 0 < w.val ∧ w.val < n - 1 ∧ S = {w}) :
    resCount P 1 = 2 := by
  classical
  unfold resCount
  have hfil : univ.filter (fun S : Finset (Fin n) => P S ∧ S.card = 1)
      = {{⟨0, by omega⟩}, {⟨n - 1, by omega⟩}} := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hPS, hcard⟩
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard
      by_cases hw0 : w.val = 0
      · left; congr 1; exact Fin.ext hw0
      · by_cases hwn : w.val = n - 1
        · right; congr 1; exact Fin.ext hwn
        · exfalso
          exact ((hP {w}).mp hPS).2 ⟨w, by omega, by have := w.isLt; omega, rfl⟩
    · rintro (rfl | rfl) <;> refine ⟨?_, Finset.card_singleton _⟩ <;>
        rw [hP] <;> refine ⟨Finset.singleton_nonempty _, ?_⟩ <;>
        rintro ⟨w, hw0, hw1, heq⟩ <;>
        have := congrArg Fin.val (Finset.singleton_inj.mp heq) <;>
        dsimp only at this <;> omega
  rw [hfil, Finset.card_pair]
  simp only [ne_eq, Finset.singleton_inj, Fin.mk.injEq]
  omega

/-- 满足路径刻画的谓词：大小 ≥ 2 的集合全部分辨。 -/
private lemma cnt_ge_two_of_char {n : ℕ} {P : Finset (Fin n) → Prop}
    (hP : ∀ S, P S ↔ S.Nonempty ∧ ¬ ∃ w : Fin n, 0 < w.val ∧ w.val < n - 1 ∧ S = {w})
    {j : ℕ} (hj : 2 ≤ j) :
    resCount P j = Nat.choose n j := by
  classical
  unfold resCount
  have hfil : univ.filter (fun S : Finset (Fin n) => P S ∧ S.card = j)
      = powersetCard j univ := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ, true_and]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h
      refine ⟨?_, h⟩
      rw [hP]
      constructor
      · rw [← Finset.card_pos, h]; omega
      · rintro ⟨w, -, -, rfl⟩
        rw [Finset.card_singleton] at h; omega
  rw [hfil, card_powersetCard, card_univ, Fintype.card_fin]

/-- 恒真谓词的计数即二项式系数。 -/
private lemma cnt_eq_choose_of_forall {n : ℕ} {P : Finset (Fin n) → Prop}
    (hP : ∀ S, P S) (j : ℕ) :
    resCount P j = Nat.choose n j := by
  classical
  unfold resCount
  have hfil : univ.filter (fun S : Finset (Fin n) => P S ∧ S.card = j)
      = powersetCard j univ := by
    ext S
    simp [mem_powersetCard, hP S]
  rw [hfil, card_powersetCard, card_univ, Fintype.card_fin]

/-- 路径顶点/边概率维数闭式（n ≥ 2 时同一公式）。 -/
private lemma pdim_of_char {n : ℕ} (hn : 2 ≤ n) {P : Finset (Fin n) → Prop}
    (hP : ∀ S, P S ↔ S.Nonempty ∧ ¬ ∃ w : Fin n, 0 < w.val ∧ w.val < n - 1 ∧ S = {w}) :
    pdimOf (resCount P) n = (2 * n - 3) / (n - 1) := by
  unfold pdimOf
  rw [← Finset.sum_subset (s₁ := ({0, 1} : Finset ℕ)) (s₂ := range n)]
  · rw [Finset.sum_pair (by norm_num), cnt_zero_of_char hP,
      cnt_one_of_char hn hP]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.choose_zero_right,
      Nat.choose_one_right, zero_div, sub_zero]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hn1Q : (n : ℚ) - 1 ≠ 0 := by
      have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
      linarith
    field_simp
    ring
  · intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rw [mem_range]
    rcases hj with rfl | rfl <;> omega
  · intro j hj hjnot
    simp only [mem_insert, mem_singleton, not_or] at hjnot
    rw [mem_range] at hj
    rw [cnt_ge_two_of_char hP (by omega : 2 ≤ j)]
    have hch : (Nat.choose n j : ℚ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [div_self hch]
    simp

theorem pdimPV_eq {n : ℕ} (hn : 3 ≤ n) : pdimPV n = (2 * n - 3) / (n - 1) :=
  pdim_of_char (by omega) (fun S => pvRes_iff (by omega) S)

theorem pdimPE_eq {n : ℕ} (hn : 3 ≤ n) : pdimPE n = (2 * n - 3) / (n - 1) :=
  pdim_of_char (by omega) (fun S => peRes_iff hn S)

theorem pdimPV_two : pdimPV 2 = 1 := by
  have h := pdim_of_char (n := 2) le_rfl (fun S => pvRes_iff le_rfl S)
  unfold pdimPV
  rw [h]
  norm_num

theorem pdimPE_two : pdimPE 2 = 0 := by
  unfold pdimPE pdimOf
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  norm_num [cnt_eq_choose_of_forall (fun S => peRes_two S)]

/-! ## 混合分辨计数与期望 -/

/-- 混合分辨集大小至少为 2（须含两端点）。 -/
private lemma cnt_pm_lt_two {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j ≤ 1) :
    resCount (pmRes (n := n)) j = 0 := by
  classical
  unfold resCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S _ ⟨hPS, hcard⟩
  rw [pmRes_iff hn] at hPS
  have hsub : ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hPS.1
    · exact hPS.2
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair (by simp only [ne_eq, Fin.mk.injEq]; omega), hcard] at hle
  omega

/-- 混合分辨集计数：固定两端点，其余任选。 -/
private lemma cnt_pm_ge_two {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : 2 ≤ j) :
    resCount (pmRes (n := n)) j = Nat.choose (n - 2) (j - 2) := by
  classical
  set a : Fin n := ⟨0, by omega⟩ with ha
  set b : Fin n := ⟨n - 1, by omega⟩ with hb
  have hab : a ≠ b := by simp only [ha, hb, ne_eq, Fin.mk.injEq]; omega
  unfold resCount
  have hfil : univ.filter (fun S : Finset (Fin n) => pmRes S ∧ S.card = j)
      = univ.filter (fun S : Finset (Fin n) => (a ∈ S ∧ b ∈ S) ∧ S.card = j) := by
    apply Finset.filter_congr
    intro S _
    rw [pmRes_iff hn]
  rw [hfil]
  have hcardcompl : (univ \ {a, b} : Finset (Fin n)).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), card_univ, Fintype.card_fin,
      Finset.card_pair hab]
  rw [← hcardcompl, ← card_powersetCard]
  apply Finset.card_bij (fun S _ => S \ {a, b})
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    rw [mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [mem_sdiff, mem_insert, mem_singleton] at hx ⊢
      exact ⟨mem_univ x, hx.2⟩
    · have hsub : ({a, b} : Finset (Fin n)) ⊆ S := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hS.1.1
        · exact hS.1.2
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hab, hS.2]
  · intro S hS T hT heq
    simp only [mem_filter, mem_univ, true_and] at hS hT
    ext x
    by_cases hx : x = a ∨ x = b
    · rcases hx with rfl | rfl
      · exact iff_of_true hS.1.1 hT.1.1
      · exact iff_of_true hS.1.2 hT.1.2
    · have : x ∈ S \ {a, b} ↔ x ∈ T \ {a, b} := by rw [heq]
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at this
      push_neg at hx
      exact ⟨fun h => (this.mp ⟨h, hx⟩).1, fun h => (this.mpr ⟨h, hx⟩).1⟩
  · intro T hT
    rw [mem_powersetCard] at hT
    have haT : a ∉ T := fun h => by
      have := hT.1 h
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at this
      exact this.2.1 trivial
    have hbT : b ∉ T := fun h => by
      have := hT.1 h
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or] at this
      exact this.2.2 trivial
    refine ⟨insert a (insert b T), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨⟨Finset.mem_insert_self a _, ?_⟩, ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self b T)
      · rw [Finset.card_insert_of_notMem (by
              simp only [mem_insert, not_or]
              exact ⟨hab, haT⟩),
          Finset.card_insert_of_notMem hbT, hT.2]
        omega
    · ext x
      simp only [mem_sdiff, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | rfl | hx, hne⟩
        · exact absurd rfl hne.1
        · exact absurd rfl hne.2
        · exact hx
      · intro hx
        exact ⟨Or.inr (Or.inr hx),
          fun e => haT (e ▸ hx), fun e => hbT (e ▸ hx)⟩

/-- 二项式恒等式 C(n,j)·j·(j-1) = C(n-2,j-2)·n·(n-1)。 -/
private lemma choose_mul_pred {n j : ℕ} (hn : 2 ≤ n) (hj : 2 ≤ j) :
    Nat.choose n j * j * (j - 1) = Nat.choose (n - 2) (j - 2) * n * (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  show Nat.choose (m + 2) (k + 2) * (k + 2) * (k + 1)
      = Nat.choose m k * (m + 2) * (m + 1)
  have h1 : (m + 2) * Nat.choose (m + 1) (k + 1)
      = Nat.choose (m + 2) (k + 2) * (k + 2) :=
    Nat.add_one_mul_choose_eq (m + 1) (k + 1)
  have h2 : (m + 1) * Nat.choose m k
      = Nat.choose (m + 1) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq m k
  calc Nat.choose (m + 2) (k + 2) * (k + 2) * (k + 1)
      = ((m + 2) * Nat.choose (m + 1) (k + 1)) * (k + 1) := by rw [h1]
    _ = (m + 2) * (Nat.choose (m + 1) (k + 1) * (k + 1)) := by ring
    _ = (m + 2) * ((m + 1) * Nat.choose m k) := by rw [← h2]
    _ = Nat.choose m k * (m + 2) * (m + 1) := by ring

/-- ∑_{j<n} j = n(n-1)/2（有理数）。 -/
private lemma sum_range_cast_id (n : ℕ) :
    ∑ j ∈ range n, (j : ℚ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem pdimPM_eq {n : ℕ} (hn : 2 ≤ n) : pdimPM n = 3 * n / 2 := by
  have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1Q : (n : ℚ) - 1 ≠ 0 := by
    have h2 : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hterm : ∀ j ∈ range n,
      (n : ℚ) / (n - j) * (1 - (resCount (pmRes (n := n)) j : ℚ) / Nat.choose n j)
        = (n + j - 1) / (n - 1) := by
    intro j hj
    rw [mem_range] at hj
    rcases Nat.lt_or_ge j 2 with hj2 | hj2
    · interval_cases j
      · rw [cnt_pm_lt_two hn (by norm_num)]
        simp only [Nat.cast_zero, sub_zero, Nat.choose_zero_right, Nat.cast_one,
          zero_div, sub_zero]
        field_simp
        ring
      · rw [cnt_pm_lt_two hn (by norm_num), Nat.choose_one_right]
        simp only [Nat.cast_zero, zero_div, sub_zero, Nat.cast_one, mul_one]
        field_simp
        ring
    · have hch : (Nat.choose n j : ℚ) ≠ 0 :=
        by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      have hnj : (n : ℚ) - j ≠ 0 := by
        have : (j : ℚ) < n := by exact_mod_cast hj
        linarith
      have hid := choose_mul_pred hn hj2
      have hidQ : (Nat.choose n j : ℚ) * j * (j - 1)
          = Nat.choose (n - 2) (j - 2) * n * (n - 1) := by
        have h := congrArg (Nat.cast (R := ℚ)) hid
        push_cast [Nat.cast_sub (show 1 ≤ j by omega),
          Nat.cast_sub (show 1 ≤ n by omega)] at h
        exact h
      have hratio : (Nat.choose (n - 2) (j - 2) : ℚ) / Nat.choose n j
          = j * (j - 1) / (n * (n - 1)) := by
        field_simp
        linear_combination -hidQ
      rw [cnt_pm_ge_two hn hj2, hratio]
      field_simp
      ring
  unfold pdimPM pdimOf
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  have hsum : ∑ j ∈ range n, ((n : ℚ) + j - 1) = n * (n - 1) + n * (n - 1) / 2 := by
    simp only [show ∀ j : ℕ, (n : ℚ) + (j : ℚ) - 1 = (n - 1) + (j : ℚ)
      from fun j => by ring]
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, sum_range_cast_id,
      nsmul_eq_mul]
  rw [hsum]
  field_simp
  ring

theorem pdimPM_two : pdimPM 2 = 3 := by
  rw [pdimPM_eq le_rfl]
  norm_num

/-! ## 单顶点退化 -/

private lemma cnt_zero_one_of_forall {P : Finset (Fin 1) → Prop}
    (hP : ∀ S, P S) : resCount P 0 = 1 := by
  have h := cnt_eq_choose_of_forall hP 0
  simpa using h

theorem pdimPV_one : pdimPV 1 = 0 := by
  have hP : ∀ S : Finset (Fin 1), pvRes S := by
    intro S u v huv
    exact absurd (Fin.ext (by have := u.isLt; have := v.isLt; omega)) huv
  unfold pdimPV pdimOf
  simp [cnt_zero_one_of_forall hP]

theorem pdimPE_one : pdimPE 1 = 0 := by
  have hP : ∀ S : Finset (Fin 1), peRes S := by
    intro S i
    exact absurd i.isLt (by simp)
  unfold pdimPE pdimOf
  simp [cnt_zero_one_of_forall hP]

theorem pdimPM_one : pdimPM 1 = 0 := by
  have hP : ∀ S : Finset (Fin 1), pmRes S := by
    intro S
    refine ⟨fun u v huv => absurd (Fin.ext (by
      have := u.isLt; have := v.isLt; omega)) huv,
      fun i => absurd i.isLt (by simp),
      fun _ i => absurd i.isLt (by simp)⟩
  unfold pdimPM pdimOf
  simp [cnt_zero_one_of_forall hP]

end Gpd
