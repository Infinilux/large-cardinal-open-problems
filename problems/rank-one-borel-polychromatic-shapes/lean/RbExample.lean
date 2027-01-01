/-
§4 非 tile 例子 T = {0,1,2,4}（L = 4）的有限计算与经典部分：
k=2 时 1 ∈ P；k=3 时 P = {3,6}（有限可达性 decide 核查圈上顶点，
再由后继唯一性强制返回步行）；k=4 时 P = ∅；经典多色数 = 3；
bThreshold = 2。与 §2 主定理的组装留给组装模块。
原文：problems/rank-one-borel-polychromatic-shapes/PaperProof.md §4。
-/
import RbCore
import RbStatement
import RbPeriod
import DeBruijnCorrespondence
import Mathlib.Tactic.Common
import Mathlib.Tactic.IntervalCases

namespace Rb

open RankOnePolychromatic

attribute [local instance] Classical.propDecidable

/-- 例子形状 T = {0,1,2,4}。 -/
def rb_T4 : Finset ℤ := {0, 1, 2, 4}

theorem rb_T4_card : rb_T4.card = 4 := by decide

theorem rb_shapeHyp : ShapeHyp rb_T4 4 := by
  refine ⟨by decide, ?_, by decide, ?_, by norm_num⟩ <;> decide

/-- 覆盖条件展开：T 的四个位置见全部颜色。 -/
theorem rb_cover_iff {k : ℕ} {f : ℤ → Fin k} :
    (∀ col : Fin k, ∃ t ∈ rb_T4, f t = col) ↔
      ∀ col : Fin k, f 0 = col ∨ f 1 = col ∨ f 2 = col ∨ f 4 = col := by
  constructor
  · intro h col
    obtain ⟨t, ht, he⟩ := h col
    simp only [rb_T4, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))
  · intro h col
    rcases h col with he | he | he | he
    · exact ⟨0, by decide, he⟩
    · exact ⟨1, by decide, he⟩
    · exact ⟨2, by decide, he⟩
    · exact ⟨4, by decide, he⟩

/-- Edge 刻画：重叠条件 + 扩展词在位置 0,1,2,4 见全部颜色
（位置 4 的字母是 b 3）。 -/
theorem rb_edge_iff {k : ℕ} {a b : Word 4 k} :
    Edge rb_T4 4 k a b ↔
      (b 0 = a 1 ∧ b 1 = a 2 ∧ b 2 = a 3) ∧
        ∀ col : Fin k, a 0 = col ∨ a 1 = col ∨ a 2 = col ∨ b 3 = col := by
  constructor
  · rintro ⟨w, hwa, hwb, hcol⟩
    have e0 : w 0 = a 0 := hwa 0
    have e1 : w 1 = a 1 := hwa 1
    have e2 : w 2 = a 2 := hwa 2
    have e3 : w 3 = a 3 := hwa 3
    have f0 : w 1 = b 0 := hwb 0
    have f1 : w 2 = b 1 := hwb 1
    have f2 : w 3 = b 2 := hwb 2
    have f3 : w 4 = b 3 := hwb 3
    refine ⟨⟨f0.symm.trans e1, f1.symm.trans e2, f2.symm.trans e3⟩, fun col => ?_⟩
    obtain ⟨t, ht, htlt, he⟩ := hcol col
    simp only [rb_T4, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (e0.symm.trans he)
    · exact Or.inr (Or.inl (e1.symm.trans he))
    · exact Or.inr (Or.inr (Or.inl (e2.symm.trans he)))
    · exact Or.inr (Or.inr (Or.inr (f3.symm.trans he)))
  · rintro ⟨⟨h0, h1, h2⟩, hcol⟩
    refine ⟨![a 0, a 1, a 2, a 3, b 3], fun i => ?_, fun i => ?_, fun col => ?_⟩
    · fin_cases i <;> simp
    · fin_cases i <;> simp [h0, h1, h2]
    · rcases hcol col with he | he | he | he
      · exact ⟨0, by decide, by norm_num, by simpa using he⟩
      · exact ⟨1, by decide, by norm_num, by simpa using he⟩
      · exact ⟨2, by decide, by norm_num, by simpa using he⟩
      · exact ⟨4, by decide, by norm_num, by simpa using he⟩

/-- k=2：顶点 0101 有长度 2 与 5 的返回步行（原文 §4），周期为 1。 -/
theorem rb_one_mem_periods_two : 1 ∈ periods (Edge rb_T4 4 2) := by
  have hw2 : Walk (Edge rb_T4 4 2) 2 ![0, 1, 0, 1] ![0, 1, 0, 1] :=
    Walk.cons (b := ![1, 0, 1, 0]) (by rw [rb_edge_iff]; decide)
      (Walk.cons (by rw [rb_edge_iff]; decide) (Walk.nil _))
  have hw5 : Walk (Edge rb_T4 4 2) 5 ![0, 1, 0, 1] ![0, 1, 0, 1] :=
    Walk.cons (b := ![1, 0, 1, 0]) (by rw [rb_edge_iff]; decide)
      (Walk.cons (b := ![0, 1, 0, 0]) (by rw [rb_edge_iff]; decide)
        (Walk.cons (b := ![1, 0, 0, 1]) (by rw [rb_edge_iff]; decide)
          (Walk.cons (b := ![0, 0, 1, 0]) (by rw [rb_edge_iff]; decide)
            (Walk.cons (by rw [rb_edge_iff]; decide) (Walk.nil _)))))
  have hcyc : Cyclic (Edge rb_T4 4 2) ![0, 1, 0, 1] := ⟨2, by norm_num, hw2⟩
  have hper : periodAt (Edge rb_T4 4 2) ![0, 1, 0, 1] = 1 :=
    Nat.eq_one_of_dvd_coprimes (by decide)
      (periodAt_dvd_return hw2) (periodAt_dvd_return hw5)
  rw [periods, Finset.mem_image]
  exact ⟨![0, 1, 0, 1], Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcyc⟩, hper⟩

/-- 覆盖四色 ⟹ 四个位置颜色两两不同。 -/
theorem rb_pairwise_of_cover4 {a b c d : Fin 4}
    (h : ∀ col : Fin 4, a = col ∨ b = col ∨ c = col ∨ d = col) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have key : ∀ x y z : Fin 4, ∃ col : Fin 4, col ≠ x ∧ col ≠ y ∧ col ≠ z := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq
  · obtain ⟨col, h1, h2, h3⟩ := key a c d
    rcases h col with rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact h1 heq.symm
    · exact h2 rfl
    · exact h3 rfl
  · obtain ⟨col, h1, h2, h3⟩ := key a b d
    rcases h col with rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h1 heq.symm
    · exact h3 rfl
  · obtain ⟨col, h1, h2, h3⟩ := key a b c
    rcases h col with rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact h1 heq.symm
  · obtain ⟨col, h1, h2, h3⟩ := key b a d
    rcases h col with rfl | rfl | rfl | rfl
    · exact h2 rfl
    · exact h1 rfl
    · exact h1 heq.symm
    · exact h3 rfl
  · obtain ⟨col, h1, h2, h3⟩ := key b a c
    rcases h col with rfl | rfl | rfl | rfl
    · exact h2 rfl
    · exact h1 rfl
    · exact h3 rfl
    · exact h1 heq.symm
  · obtain ⟨col, h1, h2, h3⟩ := key c a b
    rcases h col with rfl | rfl | rfl | rfl
    · exact h2 rfl
    · exact h3 rfl
    · exact h1 rfl
    · exact h1 heq.symm

/-- 不存在 ℤ 上 4-多色染色：c 0,…,c 4 五个位置两两不同，与四色矛盾
（T−T ⊇ [−4,4] 的直接论证）。 -/
theorem rb_not_isPolychromatic_four (c : ℤ → Fin 4) :
    ¬ IsPolychromatic rb_T4 4 c := by
  intro hc
  have cover : ∀ n : ℤ, ∀ col : Fin 4,
      c n = col ∨ c (n + 1) = col ∨ c (n + 2) = col ∨ c (n + 4) = col := by
    intro n col
    obtain ⟨t, ht, he⟩ := hc n col
    simp only [rb_T4, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact Or.inl (by simpa using he)
    · exact Or.inr (Or.inl (by simpa using he))
    · exact Or.inr (Or.inr (Or.inl (by simpa using he)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using he)))
  have h0 := rb_pairwise_of_cover4 (cover 0)
  have h1 := rb_pairwise_of_cover4 (cover 1)
  have h2 := rb_pairwise_of_cover4 (cover 2)
  have hm := rb_pairwise_of_cover4 (cover (-1))
  norm_num at h0 h1 h2 hm
  have key : ∀ a b c' d e : Fin 4, a ≠ b → a ≠ c' → a ≠ d → a ≠ e →
      b ≠ c' → b ≠ d → b ≠ e → c' ≠ d → c' ≠ e → d ≠ e → False := by
    intro a b c' d e h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    have hinj : Function.Injective ![a, b, c', d, e] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  exact key (c 0) (c 1) (c 2) (c 3) (c 4)
    h0.1 h0.2.1 hm.2.2.2.2.1 h0.2.2.1
    h0.2.2.2.1 h1.2.1 h0.2.2.2.2.1
    h1.2.2.2.1 h0.2.2.2.2.2 h2.2.2.2.1

/-- 经典 3-多色染色存在：mod 3 染色，位置 0,1,2 已见全部三色。 -/
theorem rb_exists_isPolychromatic_three :
    ∃ c : ℤ → Fin 3, IsPolychromatic rb_T4 3 c := by
  refine ⟨fun n => ⟨(n % 3).toNat, by
    have h1 := Int.emod_nonneg n (by norm_num : (3 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 3)
    omega⟩, fun n col => ?_⟩
  set t := ((col.val : ℤ) - n) % 3 with ht
  have ht0 : 0 ≤ t := Int.emod_nonneg _ (by norm_num)
  have ht3 : t < 3 := Int.emod_lt_of_pos _ (by norm_num)
  have htmem : t ∈ rb_T4 := by
    have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases this with h | h | h <;> rw [h] <;> decide
  refine ⟨t, htmem, ?_⟩
  apply Fin.ext
  show ((n + t) % 3).toNat = col.val
  have hmod : (n + t) % 3 = (col.val : ℤ) := by
    have h1 : t ≡ (col.val : ℤ) - n [ZMOD 3] := Int.mod_modEq _ _
    have h2 : n + t ≡ (col.val : ℤ) [ZMOD 3] := by
      have := h1.add_left n
      rwa [show n + ((col.val : ℤ) - n) = (col.val : ℤ) by ring] at this
    have h2' : (n + t) % 3 = (col.val : ℤ) % 3 := h2
    rw [h2']
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast col.isLt)
  rw [hmod, Int.toNat_natCast]

/-- 步行的顶点序列：V 0 = a，V n = b，相邻为边。 -/
theorem rb_walk_vertices {V : Type*} {E : V → V → Prop} {n : ℕ} {a b : V}
    (hw : Walk E n a b) :
    ∃ Vseq : ℕ → V, Vseq 0 = a ∧ Vseq n = b ∧ ∀ i < n, E (Vseq i) (Vseq (i + 1)) := by
  induction hw with
  | nil a => exact ⟨fun _ => a, rfl, rfl, fun i hi => by omega⟩
  | @cons a b c n h _ ih =>
    obtain ⟨Vseq, h0, hn, hedge⟩ := ih
    refine ⟨fun i => if i = 0 then a else Vseq (i - 1), rfl, ?_, ?_⟩
    · simp [hn]
    · intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        simp [h0, h]
      · have hi1 : i - 1 < n := by omega
        have e1 : (if i = 0 then a else Vseq (i - 1)) = Vseq (i - 1) := if_neg hi0
        have e2 : (if i + 1 = 0 then a else Vseq (i + 1 - 1)) = Vseq i := by
          rw [if_neg (by omega), Nat.add_sub_cancel]
        show E (if i = 0 then a else Vseq (i - 1))
          (if i + 1 = 0 then a else Vseq (i + 1 - 1))
        rw [e1, e2]
        have := hedge (i - 1) hi1
        rwa [show i - 1 + 1 = i by omega] at this

/-- 圈上顶点给出双向无限路径：闭步行周期延拓。 -/
theorem rb_isPath_of_cyclic {k : ℕ} {v : Word 4 k}
    (hc : Cyclic (Edge rb_T4 4 k) v) :
    ∃ u : ℤ → Word 4 k, IsPath rb_T4 4 k u := by
  obtain ⟨ℓ, hℓ, hw⟩ := hc
  obtain ⟨Vseq, h0, hℓV, hedge⟩ := rb_walk_vertices hw
  refine ⟨fun n => Vseq (n % (ℓ : ℤ)).toNat, fun n => ?_⟩
  have hℓz : (0 : ℤ) < ℓ := by exact_mod_cast hℓ
  have hmod0 : 0 ≤ n % (ℓ : ℤ) := Int.emod_nonneg _ (by positivity)
  have hmodlt : n % (ℓ : ℤ) < ℓ := Int.emod_lt_of_pos _ hℓz
  set j := (n % (ℓ : ℤ)).toNat with hj
  have hjlt : j < ℓ := by omega
  have hjn : (j : ℤ) = n % (ℓ : ℤ) := Int.toNat_of_nonneg hmod0
  have hnext : ((n + 1) % (ℓ : ℤ)).toNat = if j + 1 < ℓ then j + 1 else 0 := by
    have h1 : (n + 1) % (ℓ : ℤ) = ((j + 1 : ℕ) : ℤ) % (ℓ : ℤ) := by
      have h2 : n + 1 ≡ ((j + 1 : ℕ) : ℤ) [ZMOD (ℓ : ℤ)] := by
        have h3 : n ≡ (j : ℤ) [ZMOD (ℓ : ℤ)] := by
          rw [hjn]
          exact (Int.mod_modEq n (ℓ : ℤ)).symm
        have := h3.add_right 1
        rwa [show ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 by push_cast; ring]
      exact h2
    rw [h1]
    by_cases hj1 : j + 1 < ℓ
    · rw [if_pos hj1, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj1),
        Int.toNat_natCast]
    · have hj1' : j + 1 = ℓ := by omega
      rw [if_neg hj1, show ((j + 1 : ℕ) : ℤ) = (ℓ : ℤ) by exact_mod_cast hj1',
        Int.emod_self]
      rfl
  show Edge rb_T4 4 k (Vseq j) (Vseq ((n + 1) % (ℓ : ℤ)).toNat)
  rw [hnext]
  by_cases hj1 : j + 1 < ℓ
  · rw [if_pos hj1]
    exact hedge j hjlt
  · have hj1' : j + 1 = ℓ := by omega
    rw [if_neg hj1, h0, ← hℓV, ← hj1']
    exact hedge j hjlt

/-- k=4：D 无圈，周期集为空（闭步行给出 4-多色染色，与经典矛盾）。 -/
theorem rb_periods_four : periods (Edge rb_T4 4 4) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [periods, Finset.mem_image] at hp
  obtain ⟨v, hv, -⟩ := hp
  rw [Finset.mem_filter] at hv
  obtain ⟨u, hu⟩ := rb_isPath_of_cyclic hv.2
  exact rb_not_isPolychromatic_four _
    (isPolychromatic_firstLetter rb_shapeHyp hu)

/-- k > 4 时边不存在：四个 T 位置见 k 色需 k ≤ 4。 -/
theorem rb_no_edge_of_gt {k : ℕ} (hk : 4 < k) (a b : Word 4 k) :
    ¬ Edge rb_T4 4 k a b := by
  intro h
  have hcover := (rb_edge_iff.mp h).2
  have hsurj : Function.Surjective ![a 0, a 1, a 2, b 3] := by
    intro col
    rcases hcover col with he | he | he | he
    · exact ⟨0, by simpa using he⟩
    · exact ⟨1, by simpa using he⟩
    · exact ⟨2, by simpa using he⟩
    · exact ⟨3, by simpa using he⟩
  have hle := Fintype.card_le_of_surjective _ hsurj
  simp at hle
  omega

/-- k > 4 时周期集为空。 -/
theorem rb_periods_eq_empty_of_gt {k : ℕ} (hk : 4 < k) :
    periods (Edge rb_T4 4 k) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [periods, Finset.mem_image] at hp
  obtain ⟨v, hv, -⟩ := hp
  rw [Finset.mem_filter] at hv
  obtain ⟨ℓ, hℓ, hw⟩ := hv.2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hℓ)
  cases hw with
  | cons h _ => exact rb_no_edge_of_gt hk _ _ h

/-! ### k=3 有限核查：顶点编码为 0..80 的三进制数 -/

/-- 顶点编码：四位三进制数。 -/
def rb_code (v : Word 4 3) : ℕ :=
  (((v 0).val * 3 + (v 1).val) * 3 + (v 2).val) * 3 + (v 3).val

/-- 编码的逆：取三进制各位。 -/
def rb_wordOfCode (a : ℕ) : Word 4 3 :=
  ![⟨a / 27 % 3, Nat.mod_lt _ (by norm_num)⟩,
    ⟨a / 9 % 3, Nat.mod_lt _ (by norm_num)⟩,
    ⟨a / 3 % 3, Nat.mod_lt _ (by norm_num)⟩,
    ⟨a % 3, Nat.mod_lt _ (by norm_num)⟩]

theorem rb_code_lt (v : Word 4 3) : rb_code v < 81 := by
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  unfold rb_code
  omega

theorem rb_code_wordOfCode {a : ℕ} (ha : a < 81) :
    rb_code (rb_wordOfCode a) = a := by
  simp only [rb_code, rb_wordOfCode, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
  omega

theorem rb_wordOfCode_code (v : Word 4 3) : rb_wordOfCode (rb_code v) = v := by
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  have e0 : (v ⟨0, by norm_num⟩).val = (v 0).val := rfl
  have e1 : (v ⟨1, by norm_num⟩).val = (v 1).val := rfl
  have e2 : (v ⟨2, by norm_num⟩).val = (v 2).val := rfl
  have e3 : (v ⟨3, by norm_num⟩).val = (v 3).val := rfl
  funext i
  fin_cases i <;> apply Fin.ext <;>
    simp only [rb_wordOfCode, rb_code, Matrix.cons_val_zero',
      Matrix.cons_val_succ', Matrix.head_cons, Matrix.tail_cons] <;> omega

/-- 颜色条件（Bool 版）：a 的前三位与新字母 x 见全部三色。 -/
def rb_colCond (a x : ℕ) : Bool :=
  [0, 1, 2].all fun col =>
    col == a / 27 % 3 || col == a / 9 % 3 || col == a / 3 % 3 || col == x

/-- 邻接（Bool 版）：b 的前三位是 a 的后三位，且颜色条件成立。 -/
def rb_adjBool (a b : ℕ) : Bool :=
  (b / 3 == a % 27) && rb_colCond a (b % 3)

theorem rb_adjBool_code_of_edge {a b : Word 4 3}
    (h : Edge rb_T4 4 3 a b) : rb_adjBool (rb_code a) (rb_code b) = true := by
  obtain ⟨⟨h0, h1, h2⟩, hcover⟩ := rb_edge_iff.mp h
  have e0 : (b 0).val = (a 1).val := congrArg Fin.val h0
  have e1 : (b 1).val = (a 2).val := congrArg Fin.val h1
  have e2 : (b 2).val = (a 3).val := congrArg Fin.val h2
  have ha0 := (a 0).isLt
  have ha1 := (a 1).isLt
  have ha2 := (a 2).isLt
  have ha3 := (a 3).isLt
  have hb3 := (b 3).isLt
  unfold rb_adjBool rb_colCond rb_code
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_eq_true]
  constructor
  · omega
  · intro col hcol
    have hcol3 : col < 3 := by omega
    rcases hcover ⟨col, hcol3⟩ with he | he | he | he
    · refine Or.inl (Or.inl (Or.inl ?_))
      have hval : (a 0).val = col := congrArg Fin.val he
      omega
    · refine Or.inl (Or.inl (Or.inr ?_))
      have hval : (a 1).val = col := congrArg Fin.val he
      omega
    · refine Or.inl (Or.inr ?_)
      have hval : (a 2).val = col := congrArg Fin.val he
      omega
    · refine Or.inr ?_
      have hval : (b 3).val = col := congrArg Fin.val he
      omega

theorem rb_edge_of_adjBool {a b : Word 4 3}
    (h : rb_adjBool (rb_code a) (rb_code b) = true) :
    Edge rb_T4 4 3 a b := by
  have ha0 := (a 0).isLt
  have ha1 := (a 1).isLt
  have ha2 := (a 2).isLt
  have ha3 := (a 3).isLt
  have hb0 := (b 0).isLt
  have hb1 := (b 1).isLt
  have hb2 := (b 2).isLt
  have hb3 := (b 3).isLt
  unfold rb_adjBool rb_colCond rb_code at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_cons,
    List.not_mem_nil, or_false, Bool.or_eq_true] at h
  obtain ⟨hover, hcol⟩ := h
  refine rb_edge_iff.mpr ⟨⟨?_, ?_, ?_⟩, fun col => ?_⟩
  · apply Fin.ext; omega
  · apply Fin.ext; omega
  · apply Fin.ext; omega
  · have hcolmem : col.val = 0 ∨ col.val = 1 ∨ col.val = 2 := by
      have := col.isLt
      omega
    have hdis := hcol col.val hcolmem
    cases hdis with
    | inl h =>
      cases h with
      | inl h =>
        cases h with
        | inl he => left; apply Fin.ext; omega
        | inr he => right; left; apply Fin.ext; omega
      | inr he => right; right; left; apply Fin.ext; omega
    | inr he => right; right; right; apply Fin.ext; omega

/-- a 的后继编码集合（位掩码）。 -/
def rb_adjMask (a : ℕ) : ℕ :=
  (if rb_adjBool a ((a % 27) * 3) then 1 <<< ((a % 27) * 3) else 0) |||
  (if rb_adjBool a ((a % 27) * 3 + 1) then 1 <<< ((a % 27) * 3 + 1) else 0) |||
  (if rb_adjBool a ((a % 27) * 3 + 2) then 1 <<< ((a % 27) * 3 + 2) else 0)

theorem rb_testBit_adjMask {a b : ℕ} (hb : b < 81)
    (h : rb_adjBool a b = true) : (rb_adjMask a).testBit b = true := by
  have hover : b / 3 = a % 27 := by
    unfold rb_adjBool at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.1
  have hbmod : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hbeq : b = (a % 27) * 3 + b % 3 := by omega
  unfold rb_adjMask
  rcases hbmod with hm | hm | hm <;> rw [hm] at hbeq
  · have h1 : rb_adjBool a ((a % 27) * 3) = true := by
      have : (a % 27) * 3 = b := by omega
      rw [this]; exact h
    rw [if_pos h1]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    refine Or.inl (Or.inl ?_)
    have : (a % 27) * 3 = b := by omega
    rw [this]
    simp
  · have h1 : rb_adjBool a ((a % 27) * 3 + 1) = true := by
      have : (a % 27) * 3 + 1 = b := by omega
      rw [this]; exact h
    rw [if_pos h1]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    refine Or.inl (Or.inr ?_)
    have : (a % 27) * 3 + 1 = b := by omega
    rw [this]
    simp
  · have h1 : rb_adjBool a ((a % 27) * 3 + 2) = true := by
      have : (a % 27) * 3 + 2 = b := by omega
      rw [this]; exact h
    rw [if_pos h1]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    refine Or.inr ?_
    have : (a % 27) * 3 + 2 = b := by omega
    rw [this]
    simp

/-- 位掩码一步扩张：加入已标记顶点的全部后继。 -/
def rb_expand (m : ℕ) : ℕ :=
  (List.range 81).foldl
    (fun acc c => if m.testBit c then acc ||| rb_adjMask c else acc) m

/-- 位掩码包含关系。 -/
def rb_subset (m₁ m₂ : ℕ) : Prop :=
  ∀ i, m₁.testBit i = true → m₂.testBit i = true

theorem rb_subset_refl (m : ℕ) : rb_subset m m := fun _ h => h

theorem rb_subset_trans {m₁ m₂ m₃ : ℕ} (h₁ : rb_subset m₁ m₂)
    (h₂ : rb_subset m₂ m₃) : rb_subset m₁ m₃ :=
  fun i hi => h₂ i (h₁ i hi)

/-- foldl 扩张保持已有位。 -/
theorem rb_testBit_foldl_expand {m : ℕ} :
    ∀ (l : List ℕ) {acc i : ℕ}, acc.testBit i = true →
      (l.foldl (fun acc c => if m.testBit c then acc ||| rb_adjMask c else acc)
        acc).testBit i = true := by
  intro l
  induction l with
  | nil => intro acc i hacc; exact hacc
  | cons c l ih =>
    intro acc i hacc
    simp only [List.foldl_cons]
    apply ih
    by_cases hc : m.testBit c = true
    · rw [if_pos hc]
      simp [Nat.testBit_or, hacc]
    · rw [if_neg hc]
      exact hacc

theorem rb_subset_expand (m : ℕ) : rb_subset m (rb_expand m) :=
  fun i hi => rb_testBit_foldl_expand (List.range 81) hi

/-- foldl 扩张加入已标记顶点的后继位。 -/
theorem rb_testBit_foldl_expand_adj {m a b : ℕ} (hm : m.testBit a = true)
    (hadj : (rb_adjMask a).testBit b = true) :
    ∀ (l : List ℕ) (acc : ℕ), a ∈ l →
      (l.foldl (fun acc c => if m.testBit c then acc ||| rb_adjMask c else acc)
        acc).testBit b = true := by
  intro l
  induction l with
  | nil => intro acc ha; simp at ha
  | cons c l ih =>
    intro acc ha
    simp only [List.foldl_cons, List.mem_cons] at ha ⊢
    rcases ha with rfl | ha
    · apply rb_testBit_foldl_expand
      rw [if_pos hm]
      simp [Nat.testBit_or, hadj]
    · exact ih _ ha

theorem rb_testBit_expand_adjMask {m a b : ℕ} (ha : a < 81)
    (hm : m.testBit a = true) (hadj : (rb_adjMask a).testBit b = true) :
    (rb_expand m).testBit b = true :=
  rb_testBit_foldl_expand_adj hm hadj (List.range 81) m (List.mem_range.mpr ha)

theorem rb_testBit_expand_of_adj {m a b : ℕ} (ha : a < 81) (hb : b < 81)
    (hm : m.testBit a = true) (h : rb_adjBool a b = true) :
    (rb_expand m).testBit b = true :=
  rb_testBit_expand_adjMask ha hm (rb_testBit_adjMask hb h)

/-- 扩张单调：位在 foldl 结果中则或在初值中、或来自某已标记顶点后继。 -/
theorem rb_expand_mono {m₁ m₂ : ℕ} (h : rb_subset m₁ m₂) :
    rb_subset (rb_expand m₁) (rb_expand m₂) := by
  have key : ∀ (l : List ℕ) (acc : ℕ) (i : ℕ),
      (l.foldl (fun acc c => if m₁.testBit c then acc ||| rb_adjMask c else acc)
        acc).testBit i = true →
      acc.testBit i = true ∨
        ∃ c ∈ l, m₁.testBit c = true ∧ (rb_adjMask c).testBit i = true := by
    intro l
    induction l with
    | nil => intro acc i hi; exact Or.inl hi
    | cons c l ih =>
      intro acc i hi
      simp only [List.foldl_cons] at hi
      rcases ih _ i hi with hacc | ⟨d, hd, hd1, hd2⟩
      · by_cases hc : m₁.testBit c = true
        · rw [if_pos hc] at hacc
          simp only [Nat.testBit_or, Bool.or_eq_true] at hacc
          rcases hacc with hacc | hacc
          · exact Or.inl hacc
          · exact Or.inr ⟨c, by simp, hc, hacc⟩
        · rw [if_neg hc] at hacc
          exact Or.inl hacc
      · exact Or.inr ⟨d, by simp [hd], hd1, hd2⟩
  intro i hi
  rcases key (List.range 81) m₁ i hi with hi1 | ⟨c, hc, hc1, hc2⟩
  · exact rb_subset_expand m₂ i (h i hi1)
  · exact rb_testBit_expand_adjMask (List.mem_range.mp hc) (h c hc1) hc2

theorem rb_expand_iterate_mono {n : ℕ} {m₁ m₂ : ℕ} (h : rb_subset m₁ m₂) :
    rb_subset (rb_expand^[n] m₁) (rb_expand^[n] m₂) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact rb_expand_mono ih

theorem rb_subset_expand_iterate_le {a : ℕ} {m n : ℕ} (h : m ≤ n) :
    rb_subset (rb_expand^[m] a) (rb_expand^[n] a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simpa using rb_subset_refl _
  | succ d ih =>
    have hstep : rb_subset (rb_expand^[m + d] a) (rb_expand^[m + d + 1] a) := by
      rw [Function.iterate_succ_apply']
      exact rb_subset_expand _
    have heq : m + (d + 1) = m + d + 1 := by omega
    rw [heq]
    exact rb_subset_trans ih hstep

/-- 可达闭包：迭代扩张至不动点或燃料耗尽。 -/
def rb_closure : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if rb_expand m = m then m else rb_closure fuel (rb_expand m)

theorem rb_closure_spec : ∀ (fuel : ℕ) (m : ℕ),
    ∃ j ≤ fuel, rb_closure fuel m = rb_expand^[j] m ∧
      (rb_expand (rb_closure fuel m) = rb_closure fuel m ∨ j = fuel) := by
  intro fuel
  induction fuel with
  | zero => intro m; exact ⟨0, le_refl 0, rfl, Or.inr rfl⟩
  | succ fuel ih =>
    intro m
    by_cases hfix : rb_expand m = m
    · refine ⟨0, Nat.zero_le _, ?_, Or.inl ?_⟩
      · show (if rb_expand m = m then m else rb_closure fuel (rb_expand m)) = m
        rw [if_pos hfix]
      · show rb_expand (if rb_expand m = m then m
            else rb_closure fuel (rb_expand m)) =
          (if rb_expand m = m then m else rb_closure fuel (rb_expand m))
        rw [if_pos hfix]
        exact hfix
    · obtain ⟨j, hj, heq, hcase⟩ := ih (rb_expand m)
      refine ⟨j + 1, by omega, ?_, ?_⟩
      · show (if rb_expand m = m then m else rb_closure fuel (rb_expand m)) =
            rb_expand^[j + 1] m
        rw [if_neg hfix, heq, Function.iterate_succ_apply]
      · rcases hcase with hfix' | rfl
        · left
          show rb_expand (if rb_expand m = m then m
              else rb_closure fuel (rb_expand m)) =
            (if rb_expand m = m then m else rb_closure fuel (rb_expand m))
          rw [if_neg hfix]
          exact hfix'
        · exact Or.inr rfl

theorem rb_expand_iterate_eq_of_fixed {m j ℓ : ℕ}
    (hfix : rb_expand (rb_expand^[j] m) = rb_expand^[j] m) (h : j ≤ ℓ) :
    rb_expand^[ℓ] m = rb_expand^[j] m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [Nat.add_comm j d, Function.iterate_add_apply]
  induction d with
  | zero => simp
  | succ d ihd =>
    rw [Function.iterate_succ_apply', ihd]
    exact hfix

theorem rb_testBit_closure_of_iterate {fuel m i ℓ : ℕ} (hℓ : ℓ ≤ fuel)
    (h : (rb_expand^[ℓ] m).testBit i = true) :
    (rb_closure fuel m).testBit i = true := by
  obtain ⟨j, hj, heq, hcase⟩ := rb_closure_spec fuel m
  rw [heq]
  rcases hcase with hfix | rfl
  · rcases le_total ℓ j with hle | hle
    · exact rb_subset_expand_iterate_le hle i h
    · have hfix' : rb_expand (rb_expand^[j] m) = rb_expand^[j] m := by
        rwa [heq] at hfix
      rwa [rb_expand_iterate_eq_of_fixed hfix' hle] at h
  · exact rb_subset_expand_iterate_le hℓ i h

/-- 步行给出扩张迭代中的位。 -/
theorem rb_testBit_expand_iterate_of_walk {n : ℕ} {v w : Word 4 3}
    (hw : Walk (Edge rb_T4 4 3) n v w) :
    ∀ {m : ℕ}, m.testBit (rb_code v) = true →
      (rb_expand^[n] m).testBit (rb_code w) = true := by
  induction hw with
  | nil a => intro m hm; simpa using hm
  | @cons a b c n h _ ih =>
    intro m hm
    rw [Function.iterate_succ_apply]
    exact ih (rb_testBit_expand_of_adj (rb_code_lt a) (rb_code_lt b) hm
      (rb_adjBool_code_of_edge h))

set_option maxRecDepth 10000 in
/-- 有限核查：81 步内可达闭包已达不动点。 -/
theorem rb_closure_fixed :
    ∀ a < 81, rb_expand (rb_closure 81 (1 <<< a)) = rb_closure 81 (1 <<< a) := by
  decide

/-- 可达性给出闭包中的位（任意长度步行，不动点吸收）。 -/
theorem rb_testBit_closure_of_reach {v w : Word 4 3}
    (h : Reach (Edge rb_T4 4 3) w v) :
    (rb_closure 81 (1 <<< rb_code w)).testBit (rb_code v) = true := by
  obtain ⟨m, hw⟩ := h
  have hbit : (rb_expand^[m] (1 <<< rb_code w)).testBit (rb_code v) = true :=
    rb_testBit_expand_iterate_of_walk hw (by simp)
  obtain ⟨j, -, heq, -⟩ := rb_closure_spec 81 (1 <<< rb_code w)
  have hfix := rb_closure_fixed _ (rb_code_lt w)
  rw [heq] at hfix ⊢
  rcases le_total m j with hle | hle
  · exact rb_subset_expand_iterate_le hle _ hbit
  · rwa [rb_expand_iterate_eq_of_fixed hfix hle] at hbit

/-- 原文 §4 表格的 36 个圈上顶点编码（5 个 6-圈、2 个 3-圈，按圈序）。 -/
def rb_codes36 : List ℕ :=
  [4, 14, 44, 51, 72, 55, 5, 17, 52, 75, 63, 28, 7, 22, 68, 42, 45, 56,
   8, 25, 76, 66, 36, 29, 12, 38, 35, 24, 73, 58, 15, 46, 59, 21, 65, 34]

set_option maxRecDepth 10000 in
/-- 有限核查：正长度自达顶点恰在表中（后继闭包 decide，无 native_decide）。 -/
theorem rb_codes36_complete :
    ∀ a < 81, (rb_closure 81 (rb_adjMask a)).testBit a = true →
      a ∈ rb_codes36 := by
  decide

theorem rb_code_mem_of_cyclic {v : Word 4 3}
    (hc : Cyclic (Edge rb_T4 4 3) v) : rb_code v ∈ rb_codes36 := by
  obtain ⟨ℓ, hℓpos, hℓcard, hw⟩ := exists_return_le_card hc
  have hcard : Fintype.card (Word 4 3) = 81 := by
    rw [Fintype.card_fun]
    simp
  rw [hcard] at hℓcard
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hℓpos)
  cases hw with
  | @cons _ u _ _ h hw' =>
    have hbit : (rb_expand^[m] (rb_adjMask (rb_code v))).testBit
        (rb_code v) = true :=
      rb_testBit_expand_iterate_of_walk hw'
        (rb_testBit_adjMask (rb_code_lt u) (rb_adjBool_code_of_edge h))
    exact rb_codes36_complete _ (rb_code_lt v)
      (rb_testBit_closure_of_iterate (by omega) hbit)

/-- 缺失颜色：x,y,z 中未出现的颜色（两色情形下唯一）。 -/
def rb_missing (x y z : Fin 3) : Fin 3 :=
  if x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 then 0
  else if x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1 then 1
  else 2

/-- 表中顶点的后继：左移一位，新字母在三色齐全时取中间字母、
否则取缺失颜色。 -/
def rb_next (v : Word 4 3) : Word 4 3 :=
  ![v 1, v 2, v 3,
    if v 0 ≠ v 1 ∧ v 1 ≠ v 2 ∧ v 0 ≠ v 2 then v 1
    else rb_missing (v 0) (v 1) (v 2)]

/-- 有限核查：后继仍在表中、是真边、6 步返回且 1,2 步不返回、
同 SCC 内边后继唯一。 -/
theorem rb_next_code_mem :
    ∀ a ∈ rb_codes36, rb_code (rb_next (rb_wordOfCode a)) ∈ rb_codes36 := by
  decide

theorem rb_next_adj :
    ∀ a ∈ rb_codes36,
      rb_adjBool a (rb_code (rb_next (rb_wordOfCode a))) = true := by
  decide

theorem rb_next_iterate :
    ∀ a ∈ rb_codes36,
      rb_next^[6] (rb_wordOfCode a) = rb_wordOfCode a ∧
      rb_next^[1] (rb_wordOfCode a) ≠ rb_wordOfCode a ∧
      rb_next^[2] (rb_wordOfCode a) ≠ rb_wordOfCode a := by
  decide

set_option maxRecDepth 10000 in
theorem rb_next_unique :
    ∀ a ∈ rb_codes36, ∀ b ∈ rb_codes36, rb_adjBool a b = true →
      (rb_closure 81 (1 <<< b)).testBit a = true →
      rb_wordOfCode b = rb_next (rb_wordOfCode a) := by
  decide

theorem rb_next_mem {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    rb_code (rb_next v) ∈ rb_codes36 := by
  have h := rb_next_code_mem _ hv
  rwa [rb_wordOfCode_code] at h

theorem rb_edge_next {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    Edge rb_T4 4 3 v (rb_next v) := by
  apply rb_edge_of_adjBool
  have h := rb_next_adj _ hv
  rwa [rb_wordOfCode_code] at h

theorem rb_next_iterate6 {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    rb_next^[6] v = v := by
  have h := (rb_next_iterate _ hv).1
  rwa [rb_wordOfCode_code] at h

theorem rb_next_iterate1_ne {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    rb_next^[1] v ≠ v := by
  have h := (rb_next_iterate _ hv).2.1
  rwa [rb_wordOfCode_code] at h

theorem rb_next_iterate2_ne {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    rb_next^[2] v ≠ v := by
  have h := (rb_next_iterate _ hv).2.2
  rwa [rb_wordOfCode_code] at h

theorem rb_next_eq_of_edge {v w : Word 4 3} (hv : rb_code v ∈ rb_codes36)
    (hw : rb_code w ∈ rb_codes36) (h : Edge rb_T4 4 3 v w)
    (hreach : Reach (Edge rb_T4 4 3) w v) :
    w = rb_next v := by
  have h' := rb_next_unique _ hv _ hw (rb_adjBool_code_of_edge h)
    (rb_testBit_closure_of_reach hreach)
  rwa [rb_wordOfCode_code, rb_wordOfCode_code] at h'

/-- 沿后继的步行。 -/
theorem rb_walk_next_iterate {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    ∀ n : ℕ, Walk (Edge rb_T4 4 3) n v (rb_next^[n] v) := by
  intro n
  induction n generalizing v with
  | zero => simpa using Walk.nil v
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact Walk.cons (rb_edge_next hv) (ih (rb_next_mem hv))

theorem rb_walk_six {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    Walk (Edge rb_T4 4 3) 6 v v := by
  have h := rb_walk_next_iterate hv 6
  rwa [rb_next_iterate6 hv] at h

theorem rb_cyclic_of_mem {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    Cyclic (Edge rb_T4 4 3) v :=
  ⟨6, by norm_num, rb_walk_six hv⟩

/-- 强制步行：表中顶点出发、终点能返回起点的步行必沿后继走
（中间顶点都在圈上、故在表中，后继唯一）。 -/
theorem rb_iterate_eq_of_walk {n : ℕ} {v w : Word 4 3}
    (hw : Walk (Edge rb_T4 4 3) n v w) :
    rb_code v ∈ rb_codes36 → Reach (Edge rb_T4 4 3) w v →
      rb_next^[n] v = w := by
  induction hw with
  | nil a => intro _ _; simp
  | @cons a b c n h hw ih =>
    intro hv hreach
    obtain ⟨m, hm⟩ := hreach
    have hcycb : Cyclic (Edge rb_T4 4 3) b :=
      ⟨n + m + 1, by omega, (hw.append hm).append (Walk.single h)⟩
    have hb : rb_code b ∈ rb_codes36 := rb_code_mem_of_cyclic hcycb
    have hba : b = rb_next a := rb_next_eq_of_edge hv hb h ⟨n + m, hw.append hm⟩
    have hreach' : Reach (Edge rb_T4 4 3) c b :=
      ⟨m + 1, hm.append (Walk.single h)⟩
    rw [Function.iterate_succ_apply, ← hba]
    exact ih hb hreach'

theorem rb_next_iterate_mul_six {v : Word 4 3} (hv : rb_code v ∈ rb_codes36) :
    ∀ q : ℕ, rb_next^[6 * q] v = v := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : 6 * (q + 1) = 6 + 6 * q := by ring
    rw [heq, Function.iterate_add_apply, ih, rb_next_iterate6 hv]

/-- 返回步行长度模 6 的余数步仍返回。 -/
theorem rb_iterate_mod_eq {v : Word 4 3} (hv : rb_code v ∈ rb_codes36)
    {n : ℕ} (h : rb_next^[n] v = v) : rb_next^[n % 6] v = v := by
  have hn : n = n % 6 + 6 * (n / 6) := by omega
  rw [hn, Function.iterate_add_apply, rb_next_iterate_mul_six hv] at h
  exact h

/-- 表中顶点一切返回长度被 3 整除。 -/
theorem rb_three_dvd_return {v : Word 4 3} (hv : rb_code v ∈ rb_codes36)
    {n : ℕ} (hw : Walk (Edge rb_T4 4 3) n v v) : 3 ∣ n := by
  have hiter : rb_next^[n] v = v :=
    rb_iterate_eq_of_walk hw hv ⟨0, Walk.nil v⟩
  have hmod := rb_iterate_mod_eq hv hiter
  have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 6
  · omega
  ·
    exact absurd hmod (rb_next_iterate1_ne hv)
  ·
    exact absurd hmod (rb_next_iterate2_ne hv)
  · omega
  ·
    have h2 := congrArg rb_next^[2] hmod
    rw [← Function.iterate_add_apply] at h2
    have h2' : rb_next^[6] v = rb_next^[2] v := h2
    rw [rb_next_iterate6 hv] at h2'
    exact absurd h2'.symm (rb_next_iterate2_ne hv)
  ·
    have h1 := congrArg rb_next^[1] hmod
    rw [← Function.iterate_add_apply] at h1
    have h1' : rb_next^[6] v = rb_next^[1] v := h1
    rw [rb_next_iterate6 hv] at h1'
    exact absurd h1'.symm (rb_next_iterate1_ne hv)

/-- 圈上顶点周期 ∈ {3, 6}：3 整除周期且周期整除 6。 -/
theorem rb_periodAt_mem_three_six {v : Word 4 3}
    (hc : Cyclic (Edge rb_T4 4 3) v) :
    periodAt (Edge rb_T4 4 3) v = 3 ∨ periodAt (Edge rb_T4 4 3) v = 6 := by
  have hv := rb_code_mem_of_cyclic hc
  have h3 : 3 ∣ periodAt (Edge rb_T4 4 3) v :=
    dvd_periodAt hc (fun n hw => rb_three_dvd_return hv hw)
  have h6 : periodAt (Edge rb_T4 4 3) v ∣ 6 :=
    periodAt_dvd_return (rb_walk_six hv)
  have hpos := periodAt_pos (E := Edge rb_T4 4 3) v
  have hle : periodAt (Edge rb_T4 4 3) v ≤ 6 := Nat.le_of_dvd (by norm_num) h6
  obtain ⟨a, ha⟩ := h3
  omega

/-- 周期 3 的例子：0120。 -/
theorem rb_periodAt_three_example :
    periodAt (Edge rb_T4 4 3) ![0, 1, 2, 0] = 3 := by
  have hv : rb_code ![0, 1, 2, 0] ∈ rb_codes36 := by decide
  apply Nat.dvd_antisymm
  · have hwalk : Walk (Edge rb_T4 4 3) 3 ![0, 1, 2, 0] ![0, 1, 2, 0] := by
      have h := rb_walk_next_iterate hv 3
      rwa [show rb_next^[3] ![0, 1, 2, 0] = ![0, 1, 2, 0] by decide] at h
    exact periodAt_dvd_return hwalk
  · exact dvd_periodAt (rb_cyclic_of_mem hv)
      (fun n hw => rb_three_dvd_return hv hw)

/-- 周期 6 的例子：0011（1..5 步均不返回，故一切返回长度被 6 整除）。 -/
theorem rb_periodAt_six_example :
    periodAt (Edge rb_T4 4 3) ![0, 0, 1, 1] = 6 := by
  have hv : rb_code ![0, 0, 1, 1] ∈ rb_codes36 := by decide
  apply Nat.dvd_antisymm
  · exact periodAt_dvd_return (rb_walk_six hv)
  · apply dvd_periodAt (rb_cyclic_of_mem hv)
    intro n hw
    have hiter : rb_next^[n] ![0, 0, 1, 1] = ![0, 0, 1, 1] :=
      rb_iterate_eq_of_walk hw hv ⟨0, Walk.nil _⟩
    have hmod := rb_iterate_mod_eq hv hiter
    have hr : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases h : n % 6
    · omega
    · exact absurd hmod (by decide)
    · exact absurd hmod (by decide)
    · exact absurd hmod (by decide)
    · exact absurd hmod (by decide)
    · exact absurd hmod (by decide)

/-- k=3：P(T,3) = {3,6}。 -/
theorem rb_periods_three : periods (Edge rb_T4 4 3) = {3, 6} := by
  ext p
  simp only [periods, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hc, rfl⟩
    exact rb_periodAt_mem_three_six hc
  · rintro (rfl | rfl)
    · exact ⟨![0, 1, 2, 0],
        rb_cyclic_of_mem (by decide), rb_periodAt_three_example⟩
    · exact ⟨![0, 0, 1, 1],
        rb_cyclic_of_mem (by decide), rb_periodAt_six_example⟩

/-- b(T) = 2：k=2 时 1 ∈ P，k=3 时 P={3,6}，k=4 时 P=∅，
findGreatest 在 ≤ |T| = 4 内取最大者得 2。 -/
theorem rb_bThreshold : bThreshold rb_T4 4 = 2 := by
  unfold bThreshold
  rw [rb_T4_card]
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have hle : Nat.findGreatest (fun k => 1 ∈ periods (Edge rb_T4 4 k)) 4 ≤ 4 :=
      Nat.findGreatest_le 4
    have hspec := Nat.findGreatest_spec (P := fun k => 1 ∈ periods (Edge rb_T4 4 k))
      (by norm_num : 2 ≤ 4) rb_one_mem_periods_two
    set g := Nat.findGreatest (fun k => 1 ∈ periods (Edge rb_T4 4 k)) 4 with hg
    interval_cases g
    · change 1 ∈ periods (Edge rb_T4 4 3) at hspec
      rw [rb_periods_three] at hspec
      norm_num at hspec
    · change 1 ∈ periods (Edge rb_T4 4 4) at hspec
      rw [rb_periods_four] at hspec
      simp at hspec
  · exact Nat.le_findGreatest (by norm_num : 2 ≤ 4) rb_one_mem_periods_two

end Rb
