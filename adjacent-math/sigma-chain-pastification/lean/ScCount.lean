import ScMain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-!
# §2 DAG 子公式计数：|φ|_d = O(|C|)

把 φ 的全部不同子公式装进显式有限集 U 并数 |U|：
赋值前缀测试 O(|Σ|)（前缀树共享）、每分量 P/I/B/Ψ 节点
O(|Σ_i| + k_i·|Σ_i| + k_i)，求和即 O(|C|)，常数取 32。
-/

namespace Sc

open Formula Finset

/-- 大析取的子公式：后缀析取 ∪ 各成员子公式。 -/
theorem sub_bigOr (l : List (Formula ℕ)) :
    subformulas (bigOr l) ⊆
      (l.tails.map bigOr).toFinset ∪ l.toFinset.biUnion subformulas := by
  induction l with
  | nil =>
      intro x hx
      simp only [bigOr, subformulas, Finset.mem_singleton] at hx
      simp [hx, bigOr]
  | cons φ l ih =>
      intro x hx
      simp only [bigOr, subformulas, Finset.mem_insert, Finset.mem_union] at hx
      simp only [List.tails_cons, List.map_cons, List.toFinset_cons,
        Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_insert,
        Finset.mem_biUnion]
      rcases hx with rfl | hx | hx
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨φ, Or.inl rfl, hx⟩
      · rcases Finset.mem_union.mp (ih hx) with h | h
        · simp only [List.mem_toFinset, List.mem_map] at h
          obtain ⟨s, hs, rfl⟩ := h
          exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
        · simp only [Finset.mem_biUnion, List.mem_toFinset] at h
          obtain ⟨ψ, hψ, hxψ⟩ := h
          exact Or.inr ⟨ψ, Or.inr hψ, hxψ⟩

/-- 大合取的子公式：后缀合取 ∪ 各成员子公式。 -/
theorem sub_bigAnd (l : List (Formula ℕ)) :
    subformulas (bigAnd l) ⊆
      (l.tails.map bigAnd).toFinset ∪ l.toFinset.biUnion subformulas := by
  induction l with
  | nil =>
      intro x hx
      simp only [bigAnd, subformulas, Finset.mem_singleton] at hx
      simp [hx, bigAnd]
  | cons φ l ih =>
      intro x hx
      simp only [bigAnd, subformulas, Finset.mem_insert, Finset.mem_union] at hx
      simp only [List.tails_cons, List.map_cons, List.toFinset_cons,
        Finset.mem_union, List.mem_toFinset, List.mem_map, Finset.mem_insert,
        Finset.mem_biUnion]
      rcases hx with rfl | hx | hx
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨φ, Or.inl rfl, hx⟩
      · rcases Finset.mem_union.mp (ih hx) with h | h
        · simp only [List.mem_toFinset, List.mem_map] at h
          obtain ⟨s, hs, rfl⟩ := h
          exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
        · simp only [Finset.mem_biUnion, List.mem_toFinset] at h
          obtain ⟨ψ, hψ, hxψ⟩ := h
          exact Or.inr ⟨ψ, Or.inr hψ, hxψ⟩

namespace Chain

variable (C : Chain)

/-- 赋值测试的全部子公式全集（前缀树 + 文字 + 常量）。 -/
def UT : Finset (Formula ℕ) :=
  ((range (C.m + 1)).sigma fun j => (univ : Finset (Fin j → Bool))).image
      (fun p => T p.1 p.2) ∪
    ((range C.m) ×ˢ (univ : Finset Bool)).image (fun p => Formula.lit p.1 p.2) ∪
    {Formula.const true, Formula.const false}

theorem const_mem_UT (b : Bool) : Formula.const b ∈ C.UT := by
  cases b <;> simp [UT]

theorem sub_T {j : ℕ} (hj : j ≤ C.m) (f : Fin j → Bool) :
    subformulas (T j f) ⊆ C.UT := by
  induction j with
  | zero =>
      intro x hx
      simp only [T, subformulas, Finset.mem_singleton] at hx
      rw [hx]; exact C.const_mem_UT true
  | succ j ih =>
      intro x hx
      simp only [T, subformulas, Finset.mem_insert, Finset.mem_union,
        Finset.mem_singleton] at hx
      rcases hx with rfl | hx | rfl
      · -- T (j+1) f 本身在前缀树像中
        simp only [UT, Finset.mem_union, Finset.mem_image, Finset.mem_sigma,
          Finset.mem_range, Finset.mem_univ, and_true]
        exact Or.inl (Or.inl ⟨⟨j + 1, f⟩, by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_univ, and_true]; omega, rfl⟩)
      · exact ih (by omega) _ hx
      · simp only [UT, Finset.mem_union, Finset.mem_image, Finset.mem_product,
          Finset.mem_range, Finset.mem_univ, and_true]
        exact Or.inl (Or.inr ⟨⟨j, f ⟨j, Nat.lt_succ_self j⟩⟩, by simp only [Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]; omega, rfl⟩)

theorem card_UT_le : C.UT.card ≤ 2 ^ (C.m + 1) + 2 * C.m + 2 := by
  have h1 : (((range (C.m + 1)).sigma fun j =>
      (univ : Finset (Fin j → Bool))).image (fun p => T p.1 p.2)).card
      ≤ 2 ^ (C.m + 1) := by
    refine le_trans (Finset.card_image_le) ?_
    rw [Finset.card_sigma]
    have : ∑ j ∈ range (C.m + 1), (univ : Finset (Fin j → Bool)).card
        = ∑ j ∈ range (C.m + 1), 2 ^ j := by
      apply Finset.sum_congr rfl
      intro j _
      simp [Fintype.card_fun]
    rw [this, Nat.geomSum_eq (by norm_num : 1 < 2)]
    have h2 : 2 ^ (C.m + 1) ≥ 1 := Nat.one_le_two_pow
    omega
  have h2 : (((range C.m) ×ˢ (univ : Finset Bool)).image
      (fun p => Formula.lit p.1 p.2)).card ≤ 2 * C.m := by
    refine le_trans Finset.card_image_le ?_
    simp [Finset.card_product, mul_comm]
  calc C.UT.card ≤ 2 ^ (C.m + 1) + 2 * C.m + 2 := by
        unfold UT
        refine le_trans (Finset.card_union_le _ _) ?_
        refine Nat.add_le_add (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add h1 h2)) ?_
        simp

/-- P 测试节点与 Y/Z 节点全集（分量 i）。 -/
def UP (i : ℕ) : Finset (Formula ℕ) :=
  ((C.letters i).map (C.Ptest i)).toFinset ∪
    (if i = 0 then ∅ else
      ((range (C.k (i - 1))) ×ˢ (univ : Finset Bool)).image
        (fun p => if p.2 then Formula.Z (C.Psi (i - 1) p.1)
          else Formula.Y (C.Psi (i - 1) p.1)))

/-- I_i/B_{i,q} 后缀析取节点全集。 -/
def UIB (i : ℕ) : Finset (Formula ℕ) :=
  (((C.E i).map (C.Ptest i)).tails.map bigOr).toFinset ∪
    (range (C.k i)).biUnion
      (fun q => (((C.R i q).map (C.Ptest i)).tails.map bigOr).toFinset)

/-- Ψ/S/T 节点全集（分量 i）。 -/
def UPsi (i : ℕ) : Finset (Formula ℕ) :=
  (range (C.k i)).biUnion (fun q =>
    {C.Psi i q, Formula.S (C.Iform i) (C.Bform i q),
      Formula.T (Formula.const false) (C.Iform i)})

/-- 最终合取/析取后缀节点全集。 -/
def UFinal : Finset (Formula ℕ) :=
  (((List.range C.n).map (fun i =>
      bigOr (((List.range (C.k i)).filter (fun q => C.acc i q)).map
        (C.Psi i)))).tails.map bigAnd).toFinset ∪
    (range C.n).biUnion (fun i =>
      (((List.range (C.k i)).filter (fun q => C.acc i q)).map
        (C.Psi i)).tails.map bigOr |>.toFinset)

/-- φ 全部子公式的全集 U。 -/
def U : Finset (Formula ℕ) :=
  C.UT ∪ (range C.n).biUnion (fun i => C.UP i ∪ C.UIB i ∪ C.UPsi i) ∪ C.UFinal

theorem mem_U_of_UT {x : Formula ℕ} (hx : x ∈ C.UT) : x ∈ C.U := by
  simp only [U, Finset.mem_union]; exact Or.inl (Or.inl hx)

theorem mem_U_of_UP {i : ℕ} (hi : i < C.n) {x : Formula ℕ} (hx : x ∈ C.UP i) :
    x ∈ C.U := by
  simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inl hx)⟩)

theorem mem_U_of_UIB {i : ℕ} (hi : i < C.n) {x : Formula ℕ} (hx : x ∈ C.UIB i) :
    x ∈ C.U := by
  simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inr hx)⟩)

theorem mem_U_of_UPsi {i : ℕ} (hi : i < C.n) {x : Formula ℕ} (hx : x ∈ C.UPsi i) :
    x ∈ C.U := by
  simp only [U, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
  exact Or.inl (Or.inr ⟨i, hi, Or.inr hx⟩)

theorem mem_U_of_UFinal {x : Formula ℕ} (hx : x ∈ C.UFinal) : x ∈ C.U := by
  simp only [U, Finset.mem_union]; exact Or.inr hx

theorem subset_U_of_UT {s : Finset (Formula ℕ)} (h : s ⊆ C.UT) : s ⊆ C.U :=
  fun x hx => C.mem_U_of_UT (h hx)


/-- Ψ 子公式包含的归纳步（P 测试子公式包含作为输入）。 -/
theorem sub_Psi_aux {i : ℕ} (hi : i < C.n) {q : ℕ} (hq : q < C.k i)
    (hPtest : ∀ l ∈ C.letters i, subformulas (C.Ptest i l) ⊆ C.U) :
    subformulas (C.Psi i q) ⊆ C.U := by
  have hI : subformulas (C.Iform i) ⊆ C.U := by
    unfold Chain.Iform
    refine le_trans (sub_bigOr _) (Finset.union_subset ?_ ?_)
    · intro x hx
      apply C.mem_U_of_UIB hi
      simp only [UIB, Finset.mem_union]
      exact Or.inl hx
    · intro x hx
      simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨φ, ⟨l, hl, rfl⟩, hxφ⟩ := hx
      exact hPtest l (C.mem_E.mp hl).1 hxφ
  have hB : subformulas (C.Bform i q) ⊆ C.U := by
    unfold Chain.Bform
    refine le_trans (sub_bigOr _) (Finset.union_subset ?_ ?_)
    · intro x hx
      apply C.mem_U_of_UIB hi
      simp only [UIB, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inr ⟨q, hq, hx⟩
    · intro x hx
      simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map] at hx
      obtain ⟨φ, ⟨l, hl, rfl⟩, hxφ⟩ := hx
      exact hPtest l (C.mem_R.mp hl).1 hxφ
  have hnode : ∀ x ∈ ({C.Psi i q, Formula.S (C.Iform i) (C.Bform i q),
      Formula.T (Formula.const false) (C.Iform i)} : Finset (Formula ℕ)),
      x ∈ C.U := by
    intro x hx
    apply C.mem_U_of_UPsi hi
    simp only [UPsi, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨q, hq, hx⟩
  unfold Chain.Psi
  split_ifs with hq0
  · intro x hx
    simp only [subformulas, Finset.mem_insert, Finset.mem_union,
      Finset.mem_singleton] at hx
    rcases hx with rfl | hx | hx
    · exact hnode _ (by unfold Chain.Psi; simp [hq0])
    · rcases hx with rfl | hx | hx
      · exact hnode _ (by simp)
      · exact hI hx
      · exact hB hx
    · rcases hx with rfl | hx | hx
      · exact hnode _ (by simp)
      · rw [hx]; exact C.mem_U_of_UT (C.const_mem_UT false)
      · exact hI hx
  · intro x hx
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | hx | hx
    · exact hnode _ (by simp)
    · exact hI hx
    · exact hB hx

/-- Ψ_{i,q} 子公式 ⊆ U（对 i 归纳）。 -/
theorem sub_Psi : ∀ {i : ℕ}, i < C.n → ∀ {q : ℕ}, q < C.k i →
    subformulas (C.Psi i q) ⊆ C.U := by
  intro i
  induction i with
  | zero =>
      intro hi q hq
      have hPtest : ∀ l ∈ C.letters 0, subformulas (C.Ptest 0 l) ⊆ C.U := by
        intro l _
        unfold Chain.Ptest
        exact C.subset_U_of_UT (C.sub_T (le_refl C.m) l.1)
      exact C.sub_Psi_aux hi hq hPtest
  | succ j ih =>
      intro hi q hq
      have hPtest : ∀ l ∈ C.letters (j + 1),
          subformulas (C.Ptest (j + 1) l) ⊆ C.U := by
        intro l hl
        have hl2 : l.2 < C.k j := by
          have := C.mem_letters.mp hl
          rcases this with ⟨h, -⟩ | ⟨-, h⟩
          · omega
          · simpa using h
        unfold Chain.Ptest
        intro x hx
        simp only [subformulas, Finset.mem_insert, Finset.mem_union] at hx
        rcases hx with rfl | hx | hx
        · apply C.mem_U_of_UP hi
          simp only [UP, Finset.mem_union, List.mem_toFinset, List.mem_map]
          exact Or.inl ⟨l, hl, by unfold Chain.Ptest; rfl⟩
        · exact C.mem_U_of_UT (C.sub_T (le_refl C.m) l.1 hx)
        · by_cases hr : l.2 = C.q0 j
          · rw [if_pos hr] at hx
            simp only [subformulas, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · apply C.mem_U_of_UP hi
              simp only [UP, Finset.mem_union, List.mem_toFinset, List.mem_map,
                if_neg (Nat.succ_ne_zero j), Finset.mem_image, Finset.mem_product,
                Finset.mem_range, Finset.mem_univ, and_true]
              exact Or.inr ⟨⟨l.2, true⟩, by simpa using hl2, by simp⟩
            · exact ih (by omega) hl2 hx
          · rw [if_neg hr] at hx
            simp only [subformulas, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · apply C.mem_U_of_UP hi
              simp only [UP, Finset.mem_union, List.mem_toFinset, List.mem_map,
                if_neg (Nat.succ_ne_zero j), Finset.mem_image, Finset.mem_product,
                Finset.mem_range, Finset.mem_univ, and_true]
              exact Or.inr ⟨⟨l.2, false⟩, by simpa using hl2, by simp⟩
            · exact ih (by omega) hl2 hx
      exact C.sub_Psi_aux hi hq hPtest


/-- φ 子公式 ⊆ U。 -/
theorem sub_phi : subformulas C.phi ⊆ C.U := by
  unfold Chain.phi
  refine le_trans (sub_bigAnd _) (Finset.union_subset ?_ ?_)
  · intro x hx
    apply C.mem_U_of_UFinal
    simp only [UFinal, Finset.mem_union]
    exact Or.inl hx
  · intro x hx
    simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
      List.mem_range] at hx
    obtain ⟨φ, ⟨i, hi, rfl⟩, hxφ⟩ := hx
    have hsub := sub_bigOr
      (((List.range (C.k i)).filter (fun q => C.acc i q)).map (C.Psi i))
    rcases Finset.mem_union.mp (hsub hxφ) with h | h
    · apply C.mem_U_of_UFinal
      simp only [UFinal, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      exact Or.inr ⟨i, hi, h⟩
    · simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_map,
        List.mem_filter, List.mem_range] at h
      obtain ⟨ψ, ⟨q, ⟨hqk, -⟩, rfl⟩, hxψ⟩ := h
      exact C.sub_Psi hi hqk hxψ


theorem card_UP_le (i : ℕ) : (C.UP i).card ≤ C.sigSize i + 2 * C.k (i - 1) := by
  unfold UP
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
  · refine le_trans (List.toFinset_card_le _) ?_
    simp [C.letters_length]
  · by_cases hi : i = 0
    · simp [hi]
    · rw [if_neg hi]
      refine le_trans Finset.card_image_le ?_
      simp [Finset.card_product, mul_comm]

theorem card_UIB_le (i : ℕ) :
    (C.UIB i).card ≤ (C.sigSize i + 1) + C.k i * (C.sigSize i + 1) := by
  unfold UIB
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
  · refine le_trans (List.toFinset_card_le _) ?_
    rw [List.length_map, List.length_tails, List.length_map]
    have : (C.E i).length ≤ C.sigSize i := by
      rw [← C.letters_length i]
      exact List.length_filter_le _ _
    omega
  · refine le_trans (Finset.card_biUnion_le) ?_
    refine le_trans (Finset.sum_le_card_nsmul _ _ (C.sigSize i + 1) ?_) ?_
    · intro q _
      refine le_trans (List.toFinset_card_le _) ?_
      rw [List.length_map, List.length_tails, List.length_map]
      have : (C.R i q).length ≤ C.sigSize i := by
        rw [← C.letters_length i]
        exact List.length_filter_le _ _
      omega
    · simp

theorem card_UPsi_le (i : ℕ) : (C.UPsi i).card ≤ 3 * C.k i := by
  unfold UPsi
  refine le_trans (Finset.card_biUnion_le) ?_
  refine le_trans (Finset.sum_le_card_nsmul _ _ 3 ?_) ?_
  · intro q _
    refine le_trans (Finset.card_insert_le _ _) ?_
    simp
  · simp [nsmul_eq_mul, mul_comm]

theorem card_UFinal_le :
    C.UFinal.card ≤ (C.n + 1) + ∑ i ∈ range C.n, (C.k i + 1) := by
  unfold UFinal
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ ?_)
  · refine le_trans (List.toFinset_card_le _) ?_
    rw [List.length_map, List.length_tails, List.length_map, List.length_range]
  · refine le_trans (Finset.card_biUnion_le) ?_
    apply Finset.sum_le_sum
    intro i _
    refine le_trans (List.toFinset_card_le _) ?_
    rw [List.length_map, List.length_tails, List.length_map]
    have : ((List.range (C.k i)).filter (fun q => C.acc i q)).length ≤ C.k i := by
      refine le_trans (List.length_filter_le _ _) ?_
      simp
    omega

theorem card_U_le : C.U.card ≤ C.UT.card +
    (∑ i ∈ range C.n, ((C.sigSize i + 2 * C.k (i - 1)) +
      ((C.sigSize i + 1) + C.k i * (C.sigSize i + 1)) + 3 * C.k i)) +
    ((C.n + 1) + ∑ i ∈ range C.n, (C.k i + 1)) := by
  unfold U
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ C.card_UFinal_le)
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add le_rfl ?_)
  refine le_trans (Finset.card_biUnion_le) ?_
  apply Finset.sum_le_sum
  intro i _
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ (C.card_UPsi_le i))
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add (C.card_UP_le i)
    (C.card_UIB_le i))

/-- |Σ_i| ≥ 1（i < n）。 -/
theorem sigSize_pos {i : ℕ} (hi : i < C.n) : 1 ≤ C.sigSize i := by
  unfold sigSize
  by_cases h0 : i = 0
  · simp [h0, Nat.one_le_two_pow]
  · rw [if_neg h0]
    exact Nat.mul_pos (pow_pos (by norm_num) _)
      (C.hk (i - 1) (by omega))

theorem term_ge_sigSize {i : ℕ} (hi : i < C.n) :
    C.sigSize i ≤ C.k i * C.sigSize i :=
  Nat.le_mul_of_pos_left _ (C.hk i hi)

theorem term_ge_k {i : ℕ} (hi : i < C.n) : C.k i ≤ C.k i * C.sigSize i :=
  Nat.le_mul_of_pos_right _ (C.sigSize_pos hi)

theorem sum_sigSize_le : ∑ i ∈ range C.n, C.sigSize i ≤ C.size := by
  unfold Chain.size
  exact Finset.sum_le_sum fun i hi =>
    C.term_ge_sigSize (Finset.mem_range.mp hi)

theorem sum_k_le : ∑ i ∈ range C.n, C.k i ≤ C.size := by
  unfold Chain.size
  exact Finset.sum_le_sum fun i hi => C.term_ge_k (Finset.mem_range.mp hi)

theorem n_le_size : C.n ≤ C.size := by
  unfold Chain.size
  calc C.n = ∑ _i ∈ range C.n, 1 := by simp
    _ ≤ ∑ i ∈ range C.n, C.k i * C.sigSize i :=
        Finset.sum_le_sum fun i hi =>
          Nat.mul_pos (C.hk i (Finset.mem_range.mp hi))
            (C.sigSize_pos (Finset.mem_range.mp hi))

theorem two_pow_m_le_size : 2 ^ C.m ≤ C.size := by
  have h0 : (0 : ℕ) < C.n := C.hn
  calc 2 ^ C.m = C.sigSize 0 := by simp [sigSize]
    _ ≤ ∑ i ∈ range C.n, C.sigSize i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.mpr h0)
    _ ≤ C.size := C.sum_sigSize_le

theorem sum_kpred_le : ∑ i ∈ range C.n, C.k (i - 1) ≤ 2 * C.size := by
  obtain ⟨n', hn'⟩ : ∃ n', C.n = n' + 1 := ⟨C.n - 1, by have := C.hn; omega⟩
  have h1 : ∑ i ∈ range C.n, C.k (i - 1) =
      C.k 0 + ∑ j ∈ range (C.n - 1), C.k j := by
    conv_lhs => rw [hn']
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel]
    rw [add_comm, hn']
    simp
  have h2 : ∑ j ∈ range (C.n - 1), C.k j ≤ C.size :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le _ _)) (fun i _ _ => Nat.zero_le _))
      C.sum_k_le
  have h3 : C.k 0 ≤ C.size :=
    le_trans (Finset.single_le_sum (fun i _ => Nat.zero_le _)
      (Finset.mem_range.mpr C.hn)) C.sum_k_le
  rw [h1]; omega

/-- §2 主界：|φ|_d ≤ 32|C|。 -/
theorem dagSize_phi_le : dagSize C.phi ≤ 32 * C.size := by
  have hdag : dagSize C.phi ≤ C.U.card :=
    Finset.card_le_card C.sub_phi
  have hUT := C.card_UT_le
  have hU := C.card_U_le
  have hsig := C.sum_sigSize_le
  have hk := C.sum_k_le
  have hn := C.n_le_size
  have hpow := C.two_pow_m_le_size
  have hkpred := C.sum_kpred_le
  have hm : C.m ≤ C.size :=
    le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) hpow
  have hsize : 1 ≤ C.size := le_trans C.hn hn
  have hpow2 : 2 ^ (C.m + 1) = 2 * 2 ^ C.m := by rw [pow_succ]; ring
  have hsum : ∑ i ∈ range C.n, ((C.sigSize i + 2 * C.k (i - 1)) +
        ((C.sigSize i + 1) + C.k i * (C.sigSize i + 1)) + 3 * C.k i)
      ≤ 12 * C.size := by
    have e : ∀ i : ℕ, (C.sigSize i + 2 * C.k (i - 1)) +
          ((C.sigSize i + 1) + C.k i * (C.sigSize i + 1)) + 3 * C.k i
        = 2 * C.sigSize i + 2 * C.k (i - 1) + 1 +
          (C.k i * C.sigSize i + C.k i) + 3 * C.k i := by
      intro i; ring
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hterm : ∑ i ∈ range C.n, (C.k i * C.sigSize i + C.k i) ≤ 2 * C.size := by
      rw [Finset.sum_add_distrib]
      have hsz : ∑ i ∈ range C.n, C.k i * C.sigSize i = C.size := rfl
      omega
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have hfin : ∑ i ∈ range C.n, (C.k i + 1) ≤ 2 * C.size := by
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  omega


/-- 主定理上界：存在 ppLTL φ，L(φ)=L(C)（非空词），|φ|_d ≤ 32|C|。 -/
theorem main_upper : ∃ φ : Formula ℕ,
    (∀ w : List (Fin C.m → Bool), w ≠ [] →
      eval φ (w.map C.embed) = decide (C.accept w)) ∧
    dagSize φ ≤ 32 * C.size :=
  ⟨C.phi, fun w hw => C.eval_phi hw, C.dagSize_phi_le⟩

end Chain

/-- 主定理下界：定义 L_h 的公式 DAG ≥ h，|C_h| = 8h-4 ≤ 8|ψ|_d，
故线性界最优（h ≥ 2；h = 1 平凡）。 -/
theorem main_lower {h : ℕ} (hh : 2 ≤ h) (ψ : Formula ℕ)
    (hdef : ψ.DefinesLengthAtLeast h) :
    (Chain.chainH h (by omega)).size ≤ 8 * dagSize ψ ∧ h ≤ dagSize ψ := by
  have hlow := Formula.lower_bound_of_defines hh hdef (fun _ => false)
  rw [Chain.size_chainH]
  omega

/-- C_h 的翻译公式定义 L_h 且 DAG 线性。 -/
theorem chainH_phi_defines (h : ℕ) (hh : 1 ≤ h) :
    ∃ φ : Formula ℕ,
      (∀ w : List (Fin 1 → Bool), w ≠ [] →
        eval φ (w.map (Chain.chainH h hh).embed) = decide (h ≤ w.length)) ∧
      dagSize φ ≤ 32 * (Chain.chainH h hh).size := by
  obtain ⟨φ, hφ, hdag⟩ := (Chain.chainH h hh).main_upper
  refine ⟨φ, fun w hw => ?_, hdag⟩
  rw [hφ w hw]
  congr 1
  exact propext (Chain.accept_chainH h hh hw)


end Sc
