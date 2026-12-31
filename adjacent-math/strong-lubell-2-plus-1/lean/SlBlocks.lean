import MathlibEnv.SlNumeric

/-!
# 强 Lubell 界：反链块结构

原文 §1：合法族按「相等或不可比」分块，块是反链、块间完全可比；
非单点块的交并区间 `[a,b]`、LYM 估计给出贡献 `≤ W(a,b)`；
端点块贡献等号时成员全为单点集（或余单点集），供 §5 等号分类用。
-/

namespace Sl

open Finset

variable {n : ℕ} {F : Finset (Finset (Fin n))}

/-- 两集合不可比。 -/
def sl_incomp (A B : Finset (Fin n)) : Prop := ¬ A ⊆ B ∧ ¬ B ⊆ A

/-- 合法族：不含 `∅`、`[n]`，且无 `A ⊊ B` 与 `C` 与两者都不可比。 -/
structure sl_legal (F : Finset (Finset (Fin n))) : Prop where
  empty_not_mem : (∅ : Finset (Fin n)) ∉ F
  univ_not_mem : (Finset.univ : Finset (Fin n)) ∉ F
  no_forbidden : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
    A ⊂ B → ¬ (sl_incomp C A ∧ sl_incomp C B)

/-- Lubell 值。 -/
def sl_lubell (F : Finset (Finset (Fin n))) : ℚ :=
  ∑ X ∈ F, (n.choose #X : ℚ)⁻¹

/-- 块关系：相等或不可比。 -/
def sl_rel (A B : Finset (Fin n)) : Prop := A = B ∨ sl_incomp A B

theorem sl_rel_refl (A : Finset (Fin n)) : sl_rel A A := Or.inl rfl

theorem sl_rel_symm {A B : Finset (Fin n)} (h : sl_rel A B) : sl_rel B A := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h2, h1⟩

theorem sl_rel_trans (hF : sl_legal F) {A B C : Finset (Fin n)}
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (hAB : sl_rel A B) (hBC : sl_rel B C) : sl_rel A C := by
  rcases hAB with rfl | hAB
  · exact hBC
  rcases hBC with rfl | hBC
  · exact Or.inr hAB
  by_contra hAC
  have hne : A ≠ C := fun h => hAC (Or.inl h)
  have hcomp : A ⊆ C ∨ C ⊆ A := by
    by_contra h
    push Not at h
    exact hAC (Or.inr ⟨h.1, h.2⟩)
  rcases hcomp with hsub | hsub
  · exact hF.no_forbidden A hA C hC B hB (hsub.ssubset_of_ne hne)
      ⟨⟨hAB.2, hAB.1⟩, hBC⟩
  · exact hF.no_forbidden C hC A hA B hB (hsub.ssubset_of_ne (Ne.symm hne))
      ⟨hBC, ⟨hAB.2, hAB.1⟩⟩

/-- 均匀方向（左侧）：`A ⊊ B`、`A'` 与 `A` 同块则 `A' ⊊ B`。 -/
theorem sl_ssubset_of_rel_left (hF : sl_legal F) {A A' B : Finset (Fin n)}
    (hA : A ∈ F) (hA' : A' ∈ F) (hB : B ∈ F)
    (hAA' : sl_rel A' A) (hAB : A ⊂ B) : A' ⊂ B := by
  rcases hAA' with rfl | hinc
  · exact hAB
  have hcomp : A' ⊆ B ∨ B ⊆ A' := by
    by_contra h
    push Not at h
    exact hF.no_forbidden A hA B hB A' hA' hAB ⟨hinc, ⟨h.1, h.2⟩⟩
  rcases hcomp with hsub | hsub
  · exact hsub.ssubset_of_ne fun h => hinc.2 (h ▸ hAB.subset)
  · exact absurd (hAB.subset.trans hsub) hinc.2

/-- 均匀方向（两侧）。 -/
theorem sl_ssubset_of_rel (hF : sl_legal F) {A A' B B' : Finset (Fin n)}
    (hA : A ∈ F) (hA' : A' ∈ F) (hB : B ∈ F) (hB' : B' ∈ F)
    (hAA' : sl_rel A' A) (hBB' : sl_rel B' B) (hAB : A ⊂ B) : A' ⊂ B' := by
  have h1 : A' ⊂ B := sl_ssubset_of_rel_left hF hA hA' hB hAA' hAB
  rcases hBB' with rfl | hinc
  · exact h1
  have hcomp : A' ⊆ B' ∨ B' ⊆ A' := by
    by_contra h
    push Not at h
    exact hF.no_forbidden A' hA' B hB B' hB' h1 ⟨⟨h.2, h.1⟩, hinc⟩
  rcases hcomp with hsub | hsub
  · exact hsub.ssubset_of_ne fun h => hinc.1 (h ▸ h1.subset)
  · exact absurd (hsub.trans h1.subset) hinc.1

theorem sl_ssubset_or_of_not_rel {A B : Finset (Fin n)}
    (h : ¬ sl_rel A B) : A ⊂ B ∨ B ⊂ A := by
  have hne : A ≠ B := fun he => h (Or.inl he)
  have hcomp : A ⊆ B ∨ B ⊆ A := by
    by_contra hc
    push Not at hc
    exact h (Or.inr ⟨hc.1, hc.2⟩)
  rcases hcomp with hsub | hsub
  · exact Or.inl (hsub.ssubset_of_ne hne)
  · exact Or.inr (hsub.ssubset_of_ne (Ne.symm hne))

/-- `A` 所在的块。 -/
def sl_block (F : Finset (Finset (Fin n))) (A : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  F.filter (fun B => B = A ∨ (¬ B ⊆ A ∧ ¬ A ⊆ B))

theorem sl_mem_block {A B : Finset (Fin n)} :
    B ∈ sl_block F A ↔ B ∈ F ∧ sl_rel B A := by
  simp [sl_block, sl_rel, sl_incomp]

theorem sl_mem_block_self {A : Finset (Fin n)} (hA : A ∈ F) :
    A ∈ sl_block F A :=
  sl_mem_block.mpr ⟨hA, sl_rel_refl A⟩

theorem sl_block_eq_of_mem (hF : sl_legal F) {A B : Finset (Fin n)}
    (hA : A ∈ F) (hB : B ∈ sl_block F A) : sl_block F B = sl_block F A := by
  obtain ⟨hBF, hBA⟩ := sl_mem_block.mp hB
  ext C
  simp only [sl_mem_block]
  constructor
  · rintro ⟨hCF, hCB⟩
    exact ⟨hCF, sl_rel_trans hF hCF hBF hA hCB hBA⟩
  · rintro ⟨hCF, hCA⟩
    exact ⟨hCF, sl_rel_trans hF hCF hA hBF hCA (sl_rel_symm hBA)⟩

/-- 全部块。 -/
def sl_blocks (F : Finset (Finset (Fin n))) :
    Finset (Finset (Finset (Fin n))) :=
  F.image (sl_block F)

theorem sl_mem_blocks {B : Finset (Finset (Fin n))} :
    B ∈ sl_blocks F ↔ ∃ A ∈ F, sl_block F A = B := by
  simp [sl_blocks]

theorem sl_block_subset {B : Finset (Finset (Fin n))} (hB : B ∈ sl_blocks F) :
    B ⊆ F := by
  obtain ⟨A, hA, rfl⟩ := sl_mem_blocks.mp hB
  intro X hX
  exact (sl_mem_block.mp hX).1

theorem sl_block_nonempty {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_blocks F) : B.Nonempty := by
  obtain ⟨A, hA, rfl⟩ := sl_mem_blocks.mp hB
  exact ⟨A, sl_mem_block_self hA⟩

/-- 不同块完全可比且方向一致。 -/
theorem sl_blocks_order (hF : sl_legal F) {B C : Finset (Finset (Fin n))}
    (hB : B ∈ sl_blocks F) (hC : C ∈ sl_blocks F) (hne : B ≠ C) :
    (∀ X ∈ B, ∀ Y ∈ C, X ⊂ Y) ∨ (∀ X ∈ B, ∀ Y ∈ C, Y ⊂ X) := by
  obtain ⟨A, hA, rfl⟩ := sl_mem_blocks.mp hB
  obtain ⟨D, hD, rfl⟩ := sl_mem_blocks.mp hC
  have hrel : ¬ sl_rel A D := by
    intro h
    apply hne
    rw [← sl_block_eq_of_mem hF hD (sl_mem_block.mpr ⟨hA, h⟩)]
  rcases sl_ssubset_or_of_not_rel hrel with hlt | hlt
  · left
    intro X hX Y hY
    obtain ⟨hXF, hXA⟩ := sl_mem_block.mp hX
    obtain ⟨hYF, hYD⟩ := sl_mem_block.mp hY
    exact sl_ssubset_of_rel hF hA hXF hD hYF hXA hYD hlt
  · right
    intro X hX Y hY
    obtain ⟨hXF, hXA⟩ := sl_mem_block.mp hX
    obtain ⟨hYF, hYD⟩ := sl_mem_block.mp hY
    exact sl_ssubset_of_rel hF hD hYF hA hXF hYD hXA hlt

/-- Lubell 值按块分解。 -/
theorem sl_lubell_eq_sum_blocks (hF : sl_legal F) :
    sl_lubell F = ∑ B ∈ sl_blocks F, ∑ X ∈ B, (n.choose #X : ℚ)⁻¹ := by
  have hdisj : (sl_blocks F : Set (Finset (Finset (Fin n)))).PairwiseDisjoint id := by
    intro B hB C hC hne
    rw [Function.onFun, Finset.disjoint_left]
    intro X hX hXC
    apply hne
    obtain ⟨A, hA, rfl⟩ := sl_mem_blocks.mp (Finset.mem_coe.mp hB)
    obtain ⟨D, hD, rfl⟩ := sl_mem_blocks.mp (Finset.mem_coe.mp hC)
    rw [← sl_block_eq_of_mem hF hA hX, ← sl_block_eq_of_mem hF hD hXC]
  have hunion : (sl_blocks F).biUnion id = F := by
    ext X
    simp only [Finset.mem_biUnion, id]
    constructor
    · rintro ⟨B, hB, hX⟩
      exact sl_block_subset hB hX
    · intro hX
      exact ⟨sl_block F X, by
        rw [sl_mem_blocks]; exact ⟨X, hX, rfl⟩, sl_mem_block_self hX⟩
  conv_lhs => rw [sl_lubell, ← hunion]
  exact Finset.sum_biUnion hdisj

/-- 非单点块。 -/
def sl_nb (F : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
  (sl_blocks F).filter (fun B => 2 ≤ #B)

/-- 单点块。 -/
def sl_sb (F : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
  (sl_blocks F).filter (fun B => #B = 1)

theorem sl_mem_nb {B : Finset (Finset (Fin n))} :
    B ∈ sl_nb F ↔ B ∈ sl_blocks F ∧ 2 ≤ #B := by
  simp [sl_nb]

theorem sl_mem_sb {B : Finset (Finset (Fin n))} :
    B ∈ sl_sb F ↔ B ∈ sl_blocks F ∧ #B = 1 := by
  simp [sl_sb]

/-- 块的交。 -/
def sl_I (B : Finset (Finset (Fin n))) : Finset (Fin n) := B.inf id

/-- 块的并。 -/
def sl_U (B : Finset (Finset (Fin n))) : Finset (Fin n) := B.sup id

def sl_a (B : Finset (Finset (Fin n))) : ℕ := #(sl_I B)
def sl_b (B : Finset (Finset (Fin n))) : ℕ := #(sl_U B)
def sl_m (B : Finset (Finset (Fin n))) : ℕ := sl_b B - sl_a B

theorem sl_I_subset {B : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    (hX : X ∈ B) : sl_I B ⊆ X :=
  Finset.inf_le hX

theorem sl_subset_U {B : Finset (Finset (Fin n))} {X : Finset (Fin n)}
    (hX : X ∈ B) : X ⊆ sl_U B :=
  Finset.le_sup (f := id) hX

theorem sl_subset_I {B : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (h : ∀ X ∈ B, S ⊆ X) : S ⊆ sl_I B :=
  Finset.le_inf h

theorem sl_U_subset {B : Finset (Finset (Fin n))} {S : Finset (Fin n)}
    (h : ∀ X ∈ B, X ⊆ S) : sl_U B ⊆ S :=
  Finset.sup_le h

/-- 块内不同成员不可比。 -/
theorem sl_incomp_of_mem_block (hF : sl_legal F)
    {B : Finset (Finset (Fin n))} (hB : B ∈ sl_blocks F)
    {X Y : Finset (Fin n)} (hX : X ∈ B) (hY : Y ∈ B) (hne : X ≠ Y) :
    sl_incomp X Y := by
  obtain ⟨A, hA, rfl⟩ := sl_mem_blocks.mp hB
  obtain ⟨hXF, hXA⟩ := sl_mem_block.mp hX
  obtain ⟨hYF, hYA⟩ := sl_mem_block.mp hY
  have hrel : sl_rel X Y :=
    sl_rel_trans hF hXF hA hYF hXA (sl_rel_symm hYA)
  rcases hrel with h | h
  · exact absurd h hne
  · exact h

/-- 非单点块成员严格介于交与并之间：`a < #X < b`。 -/
theorem sl_card_between (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) {X : Finset (Fin n)} (hX : X ∈ B) :
    sl_a B < #X ∧ #X < sl_b B := by
  obtain ⟨hBbl, hBcard⟩ := sl_mem_nb.mp hB
  obtain ⟨Y, Z, hY, hZ, hneYZ⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < #B)
  obtain ⟨Y, hY, hne⟩ : ∃ Y ∈ B, Y ≠ X := by
    by_cases hYX : Y = X
    · exact ⟨Z, hZ, fun h => hneYZ (hYX.trans h.symm)⟩
    · exact ⟨Y, hY, hYX⟩
  have hinc := sl_incomp_of_mem_block hF hBbl hX hY (Ne.symm hne)
  constructor
  · apply Finset.card_lt_card
    refine (sl_I_subset hX).ssubset_of_ne fun h => ?_
    -- `I = X` 蕴含 `X ⊆ Y`
    exact hinc.1 (h ▸ sl_I_subset hY)
  · apply Finset.card_lt_card
    refine (sl_subset_U hX).ssubset_of_ne fun h => ?_
    exact hinc.2 (h ▸ sl_subset_U hY)

theorem sl_two_le_m (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) : 2 ≤ sl_m B := by
  obtain ⟨X, hX⟩ := sl_block_nonempty (sl_mem_nb.mp hB).1
  obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
  unfold sl_m
  omega

theorem sl_a_add_m (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) : sl_a B + sl_m B = sl_b B := by
  obtain ⟨X, hX⟩ := sl_block_nonempty (sl_mem_nb.mp hB).1
  obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
  unfold sl_m
  omega

theorem sl_b_le_n {B : Finset (Finset (Fin n))} : sl_b B ≤ n := by
  unfold sl_b
  calc #(sl_U B) ≤ #Finset.univ := Finset.card_le_card (Finset.subset_univ _)
    _ = n := by simp

/-- 不同非单点块的区间有序不交：`b_B ≤ a_C` 或反之。 -/
theorem sl_interval_order (hF : sl_legal F) {B C : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) (hC : C ∈ sl_nb F) (hne : B ≠ C) :
    sl_b B ≤ sl_a C ∨ sl_b C ≤ sl_a B := by
  rcases sl_blocks_order hF (sl_mem_nb.mp hB).1 (sl_mem_nb.mp hC).1 hne with
    h | h
  · left
    apply Finset.card_le_card
    apply sl_U_subset
    intro X hX
    apply sl_subset_I
    intro Y hY
    exact (h X hX Y hY).subset
  · right
    apply Finset.card_le_card
    apply sl_U_subset
    intro Y hY
    apply sl_subset_I
    intro X hX
    exact (h X hX Y hY).subset

/-- 单点成员的秩不在非单点块区间内部。 -/
theorem sl_rank_not_interior (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) {S : Finset (Fin n)} (hS : S ∈ F)
    (hne : sl_block F S ≠ B) : #S ≤ sl_a B ∨ sl_b B ≤ #S := by
  have hSB : sl_block F S ∈ sl_blocks F := by
    rw [sl_mem_blocks]; exact ⟨S, hS, rfl⟩
  rcases sl_blocks_order hF (sl_mem_nb.mp hB).1 hSB (Ne.symm hne) with h | h
  · right
    apply Finset.card_le_card
    apply sl_U_subset
    intro X hX
    exact (h X hX S (sl_mem_block_self hS)).subset
  · left
    apply Finset.card_le_card
    apply sl_subset_I
    intro X hX
    exact (h X hX S (sl_mem_block_self hS)).subset

/-- 比值 `C(m,j)/C(n,a+j)`。 -/
def sl_ratio (n a m j : ℕ) : ℚ := m.choose j / n.choose (a + j)

/-- 块的 `W(a,b)`：比值在 `1 ≤ j ≤ m-1` 上的最大值。 -/
def sl_W (n : ℕ) (B : Finset (Finset (Fin n))) : ℚ :=
  if h : 1 ≤ sl_m B - 1 then
    (Finset.Icc 1 (sl_m B - 1)).sup' ⟨1, by simp [h]⟩
      (sl_ratio n (sl_a B) (sl_m B))
  else 0

theorem sl_ratio_le_W {B : Finset (Finset (Fin n))} (hm : 2 ≤ sl_m B)
    {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ sl_m B - 1) :
    sl_ratio n (sl_a B) (sl_m B) j ≤ sl_W n B := by
  unfold sl_W
  rw [dif_pos (by omega)]
  exact Finset.le_sup' _ (by simp [hj, hjm])

theorem sl_W_le_of_forall {B : Finset (Finset (Fin n))} (hm : 2 ≤ sl_m B)
    {c : ℚ} (h : ∀ j, 1 ≤ j → j ≤ sl_m B - 1 →
      sl_ratio n (sl_a B) (sl_m B) j ≤ c) :
    sl_W n B ≤ c := by
  unfold sl_W
  rw [dif_pos (by omega)]
  apply Finset.sup'_le
  intro j hj
  simp only [Finset.mem_Icc] at hj
  exact h j hj.1 hj.2

theorem sl_W_pos (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) : 0 < sl_W n B := by
  have hm := sl_two_le_m hF hB
  have h1 := sl_ratio_le_W hm (j := 1) le_rfl (by omega)
  have hpos : 0 < sl_ratio n (sl_a B) (sl_m B) 1 := by
    unfold sl_ratio
    apply div_pos
    · exact_mod_cast Nat.choose_pos (by omega)
    · exact_mod_cast Nat.choose_pos (by
        have := sl_a_add_m hF hB
        have := sl_b_le_n (B := B)
        omega)
  linarith

/-- 块的 Lubell 贡献。 -/
def sl_contrib (n : ℕ) (B : Finset (Finset (Fin n))) : ℚ :=
  ∑ X ∈ B, (n.choose #X : ℚ)⁻¹

/-- 贡献写成比值乘 LYM 项之和。 -/
theorem sl_contrib_eq (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) :
    sl_contrib n B = ∑ X ∈ B,
      sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
        ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
  apply Finset.sum_congr rfl
  intro X hX
  obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
  have hm := sl_two_le_m hF hB
  have ham := sl_a_add_m hF hB
  have hj : #X - sl_a B ≤ sl_m B := by omega
  have hpos : ((sl_m B).choose (#X - sl_a B) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hj).ne'
  unfold sl_ratio
  rw [show sl_a B + (#X - sl_a B) = #X by omega]
  field_simp

/-- 块内 LYM 和 `≤ 1`（在 `U \ I` 上用 LYM 不等式）。 -/
theorem sl_lym_sum_le_one (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) :
    ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ ≤ 1 := by
  classical
  set I := sl_I B with hI
  set U := sl_U B with hU
  -- 像族：`X ↦ (X \ I)` 看作 `U \ I` 的子集
  set 𝒜 := B.image (fun X => (X \ I).subtype (· ∈ U \ I)) with h𝒜
  have hcard : ∀ X ∈ B, #((X \ I).subtype (· ∈ U \ I)) = #X - sl_a B := by
    intro X hX
    rw [Finset.card_subtype]
    have hsub : (X \ I).filter (· ∈ U \ I) = X \ I := by
      apply Finset.filter_true_of_mem
      intro x hx
      simp only [Finset.mem_sdiff] at hx ⊢
      exact ⟨sl_subset_U hX hx.1, hx.2⟩
    rw [hsub, Finset.card_sdiff_of_subset (sl_I_subset hX)]
    rfl
  have hinj : Set.InjOn (fun X => (X \ I).subtype (· ∈ U \ I)) B := by
    intro X hX Y hY h
    have hXY : X \ I = Y \ I := by
      ext x
      constructor
      · intro hx
        have hxU : x ∈ U \ I := by
          simp only [Finset.mem_sdiff] at hx ⊢
          exact ⟨sl_subset_U hX hx.1, hx.2⟩
        have h' : (X \ I).subtype (· ∈ U \ I) = (Y \ I).subtype (· ∈ U \ I) := h
        have : (⟨x, hxU⟩ : {x // x ∈ U \ I}) ∈ (Y \ I).subtype (· ∈ U \ I) := by
          rw [← h']
          simp [Finset.mem_subtype, hx]
        simpa [Finset.mem_subtype] using this
      · intro hy
        have hyU : x ∈ U \ I := by
          simp only [Finset.mem_sdiff] at hy ⊢
          exact ⟨sl_subset_U hY hy.1, hy.2⟩
        have h' : (X \ I).subtype (· ∈ U \ I) = (Y \ I).subtype (· ∈ U \ I) := h
        have : (⟨x, hyU⟩ : {x // x ∈ U \ I}) ∈ (X \ I).subtype (· ∈ U \ I) := by
          rw [h']
          simp [Finset.mem_subtype, hy]
        simpa [Finset.mem_subtype] using this
    have hX' : I ∪ (X \ I) = X := by
      rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset (sl_I_subset hX)
    have hY' : I ∪ (Y \ I) = Y := by
      rw [Finset.union_comm]; exact Finset.sdiff_union_of_subset (sl_I_subset hY)
    rw [← hX', ← hY', hXY]
  have hanti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset {x // x ∈ U \ I})) := by
    intro s hs t ht hne hsub
    simp only [h𝒜, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hs ht
    obtain ⟨X, hX, rfl⟩ := hs
    obtain ⟨Y, hY, rfl⟩ := ht
    have hXY : X ≠ Y := fun h => hne (by rw [h])
    have hinc := sl_incomp_of_mem_block hF (sl_mem_nb.mp hB).1 hX hY hXY
    apply hinc.1
    -- `X \ I ⊆ Y \ I` 蕴含 `X ⊆ Y`
    have hsd : X \ I ⊆ Y \ I := by
      intro x hx
      have hxU : x ∈ U \ I := by
        simp only [Finset.mem_sdiff] at hx ⊢
        exact ⟨sl_subset_U hX hx.1, hx.2⟩
      have hmem : (⟨x, hxU⟩ : {x // x ∈ U \ I}) ∈
          (Y \ I).subtype (· ∈ U \ I) :=
        hsub (by simp [Finset.mem_subtype, hx])
      simpa [Finset.mem_subtype] using hmem
    intro x hx
    by_cases hxI : x ∈ I
    · exact sl_I_subset hY hxI
    · have : x ∈ Y \ I := hsd (Finset.mem_sdiff.mpr ⟨hx, hxI⟩)
      exact (Finset.mem_sdiff.mp this).1
  have hLYM := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose
    (𝕜 := ℚ) hanti
  rw [Finset.sum_image (fun X hX Y hY h => hinj hX hY h)] at hLYM
  have hIU : I ⊆ U := by
    obtain ⟨X, hX⟩ := sl_block_nonempty (sl_mem_nb.mp hB).1
    exact (sl_I_subset hX).trans (sl_subset_U hX)
  have hm_eq : #(U \ I) = sl_m B := by
    rw [Finset.card_sdiff_of_subset hIU]
    rfl
  refine hLYM.trans_eq' ?_
  apply Finset.sum_congr rfl
  intro X hX
  rw [hcard X hX, Fintype.card_coe, hm_eq]

/-- 块贡献 `≤ W(a,b)`（原文 (1)）。 -/
theorem sl_contrib_le_W (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) : sl_contrib n B ≤ sl_W n B := by
  rw [sl_contrib_eq hF hB]
  have hm := sl_two_le_m hF hB
  calc ∑ X ∈ B, sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
        ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
      ≤ ∑ X ∈ B, sl_W n B * ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
        apply Finset.sum_le_sum
        intro X hX
        obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
        have ham := sl_a_add_m hF hB
        exact mul_le_mul_of_nonneg_right (sl_ratio_le_W hm (by omega) (by omega))
          (by positivity)
    _ = sl_W n B * ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
        rw [Finset.mul_sum]
    _ ≤ sl_W n B * 1 :=
        mul_le_mul_of_nonneg_left (sl_lym_sum_le_one hF hB) (sl_W_pos hF hB).le
    _ = sl_W n B := mul_one _

/-- 左端点块（`a = 0`）：`W ≤ m/n`。 -/
theorem sl_W_le_left (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) (ha : sl_a B = 0) (hn : 0 < n) :
    sl_W n B ≤ sl_m B / n := by
  apply sl_W_le_of_forall (sl_two_le_m hF hB)
  intro j hj hjm
  unfold sl_ratio
  rw [ha, zero_add]
  have ham := sl_a_add_m hF hB
  have hb := sl_b_le_n (B := B)
  exact sl_ratio_endpoint_le (by omega) hj (by omega) hn

/-- 右端点块（`b = n`）：`W ≤ m/n`。 -/
theorem sl_W_le_right (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) (hb : sl_b B = n) (hn : 0 < n) :
    sl_W n B ≤ sl_m B / n := by
  apply sl_W_le_of_forall (sl_two_le_m hF hB)
  intro j hj hjm
  have ham := sl_a_add_m hF hB
  have hm := sl_two_le_m hF hB
  unfold sl_ratio
  have e1 : (sl_m B).choose j = (sl_m B).choose (sl_m B - j) :=
    (Nat.choose_symm (by omega)).symm
  have e2 : n.choose (sl_a B + j) = n.choose (sl_m B - j) := by
    rw [← Nat.choose_symm (by omega : sl_a B + j ≤ n)]
    congr 1
    omega
  rw [e1, e2]
  exact sl_ratio_endpoint_le (by omega) (by omega) (by omega) hn

/-- 中间块（`n ≥ 5`）：`W ≤ m/(2n)`（原文 (3)）。 -/
theorem sl_W_le_mid (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) (hn : 5 ≤ n) (ha : 1 ≤ sl_a B)
    (hb : sl_b B ≤ n - 1) :
    sl_W n B ≤ sl_m B / (2 * n) := by
  apply sl_W_le_of_forall (sl_two_le_m hF hB)
  intro j hj hjm
  have ham := sl_a_add_m hF hB
  exact sl_ratio_mid_le hn ha (by omega) hj hjm

/-- 一般块：`W ≤ m/n`（`n = 4` 中间块 `[1,3]` 单独验算）。 -/
theorem sl_W_le_m_div_n (hF : sl_legal F) {B : Finset (Finset (Fin n))}
    (hB : B ∈ sl_nb F) (hn : 4 ≤ n) :
    sl_W n B ≤ sl_m B / n := by
  rcases eq_or_ne (sl_a B) 0 with ha | ha
  · exact sl_W_le_left hF hB ha (by omega)
  rcases eq_or_ne (sl_b B) n with hb | hb
  · exact sl_W_le_right hF hB hb (by omega)
  have ha1 : 1 ≤ sl_a B := by omega
  have hb1 : sl_b B ≤ n - 1 := by
    have := sl_b_le_n (B := B)
    omega
  rcases (by omega : n = 4 ∨ 5 ≤ n) with rfl | hn5
  · -- `n = 4`：只能 `a = 1, m = 2`，`W = 2/6 ≤ 1/2`
    have ham := sl_a_add_m hF hB
    have hm := sl_two_le_m hF hB
    have ha' : sl_a B = 1 := by omega
    have hm' : sl_m B = 2 := by omega
    have hW : sl_W 4 B ≤ 1 / 3 := by
      apply sl_W_le_of_forall hm
      intro j hj hjm
      have hj1 : j = 1 := by omega
      subst hj1
      unfold sl_ratio
      rw [ha', hm', show (4 : ℕ).choose 2 = 6 from rfl]
      norm_num
    rw [hm']
    norm_num at hW ⊢
    linarith
  · have h := sl_W_le_mid hF hB hn5 ha1 hb1
    refine h.trans ?_
    have hm := sl_two_le_m hF hB
    have : (0 : ℚ) ≤ sl_m B := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [this]

/-- 左端点块等号：贡献 `= m/n`（`m < n`）则成员全为 `U` 的单点集。 -/
theorem sl_eq_singletons_of_contrib (hF : sl_legal F)
    {B : Finset (Finset (Fin n))} (hB : B ∈ sl_nb F)
    (ha : sl_a B = 0) (hmn : sl_m B < n) (hn : 0 < n)
    (hcontrib : sl_contrib n B = sl_m B / n) :
    B = (sl_U B).image (fun x => {x}) ∧ #B = sl_m B := by
  have hm := sl_two_le_m hF hB
  have ham := sl_a_add_m hF hB
  have hlym := sl_lym_sum_le_one hF hB
  have hmn' : (0 : ℚ) < sl_m B / n := by
    apply div_pos
    · exact_mod_cast (by omega : 0 < sl_m B)
    · exact_mod_cast hn
  -- 每项 `ratio * lym ≤ (m/n) * lym`，总和等号迫使逐项等号且 LYM 和为 1
  have hterm : ∀ X ∈ B,
      sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
          ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
        ≤ (sl_m B / n) * ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
    intro X hX
    obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold sl_ratio
    rw [ha, zero_add, Nat.sub_zero]
    exact sl_ratio_endpoint_le (le_of_lt hmn) (by omega) (by omega) hn
  have hsum_le : ∑ X ∈ B, sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
        ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
      ≤ (sl_m B / n) * ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  rw [← sl_contrib_eq hF hB, hcontrib] at hsum_le
  have hlym_eq : ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ = 1 := by
    by_contra hne
    have hlt : ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ < 1 :=
      lt_of_le_of_ne hlym hne
    have := mul_lt_mul_of_pos_left hlt hmn'
    rw [mul_one] at this
    linarith
  have hterm_eq : ∀ X ∈ B,
      sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
          ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
        = (sl_m B / n) * ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
    have hsum_eq : ∑ X ∈ B, sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
          ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
        = ∑ X ∈ B, (sl_m B / n) * ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
      rw [← Finset.mul_sum, hlym_eq, mul_one, ← sl_contrib_eq hF hB, hcontrib]
    exact (Finset.sum_eq_sum_iff_of_le hterm).mp hsum_eq
  -- 逐项等号给出 `#X = 1`
  have hcard1 : ∀ X ∈ B, #X = 1 := by
    intro X hX
    obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
    have hlym_pos : (0 : ℚ) < ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
      apply inv_pos.mpr
      exact_mod_cast Nat.choose_pos (by omega)
    have hratio : sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) = sl_m B / n :=
      mul_right_cancel₀ hlym_pos.ne' (hterm_eq X hX)
    by_contra hne
    have hj2 : 2 ≤ #X := by omega
    -- `j ≥ 2` 时比值严格小于 `m/n`
    have hstrict : sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) < sl_m B / n := by
      unfold sl_ratio
      rw [ha, zero_add, Nat.sub_zero,
        div_lt_div_iff₀ (by exact_mod_cast Nat.choose_pos (by omega : #X ≤ n))
          (by exact_mod_cast hn)]
      have h := sl_endpoint_cross_strict hmn hj2 (by omega)
      have h' : (n : ℚ) * (sl_m B).choose #X < sl_m B * n.choose #X := by
        exact_mod_cast h
      push_cast
      linarith [h']
    rw [hratio] at hstrict
    exact lt_irrefl _ hstrict
  -- LYM 和为 1 且每项 `1/m`，故 `#B = m`
  have hBcard : #B = sl_m B := by
    have hsum : ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
        = #B / sl_m B := by
      rw [Finset.sum_congr rfl (g := fun _ => ((sl_m B : ℚ))⁻¹) ?_]
      · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      · intro X hX
        rw [hcard1 X hX, ha, Nat.sub_zero, Nat.choose_one_right]
    rw [hlym_eq] at hsum
    have hmpos : (sl_m B : ℚ) ≠ 0 := by exact_mod_cast (by omega : sl_m B ≠ 0)
    field_simp at hsum
    exact_mod_cast hsum.symm
  refine ⟨?_, hBcard⟩
  apply Finset.eq_of_subset_of_card_le _ (by
    rw [Finset.card_image_of_injective _ (fun x y h => by
      simpa using h), hBcard]
    show #(sl_U B) ≤ sl_m B
    unfold sl_m sl_b
    omega)
  intro X hX
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hcard1 X hX)
  rw [hx]
  apply Finset.mem_image.mpr
  refine ⟨x, ?_, rfl⟩
  have : x ∈ X := by rw [hx]; simp
  exact sl_subset_U hX this

/-- 右端点块等号：贡献 `= m/n`（`m < n`）则成员全为余单点集。 -/
theorem sl_eq_co_singletons_of_contrib (hF : sl_legal F)
    {B : Finset (Finset (Fin n))} (hB : B ∈ sl_nb F)
    (hb : sl_b B = n) (hmn : sl_m B < n) (hn : 0 < n)
    (hcontrib : sl_contrib n B = sl_m B / n) :
    B = (Finset.univ \ sl_I B).image (fun i => Finset.univ \ {i}) ∧
      #B = sl_m B := by
  have hm := sl_two_le_m hF hB
  have ham := sl_a_add_m hF hB
  have hlym := sl_lym_sum_le_one hF hB
  have hmn' : (0 : ℚ) < sl_m B / n := by
    apply div_pos
    · exact_mod_cast (by omega : 0 < sl_m B)
    · exact_mod_cast hn
  -- 比值化为端点形：`C(m,j)/C(n,a+j) = C(m,m-j)/C(n,m-j)`
  have hratio_eq : ∀ X ∈ B,
      sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B)
        = (sl_m B).choose (sl_m B - (#X - sl_a B)) /
            n.choose (sl_m B - (#X - sl_a B)) := by
    intro X hX
    obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
    unfold sl_ratio
    have e1 : (sl_m B).choose (#X - sl_a B)
        = (sl_m B).choose (sl_m B - (#X - sl_a B)) :=
      (Nat.choose_symm (by omega)).symm
    have e2 : n.choose (sl_a B + (#X - sl_a B))
        = n.choose (sl_m B - (#X - sl_a B)) := by
      rw [show sl_a B + (#X - sl_a B) = #X by omega,
        ← Nat.choose_symm (by omega : #X ≤ n)]
      congr 1
      omega
    rw [e1, e2]
  have hterm : ∀ X ∈ B,
      sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
          ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
        ≤ (sl_m B / n) * ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
    intro X hX
    obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [hratio_eq X hX]
    exact sl_ratio_endpoint_le (le_of_lt hmn) (by omega) (by omega) hn
  have hsum_le : ∑ X ∈ B, sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
        ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
      ≤ (sl_m B / n) * ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  rw [← sl_contrib_eq hF hB, hcontrib] at hsum_le
  have hlym_eq : ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ = 1 := by
    by_contra hne
    have hlt : ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ < 1 :=
      lt_of_le_of_ne hlym hne
    have := mul_lt_mul_of_pos_left hlt hmn'
    rw [mul_one] at this
    linarith
  have hterm_eq : ∀ X ∈ B,
      sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
          ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
        = (sl_m B / n) * ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
    have hsum_eq : ∑ X ∈ B, sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) *
          ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
        = ∑ X ∈ B, (sl_m B / n) * ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
      rw [← Finset.mul_sum, hlym_eq, mul_one, ← sl_contrib_eq hF hB, hcontrib]
    exact (Finset.sum_eq_sum_iff_of_le hterm).mp hsum_eq
  -- 逐项等号给出 `#X = n - 1`
  have hcard1 : ∀ X ∈ B, #X = n - 1 := by
    intro X hX
    obtain ⟨h1, h2⟩ := sl_card_between hF hB hX
    have hlym_pos : (0 : ℚ) < ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹ := by
      apply inv_pos.mpr
      exact_mod_cast Nat.choose_pos (by omega)
    have hratio : sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) = sl_m B / n :=
      mul_right_cancel₀ hlym_pos.ne' (hterm_eq X hX)
    by_contra hne
    have hj2 : 2 ≤ sl_m B - (#X - sl_a B) := by omega
    have hstrict : sl_ratio n (sl_a B) (sl_m B) (#X - sl_a B) < sl_m B / n := by
      rw [hratio_eq X hX,
        div_lt_div_iff₀
          (by exact_mod_cast Nat.choose_pos (by omega :
            sl_m B - (#X - sl_a B) ≤ n))
          (by exact_mod_cast hn)]
      have h := sl_endpoint_cross_strict hmn hj2 (by omega)
      have h' : (n : ℚ) * (sl_m B).choose (sl_m B - (#X - sl_a B))
          < sl_m B * n.choose (sl_m B - (#X - sl_a B)) := by
        exact_mod_cast h
      push_cast
      linarith [h']
    rw [hratio] at hstrict
    exact lt_irrefl _ hstrict
  have hBcard : #B = sl_m B := by
    have hsum : ∑ X ∈ B, ((sl_m B).choose (#X - sl_a B) : ℚ)⁻¹
        = #B / sl_m B := by
      rw [Finset.sum_congr rfl (g := fun _ => ((sl_m B : ℚ))⁻¹) ?_]
      · rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      · intro X hX
        have : #X - sl_a B = sl_m B - 1 := by
          rw [hcard1 X hX]
          omega
        rw [this]
        have hch : (sl_m B).choose (sl_m B - 1) = sl_m B := by
          have h := Nat.choose_symm (n := sl_m B) (k := 1) (by omega)
          rwa [Nat.choose_one_right] at h
        rw [hch]
    rw [hlym_eq] at hsum
    have hmpos : (sl_m B : ℚ) ≠ 0 := by exact_mod_cast (by omega : sl_m B ≠ 0)
    field_simp at hsum
    exact_mod_cast hsum.symm
  refine ⟨?_, hBcard⟩
  apply Finset.eq_of_subset_of_card_le _ (by
    rw [hBcard]
    have hcard_img : #((Finset.univ \ sl_I B).image (fun i => Finset.univ \ {i}))
        = sl_m B := by
      rw [Finset.card_image_of_injOn, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      · simp only [Finset.card_univ, Fintype.card_fin]
        show n - sl_a B = sl_m B
        omega
      · intro i hi j hj h
        by_contra hne
        have : i ∈ Finset.univ \ {j} := by
          simp [hne]
        have h' : Finset.univ \ {i} = Finset.univ \ {j} := h
        rw [← h'] at this
        simp at this
    rw [hcard_img])
  intro X hX
  -- `X` 余单点：存在 `i ∉ X`，`X = univ \ {i}`，且 `i ∉ I`
  have hXcard := hcard1 X hX
  obtain ⟨i, hi⟩ : ∃ i, i ∉ X := by
    by_contra h
    push Not at h
    have : X = Finset.univ := Finset.eq_univ_of_forall h
    rw [this] at hXcard
    simp at hXcard
    omega
  have hXeq : X = Finset.univ \ {i} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton,
        true_and]
      exact fun h => hi (h ▸ hx)
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
      simp [hXcard]
  rw [hXeq]
  apply Finset.mem_image.mpr
  refine ⟨i, ?_, rfl⟩
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact fun hiI => hi (sl_I_subset hX hiI)

end Sl
