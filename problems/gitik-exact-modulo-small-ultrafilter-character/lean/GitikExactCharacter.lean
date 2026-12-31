import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic

/-!
# Gitik 问题 4：一致超滤子的精确特征与模小特征相等

整题形式化（原文 `PaperProof.md` 全文）：对任意无限基数 `κ = #α` 与 `α` 上的一致
超滤子 `U`（每成员基数均为 `κ`），精确基的最小基数 `χ(U,⊇)` 等于模小基
（`B ⊆* A` 指 `#↥(B \ A) < κ`）的最小基数 `χ(U,⊇*)`。由此两约定下的超滤子数
与特征谱亦相同（点态等式直接蕴含）。

证明完全按原文路线：§1 化归为小集避让族并证 `χ* > κ`（对角分裂）；
正则情形用尾集；奇异情形固定 `ξ < κ` 做正规化分划的序数秩下降
（§2 正规化引理、§3 分划下降引理：或得终局分划，或得有限成员族 `A_α`）；
§4 由两种情形构造避让族，沿共尾列取并。

编码说明：`κ` 以 `#α` 进入；阶段与标签以 `κ.ord.ToType` 的序数索引；
标签为有限历史（初始指标加逆序的 `(阶段, 子指标)` 列表）；`cf(|P|) > ξ`
以等价形式「`ξ` 长的序数列在 `|P|.ord` 中有界」进入（good 细胞），
其否定给出共尾列，正是正规化引理所用。无 sorry、无自定义公理。
-/

open Cardinal Filter Set Ordinal

namespace Gec

variable {α : Type} {U : Ultrafilter α}

/-- 一致超滤子：每成员基数都是 `#α`。 -/
def Uniform (U : Ultrafilter α) : Prop := ∀ A ∈ U, #A = #α

/-- 模小基（原文 `χ*` 的基）。 -/
def AlmostBase (U : Ultrafilter α) (ℬ : Set (Set α)) : Prop :=
  (∀ B ∈ ℬ, B ∈ U) ∧ ∀ A ∈ U, ∃ B ∈ ℬ, #↥(B \ A) < #α

/-- 精确基（原文 `χ` 的基）。 -/
def ExactBase (U : Ultrafilter α) (ℬ : Set (Set α)) : Prop :=
  (∀ B ∈ ℬ, B ∈ U) ∧ ∀ A ∈ U, ∃ B ∈ ℬ, B ⊆ A

/-- 模小特征 `χ(U,⊇*)`。 -/
noncomputable def chiStar (U : Ultrafilter α) : Cardinal :=
  sInf {c | ∃ ℬ, AlmostBase U ℬ ∧ #ℬ = c}

/-- 精确特征 `χ(U,⊇)`。 -/
noncomputable def chi (U : Ultrafilter α) : Cardinal :=
  sInf {c | ∃ ℬ, ExactBase U ℬ ∧ #ℬ = c}

/-! ## 基数算术辅助 -/

/-- 无限基数界下乘积仍在界内。 -/
theorem mul_lt_of_lt {κ a b : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (ha : a < κ) (hb : b < κ) :
    a * b < κ := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simpa using lt_of_lt_of_le aleph0_pos hκ
  rcases eq_or_ne b 0 with rfl | hb0
  · simpa using lt_of_lt_of_le aleph0_pos hκ
  by_cases h : ℵ₀ ≤ a ∧ ℵ₀ ≤ b
  · rw [mul_eq_max h.1 h.2]; exact max_lt ha hb
  push_neg at h
  by_cases ha' : ℵ₀ ≤ a
  · have hb' : b < ℵ₀ := h ha'
    rw [mul_eq_max_of_aleph0_le_left ha' hb0]
    exact max_lt ha (lt_of_lt_of_le hb' hκ)
  · have ha'' : a < ℵ₀ := lt_of_not_ge ha'
    by_cases hb' : ℵ₀ ≤ b
    · rw [mul_eq_max_of_aleph0_le_right ha0 hb']
      exact max_lt (lt_of_lt_of_le ha'' hκ) hb
    · have : a * b < ℵ₀ := by
        obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp ha''
        obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.mp (lt_of_not_ge hb')
        rw [← Nat.cast_mul]
        exact Cardinal.natCast_lt_aleph0
      exact lt_of_lt_of_le this hκ

/-- 无限基数界下和仍在界内。 -/
theorem add_lt_of_lt {κ a b : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (ha : a < κ) (hb : b < κ) :
    a + b < κ := by
  rcases eq_or_ne (max a b) 0 with h | h
  · simp [max_eq_zero] at h; simp [h.1, h.2, lt_of_lt_of_le aleph0_pos hκ]
  calc a + b ≤ max a b + max a b := add_le_add (le_max_left a b) (le_max_right a b)
    _ = 2 * max a b := (two_mul _).symm
    _ < κ := mul_lt_of_lt hκ (lt_of_lt_of_le (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)) hκ) (max_lt ha hb)

/-- 并的基数界：每块 `≤ b` 则并 `≤ #ι * b`。 -/
theorem mk_iUnion_le {ι : Type} {t : ι → Set α} {b : Cardinal}
    (h : ∀ i, #(t i) ≤ b) : #(⋃ i, t i) ≤ #ι * b := by
  rcases eq_or_ne b 0 with rfl | hb
  · have : ∀ i, t i = ∅ := fun i => by
      simpa [Cardinal.mk_eq_zero_iff] using le_antisymm (h i) bot_le
    simp [this]
  -- 每块单射进基数为 b 的类型
  obtain ⟨β, hβ⟩ : ∃ β : Type, #β = b := ⟨b.out, Cardinal.mk_out b⟩
  have inj : ∀ i, ∃ f : t i → β, Function.Injective f := by
    intro i
    have : #(t i) ≤ #β := hβ ▸ h i
    exact ⟨_, (Cardinal.le_def _ _).mp this |>.some.injective⟩
  choose f hf using inj
  have h1 : #(⋃ i, t i) ≤ #(Σ i, t i) :=
    Cardinal.mk_le_of_surjective (f := fun p : Σ i, t i => (⟨p.2.1, mem_iUnion.mpr ⟨p.1, p.2.2⟩⟩ : ⋃ i, t i))
      (fun ⟨x, hx⟩ => by obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact ⟨⟨i, x, hi⟩, rfl⟩)
  refine h1.trans ?_
  calc #(Σ i, t i) ≤ #(ι × β) :=
        Cardinal.mk_le_of_injective (f := fun p : Σ i, t i => (p.1, f p.1 p.2)) (by
          rintro ⟨i, x⟩ ⟨j, y⟩ hxy
          simp only [Prod.mk.injEq] at hxy
          obtain rfl : i = j := hxy.1
          have := hf i hxy.2
          subst this; rfl)
    _ = #ι * b := by rw [Cardinal.mk_prod]; simp [hβ]

/-- 小集的补属于一致超滤子。 -/
theorem compl_mem_of_small (hU : Uniform U) {Y : Set α} (hY : #Y < #α) : Yᶜ ∈ U := by
  rcases Ultrafilter.mem_or_compl_mem U Y with h | h
  · rw [hU Y h] at hY; exact absurd hY (lt_irrefl _)
  · exact h

/-- 阶段指标对应的序数。 -/
noncomputable def ordOf {o : Ordinal} (β : o.ToType) : Ordinal :=
  (Ordinal.ToType.toOrd β).1

theorem ordOf_lt {o : Ordinal} (β : o.ToType) : ordOf β < o :=
  (Ordinal.ToType.toOrd β).2

theorem ordOf_inj {o : Ordinal} : Function.Injective (ordOf (o := o)) :=
  fun _ _ h => Ordinal.ToType.mk.symm.injective (Subtype.ext h)

theorem ordOf_lt_iff {o : Ordinal} {β γ : o.ToType} :
    ordOf β < ordOf γ ↔ β < γ :=
  (Ordinal.ToType.mk.symm.lt_iff_lt).symm

theorem ordOf_le_iff {o : Ordinal} {β γ : o.ToType} :
    ordOf β ≤ ordOf γ ↔ β ≤ γ :=
  (Ordinal.ToType.mk.symm.le_iff_le).symm

@[simp] theorem ordOf_mk {o : Ordinal} (x : Iio o) :
    ordOf (Ordinal.ToType.mk x) = x.1 :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply x)

/-- 序数初段的基数。 -/
theorem mk_Iio_ord {κ : Cardinal.{0}} (β : κ.ord.ToType) :
    #(Iio β) = (ordOf β).card := by
  have e : Iio β ≃ (ordOf β).ToType :=
    { toFun := fun γ => Ordinal.ToType.mk ⟨ordOf γ.1, ordOf_lt_iff.mpr γ.2⟩
      invFun := fun δ =>
        ⟨Ordinal.ToType.mk ⟨ordOf δ, (ordOf_lt δ).trans (ordOf_lt β)⟩, by
          show Ordinal.ToType.mk ⟨ordOf δ, (ordOf_lt δ).trans (ordOf_lt β)⟩ < β
          rw [← ordOf_lt_iff, ordOf_mk]
          exact ordOf_lt δ⟩
      left_inv := fun γ => by
        apply Subtype.ext
        apply ordOf_inj
        simp
      right_inv := fun δ => by
        apply ordOf_inj
        simp }
  rw [Cardinal.mk_congr e, Cardinal.mk_toType]

/-! ## §1：`χ* > κ`（对角分裂） -/

/-- 基数不大且非空时有满射。 -/
theorem exists_surjective_of_mk_le {β γ : Type} [Nonempty β] (h : #β ≤ #γ) :
    ∃ f : γ → β, Function.Surjective f := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def β γ).mp h
  refine ⟨fun x => if h : ∃ b, e b = x then Classical.choose h else Classical.choice inferInstance,
    fun b => ⟨e b, by
      show (if h : ∃ b', e b' = e b then Classical.choose h else Classical.choice inferInstance) = b
      rw [dif_pos ⟨b, rfl⟩]
      have hspec := Classical.choose_spec (⟨b, rfl⟩ : ∃ b', e b' = e b)
      exact e.injective hspec⟩⟩

/-- 模小基的基数严格大于 `κ`。 -/
theorem mk_almostBase_gt (hκ : ℵ₀ ≤ #α) (hU : Uniform U) {ℬ : Set (Set α)}
    (hℬ : AlmostBase U ℬ) : #α < #ℬ := by
  by_contra hle
  push Not at hle
  -- ℬ 非空，取满射与配对等价，使每成员出现 κ 次
  obtain ⟨B₀, hB₀, -⟩ := hℬ.2 univ Filter.univ_mem
  haveI : Nonempty ℬ := ⟨⟨B₀, hB₀⟩⟩
  obtain ⟨φ, hφ⟩ := exists_surjective_of_mk_le
    (β := ℬ) (γ := (#α).ord.ToType) (by rwa [Cardinal.mk_ord_toType])
  have hκ0 : #α ≠ 0 := ne_of_gt (aleph0_pos.trans_le hκ)
  obtain ⟨e⟩ : Nonempty ((#α).ord.ToType ≃ (#α).ord.ToType × (#α).ord.ToType) :=
    Cardinal.eq.mp (by simp [Cardinal.mk_prod, Cardinal.mk_ord_toType, mul_eq_left hκ le_rfl hκ0])
  -- 第 β 步要分裂的成员
  set B : (#α).ord.ToType → Set α := fun β => (φ (e β).1).1 with hB
  have hBU : ∀ β, B β ∈ U := fun β => hℬ.1 _ (φ (e β).1).2
  have hBcard : ∀ β, #(B β) = #α := fun β => hU _ (hBU β)
  -- 每步在 B β 中取两个新点（超限递归）
  have hex : ∀ (β : (#α).ord.ToType) (rec : ∀ γ < β, α × α),
      ∃ p : α × α, p.1 ∈ B β ∧ p.2 ∈ B β ∧ p.1 ≠ p.2 ∧
        ∀ γ (hγ : γ < β), p.1 ≠ (rec γ hγ).1 ∧ p.1 ≠ (rec γ hγ).2 ∧
          p.2 ≠ (rec γ hγ).1 ∧ p.2 ≠ (rec γ hγ).2 := by
    intro β rec
    set used : Set α := ⋃ γ : Iio β, ({(rec γ.1 γ.2).1, (rec γ.1 γ.2).2} : Set α) with hused
    have husedcard : #used < #α := by
      refine lt_of_le_of_lt (mk_iUnion_le (t := fun γ : Iio β =>
        ({(rec γ.1 γ.2).1, (rec γ.1 γ.2).2} : Set α)) (b := 2) fun γ => ?_) ?_
      · calc #({(rec γ.1 γ.2).1, (rec γ.1 γ.2).2} : Set α)
            ≤ #({(rec γ.1 γ.2).2} : Set α) + 1 := Cardinal.mk_insert_le
          _ = 2 := by norm_num
      · rw [mk_Iio_ord]
        exact mul_lt_of_lt hκ (Cardinal.lt_ord.mp (ordOf_lt β))
          (lt_of_lt_of_le (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 2)) hκ)
    obtain ⟨x, hxB, hxused⟩ : ∃ x ∈ B β, x ∉ used := by
      by_contra hcon
      push Not at hcon
      exact absurd (hBcard β ▸ Cardinal.mk_le_mk_of_subset hcon) (not_le.mpr husedcard)
    have husedx : #(↥(used ∪ {x})) < #α :=
      lt_of_le_of_lt (Cardinal.mk_union_le used {x})
        (add_lt_of_lt hκ husedcard (by simpa using lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ))
    obtain ⟨y, hyB, hyused⟩ : ∃ y ∈ B β, y ∉ used ∪ {x} := by
      by_contra hcon
      push Not at hcon
      exact absurd (hBcard β ▸ Cardinal.mk_le_mk_of_subset hcon) (not_le.mpr husedx)
    refine ⟨(x, y), hxB, hyB, fun h => hyused (Or.inr (Set.mem_singleton_iff.mpr h.symm)), fun γ hγ => ?_⟩
    have hmem : ∀ z ∈ ({(rec γ hγ).1, (rec γ hγ).2} : Set α), z ∈ used :=
      fun z hz => mem_iUnion.mpr ⟨⟨γ, hγ⟩, hz⟩
    refine ⟨fun h => hxused (by rw [show x = (rec γ hγ).1 from h]; exact hmem _ (by simp)),
      fun h => hxused (by rw [show x = (rec γ hγ).2 from h]; exact hmem _ (by simp)),
      fun h => hyused (Or.inl (by rw [show y = (rec γ hγ).1 from h]; exact hmem _ (by simp))),
      fun h => hyused (Or.inl (by rw [show y = (rec γ hγ).2 from h]; exact hmem _ (by simp)))⟩
  set p : (#α).ord.ToType → α × α :=
    WellFounded.fix (inferInstanceAs (WellFounded ((· < ·) : (#α).ord.ToType → (#α).ord.ToType → Prop))) (fun β rec => Classical.choose (hex β rec)) with hp
  have hpspec : ∀ β, (p β).1 ∈ B β ∧ (p β).2 ∈ B β ∧ (p β).1 ≠ (p β).2 ∧
      ∀ γ < β, (p β).1 ≠ (p γ).1 ∧ (p β).1 ≠ (p γ).2 ∧
        (p β).2 ≠ (p γ).1 ∧ (p β).2 ≠ (p γ).2 := by
    intro β
    rw [hp, WellFounded.fix_eq]
    exact Classical.choose_spec (hex β _)
  -- 分裂集 S：每 B∈ℬ 的两侧基数都是 κ
  set S : Set α := range fun β => (p β).1 with hS
  have hsplit : ∀ C ∈ ℬ, #(↥(C \ S)) = #α ∧ #(↥(S ∩ C)) = #α := by
    intro C hC
    obtain ⟨i, hi⟩ := hφ ⟨C, hC⟩
    -- 指标 β_j = e.symm (i, j) 处 B 恰为 C
    set βj : (#α).ord.ToType → (#α).ord.ToType := fun j => e.symm (i, j) with hβj
    have hBβj : ∀ j, B (βj j) = C := by
      intro j
      have : φ (e (βj j)).1 = ⟨C, hC⟩ := by simp [hβj, hi]
      exact congrArg Subtype.val this
    have hβj_inj : Function.Injective βj :=
      fun j₁ j₂ h => by
        have := congrArg e h
        simp [hβj] at this
        exact this
    have hne : ∀ {β γ : (#α).ord.ToType}, β ≠ γ →
        (p β).1 ≠ (p γ).1 ∧ (p β).2 ≠ (p γ).2 ∧ (p β).2 ≠ (p γ).1 := by
      intro β γ hβγ
      rcases lt_trichotomy β γ with h | h | h
      · obtain ⟨h1, h2, h3, h4⟩ := (hpspec γ).2.2.2 β h
        exact ⟨fun hh => h1 hh.symm, fun hh => h4 hh.symm, fun hh => h2 hh.symm⟩
      · exact absurd h hβγ
      · obtain ⟨h1, h2, h3, h4⟩ := (hpspec β).2.2.2 γ h
        exact ⟨h1, h4, h3⟩
    constructor
    · apply le_antisymm (Cardinal.mk_le_of_injective Subtype.val_injective)
      calc #α = #((#α).ord.ToType) := (Cardinal.mk_ord_toType _).symm
        _ ≤ #(↥(C \ S)) := Cardinal.mk_le_of_injective
            (f := fun j => (⟨(p (βj j)).2, hBβj j ▸ (hpspec (βj j)).2.1, by
              rintro ⟨γ, hγ⟩
              change (p γ).1 = (p (βj j)).2 at hγ
              rcases eq_or_ne γ (βj j) with rfl | hne'
              · exact (hpspec (βj j)).2.2.1 hγ
              · exact (hne (Ne.symm hne')).2.2 hγ.symm⟩ : ↥(C \ S))) (by
            intro j₁ j₂ h
            by_contra hne'
            exact (hne (fun hh => hne' (hβj_inj hh))).2.1 (Subtype.ext_iff.mp h))
    · apply le_antisymm (Cardinal.mk_le_of_injective Subtype.val_injective)
      calc #α = #((#α).ord.ToType) := (Cardinal.mk_ord_toType _).symm
        _ ≤ #(↥(S ∩ C)) := Cardinal.mk_le_of_injective
            (f := fun j => (⟨(p (βj j)).1, ⟨βj j, rfl⟩, hBβj j ▸ (hpspec (βj j)).1⟩ : ↥(S ∩ C))) (by
            intro j₁ j₂ h
            by_contra hne'
            exact (hne (fun hh => hne' (hβj_inj hh))).1 (Subtype.ext_iff.mp h))
  rcases Ultrafilter.mem_or_compl_mem U S with hSU | hSU
  · obtain ⟨C, hC, hsmall⟩ := hℬ.2 S hSU
    rw [(hsplit C hC).1] at hsmall
    exact lt_irrefl _ hsmall
  · obtain ⟨C, hC, hsmall⟩ := hℬ.2 Sᶜ hSU
    have heq : C \ Sᶜ = S ∩ C := by ext x; simp [and_comm]
    rw [heq, (hsplit C hC).2] at hsmall
    exact lt_irrefl _ hsmall

/-! ## §2：正规化引理 -/

/-- good：`ξ < μ` 且 `ξ` 长序数列在 `μ.ord` 中有界（即 `cf μ > ξ`）。 -/
def Good (ξ μ : Cardinal.{0}) : Prop :=
  ξ < μ ∧ ∀ f : ξ.ord.ToType → μ.ord.ToType, ∃ b, ∀ i, f i < b

/-- 正规：小（`≤ ξ`）或 good。 -/
def Normalized (ξ μ : Cardinal.{0}) : Prop := μ ≤ ξ ∨ Good ξ μ

theorem nonempty_ord_toType {κ : Cardinal.{0}} (h : 0 < κ) : Nonempty κ.ord.ToType :=
  ⟨Ordinal.ToType.mk ⟨0, Cardinal.lt_ord.mpr (by rw [Ordinal.card_zero]; exact h)⟩⟩

/-- 正规化引理：非空集可分划为至多 `ξ` 个正规细胞（以指标函数给出）。 -/
theorem normalize {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ) :
    ∀ (β : Type) (S : Set β), S.Nonempty →
      ∃ j : S → ξ.ord.ToType, ∀ t, (∃ x : S, j x = t) →
        Normalized ξ #{x : S | j x = t} ∧ #{x : S | j x = t} ≤ #S := by
  have hξ0 : Nonempty ξ.ord.ToType := nonempty_ord_toType (aleph0_pos.trans_le hξ)
  -- 对 #S 强归纳
  suffices key : ∀ μ : Cardinal.{0}, ∀ (β : Type) (S : Set β), #S = μ → S.Nonempty →
      ∃ j : S → ξ.ord.ToType, ∀ t, (∃ x : S, j x = t) →
        Normalized ξ #{x : S | j x = t} ∧ #{x : S | j x = t} ≤ #S from
    fun β S hS => key #S β S rfl hS
  intro μ
  induction μ using WellFoundedLT.induction with
  | _ μ ih =>
    intro β S hSμ hS
    by_cases hnorm : Normalized ξ μ
    · -- 已正规：单细胞
      refine ⟨fun _ => Classical.choice hξ0, fun t ⟨x, hx⟩ => ?_⟩
      have ht : t = Classical.choice hξ0 := hx.symm
      subst ht
      have hfib : {x : S | (fun _ => Classical.choice hξ0) x = Classical.choice hξ0} = (univ : Set S) := by
        ext x; simp
      rw [hfib]
      constructor
      · simpa [hSμ] using hnorm
      · simp
    · -- 未正规：μ > ξ 且有共尾列 f
      have hμξ : ξ < μ := lt_of_not_ge fun h => hnorm (Or.inl h)
      have hnotgood : ¬ ∀ f : ξ.ord.ToType → μ.ord.ToType, ∃ b, ∀ i, f i < b :=
        fun h => hnorm (Or.inr ⟨hμξ, h⟩)
      push Not at hnotgood
      obtain ⟨f, hf⟩ := hnotgood
      -- S 与 μ.ord.ToType 等势，按 f 分块
      obtain ⟨e⟩ : Nonempty (S ≃ μ.ord.ToType) :=
        Cardinal.eq.mp (by rw [hSμ, Cardinal.mk_ord_toType])
      have hleast : ∀ x : S, ∃ i : ξ.ord.ToType, e x < f i ∧
          ∀ i', e x < f i' → i ≤ i' := by
        intro x
        have hne : {i : ξ.ord.ToType | e x < f i}.Nonempty := by
          obtain ⟨i, hi⟩ := hf (Ordinal.ToType.mk ⟨ordOf (e x) + 1, Cardinal.lt_ord.mpr (by
            rw [Ordinal.card_add_one]
            exact add_lt_of_lt (hξ.trans hμξ.le) (Cardinal.lt_ord.mp (ordOf_lt _))
              (lt_of_lt_of_le Cardinal.one_lt_aleph0 (hξ.trans hμξ.le)))⟩)
          refine ⟨i, ?_⟩
          show e x < f i
          rw [← ordOf_lt_iff]
          have hi' : ordOf (e x) + 1 ≤ ordOf (f i) := by
            have hle : ¬ ordOf (f i) < ordOf (e x) + 1 := by
              intro hlt
              have hlt' : f i < Ordinal.ToType.mk ⟨ordOf (e x) + 1, Cardinal.lt_ord.mpr (by
                  rw [Ordinal.card_add_one]
                  exact add_lt_of_lt (hξ.trans hμξ.le) (Cardinal.lt_ord.mp (ordOf_lt _))
                    (lt_of_lt_of_le Cardinal.one_lt_aleph0 (hξ.trans hμξ.le)))⟩ :=
                ordOf_lt_iff.mp (by simpa using hlt)
              exact not_lt.mpr hi hlt'
            exact le_of_not_gt hle
          exact lt_of_lt_of_le (by simpa using Order.lt_succ (ordOf (e x))) hi'
        obtain ⟨i, hi, hmin⟩ := (WellFoundedRelation.wf (α := ξ.ord.ToType)).has_min _ hne
        exact ⟨i, hi, fun i' hi' => le_of_not_gt (hmin i' hi')⟩
      choose pc hpc hpcmin using hleast
      -- 每块基数 < μ
      have hpiece : ∀ i, #{x : S | pc x = i} < μ := by
        intro i
        calc #{x : S | pc x = i} ≤ #(Iio (f i)) :=
              Cardinal.mk_le_of_injective
                (f := fun x : {x : S | pc x = i} => (⟨e x.1, by have h := hpc x.1; rwa [x.2] at h⟩ : Iio (f i)))
                (fun x y h => Subtype.ext (e.injective (Subtype.ext_iff.mp h)))
          _ = (ordOf (f i)).card := mk_Iio_ord _
          _ < μ := Cardinal.lt_ord.mp (ordOf_lt _)
      -- 每块递归正规化
      have hrec : ∀ i, ∃ j : {x : S | pc x = i} → ξ.ord.ToType,
          ∀ t, (∃ x, j x = t) → Normalized ξ #{x | j x = t} ∧
            #{x | j x = t} ≤ #{x : S | pc x = i} := by
        intro i
        by_cases hne : ({x : S | pc x = i} : Set S).Nonempty
        · exact ih _ (hpiece i) S _ rfl hne
        · exact ⟨fun _ => Classical.choice hξ0, fun t ⟨x, _⟩ =>
            absurd ⟨x.1, x.2⟩ hne⟩
      choose jj hjj using hrec
      -- 把块内指标延拓到整个 S，避免依赖传输
      classical
      set J : ξ.ord.ToType → S → ξ.ord.ToType :=
        fun i x => if h : pc x = i then jj i ⟨x, h⟩ else Classical.choice hξ0 with hJ
      -- 合并指标：ξ × ξ ≃ ξ
      obtain ⟨e2⟩ : Nonempty (ξ.ord.ToType × ξ.ord.ToType ≃ ξ.ord.ToType) :=
        Cardinal.eq.mp (by rw [Cardinal.mk_prod]; simp [mul_eq_left hξ le_rfl
          (ne_of_gt (aleph0_pos.trans_le hξ))])
      refine ⟨fun x => e2 (pc x, J (pc x) x), fun t ⟨x₀, hx₀⟩ => ?_⟩
      obtain ⟨i, k, ht⟩ : ∃ i k : ξ.ord.ToType, e2 (i, k) = t :=
        ⟨(e2.symm t).1, (e2.symm t).2, by simp⟩
      -- 纤维基数等于块内纤维基数
      have hfib_eq : #{x : S | e2 (pc x, J (pc x) x) = t} =
          #{y : {x : S | pc x = i} | jj i y = k} := by
        apply le_antisymm
        · refine Cardinal.mk_le_of_injective
            (f := fun x : {x : S | e2 (pc x, J (pc x) x) = t} =>
              (⟨⟨x.1, ?_⟩, ?_⟩ : {y : {x : S | pc x = i} | jj i y = k})) ?_
          · have h : e2 (pc x.1, J (pc x.1) x.1) = e2 (i, k) := x.2.trans ht.symm
            exact (Prod.ext_iff.mp (e2.injective h)).1
          · have h : e2 (pc x.1, J (pc x.1) x.1) = e2 (i, k) := x.2.trans ht.symm
            have h1 : pc x.1 = i := (Prod.ext_iff.mp (e2.injective h)).1
            have h2 : J (pc x.1) x.1 = k := (Prod.ext_iff.mp (e2.injective h)).2
            rw [h1] at h2
            have hJ' : J i x.1 = jj i ⟨x.1, h1⟩ := dif_pos h1
            rw [hJ'] at h2
            exact h2
          · intro x y h
            have h1 := congrArg (fun z : {y : {x : S | pc x = i} | jj i y = k} => z.1.1) h
            exact Subtype.ext h1
        · refine Cardinal.mk_le_of_injective
            (f := fun y : {y : {x : S | pc x = i} | jj i y = k} =>
              (⟨y.1.1, ?_⟩ : {x : S | e2 (pc x, J (pc x) x) = t})) ?_
          · show e2 (pc y.1.1, J (pc y.1.1) y.1.1) = t
            rw [← ht, y.1.2]
            congr 1
            refine Prod.ext rfl ?_
            have hJ' : J i y.1.1 = jj i ⟨y.1.1, y.1.2⟩ := dif_pos y.1.2
            rw [hJ']
            exact y.2
          · intro x y h
            have h1 := congrArg (fun z : {x : S | e2 (pc x, J (pc x) x) = t} => z.1) h
            exact Subtype.ext (Subtype.ext h1)
      have hne : ∃ y : {x : S | pc x = i}, jj i y = k := by
        have h : e2 (pc x₀, J (pc x₀) x₀) = e2 (i, k) := hx₀.trans ht.symm
        have h1 : pc x₀ = i := (Prod.ext_iff.mp (e2.injective h)).1
        have h2 : J (pc x₀) x₀ = k := (Prod.ext_iff.mp (e2.injective h)).2
        rw [h1] at h2
        refine ⟨⟨x₀, h1⟩, ?_⟩
        have hJ' : J i x₀ = jj i ⟨x₀, h1⟩ := dif_pos h1
        rw [hJ'] at h2
        exact h2
      obtain ⟨hnorm', hle'⟩ := hjj i k hne
      constructor
      · rwa [hfib_eq]
      · rw [hfib_eq]
        refine hle'.trans ?_
        calc #{x : S | pc x = i} ≤ #(univ : Set S) := Cardinal.mk_le_mk_of_subset (subset_univ _)
          _ = #S := by simp


/-! ## §3：分划下降引理的编码

标签是有限历史：初始指标、初始子指标、逆序的 `(阶段序数, 子指标)` 列表。
细胞即标签的纤维，秩即纤维基数。 -/

/-- 标签（有限历史）。 -/
abbrev Hist (α : Type) (ι0 : Type) (ξ : Cardinal.{0}) : Type :=
  ι0 × ξ.ord.ToType × List ((#α).ord.ToType × ξ.ord.ToType)

/-- 点 `x` 所在细胞的秩。 -/
def rankOf {ι0 : Type} {ξ : Cardinal.{0}} (label : α → Hist α ι0 ξ) (x : α) : Cardinal :=
  #{y | label y = label x}

/-- 终局分划：每种 good 细胞尾集都属于 `U`。 -/
def Terminal {ι0 : Type} {ξ : Cardinal.{0}} (U : Ultrafilter α)
    (label : α → Hist α ι0 ξ) (pos : α → Ordinal) : Prop :=
  ∀ g : Hist α ι0 ξ → Ordinal,
    (∀ x, Good ξ (rankOf label x) → g (label x) < (rankOf label x).ord) →
    {x | Good ξ (rankOf label x) ∧ g (label x) ≤ pos x} ∈ U

/-- 标签在阶段 `γ` 的截断。 -/
noncomputable def trunc {ι0 : Type} {ξ : Cardinal.{0}} (γ : (#α).ord.ToType)
    (h : Hist α ι0 ξ) : Hist α ι0 ξ :=
  (h.1, h.2.1, List.filter (fun e : (#α).ord.ToType × ξ.ord.ToType => decide (e.1 ≤ γ)) h.2.2)

/-- 每细胞内取位置函数：`pos x < (rank).ord` 且在纤维上单射。 -/
theorem exists_pos {ι0 : Type} {ξ : Cardinal.{0}} (label : α → Hist α ι0 ξ) :
    ∃ pos : α → Ordinal, (∀ x, pos x < (rankOf label x).ord) ∧
      ∀ x y, label y = label x → pos y = pos x → y = x := by
  have hex : ∀ h : Hist α ι0 ξ, ∃ f : {y | label y = h} → (#{y | label y = h}).ord.ToType,
      Function.Injective f := by
    intro h
    obtain ⟨e⟩ : Nonempty ({y | label y = h} ≃ (#{y | label y = h}).ord.ToType) :=
      Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType])
    exact ⟨e, e.injective⟩
  choose f hf using hex
  refine ⟨fun x => ordOf (f (label x) ⟨x, rfl⟩), fun x => ordOf_lt _, ?_⟩
  intro x y hlabel hpos
  have h1 : f (label x) ⟨y, hlabel⟩ = f (label x) ⟨x, rfl⟩ := by
    apply ordOf_inj
    have h2 : ordOf (f (label y) ⟨y, rfl⟩) = ordOf (f (label x) ⟨x, rfl⟩) := hpos
    have hP : ∀ hh : label y = label x,
        ordOf (f (label x) ⟨y, hh⟩) = ordOf (f (label x) ⟨y, hlabel⟩) := fun hh => rfl
    have h3 : ordOf (f (label y) ⟨y, rfl⟩) = ordOf (f (label x) ⟨y, hlabel⟩) :=
      Eq.mp (congrArg (fun h => ∀ hh : label y = h,
        ordOf (f h ⟨y, hh⟩) = ordOf (f (label x) ⟨y, hlabel⟩)) hlabel.symm) hP rfl
    rw [h3] at h2
    exact h2
  exact Subtype.ext_iff.mp (hf (label x) h1)

/-- 选定的位置函数。 -/
noncomputable def choosePos {ι0 : Type} {ξ : Cardinal.{0}} (label : α → Hist α ι0 ξ) :
    α → Ordinal :=
  Classical.choose (exists_pos label)

theorem choosePos_spec {ι0 : Type} {ξ : Cardinal.{0}} (label : α → Hist α ι0 ξ) :
    (∀ x, choosePos label x < (rankOf label x).ord) ∧
      ∀ x y, label y = label x → choosePos label y = choosePos label x → y = x :=
  Classical.choose_spec (exists_pos label)

/-- 非终局时选定的截断函数 `g`（终局时任意）。 -/
theorem exists_g {ι0 : Type} {ξ : Cardinal.{0}} (label : α → Hist α ι0 ξ)
    (pos : α → Ordinal) :
    ∃ g : Hist α ι0 ξ → Ordinal,
      (∀ x, Good ξ (rankOf label x) → g (label x) < (rankOf label x).ord) ∧
      (¬ Terminal U label pos →
        {x | Good ξ (rankOf label x) ∧ g (label x) ≤ pos x} ∉ U) := by
  by_cases hterm : Terminal U label pos
  · exact ⟨fun _ => 0, fun x hx => by
      rw [Cardinal.lt_ord, Ordinal.card_zero]
      exact bot_le.trans_lt hx.1, fun h => absurd hterm h⟩
  · unfold Terminal at hterm
    push Not at hterm
    obtain ⟨g, hg, htail⟩ := hterm
    exact ⟨g, hg, fun _ => htail⟩

/-- 选定的截断函数。 -/
noncomputable def chooseG {ι0 : Type} {ξ : Cardinal.{0}} (label : α → Hist α ι0 ξ)
    (pos : α → Ordinal) : Hist α ι0 ξ → Ordinal :=
  Classical.choose (exists_g (U := U) label pos)

theorem chooseG_spec {ι0 : Type} {ξ : Cardinal.{0}} (label : α → Hist α ι0 ξ)
    (pos : α → Ordinal) :
    (∀ x, Good ξ (rankOf label x) → chooseG (U := U) label pos (label x) <
        (rankOf label x).ord) ∧
      (¬ Terminal U label pos →
        {x | Good ξ (rankOf label x) ∧ chooseG (U := U) label pos (label x) ≤ pos x} ∉ U) :=
  Classical.choose_spec (exists_g (U := U) label pos)

/-- 正规化指标函数的选择（空集时任意）。 -/
noncomputable def normalizeChoice {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ) (S : Set α) :
    S → ξ.ord.ToType :=
  @dite _ S.Nonempty (Classical.propDecidable _)
    (fun h => Classical.choose (normalize hξ α S h))
    (fun _ => fun _ => Classical.choice (nonempty_ord_toType (aleph0_pos.trans_le hξ)))

theorem normalizeChoice_spec {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ) {S : Set α}
    (hS : S.Nonempty) (t : ξ.ord.ToType) (hne : ∃ x : S, normalizeChoice hξ S x = t) :
    Normalized ξ #{x : S | normalizeChoice hξ S x = t} ∧
      #{x : S | normalizeChoice hξ S x = t} ≤ #S := by
  unfold normalizeChoice at hne ⊢
  rw [dif_pos hS] at hne ⊢
  exact Classical.choose_spec (normalize hξ α S hS) t hne

/-- 初始分划：按共尾列分块后逐块正规化。 -/
theorem exists_initialLabel {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    (hκ : ℵ₀ ≤ #α) (f0 : ι0 → (#α).ord.ToType) (hf0 : ∀ b, ∃ i, b ≤ f0 i) :
    ∃ label : α → Hist α ι0 ξ, ∀ x, rankOf label x < #α ∧
      Normalized ξ (rankOf label x) ∧ (label x).2.2 = [] := by
  obtain ⟨eα⟩ : Nonempty (α ≃ (#α).ord.ToType) :=
    Cardinal.eq.mp (by rw [Cardinal.mk_ord_toType])
  -- 每点选一块使 eα x ≤ f0 i
  have hpc : ∀ x : α, ∃ i, eα x ≤ f0 i := fun x => hf0 (eα x)
  choose pc hpc using hpc
  -- 块大小 < κ
  have hpiece : ∀ i, #{x | pc x = i} < #α := by
    intro i
    calc #{x | pc x = i} ≤ #(Iic (f0 i)) :=
          Cardinal.mk_le_of_injective
            (f := fun x : {x | pc x = i} => (⟨eα x.1, by show eα x.1 ≤ f0 i; have h := hpc x.1; rwa [x.2] at h⟩ : Iic (f0 i)))
            (fun x y h => Subtype.ext (eα.injective (Subtype.ext_iff.mp h)))
      _ ≤ (ordOf (f0 i) + 1).card := by
          rw [← Cardinal.mk_toType]
          refine Cardinal.mk_le_of_injective
            (f := fun β : Iic (f0 i) => Ordinal.ToType.mk ⟨ordOf β.1,
              lt_of_le_of_lt (ordOf_le_iff.mpr β.2)
                (by simpa using Order.lt_succ (ordOf (f0 i)))⟩) ?_
          intro β γ h
          apply Subtype.ext
          apply ordOf_inj
          have h1 := congrArg ordOf h
          simpa using h1
      _ < #α := by
          rw [Ordinal.card_add_one]
          exact add_lt_of_lt hκ (Cardinal.lt_ord.mp (ordOf_lt _))
            (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ)
  -- 逐块正规化指标延拓
  classical
  set J0 : ι0 → α → ξ.ord.ToType := fun i x =>
    if h : pc x = i then normalizeChoice hξ {x | pc x = i} ⟨x, h⟩
    else Classical.choice (nonempty_ord_toType (aleph0_pos.trans_le hξ)) with hJ0
  refine ⟨fun x => (pc x, J0 (pc x) x, []), fun x => ?_⟩
  -- 纤维即块内正规化纤维
  have hfib : rankOf (fun x => (pc x, J0 (pc x) x, [])) x =
      #{y : {y | pc y = pc x} | normalizeChoice hξ {y | pc y = pc x} y = J0 (pc x) x} := by
    apply le_antisymm
    · have key1 : ∀ y : {y | (pc y, J0 (pc y) y, ([] : List ((#α).ord.ToType × ξ.ord.ToType))) =
            (pc x, J0 (pc x) x, [])}, pc y.1 = pc x :=
        fun y => (Prod.ext_iff.mp y.2).1
      have key2 : ∀ y : {y | (pc y, J0 (pc y) y, ([] : List ((#α).ord.ToType × ξ.ord.ToType))) =
            (pc x, J0 (pc x) x, [])},
          normalizeChoice hξ {y | pc y = pc x} (⟨y.1, show y.1 ∈ {y | pc y = pc x} from key1 y⟩ : {y | pc y = pc x}) = J0 (pc x) x := by
        intro y
        have h2 : J0 (pc y.1) y.1 = J0 (pc x) x :=
          (Prod.ext_iff.mp (Prod.ext_iff.mp y.2).2).1
        rw [key1 y] at h2
        have hJ' : J0 (pc x) y.1 =
            normalizeChoice hξ {y | pc y = pc x} (⟨y.1, show y.1 ∈ {y | pc y = pc x} from key1 y⟩ : {y | pc y = pc x}) :=
          dif_pos (key1 y)
        rw [hJ'] at h2
        exact h2
      refine Cardinal.mk_le_of_injective
        (f := fun y => (⟨(⟨y.1, show y.1 ∈ {y | pc y = pc x} from key1 y⟩ : {y | pc y = pc x}), key2 y⟩ :
          {y : {y | pc y = pc x} | normalizeChoice hξ {y | pc y = pc x} y = J0 (pc x) x})) ?_
      intro y z h
      have h1 := congrArg (fun w : {y : {y | pc y = pc x} |
          normalizeChoice hξ {y | pc y = pc x} y = J0 (pc x) x} => w.1.1) h
      exact Subtype.ext h1
    · have key : ∀ y : {y : {y | pc y = pc x} |
            normalizeChoice hξ {y | pc y = pc x} y = J0 (pc x) x},
          (pc y.1.1, J0 (pc y.1.1) y.1.1, ([] : List ((#α).ord.ToType × ξ.ord.ToType))) =
            (pc x, J0 (pc x) x, []) := by
        intro y
        refine Prod.ext (show pc y.1.1 = pc x from y.1.2) (Prod.ext ?_ rfl)
        rw [show pc y.1.1 = pc x from y.1.2]
        have hJ' : J0 (pc x) y.1.1 =
            normalizeChoice hξ {y | pc y = pc x} (⟨y.1.1, y.1.2⟩ : {y | pc y = pc x}) :=
          dif_pos y.1.2
        rw [hJ']
        exact y.2
      refine Cardinal.mk_le_of_injective
        (f := fun y => (⟨y.1.1, key y⟩ :
          {y | (pc y, J0 (pc y) y, ([] : List ((#α).ord.ToType × ξ.ord.ToType))) =
            (pc x, J0 (pc x) x, [])})) ?_
      intro y z h
      have h1 := congrArg (fun w : {y | (pc y, J0 (pc y) y,
          ([] : List ((#α).ord.ToType × ξ.ord.ToType))) = (pc x, J0 (pc x) x, [])} => w.1) h
      exact Subtype.ext (Subtype.ext h1)
  have hne : ∃ y : {y | pc y = pc x},
      normalizeChoice hξ {y | pc y = pc x} y = J0 (pc x) x :=
    ⟨⟨x, rfl⟩, by
      show normalizeChoice hξ {y | pc y = pc x} ⟨x, rfl⟩ = J0 (pc x) x
      rw [hJ0]
      show normalizeChoice hξ {y | pc y = pc x} ⟨x, rfl⟩ =
        (if h : pc x = pc x then normalizeChoice hξ {y | pc y = pc x} ⟨x, h⟩
         else Classical.choice (nonempty_ord_toType (aleph0_pos.trans_le hξ)))
      rw [dif_pos rfl]⟩
  obtain ⟨hnorm, hle⟩ := normalizeChoice_spec hξ ⟨x, rfl⟩ _ hne
  refine ⟨?_, ?_, rfl⟩
  · rw [hfib]; exact lt_of_le_of_lt hle (hpiece (pc x))
  · rwa [hfib]


/-- 标签相同则秩相同。 -/
theorem rankOf_eq_of_label_eq {ι0 : Type} {ξ : Cardinal.{0}} {label : α → Hist α ι0 ξ}
    {x y : α} (h : label y = label x) : rankOf label y = rankOf label x := by
  unfold rankOf; rw [h]

/-- 细胞内初始段的正规化指标（延拓到全集）。 -/
noncomputable def Jh {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    (label : α → Hist α ι0 ξ) (pos : α → Ordinal) (g : Hist α ι0 ξ → Ordinal)
    (h : Hist α ι0 ξ) (x : α) : ξ.ord.ToType :=
  @dite _ (x ∈ {y | label y = h ∧ pos y < g h}) (Classical.propDecidable _)
    (fun hx => normalizeChoice hξ {y | label y = h ∧ pos y < g h} ⟨x, hx⟩)
    (fun _ => Classical.choice (nonempty_ord_toType (aleph0_pos.trans_le hξ)))

/-- 后继步标签：`A_α` 中的点换新标签（追加阶段戳），其余不变。 -/
noncomputable def succLabel {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    (β : (#α).ord.ToType) (label : α → Hist α ι0 ξ) (pos : α → Ordinal)
    (g : Hist α ι0 ξ → Ordinal) : α → Hist α ι0 ξ :=
  fun x => @ite _ (Good ξ (rankOf label x) ∧ pos x < g (label x))
    (Classical.propDecidable _)
    ((label x).1, (label x).2.1, (β, Jh hξ label pos g (label x) x) :: (label x).2.2)
    (label x)

/-- 后继步纤维分析。 -/
theorem succLabel_spec {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    {β γ : (#α).ord.ToType} (hβγ : γ < β) {label : α → Hist α ι0 ξ}
    {pos : α → Ordinal} {g : Hist α ι0 ξ → Ordinal}
    (hA : ∀ x, rankOf label x < #α ∧ Normalized ξ (rankOf label x))
    (hC : ∀ x, (∀ e ∈ (label x).2.2, e.1 ≤ γ) ∧
      (label x).2.2.Pairwise (fun a b => b.1 < a.1))
    (hg : ∀ x, Good ξ (rankOf label x) → g (label x) < (rankOf label x).ord)
    (hpos : ∀ x y, label y = label x → pos y = pos x → y = x) (x : α) :
    rankOf (succLabel hξ β label pos g) x ≤ rankOf label x ∧
    ((Good ξ (rankOf label x) ∧ pos x < g (label x)) →
      rankOf (succLabel hξ β label pos g) x < rankOf label x) ∧
    rankOf (succLabel hξ β label pos g) x < #α ∧
    Normalized ξ (rankOf (succLabel hξ β label pos g) x) ∧
    (∀ e ∈ (succLabel hξ β label pos g x).2.2, e.1 ≤ β) ∧
    (succLabel hξ β label pos g x).2.2.Pairwise (fun a b => b.1 < a.1) ∧
    (succLabel hξ β label pos g x).1 = (label x).1 ∧
    (succLabel hξ β label pos g x).2.1 = (label x).2.1 ∧
    (¬ (Good ξ (rankOf label x) ∧ pos x < g (label x)) →
      succLabel hξ β label pos g x = label x) ∧
    (¬ (Good ξ (rankOf label x) ∧ pos x < g (label x)) →
      rankOf (succLabel hξ β label pos g) x = rankOf label x) := by
  classical
  set label' := succLabel hξ β label pos g with hlabel'
  have hmem : ∀ y, label' y = @ite _ (Good ξ (rankOf label y) ∧ pos y < g (label y))
      (Classical.propDecidable _)
      ((label y).1, (label y).2.1, (β, Jh hξ label pos g (label y) y) :: (label y).2.2)
      (label y) := fun y => rfl
  by_cases hx : Good ξ (rankOf label x) ∧ pos x < g (label x)
  · -- x ∈ A_α：纤维即初始段内的正规化纤维
    have hlabel'x : label' x =
        ((label x).1, (label x).2.1, (β, Jh hξ label pos g (label x) x) :: (label x).2.2) := by
      rw [hmem x, if_pos hx]
    set I : Set α := {y | label y = label x ∧ pos y < g (label x)} with hI
    have hxI : x ∈ I := ⟨rfl, hx.2⟩
    have hJx : Jh hξ label pos g (label x) x = normalizeChoice hξ I ⟨x, hxI⟩ := dif_pos hxI
    have hIcard : #I ≤ (g (label x)).card := by
      calc #I ≤ #(g (label x)).ToType :=
            Cardinal.mk_le_of_injective
              (f := fun y : I => Ordinal.ToType.mk ⟨pos y.1, y.2.2⟩)
              (fun y z h => Subtype.ext (hpos z.1 y.1 (y.2.1.trans z.2.1.symm) (by
                have h1 := congrArg ordOf h
                simpa using h1)))
        _ = (g (label x)).card := Cardinal.mk_toType _
    have hgcard : (g (label x)).card < rankOf label x :=
      Cardinal.lt_ord.mp (hg x hx.1)
    have hfib : rankOf label' x =
        #{y : I | normalizeChoice hξ I y = Jh hξ label pos g (label x) x} := by
      apply le_antisymm
      · have key : ∀ y : {y | label' y = label' x}, y.1 ∈ I ∧
            normalizeChoice hξ I ⟨y.1, by
              have hy : Good ξ (rankOf label y.1) ∧ pos y.1 < g (label y.1) := by
                by_contra hcon
                have h1 : label' y.1 = label y.1 := by rw [hmem, if_neg hcon]
                have hy2 : label' y.1 = label' x := y.2
                have hy2 := h1.symm.trans (hy2.trans hlabel'x)
                have h2 : β ∈ (label y.1).2.2.map Prod.fst := by
                  have hmap := congrArg (fun h : Hist α ι0 ξ => h.2.2.map Prod.fst) hy2
                  simp only [List.map_cons] at hmap
                  rw [hmap]; exact List.mem_cons_self
                obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
                exact absurd ((hC y.1).1 e he) (not_le.mpr hβγ)
              have hlabely : label y.1 = label x := by
                have h1 : label' y.1 =
                    ((label y.1).1, (label y.1).2.1,
                      (β, Jh hξ label pos g (label y.1) y.1) :: (label y.1).2.2) := by
                  rw [hmem, if_pos hy]
                have hy2 : label' y.1 = label' x := y.2
                have hy2 := h1.symm.trans (hy2.trans hlabel'x)
                have hcomp := Prod.ext_iff.mp hy2
                have hlist := (Prod.ext_iff.mp hcomp.2).2
                have htail : (label y.1).2.2 = (label x).2.2 := (List.cons.inj hlist).2
                exact Prod.ext hcomp.1 (Prod.ext (Prod.ext_iff.mp hcomp.2).1 htail)
              exact ⟨hlabely, hlabely ▸ hy.2⟩⟩ =
            Jh hξ label pos g (label x) x := by
          intro y
          have hy : Good ξ (rankOf label y.1) ∧ pos y.1 < g (label y.1) := by
            by_contra hcon
            have h1 : label' y.1 = label y.1 := by rw [hmem, if_neg hcon]
            have hy2 : label' y.1 = label' x := y.2
            have hy2 := h1.symm.trans (hy2.trans hlabel'x)
            have h2 : β ∈ (label y.1).2.2.map Prod.fst := by
              have hmap := congrArg (fun h : Hist α ι0 ξ => h.2.2.map Prod.fst) hy2
              simp only [List.map_cons] at hmap
              rw [hmap]; exact List.mem_cons_self
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
            exact absurd ((hC y.1).1 e he) (not_le.mpr hβγ)
          have hlabely : label y.1 = label x := by
            have h1 : label' y.1 =
                ((label y.1).1, (label y.1).2.1,
                  (β, Jh hξ label pos g (label y.1) y.1) :: (label y.1).2.2) := by
              rw [hmem, if_pos hy]
            have hy2 : label' y.1 = label' x := y.2
            have hy2 := h1.symm.trans (hy2.trans hlabel'x)
            have hcomp := Prod.ext_iff.mp hy2
            have hlist := (Prod.ext_iff.mp hcomp.2).2
            have htail : (label y.1).2.2 = (label x).2.2 := (List.cons.inj hlist).2
            exact Prod.ext hcomp.1 (Prod.ext (Prod.ext_iff.mp hcomp.2).1 htail)
          refine ⟨⟨hlabely, hlabely ▸ hy.2⟩, ?_⟩
          have h1 : label' y.1 =
              ((label y.1).1, (label y.1).2.1,
                (β, Jh hξ label pos g (label y.1) y.1) :: (label y.1).2.2) := by
            rw [hmem, if_pos hy]
          have hy2 : label' y.1 = label' x := y.2
          have hy2 := h1.symm.trans (hy2.trans hlabel'x)
          have hlist := (Prod.ext_iff.mp (Prod.ext_iff.mp hy2).2).2
          have hJ : Jh hξ label pos g (label y.1) y.1 = Jh hξ label pos g (label x) x :=
            (Prod.ext_iff.mp (List.cons.inj hlist).1).2
          rw [hlabely] at hJ
          have hJy : Jh hξ label pos g (label x) y.1 =
              normalizeChoice hξ I ⟨y.1, ⟨hlabely, hlabely ▸ hy.2⟩⟩ :=
            dif_pos ⟨hlabely, hlabely ▸ hy.2⟩
          rw [hJy] at hJ
          exact hJ
        refine Cardinal.mk_le_of_injective
          (f := fun y => (⟨⟨y.1, (key y).1⟩, (key y).2⟩ :
            {y : I | normalizeChoice hξ I y = Jh hξ label pos g (label x) x})) ?_
        intro y z h
        have h1 := congrArg (fun w : {y : I |
            normalizeChoice hξ I y = Jh hξ label pos g (label x) x} => w.1.1) h
        exact Subtype.ext h1
      · have key : ∀ y : {y : I | normalizeChoice hξ I y = Jh hξ label pos g (label x) x},
            label' y.1.1 = label' x := by
          intro y
          have hy : Good ξ (rankOf label y.1.1) ∧ pos y.1.1 < g (label y.1.1) := by
            refine ⟨?_, ?_⟩
            · rw [rankOf_eq_of_label_eq y.1.2.1]; exact hx.1
            · rw [y.1.2.1]; exact y.1.2.2
          rw [hmem, if_pos hy, hlabel'x, y.1.2.1]
          have hJy : Jh hξ label pos g (label x) y.1.1 =
              normalizeChoice hξ I ⟨y.1.1, y.1.2⟩ := dif_pos y.1.2
          rw [hJy.trans y.2]
        refine Cardinal.mk_le_of_injective
          (f := fun y => (⟨y.1.1, key y⟩ : {y | label' y = label' x})) ?_
        intro y z h
        have h1 := congrArg (fun w : {y | label' y = label' x} => w.1) h
        exact Subtype.ext (Subtype.ext h1)
    obtain ⟨hnorm, hle⟩ := normalizeChoice_spec hξ ⟨x, hxI⟩ _
      ⟨⟨x, hxI⟩, hJx.symm⟩
    have hranklt : rankOf label' x < rankOf label x :=
      lt_of_le_of_lt (hfib ▸ hle.trans hIcard) hgcard
    refine ⟨hranklt.le, fun _ => hranklt, hranklt.trans (hA x).1, hfib ▸ hnorm,
      ?_, ?_, ?_, ?_, fun h => absurd hx h, fun h => absurd hx h⟩
    · intro e he
      rw [hlabel'x] at he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact le_rfl
      · exact ((hC x).1 e he).trans hβγ.le
    · rw [hlabel'x]
      refine List.pairwise_cons.mpr ⟨?_, (hC x).2⟩
      intro e he
      exact lt_of_le_of_lt ((hC x).1 e he) hβγ
    · rw [hlabel'x]
    · rw [hlabel'x]
  · -- x ∉ A_α：标签不变，纤维为原纤维去掉初始段
    have hlabel'x : label' x = label x := by rw [hmem x, if_neg hx]
    have hfib : {y | label' y = label' x} = {y | label y = label x ∧
        ¬ (Good ξ (rankOf label y) ∧ pos y < g (label y))} := by
      ext y
      constructor
      · intro hy
        have hy' : ¬ (Good ξ (rankOf label y) ∧ pos y < g (label y)) := by
          intro hcon
          have h1 : label' y =
              ((label y).1, (label y).2.1, (β, Jh hξ label pos g (label y) y) :: (label y).2.2) := by
            rw [hmem, if_pos hcon]
          have hy2 : label' y = label' x := hy
          have hy2 := h1.symm.trans (hy2.trans hlabel'x)
          have h2 : β ∈ (label x).2.2.map Prod.fst := by
            have hmap := congrArg (fun h : Hist α ι0 ξ => h.2.2.map Prod.fst) hy2
            simp only [List.map_cons] at hmap
            rw [← hmap]; exact List.mem_cons_self
          obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
          exact absurd ((hC x).1 e he) (not_le.mpr hβγ)
        refine ⟨?_, hy'⟩
        have h1 : label' y = label y := by rw [hmem, if_neg hy']
        have hy2 : label' y = label' x := hy
        exact h1.symm.trans (hy2.trans hlabel'x)
      · rintro ⟨hy, hy'⟩
        have h1 : label' y = label y := by rw [hmem, if_neg hy']
        show label' y = label' x
        rw [h1, hlabel'x, hy]
    have hrankle : rankOf label' x ≤ rankOf label x := by
      unfold rankOf
      rw [hfib]
      exact Cardinal.mk_le_mk_of_subset (fun y hy => hy.1)
    have hrankeq : rankOf label' x = rankOf label x := by
      by_cases hgood : Good ξ (rankOf label x)
      · -- good 细胞：余部基数仍为秩
        have hIcard : #{y | label y = label x ∧ pos y < g (label x)} < rankOf label x := by
          calc #{y | label y = label x ∧ pos y < g (label x)}
              ≤ #(g (label x)).ToType :=
                Cardinal.mk_le_of_injective
                  (f := fun y : {y | label y = label x ∧ pos y < g (label x)} =>
                    Ordinal.ToType.mk ⟨pos y.1, y.2.2⟩)
                  (fun y z h => Subtype.ext (hpos z.1 y.1 (y.2.1.trans z.2.1.symm) (by
                    have h1 := congrArg ordOf h
                    simpa using h1)))
            _ = (g (label x)).card := Cardinal.mk_toType _
            _ < rankOf label x := Cardinal.lt_ord.mp (hg x hgood)
        have hsplit : #{y | label y = label x ∧ pos y < g (label x)} +
            rankOf label' x = rankOf label x := by
          have hsub : {y | label' y = label' x} ⊆ {y | label y = label x} := by
            rw [hfib]; exact fun y hy => hy.1
          have h := Cardinal.mk_sdiff_add_mk hsub
          have hdiff : {y | label y = label x} \ {y | label' y = label' x} =
              {y | label y = label x ∧ pos y < g (label x)} := by
            ext y
            simp only [mem_diff, mem_setOf_eq, hfib]
            constructor
            · rintro ⟨hy, hnot⟩
              refine ⟨hy, ?_⟩
              by_contra hpos'
              exact hnot ⟨hy, fun hcon => hpos' (by
                have : pos y < g (label x) := by rw [← hy]; exact hcon.2
                exact this)⟩
            · rintro ⟨hy, hpos'⟩
              refine ⟨hy, fun hcon => ?_⟩
              exact hcon.2 ⟨by rw [rankOf_eq_of_label_eq hy]; exact hgood,
                by rw [hy]; exact hpos'⟩
          rw [hdiff] at h
          exact h
        by_contra hne
        have hranklt : rankOf label' x < rankOf label x := hrankle.lt_of_ne hne
        have hsum : #{y | label y = label x ∧ pos y < g (label x)} +
            rankOf label' x < rankOf label x :=
          add_lt_of_lt (hξ.trans hgood.1.le) hIcard hranklt
        rw [hsplit] at hsum
        exact lt_irrefl _ hsum
      · -- 小细胞：纤维不变
        unfold rankOf
        rw [hfib]
        have hset : {y | label y = label x ∧
            ¬ (Good ξ (rankOf label y) ∧ pos y < g (label y))} =
            {y | label y = label x} := by
          ext y
          simp only [mem_setOf_eq]
          constructor
          · exact fun hy => hy.1
          · intro hy
            refine ⟨hy, fun hcon => hgood ?_⟩
            rw [← rankOf_eq_of_label_eq hy]
            exact hcon.1
        rw [hset]
    refine ⟨hrankle, fun h => absurd h hx, hrankeq ▸ (hA x).1, hrankeq ▸ (hA x).2,
      ?_, ?_, ?_, ?_, fun _ => hlabel'x, fun _ => hrankeq⟩
    · intro e he
      rw [hlabel'x] at he
      exact ((hC x).1 e he).trans hβγ.le
    · rw [hlabel'x]; exact (hC x).2
    · rw [hlabel'x]
    · rw [hlabel'x]


/-- 极限步：类 `C h` 内的正规化指标（延拓到全集）。 -/
noncomputable def JhC {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    (C : Hist α ι0 ξ → Set α) (h : Hist α ι0 ξ) (x : α) : ξ.ord.ToType :=
  @dite _ (x ∈ C h) (Classical.propDecidable _)
    (fun hx => normalizeChoice hξ (C h) ⟨x, hx⟩)
    (fun _ => Classical.choice (nonempty_ord_toType (aleph0_pos.trans_le hξ)))

/-- 极限步标签：类大小等于秩时保留最终标签，否则正规化并追加阶段戳。 -/
noncomputable def limitLabelOf {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    (β : (#α).ord.ToType) (L : α → Hist α ι0 ξ) (r : α → Cardinal)
    (C : Hist α ι0 ξ → Set α) : α → Hist α ι0 ξ :=
  fun x => @ite _ (#↥(C (L x)) = r x) (Classical.propDecidable _) (L x)
    ((L x).1, (L x).2.1, (β, JhC hξ C (L x) x) :: (L x).2.2)

/-- 极限步纤维分析。 -/
theorem limitLabelOf_spec {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    {β : (#α).ord.ToType} {L : α → Hist α ι0 ξ} {r : α → Cardinal}
    {C : Hist α ι0 ξ → Set α}
    (hC : ∀ x, (∀ e ∈ (L x).2.2, e.1 < β) ∧ (L x).2.2.Pairwise (fun a b => b.1 < a.1))
    (hr : ∀ x, r x < #α ∧ Normalized ξ (r x))
    (hCcard : ∀ x, #↥(C (L x)) ≤ r x)
    (hCmem : ∀ x y, y ∈ C (L x) → L y = L x ∧ r y = r x)
    (hCself : ∀ x, x ∈ C (L x)) (x : α) :
    rankOf (limitLabelOf hξ β L r C) x ≤ r x ∧
    (#↥(C (L x)) = r x → rankOf (limitLabelOf hξ β L r C) x = r x ∧
      limitLabelOf hξ β L r C x = L x) ∧
    (#↥(C (L x)) ≠ r x → rankOf (limitLabelOf hξ β L r C) x < r x) ∧
    rankOf (limitLabelOf hξ β L r C) x < #α ∧
    Normalized ξ (rankOf (limitLabelOf hξ β L r C) x) ∧
    (∀ e ∈ (limitLabelOf hξ β L r C x).2.2, e.1 ≤ β) ∧
    (limitLabelOf hξ β L r C x).2.2.Pairwise (fun a b => b.1 < a.1) ∧
    (limitLabelOf hξ β L r C x).1 = (L x).1 ∧
    (limitLabelOf hξ β L r C x).2.1 = (L x).2.1 := by
  classical
  set label' := limitLabelOf hξ β L r C with hlabel'
  have hmem : ∀ y, label' y = @ite _ (#↥(C (L y)) = r y) (Classical.propDecidable _)
      (L y) ((L y).1, (L y).2.1, (β, JhC hξ C (L y) y) :: (L y).2.2) := fun y => rfl
  by_cases hkeep : #↥(C (L x)) = r x
  · have hlabel'x : label' x = L x := by rw [hmem x, if_pos hkeep]
    have hfib : {y | label' y = label' x} = C (L x) := by
      ext y
      constructor
      · intro hy
        have hy2 : label' y = label' x := hy
        by_cases hky : #↥(C (L y)) = r y
        · have h1 : label' y = L y := by rw [hmem y, if_pos hky]
          have hLy : L y = L x := h1.symm.trans (hy2.trans hlabel'x)
          have := hCself y
          rwa [hLy] at this
        · exfalso
          have h1 : label' y =
              ((L y).1, (L y).2.1, (β, JhC hξ C (L y) y) :: (L y).2.2) := by
            rw [hmem y, if_neg hky]
          have hy3 := h1.symm.trans (hy2.trans hlabel'x)
          have h2 : β ∈ (L x).2.2.map Prod.fst := by
            have hmap := congrArg (fun h : Hist α ι0 ξ => h.2.2.map Prod.fst) hy3
            simp only [List.map_cons] at hmap
            rw [← hmap]; exact List.mem_cons_self
          obtain ⟨e, he, he1⟩ := List.mem_map.mp h2
          have hlt := (hC x).1 e he
          rw [he1] at hlt
          exact absurd hlt (lt_irrefl β)
      · intro hy
        obtain ⟨hLy, hry⟩ := hCmem x y hy
        have hky : #↥(C (L y)) = r y := by rw [hLy, hry]; exact hkeep
        show label' y = label' x
        rw [hmem y, if_pos hky, hlabel'x, hLy]
    have hrank : rankOf label' x = r x := by
      unfold rankOf
      rw [hfib]
      exact hkeep
    refine ⟨hrank.le, fun _ => ⟨hrank, hlabel'x⟩, fun h => absurd hkeep h,
      hrank ▸ (hr x).1, hrank ▸ (hr x).2, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [hlabel'x] at he
      exact ((hC x).1 e he).le
    · rw [hlabel'x]; exact (hC x).2
    · rw [hlabel'x]
    · rw [hlabel'x]
  · have hlabel'x : label' x =
        ((L x).1, (L x).2.1, (β, JhC hξ C (L x) x) :: (L x).2.2) := by
      rw [hmem x, if_neg hkeep]
    have hJx : JhC hξ C (L x) x = normalizeChoice hξ (C (L x)) ⟨x, hCself x⟩ :=
      dif_pos (hCself x)
    have hfib : rankOf label' x =
        #{y : C (L x) | normalizeChoice hξ (C (L x)) y = JhC hξ C (L x) x} := by
      apply le_antisymm
      · have key : ∀ y : {y | label' y = label' x}, y.1 ∈ C (L x) ∧
            normalizeChoice hξ (C (L x)) ⟨y.1, by
              have hky : #↥(C (L y.1)) ≠ r y.1 := by
                intro hcon
                have h1 : label' y.1 = L y.1 := by rw [hmem, if_pos hcon]
                have hy2 : label' y.1 = label' x := y.2
                have hy3 := h1.symm.trans (hy2.trans hlabel'x)
                have h2 : β ∈ (L y.1).2.2.map Prod.fst := by
                  have hmap := congrArg (fun h : Hist α ι0 ξ => h.2.2.map Prod.fst) hy3
                  simp only [List.map_cons] at hmap
                  rw [hmap]; exact List.mem_cons_self
                obtain ⟨e, he, he1⟩ := List.mem_map.mp h2
                have hlt := (hC y.1).1 e he
                rw [he1] at hlt
                exact absurd hlt (lt_irrefl β)
              have h1 : label' y.1 =
                  ((L y.1).1, (L y.1).2.1, (β, JhC hξ C (L y.1) y.1) :: (L y.1).2.2) := by
                rw [hmem, if_neg hky]
              have hy2 : label' y.1 = label' x := y.2
              have hy3 := h1.symm.trans (hy2.trans hlabel'x)
              have hcomp := Prod.ext_iff.mp hy3
              have hlist := (Prod.ext_iff.mp hcomp.2).2
              have htail : (L y.1).2.2 = (L x).2.2 := (List.cons.inj hlist).2
              have hLy : L y.1 = L x :=
                Prod.ext hcomp.1 (Prod.ext (Prod.ext_iff.mp hcomp.2).1 htail)
              have := hCself y.1
              rwa [hLy] at this⟩ =
            JhC hξ C (L x) x := by
          intro y
          have hky : #↥(C (L y.1)) ≠ r y.1 := by
            intro hcon
            have h1 : label' y.1 = L y.1 := by rw [hmem, if_pos hcon]
            have hy2 : label' y.1 = label' x := y.2
            have hy3 := h1.symm.trans (hy2.trans hlabel'x)
            have h2 : β ∈ (L y.1).2.2.map Prod.fst := by
              have hmap := congrArg (fun h : Hist α ι0 ξ => h.2.2.map Prod.fst) hy3
              simp only [List.map_cons] at hmap
              rw [hmap]; exact List.mem_cons_self
            obtain ⟨e, he, he1⟩ := List.mem_map.mp h2
            have hlt := (hC y.1).1 e he
            rw [he1] at hlt
            exact absurd hlt (lt_irrefl β)
          have h1 : label' y.1 =
              ((L y.1).1, (L y.1).2.1, (β, JhC hξ C (L y.1) y.1) :: (L y.1).2.2) := by
            rw [hmem, if_neg hky]
          have hy2 : label' y.1 = label' x := y.2
          have hy3 := h1.symm.trans (hy2.trans hlabel'x)
          have hcomp := Prod.ext_iff.mp hy3
          have hlist := (Prod.ext_iff.mp hcomp.2).2
          have htail : (L y.1).2.2 = (L x).2.2 := (List.cons.inj hlist).2
          have hLy : L y.1 = L x :=
            Prod.ext hcomp.1 (Prod.ext (Prod.ext_iff.mp hcomp.2).1 htail)
          have hyC : y.1 ∈ C (L x) := by
            have := hCself y.1
            rwa [hLy] at this
          refine ⟨hyC, ?_⟩
          have hJ : JhC hξ C (L y.1) y.1 = JhC hξ C (L x) x :=
            (Prod.ext_iff.mp (List.cons.inj hlist).1).2
          rw [hLy] at hJ
          have hJy : JhC hξ C (L x) y.1 =
              normalizeChoice hξ (C (L x)) ⟨y.1, hyC⟩ := dif_pos hyC
          rw [hJy] at hJ
          exact hJ
        refine Cardinal.mk_le_of_injective
          (f := fun y => (⟨⟨y.1, (key y).1⟩, (key y).2⟩ :
            {y : C (L x) | normalizeChoice hξ (C (L x)) y = JhC hξ C (L x) x})) ?_
        intro y z h
        have h1 := congrArg (fun w : {y : C (L x) |
            normalizeChoice hξ (C (L x)) y = JhC hξ C (L x) x} => w.1.1) h
        exact Subtype.ext h1
      · have key : ∀ y : {y : C (L x) |
            normalizeChoice hξ (C (L x)) y = JhC hξ C (L x) x},
            label' y.1.1 = label' x := by
          intro y
          obtain ⟨hLy, hry⟩ := hCmem x y.1.1 y.1.2
          have hky : #↥(C (L y.1.1)) ≠ r y.1.1 := by
            rw [hLy, hry]; exact hkeep
          rw [hmem, if_neg hky, hlabel'x, hLy]
          have hJy : JhC hξ C (L x) y.1.1 =
              normalizeChoice hξ (C (L x)) ⟨y.1.1, y.1.2⟩ := dif_pos y.1.2
          rw [hJy.trans y.2]
        refine Cardinal.mk_le_of_injective
          (f := fun y => (⟨y.1.1, key y⟩ : {y | label' y = label' x})) ?_
        intro y z h
        have h1 := congrArg (fun w : {y | label' y = label' x} => w.1) h
        exact Subtype.ext (Subtype.ext h1)
    obtain ⟨hnorm, hle⟩ := normalizeChoice_spec hξ ⟨x, hCself x⟩ _
      ⟨⟨x, hCself x⟩, hJx.symm⟩
    have hranklt : rankOf label' x < r x :=
      lt_of_le_of_lt (hfib ▸ hle) ((hCcard x).lt_of_ne hkeep)
    refine ⟨hranklt.le, fun h => absurd h hkeep, fun _ => hranklt,
      hranklt.trans (hr x).1, hfib ▸ hnorm, ?_, ?_, ?_, ?_⟩
    · intro e he
      rw [hlabel'x] at he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact le_rfl
      · exact ((hC x).1 e he).le
    · rw [hlabel'x]
      refine List.pairwise_cons.mpr ⟨?_, (hC x).2⟩
      intro e he
      exact (hC x).1 e he
    · rw [hlabel'x]
    · rw [hlabel'x]


/-! ## §3：下降过程的状态与不变量 -/

/-- 截断在戳都 `≤ γ` 时不变。 -/
theorem trunc_eq_self {ι0 : Type} {ξ : Cardinal.{0}} {γ : (#α).ord.ToType}
    {h : Hist α ι0 ξ} (hh : ∀ e ∈ h.2.2, e.1 ≤ γ) : trunc γ h = h := by
  unfold trunc
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rw [List.filter_eq_self]
  intro e he
  simp [hh e he]

/-- 截断丢弃戳 `> γ` 的表头。 -/
theorem trunc_cons_gt {ι0 : Type} {ξ : Cardinal.{0}} {γ β : (#α).ord.ToType}
    (hβγ : γ < β) (a : ι0) (b : ξ.ord.ToType) (t : ξ.ord.ToType)
    (l : List ((#α).ord.ToType × ξ.ord.ToType)) :
    trunc γ (a, b, (β, t) :: l) = trunc γ (a, b, l) := by
  unfold trunc
  simp [List.filter_cons, decide_eq_false (not_le.mpr hβγ)]

/-- 后继步在 `A_α` 上的显式形式。 -/
theorem succLabel_of_mem {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    {β : (#α).ord.ToType} {label : α → Hist α ι0 ξ} {pos : α → Ordinal}
    {g : Hist α ι0 ξ → Ordinal} {x : α}
    (hx : Good ξ (rankOf label x) ∧ pos x < g (label x)) :
    succLabel hξ β label pos g x =
      ((label x).1, (label x).2.1, (β, Jh hξ label pos g (label x) x) :: (label x).2.2) := by
  unfold succLabel
  rw [if_pos hx]

/-- 极限步保留时的显式形式。 -/
theorem limitLabelOf_of_keep {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    {β : (#α).ord.ToType} {L : α → Hist α ι0 ξ} {r : α → Cardinal}
    {C : Hist α ι0 ξ → Set α} {x : α} (hx : #↥(C (L x)) = r x) :
    limitLabelOf hξ β L r C x = L x := by
  unfold limitLabelOf
  rw [if_pos hx]

/-- 极限步子细胞的显式形式。 -/
theorem limitLabelOf_of_child {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ)
    {β : (#α).ord.ToType} {L : α → Hist α ι0 ξ} {r : α → Cardinal}
    {C : Hist α ι0 ξ → Set α} {x : α} (hx : #↥(C (L x)) ≠ r x) :
    limitLabelOf hξ β L r C x =
      ((L x).1, (L x).2.1, (β, JhC hξ C (L x) x) :: (L x).2.2) := by
  unfold limitLabelOf
  rw [if_neg hx]

/-- 戳 `β` 出现在 cons 标签的戳列表中。 -/
theorem stamp_mem_map_of_cons_eq {ι0 : Type} {ξ : Cardinal.{0}}
    {β : (#α).ord.ToType} {a : ι0} {b t : ξ.ord.ToType}
    {l : List ((#α).ord.ToType × ξ.ord.ToType)} {h : Hist α ι0 ξ}
    (heq : (a, b, (β, t) :: l) = h) : β ∈ h.2.2.map Prod.fst := by
  have hmap := congrArg (fun h : Hist α ι0 ξ => h.2.2.map Prod.fst) heq
  simp only [List.map_cons] at hmap
  rw [← hmap]
  exact List.mem_cons_self

/-- 戳都 `≤ γ < β` 时 `β` 不在戳列表中。 -/
theorem stamp_not_mem_of_le {ι0 : Type} {ξ : Cardinal.{0}}
    {γ β : (#α).ord.ToType} (hγβ : γ < β) {h : Hist α ι0 ξ}
    (hh : ∀ e ∈ h.2.2, e.1 ≤ γ) : β ∉ h.2.2.map Prod.fst := by
  intro hmem
  obtain ⟨e, he, he1⟩ := List.mem_map.mp hmem
  have hle := hh e he
  rw [he1] at hle
  exact absurd hle (not_le.mpr hγβ)

/-- 阶段初段的基数小于 `κ`。 -/
theorem mk_Iic_lt (hκ : ℵ₀ ≤ #α) (β : (#α).ord.ToType) : #(Iic β) < #α := by
  calc #(Iic β) ≤ (ordOf β + 1).card := by
        rw [← Cardinal.mk_toType]
        refine Cardinal.mk_le_of_injective
          (f := fun γ : Iic β => Ordinal.ToType.mk ⟨ordOf γ.1,
            lt_of_le_of_lt (ordOf_le_iff.mpr γ.2) (Order.lt_succ _)⟩) ?_
        intro γ δ h
        apply Subtype.ext
        apply ordOf_inj
        have h1 := congrArg ordOf h
        simpa using h1
    _ < #α := by
        rw [Ordinal.card_add_one]
        exact add_lt_of_lt hκ (Cardinal.lt_ord.mp (ordOf_lt β))
          (lt_of_lt_of_le Cardinal.one_lt_aleph0 hκ)

/-- 非 good 点的基数至多为标签数乘 `ξ`。 -/
theorem mk_notGood_le {ι0 : Type} {ξ : Cardinal.{0}} {label : α → Hist α ι0 ξ}
    (hA : ∀ x, rankOf label x < #α ∧ Normalized ξ (rankOf label x)) :
    #{x | ¬ Good ξ (rankOf label x)} ≤ #(range label) * ξ := by
  have hunion : {x | ¬ Good ξ (rankOf label x)} =
      ⋃ h : range label, {x | label x = h.1 ∧ ¬ Good ξ (rankOf label x)} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨label x, mem_range_self x⟩, rfl, hx⟩
    · intro hx
      obtain ⟨h, -, hx⟩ := mem_iUnion.mp hx
      exact hx
  rw [hunion]
  refine mk_iUnion_le (b := ξ) fun h => ?_
  by_cases hne : ∃ x, label x = h.1 ∧ ¬ Good ξ (rankOf label x)
  · obtain ⟨x, hxlabel, hxgood⟩ := hne
    have hrank : rankOf label x ≤ ξ := by
      rcases (hA x).2 with h | h
      · exact h
      · exact absurd h hxgood
    calc #{x | label x = h.1 ∧ ¬ Good ξ (rankOf label x)}
        ≤ #{y | label y = label x} :=
          Cardinal.mk_le_mk_of_subset (fun y hy => hy.1.trans hxlabel.symm)
      _ = rankOf label x := rfl
      _ ≤ ξ := hrank
  · have hempty : {x | label x = h.1 ∧ ¬ Good ξ (rankOf label x)} = ∅ := by
      ext x
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      exact fun hx => hne ⟨x, hx⟩
    rw [hempty]
    simp

/-- 无限阶段集含严格递增的自然数列。 -/
theorem exists_strictMono_of_infinite {S : Set (#α).ord.ToType} (hS : S.Infinite) :
    ∃ f : ℕ → (#α).ord.ToType, StrictMono f ∧ ∀ n, f n ∈ S := by
  have hω : ω ≤ Ordinal.type (· < · : S → S → Prop) := by
    by_contra h
    push Not at h
    have hcard : #S < ℵ₀ := by
      have h1 := Ordinal.card_lt_aleph0.mpr h
      rwa [Ordinal.card_type] at h1
    exact absurd (Cardinal.aleph0_le_mk_set.mpr hS) (not_le.mpr hcard)
  refine ⟨fun n => (Ordinal.enum (· < · : S → S → Prop)
    ⟨(n : Ordinal), lt_of_lt_of_le (by
      rw [← Cardinal.ord_aleph0, Cardinal.lt_ord]; simp) hω⟩).1, fun m n hmn => ?_, fun n => (Ordinal.enum (· < · : S → S → Prop)
    ⟨(n : Ordinal), lt_of_lt_of_le (by
      rw [← Cardinal.ord_aleph0, Cardinal.lt_ord]; simp) hω⟩).2⟩
  have hlt : Ordinal.enum (· < · : S → S → Prop)
        ⟨(m : Ordinal), lt_of_lt_of_le (by
          rw [← Cardinal.ord_aleph0, Cardinal.lt_ord]; simp) hω⟩ <
      Ordinal.enum (· < · : S → S → Prop)
        ⟨(n : Ordinal), lt_of_lt_of_le (by
          rw [← Cardinal.ord_aleph0, Cardinal.lt_ord]; simp) hω⟩ :=
    Ordinal.enum_lt_enum.mpr (by show (m : Ordinal) < (n : Ordinal); exact_mod_cast hmn)
  exact hlt


section Descent

variable {ι0 : Type} {ξ : Cardinal.{0}} (hξ : ℵ₀ ≤ ξ) (hκ : ℵ₀ ≤ #α)
  (f0 : ι0 → (#α).ord.ToType) (hf0 : ∀ b, ∃ i, b ≤ f0 i) [Nonempty ι0]

/-- 过程状态：标签函数与位置函数。 -/
abbrev Data (α : Type) (ι0 : Type) (ξ : Cardinal.{0}) : Type 1 :=
  (α → Hist α ι0 ξ) × (α → Ordinal.{0})

/-- 初始状态。 -/
noncomputable def initialData : Data α ι0 ξ :=
  let label := Classical.choose (exists_initialLabel hξ hκ f0 hf0)
  (label, choosePos label)

theorem initialData_spec (x : α) :
    rankOf (initialData hξ hκ f0 hf0).1 x < #α ∧
    Normalized ξ (rankOf (initialData hξ hκ f0 hf0).1 x) ∧
    ((initialData hξ hκ f0 hf0).1 x).2.2 = [] :=
  Classical.choose_spec (exists_initialLabel hξ hκ f0 hf0) x

/-- 极限阶段的最终标签与秩的选择。 -/
theorem exists_eventual (hξ : ℵ₀ ≤ ξ) (β : (#α).ord.ToType)
    (rec : ∀ (γ : (#α).ord.ToType), γ < β → Data α ι0 ξ) (x : α) :
    ∃ (L0 : Hist α ι0 ξ) (r0 : Cardinal),
      (∃ γ : (#α).ord.ToType, ∃ hγ : γ < β, (rec γ hγ).1 x = L0 ∧ r0 = rankOf (rec γ hγ).1 x ∧
        ∀ δ : (#α).ord.ToType, ∀ (hδ : γ ≤ δ) (hδβ : δ < β), (rec δ hδβ).1 x = L0) ∨
      (¬ ∃ γ : (#α).ord.ToType, ∃ hγ : γ < β, ∀ δ : (#α).ord.ToType, ∀ (hδ : γ ≤ δ) (hδβ : δ < β),
        (rec δ hδβ).1 x = (rec γ hγ).1 x) := by
  by_cases hex : ∃ γ : (#α).ord.ToType, ∃ hγ : γ < β, ∀ δ : (#α).ord.ToType, ∀ (hδ : γ ≤ δ) (hδβ : δ < β),
      (rec δ hδβ).1 x = (rec γ hγ).1 x
  · obtain ⟨γ, hγ, hconst⟩ := hex
    exact ⟨(rec γ hγ).1 x, rankOf (rec γ hγ).1 x,
      Or.inl ⟨γ, hγ, rfl, rfl, hconst⟩⟩
  · exact ⟨(Classical.choice inferInstance,
      Classical.choice (nonempty_ord_toType (aleph0_pos.trans_le hξ)), []), 0, Or.inr hex⟩

/-- 最终标签。 -/
noncomputable def eventualL (hξ : ℵ₀ ≤ ξ) (β : (#α).ord.ToType) (rec : ∀ (γ : (#α).ord.ToType), γ < β → Data α ι0 ξ)
    (x : α) : Hist α ι0 ξ :=
  (Classical.choose (exists_eventual hξ β rec x))

/-- 最终秩。 -/
noncomputable def eventualR (hξ : ℵ₀ ≤ ξ) (β : (#α).ord.ToType) (rec : ∀ (γ : (#α).ord.ToType), γ < β → Data α ι0 ξ)
    (x : α) : Cardinal :=
  Classical.choose (Classical.choose_spec (exists_eventual hξ β rec x))

theorem eventual_spec (hξ : ℵ₀ ≤ ξ) (β : (#α).ord.ToType) (rec : ∀ (γ : (#α).ord.ToType), γ < β → Data α ι0 ξ) (x : α) :
    (∃ γ : (#α).ord.ToType, ∃ hγ : γ < β, (rec γ hγ).1 x = eventualL hξ β rec x ∧
      eventualR hξ β rec x = rankOf (rec γ hγ).1 x ∧
      ∀ δ : (#α).ord.ToType, ∀ (hδ : γ ≤ δ) (hδβ : δ < β), (rec δ hδβ).1 x = eventualL hξ β rec x) ∨
    (¬ ∃ γ : (#α).ord.ToType, ∃ hγ : γ < β, ∀ δ : (#α).ord.ToType, ∀ (hδ : γ ≤ δ) (hδβ : δ < β),
      (rec δ hδβ).1 x = (rec γ hγ).1 x) :=
  Classical.choose_spec (Classical.choose_spec (exists_eventual hξ β rec x))

/-- 极限阶段的类：最终标签为 `h` 且各阶段截断相符的点。 -/
def limitClass (hξ : ℵ₀ ≤ ξ) (β : (#α).ord.ToType) (rec : ∀ (γ : (#α).ord.ToType), γ < β → Data α ι0 ξ)
    (h : Hist α ι0 ξ) : Set α :=
  {y | eventualL hξ β rec y = h ∧
    ∀ γ (hγ : γ < β), trunc γ h = (rec γ hγ).1 y}

/-- 下降过程的一步。 -/
noncomputable def step (β : (#α).ord.ToType) (rec : ∀ (γ : (#α).ord.ToType), γ < β → Data α ι0 ξ) :
    Data α ι0 ξ :=
  if ordOf β = 0 then initialData hξ hκ f0 hf0
  else @dite _ (∃ γ, ordOf β = ordOf γ + 1) (Classical.propDecidable _)
    (fun hs =>
      let γ := Classical.choose hs
      let hγ : γ < β := by
        show Classical.choose hs < β
        rw [← ordOf_lt_iff]
        calc ordOf (Classical.choose hs) < ordOf (Classical.choose hs) + 1 :=
              Order.lt_succ _
          _ = ordOf β := (Classical.choose_spec hs).symm
      let d := rec γ hγ
      @ite _ (Terminal (U := U) d.1 d.2) (Classical.propDecidable _) d
        (succLabel hξ β d.1 d.2 (chooseG (U := U) d.1 d.2),
          choosePos (succLabel hξ β d.1 d.2 (chooseG (U := U) d.1 d.2))))
    (fun _ =>
      (limitLabelOf hξ β (eventualL hξ β rec) (eventualR hξ β rec)
          (limitClass hξ β rec),
        choosePos (limitLabelOf hξ β (eventualL hξ β rec) (eventualR hξ β rec)
          (limitClass hξ β rec))))

/-- 下降过程。 -/
noncomputable def state (β : (#α).ord.ToType) : Data α ι0 ξ :=
  WellFounded.fix (inferInstanceAs (WellFounded ((· < ·) :
    (#α).ord.ToType → (#α).ord.ToType → Prop)))
    (fun β rec => step hξ hκ f0 hf0 (U := U) β rec) β

theorem state_eq (β : (#α).ord.ToType) :
    state hξ hκ f0 hf0 (U := U) β =
      step hξ hκ f0 hf0 (U := U) β (fun γ _ => state hξ hκ f0 hf0 (U := U) γ) := by
  unfold state
  rw [WellFounded.fix_eq]

/-- 阶段 `β` 的标签。 -/
noncomputable def labelOf (β : (#α).ord.ToType) : α → Hist α ι0 ξ :=
  (state hξ hκ f0 hf0 (U := U) β).1

/-- 阶段 `β` 的位置。 -/
noncomputable def posOf (β : (#α).ord.ToType) : α → Ordinal.{0} :=
  (state hξ hκ f0 hf0 (U := U) β).2

/-- 过程不变量。 -/
def Inv (β : (#α).ord.ToType) : Prop :=
  posOf hξ hκ f0 hf0 (U := U) β = choosePos (labelOf hξ hκ f0 hf0 (U := U) β) ∧
  (∀ x, rankOf (labelOf hξ hκ f0 hf0 (U := U) β) x < #α ∧
    Normalized ξ (rankOf (labelOf hξ hκ f0 hf0 (U := U) β) x)) ∧
  (∀ x, (∀ e ∈ (labelOf hξ hκ f0 hf0 (U := U) β x).2.2, e.1 ≤ β) ∧
    (labelOf hξ hκ f0 hf0 (U := U) β x).2.2.Pairwise (fun a b => b.1 < a.1)) ∧
  (∀ γ ≤ β, ∀ x,
    (labelOf hξ hκ f0 hf0 (U := U) γ x).1 = (labelOf hξ hκ f0 hf0 (U := U) β x).1 ∧
    (labelOf hξ hκ f0 hf0 (U := U) γ x).2.1 = (labelOf hξ hκ f0 hf0 (U := U) β x).2.1 ∧
    (labelOf hξ hκ f0 hf0 (U := U) β x = labelOf hξ hκ f0 hf0 (U := U) γ x →
      rankOf (labelOf hξ hκ f0 hf0 (U := U) β) x =
        rankOf (labelOf hξ hκ f0 hf0 (U := U) γ) x) ∧
    (labelOf hξ hκ f0 hf0 (U := U) β x ≠ labelOf hξ hκ f0 hf0 (U := U) γ x →
      rankOf (labelOf hξ hκ f0 hf0 (U := U) β) x <
        rankOf (labelOf hξ hκ f0 hf0 (U := U) γ) x)) ∧
  (∀ γ ≤ β, ∀ x, trunc γ (labelOf hξ hκ f0 hf0 (U := U) β x) =
    labelOf hξ hκ f0 hf0 (U := U) γ x)

local notation "lab" => labelOf hξ hκ f0 hf0 (U := U)
local notation "pos" => posOf hξ hκ f0 hf0 (U := U)
local notation "st" => state hξ hκ f0 hf0 (U := U)

theorem Inv.B {β : (#α).ord.ToType} (h : Inv hξ hκ f0 hf0 (U := U) β) :
    pos β = choosePos (lab β) := h.1

theorem Inv.A {β : (#α).ord.ToType} (h : Inv hξ hκ f0 hf0 (U := U) β) :
    ∀ x, rankOf (lab β) x < #α ∧ Normalized ξ (rankOf (lab β) x) := h.2.1

theorem Inv.C {β : (#α).ord.ToType} (h : Inv hξ hκ f0 hf0 (U := U) β) :
    ∀ x, (∀ e ∈ (lab β x).2.2, e.1 ≤ β) ∧
      (lab β x).2.2.Pairwise (fun a b => b.1 < a.1) := h.2.2.1

theorem Inv.D {β : (#α).ord.ToType} (h : Inv hξ hκ f0 hf0 (U := U) β) :
    ∀ γ ≤ β, ∀ x, (lab γ x).1 = (lab β x).1 ∧ (lab γ x).2.1 = (lab β x).2.1 ∧
      (lab β x = lab γ x → rankOf (lab β) x = rankOf (lab γ) x) ∧
      (lab β x ≠ lab γ x → rankOf (lab β) x < rankOf (lab γ) x) := h.2.2.2.1

theorem Inv.F {β : (#α).ord.ToType} (h : Inv hξ hκ f0 hf0 (U := U) β) :
    ∀ γ ≤ β, ∀ x, trunc γ (lab β x) = lab γ x := h.2.2.2.2

theorem Inv.rank_le {β γ : (#α).ord.ToType} (h : Inv hξ hκ f0 hf0 (U := U) β)
    (hγ : γ ≤ β) (x : α) : rankOf (lab β) x ≤ rankOf (lab γ) x := by
  by_cases heq : lab β x = lab γ x
  · exact ((Inv.D hξ hκ f0 hf0 h γ hγ x).2.2.1 heq).le
  · exact ((Inv.D hξ hκ f0 hf0 h γ hγ x).2.2.2 heq).le

theorem state_zero_eq {β : (#α).ord.ToType} (h0 : ordOf β = 0) :
    st β = initialData hξ hκ f0 hf0 := by
  rw [state_eq]
  unfold step
  rw [if_pos h0]

theorem state_succ_eq {β γ : (#α).ord.ToType} (h : ordOf β = ordOf γ + 1) :
    st β = @ite _ (Terminal U (lab γ) (pos γ)) (Classical.propDecidable _)
      (st γ) (succLabel hξ β (lab γ) (pos γ) (chooseG (U := U) (lab γ) (pos γ)),
        choosePos (succLabel hξ β (lab γ) (pos γ) (chooseG (U := U) (lab γ) (pos γ)))) := by
  have hs : ∃ γ', ordOf β = ordOf γ' + 1 := ⟨γ, h⟩
  have hchoose : Classical.choose hs = γ :=
    ordOf_inj (Order.succ_injective ((Classical.choose_spec hs).symm.trans h))
  rw [state_eq]
  unfold step
  rw [if_neg (by rw [h]; simp), dif_pos hs]
  subst hchoose
  rfl

theorem state_limit_eq {β : (#α).ord.ToType} (h0 : ordOf β ≠ 0)
    (hs : ¬ ∃ γ : (#α).ord.ToType, ordOf β = ordOf γ + 1) :
    st β = (limitLabelOf hξ β (eventualL hξ β (fun γ _ => st γ))
        (eventualR hξ β (fun γ _ => st γ)) (limitClass hξ β (fun γ _ => st γ)),
      choosePos (limitLabelOf hξ β (eventualL hξ β (fun γ _ => st γ))
        (eventualR hξ β (fun γ _ => st γ)) (limitClass hξ β (fun γ _ => st γ)))) := by
  rw [state_eq]
  unfold step
  rw [if_neg h0, dif_neg hs]


end Descent


end Gec
