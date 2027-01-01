import PmCuts
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Rat

/-!
# 伪模型相邻层分离：理论与伪模型定义、局部模型

原文 §1、§3。语言 τ={<}∪{c_a:a∈A} 编码为 Option A（none 为 <）。
句子只有三类：序公理、基数界 ¬Q_{θ+}x(x=x)、比较 c_a<c_b，
用归纳类型 PmSentence 表示，support 为其非逻辑符号集。
目标结构/重命名按原文 Definition 4.3：重命名是符号间的部分单射，
编码为 source 集合 + 全函数（source 外为保持符号种类的哑值）+ source 上单射。
-/

open Cardinal

/-- 理论的句子。 -/
inductive PmSentence (A : Type) [LT A] where
  | orderAx : PmSentence A
  | cardAx : PmSentence A
  | cmp (a b : A) (h : a < b) : PmSentence A

/-- 句子的非逻辑符号集。 -/
def pm_support {A : Type} [LT A] : PmSentence A → Set (Option A)
  | .orderAx => {none}
  | .cardAx => ∅
  | .cmp a b _ => {none, some a, some b}

/-- 句子中出现的常元下标。 -/
def pm_consts {A : Type} [LT A] : PmSentence A → Set A
  | .orderAx => ∅
  | .cardAx => ∅
  | .cmp a b _ => {a, b}

/-- 符号种类：none 为二元关系，some 为常元。 -/
def pm_kind {A : Type} : Option A → Bool
  | none => true
  | some _ => false

/-- 目标语言 τ' 上的结构：符号种类、论域、关系与常元解释。 -/
structure PmStruct (τ' : Type) where
  kind : τ' → Bool
  M : Type
  rel : ∀ s, kind s = true → M → M → Prop
  const : ∀ s, kind s = false → M

/-- 重命名：source 上的部分单射，保持符号种类。 -/
structure PmRename {τ' : Type} (S : PmStruct τ') (A : Type) where
  source : Set (Option A)
  toFun : Option A → τ'
  inj : Set.InjOn toFun source
  kind_pres : ∀ s, S.kind (toFun s) = pm_kind s

/-- 重命名下句子的满足。 -/
def pm_sat {A τ' : Type} [LT A] (θ : Cardinal) (S : PmStruct τ') (f : PmRename S A) :
    PmSentence A → Prop
  | .orderAx => PmDense (S.rel (f.toFun none) (f.kind_pres none))
  | .cardAx => #S.M ≤ θ
  | .cmp a b _ => S.rel (f.toFun none) (f.kind_pres none)
      (S.const (f.toFun (some a)) (f.kind_pres (some a)))
      (S.const (f.toFun (some b)) (f.kind_pres (some b)))

/-- δ-伪模型（原文 Definition 4.3）：δ-forth 系统 + 每个重命名满足
support 落在其 domain 内的全部句子。 -/
def PmPseudo (θ δ : Cardinal) (A : Type) [LinearOrder A] : Prop :=
  ∃ (τ' : Type) (S : PmStruct τ') (F : Set (PmRename S A)),
    (∃ f ∈ F, f.source = ∅) ∧
    (∀ f ∈ F, #f.source < δ) ∧
    (∀ f ∈ F, ∀ σ : Set (Option A), #σ < δ → ∃ g ∈ F,
      f.source ⊆ g.source ∧ (∀ s ∈ f.source, g.toFun s = f.toFun s) ∧ σ ⊆ g.source) ∧
    (∀ f ∈ F, ∀ φ : PmSentence A, pm_support φ ⊆ f.source → pm_sat θ S f φ)

/-- 局部模型：每个 ≤θ 的子理论有 ≤θ 的普通模型（原文定理第 1 条）。 -/
def PmLocal (θ : Cardinal) (A : Type) [LinearOrder A] : Prop :=
  ∀ T : Set (PmSentence A), #T ≤ θ →
    ∃ (S : PmStruct (Option A)) (f : PmRename S A),
      S.kind = pm_kind ∧ f.source = Set.univ ∧ (∀ s, f.toFun s = s) ∧
      #S.M ≤ θ ∧ ∀ φ ∈ T, pm_sat θ S f φ

section SentenceCard

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]

/-- 理论基数 |T| = 2^θ。 -/
theorem pm_sentence_card (hθ : θ.IsRegular)
    (hdense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop))
    (hA : #(PmA θ ι V) = 2 ^ θ) :
    #(PmSentence (PmA θ ι V)) = 2 ^ θ := by
  have hinf : ℵ₀ ≤ 2 ^ θ := hθ.aleph0_le.trans (cantor θ).le
  apply le_antisymm
  · have hinj : Function.Injective
        (fun φ : PmSentence (PmA θ ι V) =>
          match φ with
          | .orderAx => Sum.inl ()
          | .cardAx => Sum.inr (Sum.inl ())
          | .cmp a b _ => Sum.inr (Sum.inr (a, b)) :
          PmSentence (PmA θ ι V) → Unit ⊕ Unit ⊕ (PmA θ ι V × PmA θ ι V)) := by
      intro φ ψ h
      cases φ <;> cases ψ <;>
        simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
        try obtain ⟨rfl, rfl⟩ := h <;> rfl
    calc #(PmSentence (PmA θ ι V))
        ≤ #(Unit ⊕ Unit ⊕ (PmA θ ι V × PmA θ ι V)) := mk_le_of_injective hinj
      _ = 1 + 1 + 2 ^ θ * 2 ^ θ := by
          simp [mk_sum, mk_prod, hA, add_assoc]
      _ = 2 ^ θ := by
          rw [mul_eq_self hinf]
          exact add_eq_right hinf (by
            calc (1 : Cardinal) + 1 ≤ ℵ₀ := by
                  exact_mod_cast natCast_le_aleph0 (n := 2)
              _ ≤ 2 ^ θ := hinf)
  · -- b ↦ c_⊥ < c_b（b≠⊥）
    have htop_ne : PmA.top hdense ≠ PmA.bot := by
      intro h
      have hmem : PmD.zero hθ.pos ∈ (PmA.top hdense).1 := trivial
      rw [h] at hmem
      exact hmem
    have hcard_ne : #{b : PmA θ ι V // b ≠ PmA.bot} = 2 ^ θ := by
      have hsum := mk_sum_compl ({PmA.bot} : Set (PmA θ ι V))
      rw [hA] at hsum
      have hcompl : #((({PmA.bot} : Set (PmA θ ι V))ᶜ : Set (PmA θ ι V))) =
          #{b : PmA θ ι V // b ≠ PmA.bot} := by
        apply mk_congr
        exact Equiv.subtypeEquivRight (fun b => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff])
      rw [hcompl] at hsum
      have hsing : #(({PmA.bot} : Set (PmA θ ι V))) = 1 := by simp
      rw [hsing] at hsum
      apply le_antisymm (by
        rw [← hsum]
        exact le_self_add.trans_eq (add_comm _ _)) _
      by_cases hκ : ℵ₀ ≤ #{b : PmA θ ι V // b ≠ PmA.bot}
      · calc (2 : Cardinal) ^ θ = 1 + #{b : PmA θ ι V // b ≠ PmA.bot} := hsum.symm
          _ ≤ #{b : PmA θ ι V // b ≠ PmA.bot} + #{b : PmA θ ι V // b ≠ PmA.bot} :=
              add_le_add (one_le_aleph0.trans hκ) le_rfl
          _ = #{b : PmA θ ι V // b ≠ PmA.bot} := add_eq_self hκ
      · push_neg at hκ
        have : (2 : Cardinal) ^ θ < ℵ₀ := by
          rw [← hsum]
          exact add_lt_of_lt le_rfl one_lt_aleph0 hκ
        exact absurd this (not_lt.mpr hinf)
    calc (2 : Cardinal) ^ θ = #{b : PmA θ ι V // b ≠ PmA.bot} := hcard_ne.symm
      _ ≤ #(PmSentence (PmA θ ι V)) := by
          apply mk_le_of_injective (f := fun b : {b : PmA θ ι V // b ≠ PmA.bot} =>
            PmSentence.cmp PmA.bot b.1 (PmA.bot_lt_iff.mpr b.2))
          intro b c h
          simp only [PmSentence.cmp.injEq] at h
          exact Subtype.ext h.2

end SentenceCard

section Local

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]

/-- A₀×ℚ 字典序稠密无端点。 -/
theorem pmDense_prodLex_rat {α : Type} [LinearOrder α] :
    PmDense (· < · : α ×ₗ ℚ → α ×ₗ ℚ → Prop) := by
  apply pmDense_of_linearOrder
  · rintro ⟨a, q⟩ ⟨a', q'⟩ h
    have h' : a < a' ∨ a = a' ∧ q < q' := Prod.Lex.lt_iff.mp h
    rcases h' with h | ⟨rfl, h⟩
    · exact ⟨(a, q + 1), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, lt_add_one q⟩),
        Prod.Lex.lt_iff.mpr (Or.inl h)⟩
    · have h1 : q < (q + q') / 2 := by linarith
      have h2 : (q + q') / 2 < q' := by linarith
      exact ⟨(a, (q + q') / 2), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h1⟩),
        Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h2⟩)⟩
  · rintro ⟨a, q⟩
    exact ⟨(a, q - 1), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, sub_lt_self q one_pos⟩)⟩
  · rintro ⟨a, q⟩
    exact ⟨(a, q + 1), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, lt_add_one q⟩)⟩

/-- 原文 §3：每个 ≤θ 子理论有 ≤θ 普通模型（A₀×ℚ 字典序）。 -/
theorem pm_local (hθ : θ.IsRegular) : PmLocal θ (PmA θ ι V) := by
  intro T hT
  -- 出现的常元下标集 A₀
  set A0 := ⋃ φ ∈ T, pm_consts φ with hA0
  have hA0card : #A0 ≤ θ := by
    calc #A0 ≤ #T * ⨆ φ : T, #(pm_consts φ.1) := by
          rw [hA0]
          exact mk_biUnion_le _ _
      _ ≤ #T * 2 := mul_le_mul' le_rfl
          (ciSup_le' (f := fun φ : T => #(pm_consts φ.1)) fun φ : T => by
          obtain ⟨φ, -⟩ := φ
          cases φ with
          | orderAx => simp [pm_consts]
          | cardAx => simp [pm_consts]
          | cmp a b _ =>
            calc #(pm_consts (PmSentence.cmp a b ‹_›))
                = #({a, b} : Set (PmA θ ι V)) := rfl
              _ ≤ 2 := by
                have h := mk_union_le ({a} : Set (PmA θ ι V)) {b}
                rw [Set.insert_eq]
                refine h.trans_eq ?_
                norm_num)
      _ ≤ θ * θ := mul_le_mul' hT (by
          calc (2 : Cardinal) ≤ ℵ₀ := by
                exact_mod_cast natCast_le_aleph0 (n := 2)
            _ ≤ θ := hθ.aleph0_le)
      _ = θ := mul_eq_self hθ.aleph0_le
  -- 论域 (A₀∪{⊥})×ℚ
  set A1 := {a : PmA θ ι V // a ∈ A0 ∪ {PmA.bot}} with hA1
  have hA1card : #A1 ≤ θ := by
    calc #A1 ≤ #(A0 ∪ {PmA.bot} : Set (PmA θ ι V)) := le_rfl
      _ ≤ #A0 + 1 := by
          exact (mk_union_le A0 {PmA.bot}).trans_eq (by simp)
      _ ≤ θ + θ := add_le_add hA0card (one_le_aleph0.trans hθ.aleph0_le)
      _ = θ := add_eq_self hθ.aleph0_le
  have hMcard : #(A1 ×ₗ ℚ) ≤ θ := by
    calc #(A1 ×ₗ ℚ) = #A1 * #ℚ := by
          show #(A1 × ℚ) = #A1 * #ℚ
          rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
      _ ≤ θ * θ := mul_le_mul' hA1card (by
          rw [Cardinal.mkRat]
          exact hθ.aleph0_le)
      _ = θ := mul_eq_self hθ.aleph0_le
  -- 常元解释
  set cval : PmA θ ι V → A1 ×ₗ ℚ := by
    classical
    exact fun a =>
      (⟨if a ∈ A0 then a else PmA.bot, by
        by_cases ha : a ∈ A0
        · simp [ha]
        · simp [ha]⟩, 0) with hcval
  have hcval_of_mem : ∀ a (ha : a ∈ A0), cval a = (⟨a, Or.inl ha⟩, 0) := by
    intro a ha
    rw [hcval]
    dsimp only
    congr 1
    apply Subtype.ext
    exact if_pos ha
  -- 结构与恒等重命名
  let S : PmStruct (Option (PmA θ ι V)) :=
    { kind := pm_kind
      M := A1 ×ₗ ℚ
      rel := fun s _ => match s with
        | none => (· < ·)
        | some _ => fun _ _ => False
      const := fun s _ => match s with
        | none => (⟨⟨PmA.bot, Or.inr rfl⟩, 0⟩ : A1 ×ₗ ℚ)
        | some a => cval a }
  let f : PmRename S (PmA θ ι V) :=
    { source := Set.univ
      toFun := id
      inj := Set.injOn_id _
      kind_pres := fun s => rfl }
  refine ⟨S, f, rfl, rfl, fun s => rfl, hMcard, ?_⟩
  intro φ hφ
  cases φ with
  | orderAx => exact pmDense_prodLex_rat
  | cardAx => exact hMcard
  | cmp a b hab =>
    have ha : a ∈ A0 := Set.mem_biUnion hφ (by simp [pm_consts])
    have hb : b ∈ A0 := Set.mem_biUnion hφ (by simp [pm_consts])
    show (cval a : A1 ×ₗ ℚ) < cval b
    rw [hcval_of_mem a ha, hcval_of_mem b hb]
    exact Prod.Lex.lt_iff.mpr (Or.inl hab)

end Local
