/-
整题覆盖：原文定理全部结论——|T|=2^θ、每 ≤θ 子理论有 ≤θ 普通模型、
θ-伪模型存在、无 θ⁺-伪模型（θ=ω 即回答 Boney–Dimopoulos–Gitman–Magidor
Question 4.10）。编码说明：D 用显式模型（支撑 <θ 的字典序函数）代替原文
超限插入构造，插值由逐坐标贪心递归给出；|A|=2^θ 用切注入代替二元区间树；
句子/重命名按三类句子与部分单射编码（source 外哑值保持符号种类）；
θ^{<θ}=θ 形式化为 ∀κ<θ, θ^κ≤θ。无外部定理假设，无 sorry。
-/

import PmPseudo
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Data.EReal.Basic
import Mathlib.Order.Prod.Lex.Basic

/-!
# 伪模型相邻层分离：主定理组装

原文定理：θ 无限正则、θ^{<θ}=θ（形式化为 ∀κ<θ, θ^κ≤θ）时，
存在基数 2^θ 的理论 T：每个 ≤θ 子理论有 ≤θ 模型，有 θ-伪模型，
无 θ⁺-伪模型。θ=ω 时值域 V=ℚ；θ>ω 时 V=ι×ₗEReal（ι=θ.ord 以下序数）。
-/

open Cardinal Order

section Iota

variable {θ : Cardinal} (hθ : θ.IsRegular)

/-- 指标集 ι = θ.ord 的序型载体（Type 0）。 -/
abbrev PmIota (θ : Cardinal) : Type := θ.ord.ToType

theorem pmIota_card : #(PmIota θ) = θ := mk_ord_toType θ

include hθ in
theorem pmIota_succ_lt (β : PmIota θ) : β.toOrd.1 + 1 < θ.ord := by
  have hβ : β.toOrd.1.card < θ := Cardinal.lt_ord.mp β.toOrd.2
  rw [Cardinal.lt_ord]
  calc (β.toOrd.1 + 1).card ≤ β.toOrd.1.card + 1 := by
        have h := Ordinal.card_add β.toOrd.1 1
        simpa using h.le
    _ < θ := add_lt_of_lt hθ.aleph0_le hβ
        (one_lt_aleph0.trans_le hθ.aleph0_le)

include hθ in
theorem pmIota_bound : ∀ U : Set (PmIota θ), #U < θ →
    ∃ α, ∀ β ∈ U, β < α := by
  intro U hU
  set α₀ := ⨆ β : U, (β.1.toOrd.1 + 1) with hα₀
  have hα₀lt : α₀ < θ.ord := by
    rw [hα₀]
    apply Ordinal.iSup_lt_of_lt_cof _ (fun β : U => pmIota_succ_lt hθ β.1)
    rw [hθ.cof_ord]
    exact hU
  refine ⟨Ordinal.ToType.mk ⟨α₀, hα₀lt⟩, fun β hβ => ?_⟩
  have hle : β.toOrd.1 + 1 ≤ α₀ := Ordinal.le_iSup (fun β : U => β.1.toOrd.1 + 1) ⟨β, hβ⟩
  have hlt : β.toOrd.1 < α₀ :=
    (lt_add_one _).trans_le hle
  rw [← Ordinal.ToType.mk.right_inv β]
  exact Ordinal.ToType.mk.lt_iff_lt.mpr hlt

include hθ in
theorem pmIota_seg : ∀ α : PmIota θ, #{β : PmIota θ // β < α} < θ := by
  intro α
  have hequiv : {β : PmIota θ // β < α} ≃ {γ : Ordinal // γ < α.toOrd.1} :=
    { toFun := fun β => ⟨β.1.toOrd.1,
        Ordinal.ToType.mk.lt_iff_lt.mp (by simpa using β.2)⟩
      invFun := fun γ => ⟨Ordinal.ToType.mk ⟨γ.1, γ.2.trans α.toOrd.2⟩, by
        have h : Ordinal.ToType.mk ⟨γ.1, γ.2.trans α.toOrd.2⟩ <
            Ordinal.ToType.mk α.toOrd :=
          Ordinal.ToType.mk.lt_iff_lt.mpr γ.2
        simpa using h⟩
      left_inv := fun β => by
        apply Subtype.ext
        exact Ordinal.ToType.mk.right_inv β.1
      right_inv := fun γ => by apply Subtype.ext; simp }
  have hcard : #{β : PmIota θ // β < α} = α.toOrd.1.card := by
    have h := mk_congr (Equiv.ulift.trans hequiv)
    rw [mk_uLift] at h
    exact Cardinal.lift_injective (h.trans (Ordinal.cardinalMk_Iio α.toOrd.1))
  rw [hcard]
  exact Cardinal.lt_ord.mp α.toOrd.2

include hθ in
theorem pmIota_notop : ∀ α : PmIota θ, ∃ β, α < β := by
  intro α
  refine ⟨Ordinal.ToType.mk ⟨α.toOrd.1 + 1, pmIota_succ_lt hθ α⟩, ?_⟩
  have h : Ordinal.ToType.mk α.toOrd <
      Ordinal.ToType.mk ⟨α.toOrd.1 + 1, pmIota_succ_lt hθ α⟩ :=
    Ordinal.ToType.mk.lt_iff_lt.mpr (lt_add_one α.toOrd.1)
  simpa using h

end Iota

section RatValue

/-- θ=ω 时 V=ℚ 的上确界（有限集取最大元）。 -/
theorem pm_rat_sup {S : Set ℚ} (hne : S.Nonempty) (hS : #S < ℵ₀) :
    ∃ a, IsLUB S a := by
  have hfin : S.Finite := by
    rw [Cardinal.mk_lt_aleph0_iff, Set.finite_coe_iff] at hS
    exact hS
  refine ⟨hfin.toFinset.max' (by
    rw [Set.Finite.toFinset_nonempty]
    exact hne), ⟨fun s hs => ?_, fun b hb => ?_⟩⟩
  · exact Finset.le_max' _ _ (by simpa using hs)
  · exact hb (by
      have := Finset.max'_mem hfin.toFinset (by
        rw [Set.Finite.toFinset_nonempty]
        exact hne)
      simpa using this)

theorem pm_rat_inf {S : Set ℚ} (hne : S.Nonempty) (hS : #S < ℵ₀) :
    ∃ a, IsGLB S a := by
  have hfin : S.Finite := by
    rw [Cardinal.mk_lt_aleph0_iff, Set.finite_coe_iff] at hS
    exact hS
  refine ⟨hfin.toFinset.min' (by
    rw [Set.Finite.toFinset_nonempty]
    exact hne), ⟨fun s hs => ?_, fun b hb => ?_⟩⟩
  · exact Finset.min'_le _ _ (by simpa using hs)
  · exact hb (by
      have := Finset.min'_mem hfin.toFinset (by
        rw [Set.Finite.toFinset_nonempty]
        exact hne)
      simpa using this)

end RatValue

section ERealValue

variable {θ : Cardinal} (hθ : θ.IsRegular) (hθgt : ℵ₀ < θ)
variable (hpow : ∀ κ < θ, θ ^ κ ≤ θ)

include hθ hθgt hpow in
/-- #EReal ≤ 𝔠 ≤ θ（θ>ω 时）。 -/
theorem pm_ereal_card_le : #EReal ≤ θ := by
  have h1 : #EReal ≤ 𝔠 + 2 := by
    have hinj : Function.Injective
        (fun e : EReal => if e = ⊥ then Sum.inr (Sum.inl ())
          else if e = ⊤ then Sum.inr (Sum.inr ())
          else Sum.inl e.toReal :
          EReal → ℝ ⊕ Unit ⊕ Unit) := by
      classical
      intro a b hab
      dsimp only at hab
      by_cases ha : a = ⊥
      · rw [if_pos ha] at hab
        by_cases hb : b = ⊥
        · rw [ha, hb]
        · rw [if_neg hb] at hab
          by_cases hb' : b = ⊤
          · rw [if_pos hb'] at hab
            simp at hab
          · rw [if_neg hb'] at hab
            simp at hab
      · rw [if_neg ha] at hab
        by_cases ha' : a = ⊤
        · rw [if_pos ha'] at hab
          by_cases hb : b = ⊥
          · rw [if_pos hb] at hab
            simp at hab
          · rw [if_neg hb] at hab
            by_cases hb' : b = ⊤
            · rw [ha', hb']
            · rw [if_neg hb'] at hab
              simp at hab
        · rw [if_neg ha'] at hab
          by_cases hb : b = ⊥
          · rw [if_pos hb] at hab
            simp at hab
          · rw [if_neg hb] at hab
            by_cases hb' : b = ⊤
            · rw [if_pos hb'] at hab
              simp at hab
            · rw [if_neg hb'] at hab
              simp only [Sum.inl.injEq] at hab
              have h1 : ((a.toReal : ℝ) : EReal) = a := EReal.coe_toReal ha' ha
              have h2 : ((b.toReal : ℝ) : EReal) = b := EReal.coe_toReal hb' hb
              rw [← h1, ← h2, hab]
    calc #EReal ≤ #(ℝ ⊕ Unit ⊕ Unit) := mk_le_of_injective hinj
      _ = 𝔠 + 2 := by simp [mk_sum, mk_real]
  have h2 : 𝔠 ≤ θ := by
    calc 𝔠 = 2 ^ ℵ₀ := rfl
      _ ≤ θ ^ ℵ₀ := power_le_power_right (by
          calc (2 : Cardinal) ≤ ℵ₀ := by
                exact_mod_cast natCast_le_aleph0 (n := 2)
            _ ≤ θ := hθ.aleph0_le)
      _ ≤ θ := hpow ℵ₀ hθgt
  calc #EReal ≤ 𝔠 + 2 := h1
    _ ≤ θ + θ := add_le_add h2 (by
        calc (2 : Cardinal) ≤ ℵ₀ := by
              exact_mod_cast natCast_le_aleph0 (n := 2)
          _ ≤ θ := hθ.aleph0_le)
    _ = θ := add_eq_self hθ.aleph0_le

include hθ in
/-- V=ι×ₗEReal 的 <θ 上确界。 -/
theorem pm_prodLex_sup {S : Set (PmIota θ ×ₗ EReal)} (hne : S.Nonempty)
    (hS : #S < θ) : ∃ a, IsLUB S a := by
  set U := Prod.fst '' S with hU
  have hUcard : #U < θ := mk_image_le.trans_lt hS
  obtain ⟨αstar, hαstar⟩ := pmIota_bound hθ U hUcard
  -- 最小上界坐标 α₀
  set B := {α : PmIota θ | ∀ β ∈ U, β ≤ α} with hB
  have hBne : B.Nonempty := ⟨αstar, fun β hβ => (hαstar β hβ).le⟩
  set α₀ := wellFounded_lt.min B hBne with hα₀
  have hα₀B : α₀ ∈ B := wellFounded_lt.min_mem B hBne
  set q₀ := {q : EReal | (α₀, q) ∈ S} with hq₀
  refine ⟨(α₀, sSup q₀), ⟨?_, ?_⟩⟩
  · rintro ⟨α, q⟩ hαq
    have hαle : α ≤ α₀ := hα₀B α ⟨⟨α, q⟩, hαq, rfl⟩
    rcases hαle.lt_or_eq with h | rfl
    · exact Prod.Lex.le_iff.mpr (Or.inl h)
    · exact Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, le_sSup hαq⟩)
  · rintro ⟨β, r⟩ hβr
    rcases lt_trichotomy β α₀ with h | rfl | h
    · -- β<α₀ 不是上界坐标，矛盾
      have hβB : β ∉ B := fun hβB =>
        wellFounded_lt.not_lt_min B hβB h
      rw [hB] at hβB
      simp only [Set.mem_setOf_eq] at hβB
      push_neg at hβB
      obtain ⟨α, hαU, hαβ⟩ := hβB
      obtain ⟨⟨α', q⟩, hα'q, hα'α⟩ := hαU
      simp only [] at hα'α
      subst hα'α
      have hle : α' < β ∨ α' = β ∧ q ≤ r := Prod.Lex.le_iff.mp (hβr hα'q)
      rcases hle with hle | ⟨hle, -⟩
      · exact absurd hle (not_lt.mpr hαβ.le)
      · exact absurd hle (ne_of_gt hαβ)
    · refine Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, ?_⟩)
      apply sSup_le
      intro q hq
      have hle : α₀ < α₀ ∨ α₀ = α₀ ∧ q ≤ r := Prod.Lex.le_iff.mp (hβr hq)
      rcases hle with hle | ⟨-, hle⟩
      · exact absurd hle (lt_irrefl _)
      · exact hle
    · exact Prod.Lex.le_iff.mpr (Or.inl h)

include hθ in
/-- V=ι×ₗEReal 的 <θ 下确界。 -/
theorem pm_prodLex_inf {S : Set (PmIota θ ×ₗ EReal)} (hne : S.Nonempty)
    (hS : #S < θ) : ∃ a, IsGLB S a := by
  set U := Prod.fst '' S with hU
  have hUne : U.Nonempty := hne.image _
  set α₁ := wellFounded_lt.min U hUne with hα₁
  have hα₁U : α₁ ∈ U := wellFounded_lt.min_mem U hUne
  obtain ⟨⟨α', q'⟩, hα'q', hα'α⟩ := hα₁U
  simp only [] at hα'α
  subst hα'α
  set q₁ := {q : EReal | (α₁, q) ∈ S} with hq₁
  refine ⟨(α₁, sInf q₁), ⟨?_, ?_⟩⟩
  · rintro ⟨α, q⟩ hαq
    have hαge : α₁ ≤ α := by
      by_contra h
      push_neg at h
      exact wellFounded_lt.not_lt_min U ⟨⟨α, q⟩, hαq, rfl⟩ h
    rcases hαge.lt_or_eq with h | h
    · exact Prod.Lex.le_iff.mpr (Or.inl h)
    · subst h
      exact Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, sInf_le hαq⟩)
  · rintro ⟨β, r⟩ hβr
    rcases lt_trichotomy β α₁ with h | rfl | h
    · exact Prod.Lex.le_iff.mpr (Or.inl h)
    · refine Prod.Lex.le_iff.mpr (Or.inr ⟨rfl, ?_⟩)
      apply le_sInf
      intro q hq
      have hle : α₁ < α₁ ∨ α₁ = α₁ ∧ r ≤ q := Prod.Lex.le_iff.mp (hβr hq)
      rcases hle with hle | ⟨-, hle⟩
      · exact absurd hle (lt_irrefl _)
      · exact hle
    · have hle : β < α₁ ∨ β = α₁ ∧ r ≤ q' := Prod.Lex.le_iff.mp (hβr hα'q')
      rcases hle with hle | ⟨hle, -⟩
      · exact absurd hle (not_lt.mpr h.le)
      · exact absurd hle (ne_of_gt h)

end ERealValue

/-- 原文定理：θ 无限正则、θ^{<θ}=θ 时相邻伪模型层严格分离。 -/
theorem pm_main (θ : Cardinal) (hθ : θ.IsRegular)
    (hpow : ∀ κ < θ, θ ^ κ ≤ θ) :
    ∃ (A : Type) (inst : LinearOrder A),
      #(@PmSentence A inst.toLT) = 2 ^ θ ∧
      @PmLocal θ A inst ∧
      @PmPseudo θ θ A inst ∧
      ¬ @PmPseudo θ (Order.succ θ) A inst := by
  rcases hθ.aleph0_le.lt_or_eq with hθgt | hθeq
  · -- θ>ω：V=ι×ₗEReal
    letI : Zero (PmIota θ) := ⟨Ordinal.ToType.mk ⟨0, hθ.ord_pos⟩⟩
    letI : Zero (PmIota θ ×ₗ EReal) := ⟨(0, 0)⟩
    have hV : #(PmIota θ ×ₗ EReal) ≤ θ := by
      calc #(PmIota θ ×ₗ EReal) = #(PmIota θ) * #EReal := by
            show #(PmIota θ × EReal) = #(PmIota θ) * #EReal
            rw [mk_prod, Cardinal.lift_id, Cardinal.lift_id]
        _ ≤ θ * θ := mul_le_mul' (pmIota_card (θ := θ)).le
            (pm_ereal_card_le hθ hθgt hpow)
        _ = θ := mul_eq_self hθ.aleph0_le
    have htop : ∀ a : PmIota θ ×ₗ EReal, ∃ b, a < b := by
      rintro ⟨α, q⟩
      obtain ⟨β, hβ⟩ := pmIota_notop hθ α
      exact ⟨(β, ⊥), Prod.Lex.lt_iff.mpr (Or.inl hβ)⟩
    have hneg : ∃ n : PmIota θ ×ₗ EReal, n < 0 := by
      have h : ((-1 : ℝ) : EReal) < 0 := by
        exact_mod_cast (by norm_num : (-1 : ℝ) < 0)
      exact ⟨(0, ((-1 : ℝ) : EReal)), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩)⟩
    have hvp : ∃ v p : PmIota θ ×ₗ EReal, 0 < v ∧ v < p := by
      have h1 : (0 : EReal) < ((1 / 2 : ℝ) : EReal) := by
        exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : ((1 / 2 : ℝ) : EReal) < ((1 : ℝ) : EReal) := by
        exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨(0, ((1 / 2 : ℝ) : EReal)), (0, ((1 : ℝ) : EReal)),
        Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h1⟩),
        Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h2⟩)⟩
    obtain ⟨h1, h2, h3, h4⟩ := pm_main_abstract hθ hpow (pmIota_card (θ := θ))
      (pmIota_bound hθ) (pmIota_seg hθ) (pmIota_notop hθ) hV
      (fun S hne hS => pm_prodLex_sup hθ hne hS)
      (fun S hne hS => pm_prodLex_inf hθ hne hS)
      htop hneg hvp
    exact ⟨PmA θ (PmIota θ) (PmIota θ ×ₗ EReal), inferInstance, h1, h2, h3, h4⟩
  · -- θ=ω：V=ℚ
    subst hθeq
    have hV : #ℚ ≤ ℵ₀ := by
      rw [Cardinal.mkRat]
    obtain ⟨h1, h2, h3, h4⟩ := pm_main_abstract hθ hpow (pmIota_card (θ := ℵ₀))
      (pmIota_bound hθ) (pmIota_seg hθ) (pmIota_notop hθ) hV
      (fun S hne hS => pm_rat_sup hne hS)
      (fun S hne hS => pm_rat_inf hne hS)
      (fun a => ⟨a + 1, by linarith⟩) ⟨-1, by norm_num⟩
      ⟨1 / 2, 1, by norm_num, by norm_num⟩
    exact ⟨PmA ℵ₀ (PmIota ℵ₀) ℚ, inferInstance, h1, h2, h3, h4⟩
