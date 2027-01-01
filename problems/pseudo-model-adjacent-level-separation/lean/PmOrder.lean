import Mathlib.Order.PiLex
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic

/-!
# 伪模型相邻层分离：饱和稠密序 D

原文 problems/pseudo-model-adjacent-level-separation/PaperProof.md §2。
原文用超限递归逐阶段插入插值点构造 θ-饱和稠密序；这里用显式模型：
D = 指标集 ι（#ι=θ、良序、<θ 子集有界）到值域 V 的 <θ 支撑函数，
字典序。V 抽象化：#V≤θ、<θ 子集有上下确界、无最大元、有负元。
插值用贪心逐坐标取左集值的上确界（原文插值性质的直接构造）。
-/

open Cardinal

/-- 稠密无端点严格线性序的谓词形式（理论的序公理）。 -/
def PmDense {M : Type} (R : M → M → Prop) : Prop :=
  (∀ x, ¬ R x x) ∧ (∀ x y z, R x y → R y z → R x z) ∧
  (∀ x y, x ≠ y → R x y ∨ R y x) ∧ (∀ x y, R x y → ∃ z, R x z ∧ R z y) ∧
  (∀ x, ∃ y, R y x) ∧ (∀ x, ∃ y, R x y)

/-- 线性序 + 稠密 + 无端点 ⇒ PmDense。 -/
theorem pmDense_of_linearOrder {M : Type} [LinearOrder M]
    (hd : ∀ x y : M, x < y → ∃ z, x < z ∧ z < y)
    (hl : ∀ x : M, ∃ y, y < x) (hr : ∀ x : M, ∃ y, x < y) : PmDense (· < · : M → M → Prop) :=
  ⟨fun x => lt_irrefl x, fun _ _ _ => lt_trans,
   fun x y h => lt_or_gt_of_ne h, hd, hl, hr⟩

/-- D：<θ 支撑函数 ι → V，字典序。 -/
def PmD (θ : Cardinal) (ι V : Type) [LinearOrder ι] [WellFoundedLT ι]
    [LinearOrder V] [Zero V] : Type :=
  {x : Lex (ι → V) // #(Function.support fun i => x i) < θ}

namespace PmD

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]

noncomputable instance : LinearOrder (PmD θ ι V) :=
  inferInstanceAs (LinearOrder
    {x : Lex (ι → V) // #(Function.support fun i => x i) < θ})

/-- D 元素在坐标 i 的值。 -/
def val (d : PmD θ ι V) (i : ι) : V := d.1 i

/-- 由 <θ 支撑函数造 D 元素。 -/
def mk (x : ι → V) (h : #(Function.support x) < θ) : PmD θ ι V :=
  ⟨toLex x, h⟩

@[simp] theorem val_mk (x : ι → V) (h : #(Function.support x) < θ) (i : ι) :
    val (mk x h) i = x i := rfl

theorem ext {d e : PmD θ ι V} (h : ∀ i, val d i = val e i) : d = e :=
  Subtype.ext (funext h)

theorem lt_iff {d e : PmD θ ι V} :
    d < e ↔ ∃ i, (∀ j < i, val d j = val e j) ∧ val d i < val e i := Iff.rfl

/-- 支撑外值为 0。 -/
theorem val_eq_zero_of_notMem {d : PmD θ ι V} {i : ι}
    (h : i ∉ Function.support (val d)) : val d i = 0 := by
  simpa [Function.support] using h

theorem support_card (d : PmD θ ι V) : #(Function.support (val d)) < θ := d.2

/-- 零函数元素。 -/
def zero (hθ : (0 : Cardinal) < θ) : PmD θ ι V :=
  mk 0 (by simpa using hθ)

@[simp] theorem val_zero (hθ : (0 : Cardinal) < θ) (i : ι) : val (zero hθ) i = 0 := rfl

/-- 单点支撑元素。 -/
def single (h1θ : (1 : Cardinal) < θ) (p : V) (β : ι) : PmD θ ι V :=
  mk (Function.update (0 : ι → V) β p) (by
    apply lt_of_le_of_lt _ h1θ
    calc #(Function.support (Function.update (0 : ι → V) β p))
        ≤ #({β} : Set ι) := mk_le_mk_of_subset (by
          intro i hi
          simp only [Function.support, ne_eq, Set.mem_setOf_eq] at hi
          by_contra hβ
          rw [Set.mem_singleton_iff] at hβ
          exact hi (by simp [Function.update_of_ne hβ]))
      _ = 1 := mk_singleton β)

@[simp] theorem val_single (h1θ : (1 : Cardinal) < θ) (p : V) (β i : ι) :
    val (single h1θ p β) i = Function.update (0 : ι → V) β p i := rfl

end PmD

section Pick

variable {θ : Cardinal} {V : Type} [LinearOrder V] [Zero V]
variable (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
variable (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
variable (htop : ∀ a : V, ∃ b, a < b)

include hsup hinf htop in
/-- 贪心一步的取值：两侧非空取左集上确界；只有左集取上确界上方；
只有右集取下确界下方（若存在）；两侧空取 0。 -/
noncomputable def pm_pick (S T : Set V) : V := by
  classical
  exact if h : S.Nonempty ∧ T.Nonempty ∧ #S < θ ∧ #T < θ then
    Classical.choose (hsup S h.1 h.2.2.1)
  else if h : S.Nonempty ∧ #S < θ then
    Classical.choose (htop (Classical.choose (hsup S h.1 h.2)))
  else if h : T.Nonempty ∧ #T < θ then
    if h' : ∃ x, x < Classical.choose (hinf T h.1 h.2) then Classical.choose h'
    else Classical.choose (hinf T h.1 h.2)
  else 0

include hsup hinf htop in
theorem pm_pick_spec {S T : Set V} (hS : #S < θ) (hT : #T < θ) :
    (S.Nonempty → T.Nonempty → IsLUB S (pm_pick hsup hinf htop S T)) ∧
    (S.Nonempty → T = ∅ → ∃ a, IsLUB S a ∧ a < pm_pick hsup hinf htop S T) ∧
    (S = ∅ → T.Nonempty → ∃ b, IsGLB T b ∧ pm_pick hsup hinf htop S T ≤ b ∧
      ((∃ x, x < b) → pm_pick hsup hinf htop S T < b)) ∧
    (S = ∅ → T = ∅ → pm_pick hsup hinf htop S T = 0) := by
  by_cases hSe : S.Nonempty <;> by_cases hTe : T.Nonempty
  · have h1 : S.Nonempty ∧ T.Nonempty ∧ #S < θ ∧ #T < θ := ⟨hSe, hTe, hS, hT⟩
    simp only [pm_pick, dif_pos h1]
    exact ⟨fun _ _ => Classical.choose_spec (hsup S hSe hS),
      fun _ h => absurd h (Set.nonempty_iff_ne_empty.mp hTe),
      fun h _ => absurd h (Set.nonempty_iff_ne_empty.mp hSe),
      fun h _ => absurd h (Set.nonempty_iff_ne_empty.mp hSe)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hTe
    have h1 : ¬ (S.Nonempty ∧ T.Nonempty ∧ #S < θ ∧ #T < θ) := by
      simp [hTe]
    have h2 : S.Nonempty ∧ #S < θ := ⟨hSe, hS⟩
    simp only [pm_pick, dif_neg h1, dif_pos h2]
    refine ⟨fun _ h => absurd h (by rw [hTe]; exact Set.not_nonempty_empty), fun _ _ => ?_,
      fun h _ => absurd h (Set.nonempty_iff_ne_empty.mp hSe),
      fun h _ => absurd h (Set.nonempty_iff_ne_empty.mp hSe)⟩
    exact ⟨_, Classical.choose_spec (hsup S hSe hS),
      Classical.choose_spec (htop _)⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hSe
    have h1 : ¬ (S.Nonempty ∧ T.Nonempty ∧ #S < θ ∧ #T < θ) := by simp [hSe]
    have h2 : ¬ (S.Nonempty ∧ #S < θ) := by simp [hSe]
    have h3 : T.Nonempty ∧ #T < θ := ⟨hTe, hT⟩
    simp only [pm_pick, dif_neg h1, dif_neg h2, dif_pos h3]
    refine ⟨fun h _ => absurd h (by rw [hSe]; exact Set.not_nonempty_empty),
      fun h _ => absurd h (by rw [hSe]; exact Set.not_nonempty_empty), fun _ _ => ?_,
      fun _ h => absurd h (Set.nonempty_iff_ne_empty.mp hTe)⟩
    refine ⟨_, Classical.choose_spec (hinf T hTe hT), ?_, ?_⟩
    · by_cases h' : ∃ x, x < Classical.choose (hinf T hTe hT)
      · rw [dif_pos h']; exact (Classical.choose_spec h').le
      · rw [dif_neg h']
    · intro hx
      rw [dif_pos hx]; exact Classical.choose_spec hx
  · rw [Set.not_nonempty_iff_eq_empty] at hSe hTe
    have h1 : ¬ (S.Nonempty ∧ T.Nonempty ∧ #S < θ ∧ #T < θ) := by simp [hSe]
    have h2 : ¬ (S.Nonempty ∧ #S < θ) := by simp [hSe]
    have h3 : ¬ (T.Nonempty ∧ #T < θ) := by simp [hTe]
    simp only [pm_pick, dif_neg h1, dif_neg h2, dif_neg h3]
    exact ⟨fun h _ => absurd h (by rw [hSe]; exact Set.not_nonempty_empty),
      fun h _ => absurd h (by rw [hSe]; exact Set.not_nonempty_empty),
      fun _ h => absurd h (by rw [hTe]; exact Set.not_nonempty_empty),
      fun _ _ => by simp⟩

end Pick

section Greedy

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]
variable (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
variable (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
variable (htop : ∀ a : V, ∃ b, a < b)

/-- 紧贴集：与 x 在 β 之前处处一致的元素。 -/
def pm_tight (L0 : Set (PmD θ ι V)) (x : ι → V) (β : ι) : Set (PmD θ ι V) :=
  {l ∈ L0 | ∀ γ < β, PmD.val l γ = x γ}

theorem pm_tight_subset (L0 : Set (PmD θ ι V)) (x : ι → V) (β : ι) :
    pm_tight L0 x β ⊆ L0 := fun _ h => h.1

include hsup hinf htop in
/-- 贪心函数：逐坐标对紧贴集的值用 pm_pick。 -/
noncomputable def pm_greedy (L0 R0 : Set (PmD θ ι V)) : ι → V :=
  WellFounded.fix (C := fun _ => V) wellFounded_lt fun β rec =>
    pm_pick hsup hinf htop
      ((fun l => PmD.val l β) '' {l ∈ L0 | ∀ γ (h : γ < β), PmD.val l γ = rec γ h})
      ((fun r => PmD.val r β) '' {r ∈ R0 | ∀ γ (h : γ < β), PmD.val r γ = rec γ h})

include hsup hinf htop in
theorem pm_greedy_eq (L0 R0 : Set (PmD θ ι V)) (β : ι) :
    pm_greedy hsup hinf htop L0 R0 β =
      pm_pick hsup hinf htop
        ((fun l => PmD.val l β) '' pm_tight L0 (pm_greedy hsup hinf htop L0 R0) β)
        ((fun r => PmD.val r β) '' pm_tight R0 (pm_greedy hsup hinf htop L0 R0) β) := by
  unfold pm_greedy
  rw [WellFounded.fix_eq]
  rfl

end Greedy

section Interp

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]
variable (hθ : θ.IsRegular)
variable (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
variable (hsup : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsLUB S a)
variable (hinf : ∀ S : Set V, S.Nonempty → #S < θ → ∃ a, IsGLB S a)
variable (htop : ∀ a : V, ∃ b, a < b) (hneg : ∃ n : V, n < 0)

include hθ hbound hsup hinf htop hneg in
/-- 原文 §2 插值性质：L₀,R₀ 各 <θ 且 L₀<R₀，则有 d 使 L₀<d<R₀。 -/
theorem pmD_interp {L0 R0 : Set (PmD θ ι V)} (hL : #L0 < θ) (hR : #R0 < θ)
    (hLR : ∀ l ∈ L0, ∀ r ∈ R0, l < r) :
    ∃ d, (∀ l ∈ L0, l < d) ∧ (∀ r ∈ R0, d < r) := by
  have h1θ : (1 : Cardinal) < θ := one_lt_aleph0.trans_le hθ.aleph0_le
  set x := pm_greedy hsup hinf htop L0 R0 with hx
  -- 支撑并 U 与界 α
  set U := ⋃ l ∈ (L0 ∪ R0), Function.support (PmD.val l) with hU
  have hLRcard : #((L0 ∪ R0) : Set (PmD θ ι V)) < θ :=
    (mk_union_le L0 R0).trans_lt (add_lt_of_lt hθ.aleph0_le hL hR)
  have hUcard : #U < θ := by
    rw [hU, card_biUnion_lt_iff_forall_of_isRegular hθ hLRcard]
    intro l _
    exact PmD.support_card l
  obtain ⟨α, hα⟩ := hbound U hUcard
  have hαU : α ∉ U := fun h => lt_irrefl α (hα α h)
  have hsupp_sub : ∀ l ∈ L0 ∪ R0, Function.support (PmD.val l) ⊆ U := by
    intro l hl
    rw [hU]
    exact Set.subset_biUnion_of_mem (s := L0 ∪ R0)
      (u := fun l => Function.support (PmD.val l)) hl
  have hval0 : ∀ l ∈ L0 ∪ R0, ∀ β ∉ U, PmD.val l β = 0 := by
    intro l hl β hβ
    exact PmD.val_eq_zero_of_notMem (fun h => hβ (hsupp_sub l hl h))
  -- 紧贴集值集的基数
  have htight_card : ∀ (S0 : Set (PmD θ ι V)) (β : ι), #S0 < θ →
      #((fun l => PmD.val l β) '' pm_tight S0 x β) < θ := by
    intro S0 β hS0
    exact (mk_image_le.trans (mk_le_mk_of_subset (pm_tight_subset S0 x β))).trans_lt hS0
  -- 紧贴的 l,r 在 β 处值可比
  have hval_le : ∀ β, ∀ l ∈ pm_tight L0 x β, ∀ r ∈ pm_tight R0 x β,
      PmD.val l β ≤ PmD.val r β := by
    intro β l hl r hr
    by_contra h
    push_neg at h
    obtain ⟨δ, hδ1, hδ2⟩ := PmD.lt_iff.mp (hLR l hl.1 r hr.1)
    rcases lt_trichotomy δ β with hδβ | rfl | hδβ
    · rw [hl.2 δ hδβ, hr.2 δ hδβ] at hδ2
      exact lt_irrefl _ hδ2
    · exact absurd hδ2 (not_lt.mpr h.le)
    · have e1 : PmD.val l β = PmD.val r β := by
        have := hδ1 β hδβ
        exact this
      rw [e1] at h
      exact lt_irrefl _ h
  -- x β 的刻画
  have hxβ : ∀ β, x β = pm_pick hsup hinf htop
      ((fun l => PmD.val l β) '' pm_tight L0 x β)
      ((fun r => PmD.val r β) '' pm_tight R0 x β) :=
    fun β => pm_greedy_eq hsup hinf htop L0 R0 β
  have hspec : ∀ β,
      ((pm_tight L0 x β).Nonempty → (pm_tight R0 x β).Nonempty →
        IsLUB ((fun l => PmD.val l β) '' pm_tight L0 x β) (x β)) ∧
      ((pm_tight L0 x β).Nonempty → pm_tight R0 x β = ∅ →
        ∃ a, IsLUB ((fun l => PmD.val l β) '' pm_tight L0 x β) a ∧ a < x β) ∧
      (pm_tight L0 x β = ∅ → (pm_tight R0 x β).Nonempty →
        ∃ b, IsGLB ((fun r => PmD.val r β) '' pm_tight R0 x β) b ∧ x β ≤ b ∧
          ((∃ y, y < b) → x β < b)) ∧
      (pm_tight L0 x β = ∅ → pm_tight R0 x β = ∅ → x β = 0) := by
    intro β
    rw [hxβ β]
    have h := pm_pick_spec hsup hinf htop (htight_card L0 β hL) (htight_card R0 β hR)
    refine ⟨fun h1 h2 => h.1 (h1.image _) (h2.image _), fun h1 h2 => ?_,
      fun h1 h2 => ?_, fun h1 h2 => h.2.2.2 (by simp [h1]) (by simp [h2])⟩
    · exact h.2.1 (h1.image _) (by simp [h2])
    · exact h.2.2.1 (by simp [h1]) (h2.image _)
  -- β ∉ U 时紧贴值集为 {0} 或空
  have hvalset : ∀ (S0 : Set (PmD θ ι V)) (β : ι), S0 ⊆ L0 ∪ R0 → β ∉ U →
      (pm_tight S0 x β).Nonempty →
      (fun l => PmD.val l β) '' pm_tight S0 x β = {0} := by
    intro S0 β hS0 hβ hne
    apply Set.Subset.antisymm
    · rintro _ ⟨l, hl, rfl⟩
      exact hval0 l (hS0 hl.1) β hβ
    · obtain ⟨l, hl⟩ := hne
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨l, hl, by dsimp only; rw [hy]; exact hval0 l (hS0 hl.1) β hβ⟩
  -- 支撑控制：U 外至多一个非零坐标
  have huniq : ∀ β₁ β₂ : ι, β₁ ∉ U → β₂ ∉ U → x β₁ ≠ 0 → x β₂ ≠ 0 → β₁ = β₂ := by
    intro β₁ β₂ hβ₁ hβ₂ hx1 hx2
    by_contra hne
    wlog hlt : β₁ < β₂ generalizing β₁ β₂ with H
    · exact H β₂ β₁ hβ₂ hβ₁ hx2 hx1 (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    -- β₁ 处必有一侧紧贴空、另一侧非空，且 x β₁ 越过 0
    have htight_mono : ∀ (S0 : Set (PmD θ ι V)) {β γ : ι}, β ≤ γ →
        pm_tight S0 x γ ⊆ pm_tight S0 x β := by
      intro S0 β γ hβγ l hl
      exact ⟨hl.1, fun δ hδ => hl.2 δ (hδ.trans_le hβγ)⟩
    by_cases hL1 : (pm_tight L0 x β₁).Nonempty
    · by_cases hR1 : (pm_tight R0 x β₁).Nonempty
      · -- 两侧非空：x β₁ = sup {0} = 0
        have hLUB := (hspec β₁).1 hL1 hR1
        rw [hvalset L0 β₁ Set.subset_union_left hβ₁ hL1] at hLUB
        exact hx1 (le_antisymm (hLUB.2 (by simp)) (hLUB.1 (by simp)))
      · rw [Set.not_nonempty_iff_eq_empty] at hR1
        obtain ⟨a, haLUB, ha⟩ := (hspec β₁).2.1 hL1 hR1
        rw [hvalset L0 β₁ Set.subset_union_left hβ₁ hL1] at haLUB
        have ha0 : a = 0 := le_antisymm (haLUB.2 (by simp)) (haLUB.1 (by simp))
        -- β₂ 处两侧紧贴皆空
        have hL2 : pm_tight L0 x β₂ = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro l hl
          have hl1 := htight_mono L0 hlt.le hl
          have : PmD.val l β₁ = x β₁ := hl.2 β₁ hlt
          rw [hval0 l (Or.inl hl.1) β₁ hβ₁] at this
          rw [ha0] at ha
          exact absurd this.symm (ne_of_gt ha)
        have hR2 : pm_tight R0 x β₂ = ∅ :=
          Set.eq_empty_of_subset_empty (hR1 ▸ htight_mono R0 hlt.le)
        exact hx2 ((hspec β₂).2.2.2 hL2 hR2)
    · rw [Set.not_nonempty_iff_eq_empty] at hL1
      by_cases hR1 : (pm_tight R0 x β₁).Nonempty
      · obtain ⟨b, hbGLB, -, hb⟩ := (hspec β₁).2.2.1 hL1 hR1
        rw [hvalset R0 β₁ Set.subset_union_right hβ₁ hR1] at hbGLB
        have hb0 : b = 0 := le_antisymm (hbGLB.1 (by simp)) (hbGLB.2 (by simp))
        have hxβ1 : x β₁ < 0 := hb0 ▸ hb (hb0.symm ▸ hneg)
        have hR2 : pm_tight R0 x β₂ = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro r hr
          have : PmD.val r β₁ = x β₁ := hr.2 β₁ hlt
          rw [hval0 r (Or.inr hr.1) β₁ hβ₁] at this
          exact absurd this (ne_of_gt hxβ1)
        have hL2 : pm_tight L0 x β₂ = ∅ :=
          Set.eq_empty_of_subset_empty (hL1 ▸ htight_mono L0 hlt.le)
        exact hx2 ((hspec β₂).2.2.2 hL2 hR2)
      · rw [Set.not_nonempty_iff_eq_empty] at hR1
        exact hx1 ((hspec β₁).2.2.2 hL1 hR1)
  -- 造 d
  have hsupp_x : #(Function.support x) < θ := by
    by_cases hex : ∃ β ∉ U, x β ≠ 0
    · obtain ⟨β₀, hβ₀, hxβ₀⟩ := hex
      have hsub : Function.support x ⊆ U ∪ {β₀} := by
        intro β hβ
        by_cases hβU : β ∈ U
        · exact Or.inl hβU
        · exact Or.inr (huniq β β₀ hβU hβ₀ hβ hxβ₀)
      have hsing : #({β₀} : Set ι) = 1 := by simp
      exact ((mk_le_mk_of_subset hsub).trans (mk_union_le U {β₀})).trans_lt
        (hsing ▸ add_lt_of_lt hθ.aleph0_le hUcard h1θ)
    · push_neg at hex
      have hsub : Function.support x ⊆ U := by
        intro β hβ
        by_contra hβU
        exact hβ (hex β hβU)
      exact (mk_le_mk_of_subset hsub).trans_lt hUcard
  refine ⟨PmD.mk x hsupp_x, ?_, ?_⟩
  · intro l hl
    by_cases hltight : l ∈ pm_tight L0 x α
    · -- l 紧贴到 α：R 侧 α 处紧贴必空，x α > 0
      have hRα : pm_tight R0 x α = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro r hr
        have heq : ∀ γ, PmD.val l γ = PmD.val r γ := by
          intro γ
          rcases lt_trichotomy γ α with hγα | hγα | hγα
          · rw [hltight.2 γ hγα, hr.2 γ hγα]
          · rw [hγα, hval0 l (Or.inl hl) α hαU, hval0 r (Or.inr hr.1) α hαU]
          · have hγU : γ ∉ U := fun h => absurd (hα γ h) (not_lt.mpr hγα.le)
            rw [hval0 l (Or.inl hl) γ hγU, hval0 r (Or.inr hr.1) γ hγU]
        exact absurd (hLR l hl r hr.1) (by rw [PmD.ext heq]; exact lt_irrefl _)
      obtain ⟨a, haLUB, ha⟩ := (hspec α).2.1 ⟨l, hltight⟩ hRα
      rw [hvalset L0 α Set.subset_union_left hαU ⟨l, hltight⟩] at haLUB
      have ha0 : a = 0 := le_antisymm (haLUB.2 (by simp)) (haLUB.1 (by simp))
      refine PmD.lt_iff.mpr ⟨α, fun γ hγ => ?_, ?_⟩
      · rw [PmD.val_mk, hltight.2 γ hγ]
      · rw [PmD.val_mk, hval0 l (Or.inl hl) α hαU, ← ha0]
        exact ha
    · -- l 在 α 前某最小 γ 处脱离紧贴
      have hex : ∃ γ < α, PmD.val l γ ≠ x γ := by
        by_contra h
        push_neg at h
        exact hltight ⟨hl, h⟩
      obtain ⟨γ, ⟨hγα, hγne⟩, hγmin⟩ :=
        wellFounded_lt.has_min {γ | γ < α ∧ PmD.val l γ ≠ x γ} hex
      have hagree : ∀ δ < γ, PmD.val l δ = x δ := by
        intro δ hδ
        by_contra hne
        exact (hγmin δ ⟨hδ.trans hγα, hne⟩) hδ
      have hltightγ : l ∈ pm_tight L0 x γ := ⟨hl, hagree⟩
      have hltγ : PmD.val l γ < x γ := by
        by_cases hRγ : (pm_tight R0 x γ).Nonempty
        · have hLUB := (hspec γ).1 ⟨l, hltightγ⟩ hRγ
          have hle : PmD.val l γ ≤ x γ := hLUB.1 ⟨l, hltightγ, rfl⟩
          exact hle.lt_of_ne hγne
        · rw [Set.not_nonempty_iff_eq_empty] at hRγ
          obtain ⟨a, haLUB, ha⟩ := (hspec γ).2.1 ⟨l, hltightγ⟩ hRγ
          exact (haLUB.1 ⟨l, hltightγ, rfl⟩).trans_lt ha
      exact PmD.lt_iff.mpr ⟨γ, fun δ hδ => by rw [PmD.val_mk, hagree δ hδ],
        by rw [PmD.val_mk]; exact hltγ⟩
  · intro r hr
    by_cases hrtight : r ∈ pm_tight R0 x α
    · have hLα : pm_tight L0 x α = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro l hl
        have heq : ∀ γ, PmD.val l γ = PmD.val r γ := by
          intro γ
          rcases lt_trichotomy γ α with hγα | hγα | hγα
          · rw [hl.2 γ hγα, hrtight.2 γ hγα]
          · rw [hγα, hval0 l (Or.inl hl.1) α hαU, hval0 r (Or.inr hr) α hαU]
          · have hγU : γ ∉ U := fun h => absurd (hα γ h) (not_lt.mpr hγα.le)
            rw [hval0 l (Or.inl hl.1) γ hγU, hval0 r (Or.inr hr) γ hγU]
        exact absurd (hLR l hl.1 r hr) (by rw [PmD.ext heq]; exact lt_irrefl _)
      obtain ⟨b, hbGLB, -, hb⟩ := (hspec α).2.2.1 hLα ⟨r, hrtight⟩
      rw [hvalset R0 α Set.subset_union_right hαU ⟨r, hrtight⟩] at hbGLB
      have hb0 : b = 0 := le_antisymm (hbGLB.1 (by simp)) (hbGLB.2 (by simp))
      refine PmD.lt_iff.mpr ⟨α, fun γ hγ => ?_, ?_⟩
      · rw [PmD.val_mk, hrtight.2 γ hγ]
      · rw [PmD.val_mk, hval0 r (Or.inr hr) α hαU]
        exact hb0 ▸ hb (hb0.symm ▸ hneg)
    · have hex : ∃ γ < α, PmD.val r γ ≠ x γ := by
        by_contra h
        push_neg at h
        exact hrtight ⟨hr, h⟩
      obtain ⟨γ, ⟨hγα, hγne⟩, hγmin⟩ :=
        wellFounded_lt.has_min {γ | γ < α ∧ PmD.val r γ ≠ x γ} hex
      have hagree : ∀ δ < γ, PmD.val r δ = x δ := by
        intro δ hδ
        by_contra hne
        exact (hγmin δ ⟨hδ.trans hγα, hne⟩) hδ
      have hrtightγ : r ∈ pm_tight R0 x γ := ⟨hr, hagree⟩
      have hltγ : x γ < PmD.val r γ := by
        by_cases hLγ : (pm_tight L0 x γ).Nonempty
        · have hLUB := (hspec γ).1 hLγ ⟨r, hrtightγ⟩
          have hle : x γ ≤ PmD.val r γ := by
            apply hLUB.2
            rintro _ ⟨l, hl, rfl⟩
            exact hval_le γ l hl r hrtightγ
          exact hle.lt_of_ne (Ne.symm hγne)
        · rw [Set.not_nonempty_iff_eq_empty] at hLγ
          obtain ⟨b, hbGLB, hb1, -⟩ := (hspec γ).2.2.1 hLγ ⟨r, hrtightγ⟩
          have hle : x γ ≤ PmD.val r γ :=
            hb1.trans (hbGLB.1 ⟨r, hrtightγ, rfl⟩)
          exact hle.lt_of_ne (Ne.symm hγne)
      exact PmD.lt_iff.mpr ⟨γ, fun δ hδ => by rw [PmD.val_mk, hagree δ hδ],
        by rw [PmD.val_mk]; exact hltγ⟩

include hθ hbound hsup hinf htop hneg in
/-- D 稠密无端点（插值的单点/空集情形）。 -/
theorem pmD_dense : PmDense (· < · : PmD θ ι V → PmD θ ι V → Prop) := by
  have h1θ : (1 : Cardinal) < θ := one_lt_aleph0.trans_le hθ.aleph0_le
  apply pmDense_of_linearOrder
  · intro d e hde
    obtain ⟨z, hz1, hz2⟩ := pmD_interp hθ hbound hsup hinf htop hneg
      (L0 := {d}) (R0 := {e}) (by simpa using h1θ) (by simpa using h1θ)
      (by simpa using hde)
    exact ⟨z, hz1 d rfl, hz2 e rfl⟩
  · intro d
    obtain ⟨z, -, hz2⟩ := pmD_interp hθ hbound hsup hinf htop hneg
      (L0 := ∅) (R0 := {d}) (by simp [hθ.pos]) (by simpa using h1θ)
      (by simp)
    exact ⟨z, hz2 d rfl⟩
  · intro d
    obtain ⟨z, hz1, -⟩ := pmD_interp hθ hbound hsup hinf htop hneg
      (L0 := {d}) (R0 := ∅) (by simpa using h1θ) (by simp [hθ.pos])
      (by simp)
    exact ⟨z, hz1 d rfl⟩

end Interp

section Card

variable {θ : Cardinal} {ι V : Type} [LinearOrder ι] [WellFoundedLT ι]
  [LinearOrder V] [Zero V]
variable (hθ : θ.IsRegular) (hpow : ∀ κ < θ, θ ^ κ ≤ θ)
variable (hι : #ι = θ) (hbound : ∀ U : Set ι, #U < θ → ∃ α, ∀ β ∈ U, β < α)
variable (hseg : ∀ α : ι, #{β : ι // β < α} < θ)
variable (hV : #V ≤ θ) (hvp : ∃ v p : V, 0 < v ∧ v < p)

include hθ hpow hι hbound hseg in
/-- <θ 子集的个数 ≤ θ（用初始段到 ι 的函数满射编码）。 -/
theorem pm_small_subsets_card : #{s : Set ι // #s < θ} ≤ θ := by
  have hsurj : Function.Surjective
      (fun f : Σ α : ι, ({β : ι // β < α} → ι) =>
        (⟨Set.range f.2, (mk_range_le).trans_lt (hseg f.1)⟩ :
          {s : Set ι // #s < θ})) := by
    intro ⟨s, hs⟩
    by_cases hsne : s.Nonempty
    · -- 取 α 使初始段基数 ≥ #s
      obtain ⟨α, hα⟩ := hbound s hs
      have hseg_ge : #s ≤ #{β : ι // β < α} := by
        apply mk_le_of_injective (f := fun x : s => (⟨x.1, hα x.1 x.2⟩ : {β : ι // β < α}))
        intro x y hxy
        dsimp only at hxy
        exact Subtype.ext (congrArg (fun z : {β : ι // β < α} => z.1) hxy)
      -- 由基数 ≤ 得满射
      obtain ⟨emb⟩ := (Cardinal.le_def s {β : ι // β < α}).mp hseg_ge
      obtain ⟨y0, hy0⟩ := hsne
      obtain ⟨g, hg⟩ : ∃ g : {β : ι // β < α} → s, Function.Surjective g := by
        classical
        refine ⟨fun β => if h : ∃ y : s, emb y = β then Classical.choose h
          else ⟨y0, hy0⟩, fun y => ⟨emb y, ?_⟩⟩
        dsimp only
        rw [dif_pos ⟨y, rfl⟩]
        have hspec := Classical.choose_spec
          (show ∃ z : s, emb z = emb y from ⟨y, rfl⟩)
        exact emb.injective hspec
      refine ⟨⟨α, fun β => (g β).1⟩, ?_⟩
      apply Subtype.ext
      apply Set.Subset.antisymm
      · rintro _ ⟨β, rfl⟩
        exact (g β).2
      · intro y hy
        obtain ⟨β, hβ⟩ := hg ⟨y, hy⟩
        exact ⟨β, congrArg Subtype.val hβ⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hsne
      -- 最小元的初始段为空
      have hιne : Nonempty ι := by
        by_contra h
        rw [not_nonempty_iff] at h
        have h0 : #ι = 0 := mk_eq_zero ι
        rw [hι] at h0
        exact hθ.ne_zero h0
      obtain ⟨α, -, hα⟩ := wellFounded_lt.has_min (Set.univ : Set ι)
        ⟨Classical.arbitrary ι, trivial⟩
      refine ⟨⟨α, fun β => absurd β.2 (hα β.1 trivial)⟩, ?_⟩
      subst hsne
      apply Subtype.ext
      rw [Set.range_eq_empty_iff]
      exact ⟨fun β => absurd β.2 (hα β.1 trivial)⟩
  calc #{s : Set ι // #s < θ}
      ≤ #(Σ α : ι, ({β : ι // β < α} → ι)) := mk_le_of_surjective hsurj
    _ = Cardinal.sum (fun α : ι => #({β : ι // β < α} → ι)) := mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ι => θ) := by
        apply sum_le_sum
        intro α
        rw [mk_arrow]
        simp only [lift_id]
        exact (power_le_power_right hι.le).trans (hpow _ (hseg α))
    _ = #ι * θ := sum_const' ι θ
    _ = θ := by rw [hι, mul_eq_self hθ.aleph0_le]

include hθ hpow hι hbound hseg hV hvp in
/-- #D = θ。 -/
theorem pmD_card : #(PmD θ ι V) = θ := by
  obtain ⟨v, p, hv, hvp'⟩ := hvp
  have hp0 : p ≠ 0 := ne_of_gt (hv.trans hvp')
  apply le_antisymm
  · -- 注入到 Σ (小支撑), (支撑内函数)
    have hinj : Function.Injective
        (fun d : PmD θ ι V =>
          (⟨⟨Function.support (PmD.val d), PmD.support_card d⟩,
            ⟨PmD.val d, Set.Subset.rfl⟩⟩ :
            Σ s : {s : Set ι // #s < θ}, {x : ι → V // Function.support x ⊆ s.1})) := by
      intro d e hde
      apply PmD.ext
      intro i
      exact congrArg (fun f => f.2.1 i) hde
    calc #(PmD θ ι V)
        ≤ #(Σ s : {s : Set ι // #s < θ}, {x : ι → V // Function.support x ⊆ s.1}) :=
          mk_le_of_injective hinj
      _ = Cardinal.sum (fun s : {s : Set ι // #s < θ} =>
            #{x : ι → V // Function.support x ⊆ s.1}) := mk_sigma _
      _ ≤ Cardinal.sum (fun _ : {s : Set ι // #s < θ} => θ) := by
          apply sum_le_sum
          intro s
          have hle : #{x : ι → V // Function.support x ⊆ s.1} ≤ #(s.1 → V) := by
            apply mk_le_of_injective (f := fun x : {x : ι → V //
                Function.support x ⊆ s.1} => fun i : s.1 => x.1 i.1)
            intro x y hxy
            apply Subtype.ext
            funext i
            by_cases hi : i ∈ s.1
            · exact congrFun hxy ⟨i, hi⟩
            · have hx0 : x.1 i = 0 := by
                by_contra h
                exact hi (x.2 h)
              have hy0 : y.1 i = 0 := by
                by_contra h
                exact hi (y.2 h)
              rw [hx0, hy0]
          refine hle.trans ?_
          rw [mk_arrow]
          simp only [lift_id]
          exact (power_le_power_right hV).trans (hpow _ s.2)
      _ = #{s : Set ι // #s < θ} * θ := sum_const' _ θ
      _ ≤ θ * θ := mul_le_mul' (pm_small_subsets_card hθ hpow hι hbound hseg) le_rfl
      _ = θ := mul_eq_self hθ.aleph0_le
  · -- ι 注入 D：单点支撑
    have h1θ : (1 : Cardinal) < θ := one_lt_aleph0.trans_le hθ.aleph0_le
    have hinj : Function.Injective (PmD.single (ι := ι) h1θ p) := by
      intro β γ hβγ
      by_contra hne
      have h := congrArg (fun d => PmD.val d β) hβγ
      simp only [PmD.val_single, Function.update_self] at h
      rw [Function.update_of_ne hne] at h
      simp only [Pi.zero_apply] at h
      exact hp0 h
    calc θ = #ι := hι.symm
      _ ≤ #(PmD θ ι V) := mk_le_of_injective hinj

end Card
