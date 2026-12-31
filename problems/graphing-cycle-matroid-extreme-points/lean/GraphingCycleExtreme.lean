/-
形式化范围：原文定理（treeing 的 mm₊/bmm₊ 极端点为指标函数）的有限树版本。
有限森林上圈拟阵秩 ρ(A) = |A|；mm₊ 约束写成支撑形式
Σ_{e∈A} f(e) ≤ |V(A)| − 1（A 连通时即 ρ(A) = |V(A)| − 1，一般 A 由
各分量求和等价），由此 mm₊ 化为立方体 [0,1]^E。
按原文路线形式化两步：Lemma 1 端点分配判据的有限版——叶归纳构造分数
端点分配 (1) 并证支撑界（原文 (3) 的有限对应）；以及 §3 扰动思想的
有限版——分数坐标处双向扰动——得极端点恰为指标函数。
编码：有限森林以端点函数 s, t : E → V（s ≠ t）与无圈条件
|A| + 1 ≤ |V(A)|（A 非空）给出，这是无圈的通常等价刻画，参数取最弱形式。
未做：graphing/Borel 测度、质量输运、§4 正测度同时扰动、§6 有限块扩张。
有限情形这些塌缩为上述组合论证，在此明示，不冒充一般情形。
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Gc

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
  {s t : E → V} {f : E → ℝ}

/-- 边集 `A` 的支撑顶点集 `V(A)`。 -/
def gc_supp (s t : E → V) (A : Finset E) : Finset V :=
  A.biUnion fun e => {s e, t e}

lemma gc_mem_supp {A : Finset E} {v : V} :
    v ∈ gc_supp s t A ↔ ∃ e ∈ A, s e = v ∨ t e = v := by
  simp [gc_supp, eq_comm]

/-- 有限森林：端点不同，且每非空边集张成至少 `|A| + 1` 个顶点（无圈）。 -/
structure GcForest (s t : E → V) : Prop where
  gc_ne : ∀ e, s e ≠ t e
  gc_acyclic : ∀ A : Finset E, A.Nonempty → A.card + 1 ≤ (gc_supp s t A).card

/-- 顶点 `v` 在边集 `A` 中的度数（两端分别计数）。 -/
def gc_deg (s t : E → V) (A : Finset E) (v : V) : ℕ :=
  (A.filter fun e => s e = v).card + (A.filter fun e => t e = v).card

/-- 度数和为边数的两倍。 -/
lemma gc_sum_deg (A : Finset E) :
    ∑ v ∈ gc_supp s t A, gc_deg s t A v = 2 * A.card := by
  have hs : ∑ v ∈ gc_supp s t A, (A.filter fun e => s e = v).card = A.card :=
    (Finset.card_eq_sum_card_fiberwise
      (fun e he => gc_mem_supp.mpr ⟨e, he, Or.inl rfl⟩)).symm
  have ht : ∑ v ∈ gc_supp s t A, (A.filter fun e => t e = v).card = A.card :=
    (Finset.card_eq_sum_card_fiberwise
      (fun e he => gc_mem_supp.mpr ⟨e, he, Or.inr rfl⟩)).symm
  simp only [gc_deg, Finset.sum_add_distrib, hs, ht]
  ring

/-- 有限森林的叶：非空边集必有恰关联一条边的顶点。 -/
lemma gc_exists_leaf (h : GcForest s t) {A : Finset E} (hA : A.Nonempty) :
    ∃ v e, e ∈ A ∧ (s e = v ∨ t e = v) ∧
      ∀ e' ∈ A, (s e' = v ∨ t e' = v) → e' = e := by
  have hex : ∃ v ∈ gc_supp s t A, gc_deg s t A v ≤ 1 := by
    by_contra hc
    push Not at hc
    have hsum : ∑ _v ∈ gc_supp s t A, 2 ≤ ∑ v ∈ gc_supp s t A, gc_deg s t A v :=
      Finset.sum_le_sum fun v hv => hc v hv
    rw [gc_sum_deg, Finset.sum_const, smul_eq_mul] at hsum
    have := h.gc_acyclic A hA
    omega
  obtain ⟨v, hv, hdeg⟩ := hex
  obtain ⟨e, he, hev⟩ := gc_mem_supp.mp hv
  refine ⟨v, e, he, hev, fun e' he' he'v => ?_⟩
  by_contra hne
  unfold gc_deg at hdeg
  have hpos : ∀ (u : E → V), (∃ x ∈ A, u x = v) →
      0 < (A.filter fun x => u x = v).card :=
    fun u ⟨x, hx, hux⟩ => Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hux⟩⟩
  have htwo : ∀ (u : E → V), u e = v → u e' = v →
      2 ≤ (A.filter fun x => u x = v).card := fun u hu hu' =>
    Finset.one_lt_card.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hu⟩,
      e', Finset.mem_filter.mpr ⟨he', hu'⟩, Ne.symm hne⟩
  rcases hev with h1 | h1 <;> rcases he'v with h2 | h2
  · have := htwo s h1 h2; omega
  · have h1' := hpos s ⟨e, he, h1⟩; have h2' := hpos t ⟨e', he', h2⟩; omega
  · have h1' := hpos t ⟨e, he, h1⟩; have h2' := hpos s ⟨e', he', h2⟩; omega
  · have := htwo t h1 h2; omega

/-- 原文 (1) 的分数端点分配：`g v e` 为边 `e` 分给端点 `v` 的份额，
每边两端份额和为 `f e`，每顶点总份额至多 1。 -/
def gc_alloc [Fintype E] (s t : E → V) (f : E → ℝ) (g : V → E → ℝ) : Prop :=
  (∀ v e, 0 ≤ g v e) ∧ (∀ v e, v ≠ s e → v ≠ t e → g v e = 0) ∧
    (∀ e, g (s e) e + g (t e) e = f e) ∧ ∀ v, ∑ e, g v e ≤ 1

/-- 分配存在性（原文 Lemma 1 必要方向的有限版）：叶边份额全给叶顶点，
删叶归纳。 -/
lemma gc_alloc_exists_aux (h : GcForest s t) :
    ∀ n, ∀ A : Finset E, A.card = n → ∀ f : E → ℝ,
      (∀ e ∈ A, 0 ≤ f e ∧ f e ≤ 1) → ∃ g : V → E → ℝ,
        (∀ v e, 0 ≤ g v e) ∧ (∀ v e, v ≠ s e → v ≠ t e → g v e = 0) ∧
          (∀ e ∈ A, g (s e) e + g (t e) e = f e) ∧
          (∀ e ∉ A, ∀ v, g v e = 0) ∧ ∀ v, ∑ e ∈ A, g v e ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro A hA f _
    have : A = ∅ := Finset.card_eq_zero.mp hA
    subst this
    exact ⟨fun _ _ => 0, by simp⟩
  | succ n ih =>
    intro A hA f hf
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, e, he, hev, huniq⟩ := gc_exists_leaf h hAne
    obtain ⟨g, hg0, hginc, hgsum, hgout, hgcap⟩ := ih (A.erase e)
      (by rw [Finset.card_erase_of_mem he, hA]; omega) f
      (fun e' he' => hf e' (Finset.mem_of_mem_erase he'))
    have hfe := hf e he
    refine ⟨fun x e' => if e' = e then (if x = v then f e else 0) else g x e',
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x e'
      by_cases h1 : e' = e
      · simp only [h1, ↓reduceIte]
        split <;> [exact hfe.1; exact le_rfl]
      · simp only [h1, ↓reduceIte]; exact hg0 x e'
    · intro x e' hx1 hx2
      by_cases h1 : e' = e
      · subst h1
        simp only [↓reduceIte]
        by_cases hx : x = v
        · subst hx
          rcases hev with rfl | rfl
          · exact absurd rfl hx1
          · exact absurd rfl hx2
        · simp [hx]
      · simp only [h1, ↓reduceIte]; exact hginc x e' hx1 hx2
    · intro e' he'
      by_cases h1 : e' = e
      · subst h1
        simp only [↓reduceIte]
        rcases hev with rfl | rfl
        · simp [(h.gc_ne e').symm]
        · simp [h.gc_ne e']
      · simp only [h1, ↓reduceIte]
        exact hgsum e' (Finset.mem_erase.mpr ⟨h1, he'⟩)
    · intro e' he' x
      have h1 : e' ≠ e := fun hh => he' (hh ▸ he)
      simp only [h1, ↓reduceIte]
      exact hgout e' (fun hh => he' (Finset.mem_of_mem_erase hh)) x
    · intro x
      show ∑ e' ∈ A, (if e' = e then (if x = v then f e else 0) else g x e') ≤ 1
      have hsplit : ∑ e' ∈ A, (if e' = e then (if x = v then f e else 0) else g x e')
          = (if x = v then f e else 0) + ∑ e' ∈ A.erase e, g x e' := by
        rw [← Finset.add_sum_erase A _ he]
        congr 1
        · simp
        · apply Finset.sum_congr rfl
          intro e' he'
          simp [(Finset.mem_erase.mp he').1]
      rw [hsplit]
      by_cases hx : x = v
      · subst hx
        have hzero : ∑ e' ∈ A.erase e, g x e' = 0 := by
          apply Finset.sum_eq_zero
          intro e' he'
          have hne : e' ≠ e := (Finset.mem_erase.mp he').1
          have he'A : e' ∈ A := Finset.mem_of_mem_erase he'
          exact hginc x e' (fun hh => hne (huniq e' he'A (Or.inl hh.symm)))
            (fun hh => hne (huniq e' he'A (Or.inr hh.symm)))
        simpa [hzero] using hfe.2
      · simp only [hx, ↓reduceIte, zero_add]
        exact hgcap x

/-- 支撑界（原文 (3) 的有限对应）：叶边至多贡献 1，
删叶后支撑至少少一个顶点。 -/
lemma gc_support_bound_aux (h : GcForest s t)
    (hf1 : ∀ e, f e ≤ 1) :
    ∀ n, ∀ A : Finset E, A.card = n → A.Nonempty →
      ∑ e ∈ A, f e ≤ (gc_supp s t A).card - 1 := by
  intro n
  induction n with
  | zero =>
    intro A hA hne
    have := Finset.card_pos.mpr hne
    omega
  | succ n ih =>
    intro A hA hne
    obtain ⟨v, e, he, hev, huniq⟩ := gc_exists_leaf h hne
    have hsum : ∑ e' ∈ A, f e' = f e + ∑ e' ∈ A.erase e, f e' :=
      (Finset.add_sum_erase A f he).symm
    by_cases herase : (A.erase e).Nonempty
    · have ih' := ih (A.erase e)
        (by rw [Finset.card_erase_of_mem he, hA]; omega) herase
      have hv : v ∈ gc_supp s t A := gc_mem_supp.mpr ⟨e, he, hev⟩
      have hsupp : gc_supp s t (A.erase e) ⊆ (gc_supp s t A).erase v := by
        intro x hx
        obtain ⟨e', he', hx'⟩ := gc_mem_supp.mp hx
        refine Finset.mem_erase.mpr ⟨?_, gc_mem_supp.mpr
          ⟨e', Finset.mem_of_mem_erase he', hx'⟩⟩
        rintro rfl
        exact (Finset.mem_erase.mp he').1
          (huniq e' (Finset.mem_of_mem_erase he') hx')
      have hcard : (gc_supp s t (A.erase e)).card + 1 ≤ (gc_supp s t A).card := by
        calc (gc_supp s t (A.erase e)).card + 1
            ≤ ((gc_supp s t A).erase v).card + 1 :=
              Nat.add_le_add_right (Finset.card_le_card hsupp) 1
          _ = (gc_supp s t A).card := by
              rw [Finset.card_erase_of_mem hv]
              have : 0 < (gc_supp s t A).card := Finset.card_pos.mpr ⟨v, hv⟩
              omega
      have hcard' : ((gc_supp s t (A.erase e)).card : ℝ) + 1
          ≤ (gc_supp s t A).card := by exact_mod_cast hcard
      rw [hsum]
      linarith [hf1 e]
    · have herase' : A.erase e = ∅ := Finset.not_nonempty_iff_eq_empty.mp herase
      have hAeq : A = {e} := by
        apply Finset.eq_singleton_iff_unique_mem.mpr
        refine ⟨he, fun e' he' => ?_⟩
        by_contra hne'
        have : e' ∈ A.erase e := Finset.mem_erase.mpr ⟨hne', he'⟩
        rw [herase'] at this
        exact Finset.notMem_empty e' this
      subst hAeq
      have hsupp : gc_supp s t {e} = {s e, t e} := by simp [gc_supp]
      rw [Finset.sum_singleton, hsupp, Finset.card_pair (h.gc_ne e)]
      simp only [Nat.cast_ofNat]
      linarith [hf1 e]

/-- 有限树的非负极小化多面体 `mm₊`（支撑形式约束）。 -/
def gc_mm (s t : E → V) (f : E → ℝ) : Prop :=
  (∀ e, 0 ≤ f e) ∧ ∀ A : Finset E, A.Nonempty →
    ∑ e ∈ A, f e ≤ (gc_supp s t A).card - 1

/-- 有限树上 `mm₊` 化为立方体：单点集给 `f ≤ 1`，
无圈条件给反向包含。 -/
lemma gc_mm_iff_cube (h : GcForest s t) :
    gc_mm s t f ↔ ∀ e, 0 ≤ f e ∧ f e ≤ 1 := by
  constructor
  · intro hf e
    refine ⟨hf.1 e, ?_⟩
    have h1 := hf.2 {e} (Finset.singleton_nonempty e)
    have hsupp : gc_supp s t {e} = {s e, t e} := by simp [gc_supp]
    rw [Finset.sum_singleton, hsupp, Finset.card_pair (h.gc_ne e)] at h1
    simp only [Nat.cast_ofNat] at h1
    linarith
  · intro hf
    refine ⟨fun e => (hf e).1, fun A hA => ?_⟩
    calc ∑ e ∈ A, f e ≤ ∑ _e ∈ A, (1 : ℝ) :=
          Finset.sum_le_sum fun e _ => (hf e).2
      _ = A.card := by simp
      _ ≤ (gc_supp s t A).card - 1 := by
          have := h.gc_acyclic A hA
          have h' : (A.card : ℝ) + 1 ≤ (gc_supp s t A).card := by exact_mod_cast this
          linarith

/-- 原文 Lemma 1 的有限版：在 `0 ≤ f ≤ 1` 前提下，
`f ∈ mm₊` 当且仅当分数端点分配 (1) 存在。 -/
theorem gc_lemma1 [Fintype E] (h : GcForest s t) (hf : ∀ e, 0 ≤ f e ∧ f e ≤ 1) :
    gc_mm s t f ↔ ∃ g, gc_alloc s t f g := by
  constructor
  · intro _
    obtain ⟨g, hg0, hginc, hgsum, -, hgcap⟩ :=
      gc_alloc_exists_aux h (Finset.univ.card) Finset.univ rfl f
        (fun e _ => hf e)
    exact ⟨g, hg0, hginc, fun e => hgsum e (Finset.mem_univ e),
      fun v => by simpa using hgcap v⟩
  · rintro ⟨g, hg⟩
    exact ⟨fun e => (hf e).1, fun A hA =>
      gc_support_bound_aux h (fun e => (hf e).2) A.card A rfl hA⟩

/-- `mm₊` 的极端点：不能写成两个不同可行点的中点。 -/
def gc_extreme (s t : E → V) (f : E → ℝ) : Prop :=
  gc_mm s t f ∧ ∀ f₁ f₂, gc_mm s t f₁ → gc_mm s t f₂ →
    (∀ e, f e = (f₁ e + f₂ e) / 2) → ∀ e, f₁ e = f₂ e

/-- 主定理（有限树版本）：`mm₊` 的极端点恰为指标函数。
分数坐标处按原文 §3 思想作双向扰动，排除极端性。 -/
theorem gc_extreme_iff_indicator (h : GcForest s t) :
    gc_extreme s t f ↔ gc_mm s t f ∧ ∀ e, f e = 0 ∨ f e = 1 := by
  constructor
  · rintro ⟨hf, hext⟩
    refine ⟨hf, fun e => ?_⟩
    have hcube := (gc_mm_iff_cube h).mp hf e
    by_contra hcon
    push Not at hcon
    have hpos : 0 < f e := lt_of_le_of_ne hcube.1 (Ne.symm hcon.1)
    have hlt : f e < 1 := lt_of_le_of_ne hcube.2 hcon.2
    set δ := min (f e) (1 - f e) with hδ
    have hδpos : 0 < δ := lt_min hpos (by linarith)
    have hδ1 : δ ≤ f e := min_le_left _ _
    have hδ2 : δ ≤ 1 - f e := min_le_right _ _
    have hcube' := (gc_mm_iff_cube h).mp hf
    have hplus : gc_mm s t (fun x => f x + if x = e then δ else 0) := by
      rw [gc_mm_iff_cube h]
      intro x
      by_cases hx : x = e
      · subst hx; simp only [↓reduceIte]
        constructor <;> linarith [(hcube' x).1]
      · simp only [hx, ↓reduceIte, add_zero]; exact hcube' x
    have hminus : gc_mm s t (fun x => f x - if x = e then δ else 0) := by
      rw [gc_mm_iff_cube h]
      intro x
      by_cases hx : x = e
      · subst hx; simp only [↓reduceIte]
        constructor <;> linarith [(hcube' x).2]
      · simp only [hx, ↓reduceIte, sub_zero]; exact hcube' x
    have hmid : ∀ x, f x = ((f x + if x = e then δ else 0)
        + (f x - if x = e then δ else 0)) / 2 := fun x => by ring
    have := hext _ _ hplus hminus hmid e
    simp only [↓reduceIte] at this
    linarith
  · rintro ⟨hf, hind⟩
    refine ⟨hf, fun f₁ f₂ hf₁ hf₂ hmid e => ?_⟩
    have h1 := (gc_mm_iff_cube h).mp hf₁ e
    have h2 := (gc_mm_iff_cube h).mp hf₂ e
    have hm := hmid e
    rcases hind e with h0 | h1'
    · rw [h0] at hm; linarith
    · rw [h1'] at hm; linarith

end Gc
