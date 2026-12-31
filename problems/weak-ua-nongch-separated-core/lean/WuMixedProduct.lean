/-
小题狂做 weak-ua-nongch-separated-core §5「混合积超滤子引理」的形式化。

原文（PaperProof.md §5）：超滤子 F 在 A×C 上，投影为 F_A、F_C，
F_C 是 κ-完备的且 |A| < κ，则 F 由其投影唯一确定，且是两投影的
有序 Fubini 积；两种取积顺序在此情形下可交换。
原文证明：对 X ⊆ A×C 记 X_a = {c | (a,c) ∈ X}、Y = {a | X_a ∈ F_C}，
把 |A| < κ 个集合 X_a（a ∈ Y）与 C∖X_a（a ∉ Y）取交得 C₀ ∈ F_C；
在 A×C₀ 上 X 与 Y×C₀ 一致，而 A×C₀ ∈ F，故 X ∈ F 当且仅当 Y ∈ F_A。

本文件完全按此路线证。参数取最弱强度：核心引理只要求 F 是滤子、
第二投影是素的（每集合或其补属于它，超滤子投影的实际用到的性质）
且对 A-指标交封闭；κ-完备 + |A| < κ 的原文形式作为推论，
κ-完备用 Mathlib 的 CardinalInterFilter 类表达。
未做：§1–§4、§6 的力迫、内模型、分类与 Weak UA 组装，
以及原文中 D^m、T^n 的具体测度。
-/
import Mathlib.Order.Filter.CardinalInter
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Data.Set.Prod

open Filter Set

universe u

variable {A C : Type u}

/-- 有序 Fubini 积：先对第二坐标按 q 取截面，再对第一坐标按 p 判定。 -/
def wu_prod (p : Filter A) (q : Filter C) : Filter (A × C) where
  sets := {X | {a | {c | (a, c) ∈ X} ∈ q} ∈ p}
  univ_sets := by
    show {a | {c | (a, c) ∈ (Set.univ : Set (A × C))} ∈ q} ∈ p
    simp
  sets_of_superset := by
    intro X Y hX hXY
    apply mem_of_superset hX
    intro a ha
    exact mem_of_superset ha (fun c hc => hXY hc)
  inter_sets := by
    intro X Y hX hY
    apply mem_of_superset (inter_mem hX hY)
    rintro a ⟨ha, hb⟩
    show {c | (a, c) ∈ X ∩ Y} ∈ q
    have : {c | (a, c) ∈ X ∩ Y} = {c | (a, c) ∈ X} ∩ {c | (a, c) ∈ Y} := rfl
    rw [this]
    exact inter_mem ha hb

/-- 交换顺序的 Fubini 积：经坐标交换把 wu_prod q p 搬回 A×C。 -/
def wu_prod_swap (p : Filter A) (q : Filter C) : Filter (A × C) :=
  Filter.map Prod.swap (wu_prod q p)

theorem wu_mem_prod {p : Filter A} {q : Filter C} {X : Set (A × C)} :
    X ∈ wu_prod p q ↔ {a | {c | (a, c) ∈ X} ∈ q} ∈ p :=
  Iff.rfl

theorem wu_mem_prod_swap {p : Filter A} {q : Filter C} {X : Set (A × C)} :
    X ∈ wu_prod_swap p q ↔ {c | {a | (a, c) ∈ X} ∈ p} ∈ q :=
  Iff.rfl

/-- 第二投影对 A-指标交封闭（κ-完备且 |A| < κ 时实际用到的强度）。 -/
def wu_complete (A : Type u) (q : Filter C) : Prop :=
  ∀ s : A → Set C, (∀ a, s a ∈ q) → ⋂ a, s a ∈ q

/-- 原文证明的核心一步：存在条带 C₀ ∈ F_C，
在其上每条竖截面 {a | (a,c) ∈ X} 恰等于 Y = {a | X_a ∈ F_C}。 -/
theorem wu_exists_strip {F : Filter (A × C)}
    (hq : ∀ s : Set C, s ∈ map Prod.snd F ∨ sᶜ ∈ map Prod.snd F)
    (hc : wu_complete A (map Prod.snd F)) (X : Set (A × C)) :
    ∃ C₀ ∈ map Prod.snd F,
      ∀ c ∈ C₀, {a | (a, c) ∈ X} = {a | {c | (a, c) ∈ X} ∈ map Prod.snd F} := by
  classical
  set Y := {a | {c | (a, c) ∈ X} ∈ map Prod.snd F} with hY
  refine ⟨⋂ a, (if a ∈ Y then {c | (a, c) ∈ X} else {c | (a, c) ∈ X}ᶜ), hc _ fun a => ?_,
    fun c hc₀ => ?_⟩
  · by_cases ha : a ∈ Y
    · simp only [ha, ↓reduceIte]; exact ha
    · simp only [ha, ↓reduceIte]; exact (hq _).resolve_left ha
  · ext a
    have ha := mem_iInter.mp hc₀ a
    by_cases h : a ∈ Y
    · simp only [h, ↓reduceIte] at ha
      exact ⟨fun _ => h, fun _ => ha⟩
    · simp only [h, ↓reduceIte] at ha
      exact ⟨fun hac => (ha hac).elim, fun h' => absurd h' h⟩

/-- 混合积引理的判定形式：X ∈ F 当且仅当 Y ∈ F_A，即 F 是投影的 Fubini 积。 -/
theorem wu_mem_iff {F : Filter (A × C)}
    (hq : ∀ s : Set C, s ∈ map Prod.snd F ∨ sᶜ ∈ map Prod.snd F)
    (hc : wu_complete A (map Prod.snd F)) (X : Set (A × C)) :
    X ∈ F ↔ {a | {c | (a, c) ∈ X} ∈ map Prod.snd F} ∈ map Prod.fst F := by
  obtain ⟨C₀, hC₀, hsec⟩ := wu_exists_strip hq hc X
  set Y := {a | {c | (a, c) ∈ X} ∈ map Prod.snd F} with hY
  have hstrip : Set.univ ×ˢ C₀ ∈ F := by
    have h : (Prod.snd : A × C → C) ⁻¹' C₀ = (Set.univ : Set A) ×ˢ C₀ := by
      ext ⟨a, c⟩
      simp
    rwa [mem_map, h] at hC₀
  -- 在条带上 X 与 Y×C₀ 一致（原文关键观察）
  have hX : X ∩ (Set.univ ×ˢ C₀) = Y ×ˢ C₀ := by
    ext ⟨a, c⟩
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and]
    constructor
    · rintro ⟨hac, hc₀⟩
      exact ⟨by rw [← hsec c hc₀]; exact hac, hc₀⟩
    · rintro ⟨ha, hc₀⟩
      refine ⟨?_, hc₀⟩
      have hmem : a ∈ {a | (a, c) ∈ X} := by rw [hsec c hc₀]; exact ha
      exact hmem
  have hYiff : Y ×ˢ C₀ ∈ F ↔ Y ∈ map Prod.fst F := by
    constructor
    · intro h
      rw [mem_map]
      exact mem_of_superset h (fun ⟨a, c⟩ hac => hac.1)
    · intro h
      rw [mem_map] at h
      have h1 : Prod.fst ⁻¹' Y ∩ (Set.univ ×ˢ C₀) = Y ×ˢ C₀ := by
        ext ⟨a, c⟩
        simp
      have h2 := inter_mem h hstrip
      rwa [h1] at h2
  constructor
  · intro h
    exact hYiff.mp (hX ▸ inter_mem h hstrip)
  · intro h
    exact mem_of_superset (hYiff.mpr h) (hX ▸ inter_subset_left)

/-- 交换顺序的判定形式：同一 F 也等于另一顺序的 Fubini 积。 -/
theorem wu_mem_swap_iff {F : Filter (A × C)} [NeBot (map Prod.snd F)]
    (hq : ∀ s : Set C, s ∈ map Prod.snd F ∨ sᶜ ∈ map Prod.snd F)
    (hc : wu_complete A (map Prod.snd F)) (X : Set (A × C)) :
    X ∈ F ↔ {c | {a | (a, c) ∈ X} ∈ map Prod.fst F} ∈ map Prod.snd F := by
  obtain ⟨C₀, hC₀, hsec⟩ := wu_exists_strip hq hc X
  rw [wu_mem_iff hq hc]
  by_cases hY : {a | {c | (a, c) ∈ X} ∈ map Prod.snd F} ∈ map Prod.fst F
  · constructor
    · intro _
      refine mem_of_superset hC₀ (fun c hc₀ => ?_)
      show {a | (a, c) ∈ X} ∈ map Prod.fst F
      rw [hsec c hc₀]; exact hY
    · intro _; exact hY
  · constructor
    · intro h; exact absurd h hY
    · intro hZ
      exfalso
      have hempty : C₀ ∩ {c | {a | (a, c) ∈ X} ∈ map Prod.fst F} = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro c ⟨hc₀, hcZ⟩
        apply hY
        show {a | {c | (a, c) ∈ X} ∈ map Prod.snd F} ∈ map Prod.fst F
        rw [← hsec c hc₀]; exact hcZ
      exact absurd (hempty ▸ inter_mem hC₀ hZ) (empty_notMem _)

/-- F 等于其两投影的有序 Fubini 积。 -/
theorem wu_eq_prod {F : Filter (A × C)}
    (hq : ∀ s : Set C, s ∈ map Prod.snd F ∨ sᶜ ∈ map Prod.snd F)
    (hc : wu_complete A (map Prod.snd F)) :
    F = wu_prod (map Prod.fst F) (map Prod.snd F) :=
  Filter.ext fun X => by rw [wu_mem_prod]; exact wu_mem_iff hq hc X

/-- F 也等于交换顺序的 Fubini 积，即两顺序可交换。 -/
theorem wu_eq_prod_swap {F : Filter (A × C)} [NeBot (map Prod.snd F)]
    (hq : ∀ s : Set C, s ∈ map Prod.snd F ∨ sᶜ ∈ map Prod.snd F)
    (hc : wu_complete A (map Prod.snd F)) :
    F = wu_prod_swap (map Prod.fst F) (map Prod.snd F) :=
  Filter.ext fun X => by rw [wu_mem_prod_swap]; exact wu_mem_swap_iff hq hc X

/-- 唯一性：投影相同（且第二投影满足素性与 A-完备）的两个滤子相等。 -/
theorem wu_unique {F G : Filter (A × C)}
    (hq : ∀ s : Set C, s ∈ map Prod.snd F ∨ sᶜ ∈ map Prod.snd F)
    (hc : wu_complete A (map Prod.snd F))
    (h₁ : map Prod.fst G = map Prod.fst F) (h₂ : map Prod.snd G = map Prod.snd F) :
    G = F := by
  rw [wu_eq_prod (F := G) (by rwa [h₂]) (by rwa [h₂]), h₁, h₂, ← wu_eq_prod hq hc]

/-- κ-完备且 |A| < κ 蕴含 A-指标交封闭。 -/
theorem wu_complete_of_cardinalInter {q : Filter C} {κ : Cardinal.{u}}
    [CardinalInterFilter q κ] (hA : Cardinal.mk A < κ) : wu_complete A q :=
  fun _s hs => (Filter.cardinal_iInter_mem hA).mpr hs

/-- 原文形式的混合积引理：F 超滤子、F_C κ-完备、|A| < κ，
则 F 是投影的有序 Fubini 积，也等于交换顺序的积。 -/
theorem wu_ultrafilter_eq_prod (F : Ultrafilter (A × C)) {κ : Cardinal.{u}}
    [CardinalInterFilter (map Prod.snd (F : Filter (A × C))) κ]
    (hA : Cardinal.mk A < κ) :
    (F : Filter (A × C)) = wu_prod (map Prod.fst (F : Filter (A × C)))
        (map Prod.snd (F : Filter (A × C)))
      ∧ (F : Filter (A × C)) = wu_prod_swap (map Prod.fst (F : Filter (A × C)))
        (map Prod.snd (F : Filter (A × C))) := by
  have hq : ∀ s : Set C, s ∈ map Prod.snd (F : Filter (A × C))
      ∨ sᶜ ∈ map Prod.snd (F : Filter (A × C)) := by
    intro s
    have h : s ∈ (Ultrafilter.map Prod.snd F : Filter C)
        ∨ sᶜ ∈ (Ultrafilter.map Prod.snd F : Filter C) :=
      (Ultrafilter.map Prod.snd F).mem_or_compl_mem s
    rwa [Ultrafilter.coe_map] at h
  have hc : wu_complete A (map Prod.snd (F : Filter (A × C))) :=
    wu_complete_of_cardinalInter hA
  exact ⟨wu_eq_prod hq hc, wu_eq_prod_swap hq hc⟩
