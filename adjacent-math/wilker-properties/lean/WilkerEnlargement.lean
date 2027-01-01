/-
整题覆盖范围（adjacent-math/wilker-properties，原文
paper/PropertySAndHyperspaceReflection.md，Wang–Tang Questions 5.4–5.6）：
- Q5.4 上 Vietoris 反射：已有 WilkerReflection.lean；
- Q5.5 精细化反例：已有 WilkerCounterexample.lean；
- Q5.6 任意大反例：本文件。原文引用的源论文结论以显式假设给出：
  可数紧 T₁ 空间 T₀ ∈ W 且 P_S(T₀) ∉ W（Corollary 4.13），
  其余全部真证：紧 Hausdorff ∈ W（Proposition 3.8 的情形）、
  不交和保 W、连续收缩保 W（Proposition 3.6 的情形）、
  上 Vietoris 函子性（饱和像、复合与恒等）、
  一点紧化给出每个不可数基数的反例。
  原文明示的局限保留：反例仍以可数反例为 clopen 收缩核，
  不声称内在不可数的构造。
-/
import WilkerReflection
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.SetTheory.Cardinal.Arithmetic

namespace WilkerProperties

open Set TopologicalSpace Cardinal

/-- 紧 Hausdorff 空间是 Wilker 的（原文 Proposition 3.8 所用情形）：
正规性给出开集 W ⊇ K∖U 且 closure W ⊆ V，取
A = K∖W、B = K ∩ closure W。 -/
theorem wk_wilker_of_compact_t2 (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] : Wilker X := by
  intro K U V hK hU hV hcover
  have hKU : IsClosed (K \ U) := by
    rw [Set.sdiff_eq]; exact hK.isClosed.inter hU.isClosed_compl
  have hsub : K \ U ⊆ V := fun x hx =>
    (hcover hx.1).resolve_left hx.2
  obtain ⟨W, hW, hKW, hclW⟩ := normal_exists_closure_subset hKU hV hsub
  refine ⟨K ∩ Wᶜ, K ∩ closure W,
    hK.inter_right (isClosed_compl_iff.mpr hW),
    hK.inter_right isClosed_closure, ?_, ?_, ?_⟩
  · rintro x ⟨hxK, hxW⟩
    by_contra hxU
    exact hxW (hKW ⟨hxK, hxU⟩)
  · exact fun x hx => hclW hx.2
  · intro x hxK
    by_cases hxW : x ∈ W
    · exact Or.inr ⟨hxK, subset_closure hxW⟩
    · exact Or.inl ⟨hxK, hxW⟩

/-- 不交和保 Wilker：两分量各取见证再取有限并。 -/
theorem wk_wilker_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Wilker X) (hY : Wilker Y) : Wilker (X ⊕ Y) := by
  intro K U V hK hU hV hcover
  obtain ⟨A₁, B₁, hA₁, hB₁, hA₁U, hB₁V, hAB₁⟩ := hX (Sum.inl ⁻¹' K)
    (Sum.inl ⁻¹' U) (Sum.inl ⁻¹' V)
    (Topology.IsClosedEmbedding.inl.isCompact_preimage hK)
    (hU.preimage continuous_inl) (hV.preimage continuous_inl)
    (preimage_mono hcover)
  obtain ⟨A₂, B₂, hA₂, hB₂, hA₂U, hB₂V, hAB₂⟩ := hY (Sum.inr ⁻¹' K)
    (Sum.inr ⁻¹' U) (Sum.inr ⁻¹' V)
    (Topology.IsClosedEmbedding.inr.isCompact_preimage hK)
    (hU.preimage continuous_inr) (hV.preimage continuous_inr)
    (preimage_mono hcover)
  replace hA₁U := image_subset_iff.mpr hA₁U
  replace hB₁V := image_subset_iff.mpr hB₁V
  replace hA₂U := image_subset_iff.mpr hA₂U
  replace hB₂V := image_subset_iff.mpr hB₂V
  refine ⟨Sum.inl '' A₁ ∪ Sum.inr '' A₂, Sum.inl '' B₁ ∪ Sum.inr '' B₂,
    (hA₁.image continuous_inl).union (hA₂.image continuous_inr),
    (hB₁.image continuous_inl).union (hB₂.image continuous_inr),
    union_subset hA₁U hA₂U, union_subset hB₁V hB₂V, ?_⟩
  intro z hz
  cases z with
  | inl x =>
    rcases hAB₁ hz with h | h
    · exact Or.inl (Or.inl ⟨x, h, rfl⟩)
    · exact Or.inr (Or.inl ⟨x, h, rfl⟩)
  | inr y =>
    rcases hAB₂ hz with h | h
    · exact Or.inl (Or.inr ⟨y, h, rfl⟩)
    · exact Or.inr (Or.inr ⟨y, h, rfl⟩)

/-- 连续收缩保 Wilker（原文 Proposition 3.6 所用情形）：
i : Y → X、r : X → Y 连续且 r ∘ i = id，则 X ∈ W ⇒ Y ∈ W。 -/
theorem wk_wilker_of_retract {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : Wilker X) {i : Y → X} {r : X → Y}
    (hi : Continuous i) (hr : Continuous r) (hri : ∀ y, r (i y) = y) :
    Wilker Y := by
  intro K U V hK hU hV hcover
  obtain ⟨A, B, hA, hB, hAU, hBV, hAB⟩ := hX (i '' K) (r ⁻¹' U) (r ⁻¹' V)
    (hK.image hi) (hU.preimage hr) (hV.preimage hr) (by
      rintro _ ⟨y, hy, rfl⟩
      rcases hcover hy with h | h
      · exact Or.inl (by show r (i y) ∈ U; rw [hri y]; exact h)
      · exact Or.inr (by show r (i y) ∈ V; rw [hri y]; exact h))
  refine ⟨r '' A, r '' B, hA.image hr, hB.image hr,
    image_subset_iff.mpr hAU, image_subset_iff.mpr hBV, ?_⟩
  intro y hy
  rcases hAB ⟨y, hy, rfl⟩ with h | h
  · exact Or.inl ⟨i y, h, hri y⟩
  · exact Or.inr ⟨i y, h, hri y⟩

/-- 饱和化：含 A 的一切开集之交。 -/
def wk_sat {X : Type*} [TopologicalSpace X] (A : Set X) : Set X :=
  {y | ∀ U : Set X, IsOpen U → A ⊆ U → y ∈ U}

theorem wk_subset_sat {X : Type*} [TopologicalSpace X] (A : Set X) :
    A ⊆ wk_sat A := fun _ hx _ _ hAU => hAU hx

theorem wk_sat_subset_of_open {X : Type*} [TopologicalSpace X] {A U : Set X}
    (hU : IsOpen U) (hAU : A ⊆ U) : wk_sat A ⊆ U :=
  fun _ hy => hy U hU hAU

theorem wk_sat_mono {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : A ⊆ B) : wk_sat A ⊆ wk_sat B :=
  fun _ hy U hU hBU => hy U hU (h.trans hBU)

theorem wk_saturated_sat {X : Type*} [TopologicalSpace X] (A : Set X) :
    Saturated (wk_sat A) :=
  fun _ hy U hU hAU => hy U hU (wk_sat_subset_of_open hU hAU)

theorem wk_sat_eq_of_saturated {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : Saturated A) : wk_sat A = A :=
  Subset.antisymm (fun y hy => hA y hy) (wk_subset_sat A)

/-- 紧集的饱和化仍紧：有限子覆盖的并是含原集的开集，故含饱和化。 -/
theorem wk_sat_compact {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsCompact A) : IsCompact (wk_sat A) := by
  classical
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho hc
  obtain ⟨s, hs⟩ := hA.elim_finite_subcover U ho
    ((wk_subset_sat A).trans hc)
  exact ⟨s, wk_sat_subset_of_open (isOpen_biUnion fun i _ => ho i) hs⟩

/-- 连续映射诱导的上 Vietoris 映射：取像的饱和化。 -/
def wk_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (hf : Continuous f) : UpperHyperspace X → UpperHyperspace Y :=
  fun K => ⟨wk_sat (f '' K.carrier),
    K.nonempty.image f |>.mono (wk_subset_sat _),
    wk_sat_compact (K.compact.image hf), wk_saturated_sat _⟩

theorem wk_map_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) :
    Continuous (wk_map f hf) := by
  show @Continuous (UpperHyperspace X) (UpperHyperspace Y) _ (generateFrom _) _
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨U, hU, rfl⟩
  have he : wk_map f hf ⁻¹' box U = box (f ⁻¹' U) := by
    ext K
    constructor
    · intro hK
      exact image_subset_iff.mp
        ((wk_subset_sat _).trans hK)
    · intro hK
      exact wk_sat_subset_of_open hU (image_subset_iff.mpr hK)
  rw [he]
  exact isOpen_box (hU.preimage hf)

theorem wk_map_id {X : Type*} [TopologicalSpace X] :
    wk_map (id : X → X) continuous_id = id := by
  funext K
  cases K with
  | mk carrier nonempty compact saturated =>
    simp [wk_map, wk_sat_eq_of_saturated saturated]

theorem wk_map_comp {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (f : X → Y) (g : Y → Z)
    (hf : Continuous f) (hg : Continuous g) :
    wk_map (g ∘ f) (hg.comp hf) = wk_map g hg ∘ wk_map f hf := by
  funext K
  cases K with
  | mk carrier nonempty compact saturated =>
    simp only [Function.comp_apply, wk_map, UpperHyperspace.mk.injEq]
    rw [← image_image]
    apply Subset.antisymm
    · exact wk_sat_mono (image_mono (wk_subset_sat _))
    · intro y hy U hU hsub
      apply hy U hU
      exact image_subset_iff.mpr
        (wk_sat_subset_of_open (hU.preimage hg) (image_subset_iff.mp hsub))

/-- T₁ 的不交和仍 T₁（Mathlib 无此实例，手工给）。 -/
theorem wk_t1_sum {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space X] [T1Space Y] : T1Space (X ⊕ Y) := by
  constructor
  intro z
  cases z with
  | inl x =>
    have : ({Sum.inl x} : Set (X ⊕ Y)) = Sum.inl '' {x} := by simp
    rw [this]
    exact Topology.IsClosedEmbedding.inl.isClosedMap _ isClosed_singleton
  | inr y =>
    have : ({Sum.inr y} : Set (X ⊕ Y)) = Sum.inr '' {y} := by simp
    rw [this]
    exact Topology.IsClosedEmbedding.inr.isClosedMap _ isClosed_singleton

/-- Q5.6 主步：T₀ 紧 T₁、∈ W、P_S(T₀) ∉ W（源论文 Corollary 4.13
给出的可数反例，以假设形式输入），Y 非空紧 Hausdorff，则
T = T₀ ⊔ Y 紧 T₁、∈ W 且 P_S(T) ∉ W。T₀ 是 T 的连续收缩核，
故 P_S(T₀) 是 P_S(T) 的连续收缩核。 -/
theorem wk_q56 {T₀ Y : Type*} [TopologicalSpace T₀] [TopologicalSpace Y]
    [CompactSpace T₀] [T1Space T₀] [Nonempty T₀]
    [CompactSpace Y] [T2Space Y] [Nonempty Y]
    (hW : Wilker T₀) (hNW : ¬ Wilker (UpperHyperspace T₀)) :
    Wilker (T₀ ⊕ Y) ∧ ¬ Wilker (UpperHyperspace (T₀ ⊕ Y)) := by
  refine ⟨wk_wilker_sum hW (wk_wilker_of_compact_t2 Y), fun h => hNW ?_⟩
  obtain ⟨t₀⟩ := ‹Nonempty T₀›
  have hr : Continuous (Sum.elim id (fun _ : Y => t₀)) :=
    continuous_id.sumElim continuous_const
  refine wk_wilker_of_retract h (wk_map_continuous Sum.inl continuous_inl)
    (wk_map_continuous _ hr) (fun K => ?_)
  have hcomp := congrFun (wk_map_comp Sum.inl
    (Sum.elim id (fun _ : Y => t₀)) continuous_inl hr) K
  exact hcomp.symm.trans (congrFun wk_map_id K)

universe u

/-- Q5.6 基数版：每个不可数基数都有紧 T₁ 的 Wilker 空间 T，
其上 Vietoris 超空间不是 Wilker 的，且 #T 等于该基数。
取 Y 为离散空间的一点紧化。T₀ 的可数性只用于基数计算。 -/
theorem wk_q56_cardinal {T₀ α : Type u} [TopologicalSpace T₀]
    [CompactSpace T₀] [T1Space T₀] [Nonempty T₀] [Countable T₀]
    (hW : Wilker T₀) (hNW : ¬ Wilker (UpperHyperspace T₀))
    (hα : ℵ₀ < #α) :
    ∃ T : Type u, ∃ _ : TopologicalSpace T, CompactSpace T ∧ T1Space T ∧
      Wilker T ∧ ¬ Wilker (UpperHyperspace T) ∧ #T = #α := by
  letI : TopologicalSpace α := ⊥
  haveI : DiscreteTopology α := ⟨rfl⟩
  haveI : WeaklyLocallyCompactSpace α :=
    ⟨fun x => ⟨{x}, isCompact_singleton, (isOpen_discrete _).mem_nhds rfl⟩⟩
  haveI : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : #α = 0 := by simp [Cardinal.mk_eq_zero_iff]
    rw [h0] at hα; simp at hα
  haveI : T1Space (T₀ ⊕ OnePoint α) := wk_t1_sum
  refine ⟨T₀ ⊕ OnePoint α, inferInstance, inferInstance, inferInstance,
    (wk_q56 hW hNW).1, (wk_q56 hW hNW).2, ?_⟩
  rw [mk_sum, lift_id, lift_id]
  have h1 : #(OnePoint α) = #α := by
    have : #(OnePoint α) = #α + 1 := mk_option
    rw [this, Cardinal.add_one_eq hα.le]
  rw [h1, add_comm, Cardinal.add_eq_left hα.le]
  exact (Cardinal.mk_le_aleph0 (α := T₀)).trans hα.le

end WilkerProperties

#print axioms WilkerProperties.wk_q56_cardinal
