/-
整题补齐（续）：第二可数性与主定理。基础部分见 CsCt2Basic.lean。
-/
import CsCt2Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

open Set Filter Topology TopologicalSpace

namespace ContinuousSeparation

attribute [local instance] TopologicalSpace.vietoris

variable {X : Type*} [TopologicalSpace X]

/-- 第二可数性：稠密可数集 A 的点对给出可数基（原文初等证明第三步）。 -/
theorem cs_secondCountable [T2Space X] [RegularSpace X] [CountablyCompactSpace X]
    {φ : DistinctPairs X → NonemptyClosed X × NonemptyClosed X}
    (hφc : Continuous φ)
    (hφ : ∀ p, p.1.1 ∉ (φ p).1.1 ∧ p.1.2 ∉ (φ p).2.1 ∧
      (φ p).1.1 ∪ (φ p).2.1 = univ) :
    SecondCountableTopology X := by
  classical
  obtain ⟨A, hAcount, hAdense⟩ := cs_separable hφc hφ
  haveI : Countable A := hAcount.to_subtype
  -- U' d e = φ₁(d,e)ᶜ，V' d e = φ₂(d,e)ᶜ（d = e 时取全集）
  let U' : X → X → Set X := fun d e => if h : d ≠ e then (cs_fst (φ := φ) h)ᶜ else univ
  let V' : X → X → Set X := fun d e => if h : d ≠ e then (cs_snd (φ := φ) h)ᶜ else univ
  have hU'open : ∀ d e, IsOpen (U' d e) := by
    intro d e
    by_cases h : d ≠ e
    · simp only [U', dif_pos h]
      exact (φ ⟨(d, e), h⟩).1.2.1.isOpen_compl
    · simp only [U', dif_neg h]; exact isOpen_univ
  have hV'open : ∀ d e, IsOpen (V' d e) := by
    intro d e
    by_cases h : d ≠ e
    · simp only [V', dif_pos h]
      exact (φ ⟨(d, e), h⟩).2.2.1.isOpen_compl
    · simp only [V', dif_neg h]; exact isOpen_univ
  -- 关键：x ∈ O 开 ⇒ 有有限个 A 中点对，U' 之交含 x 且含于 O
  have key : ∀ (x : X) (O : Set X), IsOpen O → x ∈ O →
      ∃ P : Finset (A × A), x ∈ ⋂ p ∈ P, U' p.1.1 p.2.1 ∧
        (⋂ p ∈ P, U' p.1.1 p.2.1) ⊆ O := by
    intro x O hO hxO
    -- 对 y ∉ O 取 d, e ∈ A 使 R d e x 且 S d e y
    have hpair : ∀ y ∉ O, ∃ d ∈ A, ∃ e ∈ A, d ≠ e ∧ x ∈ U' d e ∧ y ∈ V' d e := by
      intro y hyO
      have hyx : y ≠ x := fun h => hyO (h ▸ hxO)
      obtain ⟨U₁, V₁, W₁, hU₁, hV₁, hW₁, hxU₁, hyV₁, hxW₁, hR⟩ :=
        cs_R_open hφc (cs_R_self (φ := φ) hφ (Ne.symm hyx))
      obtain ⟨U₂, V₂, W₂, hU₂, hV₂, hW₂, hxU₂, hyV₂, hyW₂, hS⟩ :=
        cs_S_open hφc (cs_S_self (φ := φ) hφ (Ne.symm hyx))
      obtain ⟨d, hdU, hdA⟩ := hAdense.inter_open_nonempty (U₁ ∩ U₂)
        (hU₁.inter hU₂) ⟨x, hxU₁, hxU₂⟩
      obtain ⟨e, heV, heA⟩ := hAdense.inter_open_nonempty (V₁ ∩ V₂)
        (hV₁.inter hV₂) ⟨y, hyV₁, hyV₂⟩
      have hRdex : cs_R (φ := φ) d e x := hR d hdU.1 e heV.1 x hxW₁
      have hSdey : cs_S (φ := φ) d e y := hS d hdU.2 e heV.2 y hyW₂
      obtain ⟨hde, hxnot⟩ := hRdex
      obtain ⟨hde', hynot⟩ := hSdey
      exact ⟨d, hdA, e, heA, hde, by simp only [U', dif_pos hde]; exact hxnot,
        by simp only [V', dif_pos hde]; exact hynot⟩
    -- V' 覆盖 Oᶜ，可数紧给出有限子覆盖
    let Q := {p : A × A // p.1.1 ≠ p.2.1 ∧ x ∈ U' p.1.1 p.2.1}
    have hcover : Oᶜ ⊆ ⋃ q : Q, V' q.1.1.1 q.1.2.1 := by
      intro y hyO
      obtain ⟨d, hdA, e, heA, hde, hxU, hyV⟩ := hpair y hyO
      exact mem_iUnion.mpr ⟨⟨(⟨d, hdA⟩, ⟨e, heA⟩), hde, hxU⟩, hyV⟩
    obtain ⟨t, ht⟩ := IsCountablyCompact.elim_finite_subcover
      hO.isClosed_compl.isCountablyCompact
      (U := fun q : Q => V' q.1.1.1 q.1.2.1) (fun q => hV'open _ _) hcover
    refine ⟨t.image (fun q : Q => q.1), ?_, ?_⟩
    · simp only [mem_iInter]
      intro p hp
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
      exact q.2.2
    · intro z hz
      by_contra hzO
      obtain ⟨q, hqt, hzV⟩ := mem_iUnion₂.mp (ht hzO)
      have hzU : z ∈ U' q.1.1.1 q.1.2.1 := by
        have := hz
        simp only [mem_iInter] at this
        exact this q.1 (Finset.mem_image.mpr ⟨q, hqt, rfl⟩)
      -- U' 与 V' 不交（两闭值覆盖全空间）
      have hde := q.2.1
      simp only [U', dif_pos hde, mem_compl_iff] at hzU
      simp only [V', dif_pos hde, mem_compl_iff] at hzV
      exact cs_not_R_and_S hφ ⟨hde, hzU⟩ ⟨hde, hzV⟩
  -- 有限交构成可数基
  refine ⟨Set.range (fun P : Finset (A × A) => ⋂ p ∈ P, U' p.1.1 p.2.1),
    Set.countable_range _, ?_⟩
  apply le_antisymm
  · intro O hO
    induction hO with
    | basic B hB =>
      obtain ⟨P, rfl⟩ := hB
      exact isOpen_biInter_finset fun p _ => hU'open _ _
    | univ => exact isOpen_univ
    | inter _ _ _ _ ih₁ ih₂ => exact ih₁.inter ih₂
    | sUnion _ _ ih => exact isOpen_sUnion ih
  · intro O hO
    have hOeq : O = ⋃₀ {B | B ∈ Set.range (fun P : Finset (A × A) => ⋂ p ∈ P, U' p.1.1 p.2.1) ∧ B ⊆ O} := by
      ext x
      constructor
      · intro hxO
        obtain ⟨P, hxP, hPO⟩ := key x O hO hxO
        exact mem_sUnion.mpr ⟨_, ⟨⟨P, rfl⟩, hPO⟩, hxP⟩
      · intro hx
        obtain ⟨B, ⟨-, hBO⟩, hxB⟩ := mem_sUnion.mp hx
        exact hBO hxB
    rw [hOeq]
    exact @isOpen_sUnion _ (TopologicalSpace.generateFrom _) _
      fun B hB => isOpen_generateFrom_of_mem hB.1

/-- 主定理（原文初等加强版）：正则可数紧 CT₂ 空间可度量化且紧。 -/
theorem cs_metrizable_compact [T2Space X] [RegularSpace X] [CountablyCompactSpace X]
    (hCT2 : CT2 X) : MetrizableSpace X ∧ CompactSpace X := by
  obtain ⟨φ, hφc, hφ⟩ := hCT2
  haveI := cs_firstCountable hφc hφ
  haveI := cs_secondCountable hφc hφ
  haveI : T3Space X := ⟨⟩
  haveI : MetrizableSpace X := inferInstance
  exact ⟨inferInstance, compactSpace_iff_seqCompactSpace.mpr inferInstance⟩

/-- 紧 Hausdorff CT₂ 空间可度量化（Problem 9.5 的必要结论）。 -/
theorem cs_metrizable_of_compact_ct2 [T2Space X] [CompactSpace X]
    (hCT2 : CT2 X) : MetrizableSpace X :=
  (cs_metrizable_compact hCT2).1

/-- CT₄ 蕴含 CT₂：限制到单点对。 -/
theorem cs_ct2_of_ct4 [T1Space X] (hCT4 : ParametricUrysohn.CT4 X) : CT2 X := by
  obtain ⟨f, hfc, hf⟩ := hCT4
  have hsing : Continuous fun x : X =>
      (⟨{x}, isClosed_singleton, singleton_nonempty x⟩ :
        ParametricUrysohn.ClosedStar X) :=
    Continuous.subtype_mk TopologicalSpace.vietoris.continuous_singleton _
  let g : DistinctPairs X → ParametricUrysohn.ClosedPair X := fun p =>
    ⟨(⟨{p.1.1}, isClosed_singleton, singleton_nonempty _⟩,
      ⟨{p.1.2}, isClosed_singleton, singleton_nonempty _⟩),
      by
        rw [Set.disjoint_singleton]
        exact fun h => p.2 (mem_singleton_iff.mp h)⟩
  have hg : Continuous g :=
    Continuous.subtype_mk
      ((hsing.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (hsing.comp (continuous_snd.comp continuous_subtype_val))) _
  refine ⟨fun p => (⟨(f (g p)).1.1, (f (g p)).1.2⟩,
      ⟨(f (g p)).2.1, (f (g p)).2.2⟩), ?_, ?_⟩
  · exact (Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_fst.comp (hfc.comp hg))) _).prodMk
      (Continuous.subtype_mk
        (continuous_subtype_val.comp (continuous_snd.comp (hfc.comp hg))) _)
  · intro p
    obtain ⟨h1, h2, h3⟩ := hf (g p)
    exact ⟨fun h => Set.disjoint_left.mp h1 rfl h,
      fun h => Set.disjoint_left.mp h2 rfl h, h3⟩

/-- CT₄ 结论（初等路线回收）：Hausdorff 可数紧 CT₄ 空间可度量化且紧。
原文引用的「CT₄ ⇒ 可数紧」（源论文 Theorem 4.13）未在原文证明，故以假设明示。 -/
theorem cs_metrizable_compact_of_ct4 [T2Space X] [CountablyCompactSpace X]
    (hCT4 : ParametricUrysohn.CT4 X) : MetrizableSpace X ∧ CompactSpace X := by
  haveI := ParametricUrysohn.normalSpace_of_ct4 hCT4
  haveI : RegularSpace X := inferInstance
  exact cs_metrizable_compact (cs_ct2_of_ct4 hCT4)

end ContinuousSeparation
