/-
整题补齐：adjacent-math/continuous-separation 之 CT4MetrizabilityAndTietze.md
覆盖范围：
- 正则 + 可数紧 + CT₂ ⇒ 可度量化且紧（原文初等加强版全程：第一可数、可分、第二可数）；
- 紧 Hausdorff + CT₂ ⇒ 可度量化（Problem 9.5 的必要结论）；
- Hausdorff + 可数紧 + CT₄ ⇒ 可度量化且紧（CT₄ 结论经初等路线回收，不用广义度量化定理；
  原文引用的「CT₄ ⇒ 可数紧」是源论文 Theorem 4.13，未在原文证明，故此处以可数紧为假设明示）。
其余四篇（零维 CT₃、稠密子空间反例、单点非可度量 CT₃、参数 Urysohn/Tietze）已有形式化，未改动。
-/
import DenseSubspaceCounterexample
import ParametricUrysohn
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Sequences

open Set Filter Topology

namespace ContinuousSeparation

attribute [local instance] TopologicalSpace.vietoris

variable {X : Type*} [TopologicalSpace X]

section CT2Data

variable {φ : DistinctPairs X → NonemptyClosed X × NonemptyClosed X}
  (hφc : Continuous φ)
  (hφ : ∀ p, p.1.1 ∉ (φ p).1.1 ∧ p.1.2 ∉ (φ p).2.1 ∧
    (φ p).1.1 ∪ (φ p).2.1 = univ)

/-- CT₂ 映射的第一个闭值。 -/
def cs_fst {p a : X} (h : p ≠ a) : Set X := (φ ⟨(p, a), h⟩).1.1

/-- CT₂ 映射的第二个闭值。 -/
def cs_snd {p a : X} (h : p ≠ a) : Set X := (φ ⟨(p, a), h⟩).2.1

/-- 原文谓词 R(p,a,q)：q ∉ φ₁(p,a)。 -/
def cs_R (p a q : X) : Prop := ∃ h : p ≠ a, q ∉ cs_fst (φ := φ) h

/-- 原文谓词 S(p,a,q)：q ∉ φ₂(p,a)。 -/
def cs_S (p a q : X) : Prop := ∃ h : p ≠ a, q ∉ cs_snd (φ := φ) h

include hφ in
theorem cs_R_self {p a : X} (h : p ≠ a) : cs_R (φ := φ) p a p :=
  ⟨h, (hφ ⟨(p, a), h⟩).1⟩

include hφ in
theorem cs_S_self {p a : X} (h : p ≠ a) : cs_S (φ := φ) p a a :=
  ⟨h, (hφ ⟨(p, a), h⟩).2.1⟩

theorem cs_R_ne {p a q : X} (h : cs_R (φ := φ) p a q) : p ≠ a := h.1

include hφ in
theorem cs_not_R_and_S {p a q : X} (hR : cs_R (φ := φ) p a q)
    (hS : cs_S (φ := φ) p a q) : False := by
  obtain ⟨h, hq⟩ := hR
  obtain ⟨h', hq'⟩ := hS
  have hcover := (hφ ⟨(p, a), h⟩).2.2
  have : q ∈ cs_fst (φ := φ) h ∪ cs_snd (φ := φ) h := hcover.symm ▸ mem_univ q
  exact this.elim hq hq'

include hφc in
/-- R 的开性（局部形式）：R 在 (p,a,q) 成立，则在三个坐标的邻域内处处成立。
用正则性把 q 与闭集 φ₁(p,a) 用闭包分离，再用上 Vietoris 邻域控制 φ₁ 的变化。 -/
theorem cs_R_open [T2Space X] [RegularSpace X] {p a q : X}
    (hR : cs_R (φ := φ) p a q) :
    ∃ U V W : Set X, IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ p ∈ U ∧ a ∈ V ∧ q ∈ W ∧
      ∀ p' ∈ U, ∀ a' ∈ V, ∀ q' ∈ W, cs_R (φ := φ) p' a' q' := by
  obtain ⟨h, hq⟩ := hR
  -- 闭邻域 W' ∋ q 与 φ₁(p,a) 不交
  have hclosed : IsClosed (cs_fst (φ := φ) h) := (φ ⟨(p, a), h⟩).1.2.1
  obtain ⟨W', ⟨hW'nhds, hW'closed⟩, hW'sub⟩ :=
    (closed_nhds_basis q).mem_iff.mp (hclosed.isOpen_compl.mem_nhds hq)
  -- φ₁ 在 (p,a) 附近含于 W'ᶜ
  have hcont : Continuous fun r : DistinctPairs X => (φ r).1 :=
    continuous_fst.comp hφc
  have hpre : (fun r : DistinctPairs X => (φ r).1) ⁻¹'
      {F : NonemptyClosed X | F.1 ⊆ W'ᶜ} ∈ 𝓝 ⟨(p, a), h⟩ := by
    apply hcont.continuousAt
    have hopen : IsOpen {F : NonemptyClosed X | F.1 ⊆ W'ᶜ} :=
      (hW'closed.isOpen_compl.powerset_vietoris).preimage continuous_subtype_val
    exact hopen.mem_nhds (fun x hx hxW => hW'sub hxW hx)
  rw [nhds_subtype_eq_comap, mem_comap] at hpre
  obtain ⟨T, hT, hTsub⟩ := hpre
  rw [nhds_prod_eq, mem_prod_iff] at hT
  obtain ⟨U, hU, V, hV, hUV⟩ := hT
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hVsub, hVo, haV⟩ := mem_nhds_iff.mp hV
  have hUV : U ×ˢ V ⊆ T := (prod_mono hUsub hVsub).trans hUV
  -- 再分离 p、a 保证 p' ≠ a'
  obtain ⟨U₁, V₁, hU₁, hV₁, hpU₁, haV₁, hdisj⟩ := t2_separation h
  refine ⟨U ∩ U₁, V ∩ V₁, interior W', hUo.inter hU₁, hVo.inter hV₁,
    isOpen_interior, ⟨hpU, hpU₁⟩, ⟨haV, haV₁⟩, mem_interior_iff_mem_nhds.mpr hW'nhds,
    ?_⟩
  intro p' hp' a' ha' q' hq'
  have hne : p' ≠ a' := fun he =>
    Set.disjoint_left.mp hdisj hp'.2 (he ▸ ha'.2)
  refine ⟨hne, fun hmem => ?_⟩
  have hsub : cs_fst (φ := φ) hne ⊆ W'ᶜ :=
    hTsub (hUV ⟨hp'.1, ha'.1⟩)
  exact hsub hmem (interior_subset hq')

include hφc in
/-- S 的开性（局部形式），与 R 对称。 -/
theorem cs_S_open [T2Space X] [RegularSpace X] {p a q : X}
    (hS : cs_S (φ := φ) p a q) :
    ∃ U V W : Set X, IsOpen U ∧ IsOpen V ∧ IsOpen W ∧ p ∈ U ∧ a ∈ V ∧ q ∈ W ∧
      ∀ p' ∈ U, ∀ a' ∈ V, ∀ q' ∈ W, cs_S (φ := φ) p' a' q' := by
  obtain ⟨h, hq⟩ := hS
  have hclosed : IsClosed (cs_snd (φ := φ) h) := (φ ⟨(p, a), h⟩).2.2.1
  obtain ⟨W', ⟨hW'nhds, hW'closed⟩, hW'sub⟩ :=
    (closed_nhds_basis q).mem_iff.mp (hclosed.isOpen_compl.mem_nhds hq)
  have hcont : Continuous fun r : DistinctPairs X => (φ r).2 :=
    continuous_snd.comp hφc
  have hpre : (fun r : DistinctPairs X => (φ r).2) ⁻¹'
      {F : NonemptyClosed X | F.1 ⊆ W'ᶜ} ∈ 𝓝 ⟨(p, a), h⟩ := by
    apply hcont.continuousAt
    have hopen : IsOpen {F : NonemptyClosed X | F.1 ⊆ W'ᶜ} :=
      (hW'closed.isOpen_compl.powerset_vietoris).preimage continuous_subtype_val
    exact hopen.mem_nhds (fun x hx hxW => hW'sub hxW hx)
  rw [nhds_subtype_eq_comap, mem_comap] at hpre
  obtain ⟨T, hT, hTsub⟩ := hpre
  rw [nhds_prod_eq, mem_prod_iff] at hT
  obtain ⟨U, hU, V, hV, hUV⟩ := hT
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.mp hU
  obtain ⟨V, hVsub, hVo, haV⟩ := mem_nhds_iff.mp hV
  have hUV : U ×ˢ V ⊆ T := (prod_mono hUsub hVsub).trans hUV
  obtain ⟨U₁, V₁, hU₁, hV₁, hpU₁, haV₁, hdisj⟩ := t2_separation h
  refine ⟨U ∩ U₁, V ∩ V₁, interior W', hUo.inter hU₁, hVo.inter hV₁,
    isOpen_interior, ⟨hpU, hpU₁⟩, ⟨haV, haV₁⟩, mem_interior_iff_mem_nhds.mpr hW'nhds,
    ?_⟩
  intro p' hp' a' ha' q' hq'
  have hne : p' ≠ a' := fun he =>
    Set.disjoint_left.mp hdisj hp'.2 (he ▸ ha'.2)
  refine ⟨hne, fun hmem => ?_⟩
  have hsub : cs_snd (φ := φ) hne ⊆ W'ᶜ :=
    hTsub (hUV ⟨hp'.1, ha'.1⟩)
  exact hsub hmem (interior_subset hq')

end CT2Data

/-- 第一可数性：正则可数紧 CT₂ 空间是第一可数的（原文初等证明第一步）。 -/
theorem cs_firstCountable [T2Space X] [RegularSpace X] [CountablyCompactSpace X]
    {φ : DistinctPairs X → NonemptyClosed X × NonemptyClosed X}
    (hφc : Continuous φ)
    (hφ : ∀ p, p.1.1 ∉ (φ p).1.1 ∧ p.1.2 ∉ (φ p).2.1 ∧
      (φ p).1.1 ∪ (φ p).2.1 = univ) :
    FirstCountableTopology X := by
  refine ⟨fun x => ?_⟩
  by_cases hxiso : {x} ∈ 𝓝 x
  · exact (Filter.HasBasis.isCountablyGenerated (ι := ℕ) (p := fun _ : ℕ => True)
      (s := fun _ : ℕ => {x})
      ⟨fun s => ⟨fun hs => ⟨0, trivial, singleton_subset_iff.mpr (mem_of_mem_nhds hs)⟩,
        fun ⟨_, _, hs⟩ => mem_of_superset hxiso hs⟩⟩)
  -- x 非孤立：每邻域含异于 x 的点
  have hnoniso : ∀ U : Set X, IsOpen U → x ∈ U → ∃ a ∈ U, a ≠ x := by
    intro U hU hxU
    by_contra hcon
    push Not at hcon
    exact hxiso (mem_of_superset (hU.mem_nhds hxU)
      (fun y hy => hcon y hy))
  -- 一步收缩
  have step : ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ V a, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U ∧ a ∈ U ∧ a ≠ x ∧
        (∀ p ∈ V, ∀ q ∈ V, cs_R (φ := φ) p a q) ∧ a ∉ closure V := by
    intro U hU hxU
    obtain ⟨a, haU, hax⟩ := hnoniso U hU hxU
    obtain ⟨U₁, V₁, W₁, hU₁, -, hW₁, hxU₁, haV₁, hxW₁, hR⟩ :=
      cs_R_open hφc (cs_R_self hφ (Ne.symm hax))
    have hnbhd : U₁ ∩ W₁ ∩ (U ∩ {a}ᶜ) ∈ 𝓝 x :=
      ((hU₁.inter hW₁).inter (hU.inter (isClosed_singleton.isOpen_compl))).mem_nhds
        ⟨⟨hxU₁, hxW₁⟩, hxU, fun h => hax h.symm⟩
    obtain ⟨C, ⟨hCnhds, hCclosed⟩, hCsub⟩ :=
      (closed_nhds_basis x).mem_iff.mp hnbhd
    refine ⟨interior C, a, isOpen_interior, mem_interior_iff_mem_nhds.mpr hCnhds,
      (closure_minimal interior_subset hCclosed).trans
        (fun y hy => (hCsub hy).2.1), haU, hax,
      fun p hp q hq => hR p (hCsub (interior_subset hp)).1.1 a haV₁ q
        (hCsub (interior_subset hq)).1.2,
      fun ha => (hCsub ((closure_minimal interior_subset hCclosed) ha)).2.2 rfl⟩
  -- 递归构造嵌套邻域列与见证点列
  let S := {U : Set X // IsOpen U ∧ x ∈ U}
  have step' : ∀ u : S, ∃ v : S, ∃ a, closure v.1 ⊆ u.1 ∧ a ∈ u.1 ∧ a ≠ x ∧
      (∀ p ∈ v.1, ∀ q ∈ v.1, cs_R (φ := φ) p a q) ∧ a ∉ closure v.1 := by
    intro u
    obtain ⟨V, a, hV, hxV, h1, h2, h3, h4, h5⟩ := step u.1 u.2.1 u.2.2
    exact ⟨⟨V, hV, hxV⟩, a, h1, h2, h3, h4, h5⟩
  choose stepFn aFn stepSpec using step'
  let U : ℕ → S := fun n => Nat.rec (motive := fun _ => S)
    ⟨univ, isOpen_univ, mem_univ x⟩ (fun _ u => stepFn u) n
  have hUstep : ∀ n, U (n + 1) = stepFn (U n) := fun n => rfl
  let a : ℕ → X := fun n => aFn (U n)
  have hclos : ∀ n, closure (U (n + 1)).1 ⊆ (U n).1 := fun n => by
    rw [hUstep]; exact (stepSpec (U n)).1
  have ha_mem : ∀ n, a n ∈ (U n).1 := fun n => (stepSpec (U n)).2.1
  have ha_ne : ∀ n, a n ≠ x := fun n => (stepSpec (U n)).2.2.1
  have hR : ∀ n, ∀ p ∈ (U (n + 1)).1, ∀ q ∈ (U (n + 1)).1,
      cs_R (φ := φ) p (a n) q := fun n => by
    rw [hUstep]; exact (stepSpec (U n)).2.2.2.1
  have ha_notclos : ∀ n, a n ∉ closure (U (n + 1)).1 := fun n => by
    rw [hUstep]; exact (stepSpec (U n)).2.2.2.2
  have hnest : ∀ m n, m ≤ n → (U n).1 ⊆ (U m).1 := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Subset.rfl
    | succ n _ ih => exact ((subset_closure.trans (hclos n)).trans ih)
  -- 闭包交为 {x}
  have hinter : ∀ y, (∀ n, y ∈ closure (U n).1) → y = x := by
    intro y hy
    by_contra hyx
    have hyU : ∀ n, y ∈ (U n).1 := fun n => hclos n (hy (n + 1))
    obtain ⟨z, -, hz⟩ := IsCountablyCompact.seq_clusterPt
      CountablyCompactSpace.isCountablyCompact_univ a (Eventually.of_forall fun _ => mem_univ _)
    -- 取 w ∈ {x, y}，w ≠ z
    obtain ⟨w, hwz, hwU⟩ : ∃ w, w ≠ z ∧ ∀ n, w ∈ (U n).1 := by
      by_cases hzx : z = x
      · exact ⟨y, fun h => hyx (h.trans hzx), hyU⟩
      · exact ⟨x, fun h => hzx h.symm, fun n => (U n).2.2⟩
    obtain ⟨U', V', W', hU', hV', hW', hwU', hzV', hzW', hS⟩ :=
      cs_S_open hφc (cs_S_self (φ := φ) hφ hwz)
    have hfreq : ∃ᶠ n in atTop, a n ∈ V' ∩ W' :=
      hz.frequently ((hV'.inter hW').mem_nhds ⟨hzV', hzW'⟩)
    rw [frequently_atTop] at hfreq
    obtain ⟨i, -, hi⟩ := hfreq 0
    obtain ⟨j, hji, hj⟩ := hfreq (i + 1)
    exact cs_not_R_and_S hφ
      (hR i w (hwU (i + 1)) (a j) (hnest (i + 1) j hji (ha_mem j)))
      (hS w hwU' (a i) hi.1 (a j) hj.2)
  -- U n 是 x 处的局部基
  have hbasis : ∀ O : Set X, IsOpen O → x ∈ O → ∃ n, (U n).1 ⊆ O := by
    intro O hO hxO
    by_contra hcon
    push Not at hcon
    choose y hy using fun n => not_subset.mp (hcon n)
    obtain ⟨z, -, hz⟩ := IsCountablyCompact.seq_clusterPt
      CountablyCompactSpace.isCountablyCompact_univ y (Eventually.of_forall fun _ => mem_univ _)
    have hzclos : ∀ m, z ∈ closure (U m).1 := by
      intro m
      by_contra hznot
      have hfreq : ∃ᶠ n in atTop, y n ∈ (closure (U m).1)ᶜ :=
        hz.frequently (isClosed_closure.isOpen_compl.mem_nhds hznot)
      obtain ⟨n, hnm, hn⟩ := (frequently_atTop.mp hfreq) m
      exact hn (subset_closure (hnest m n hnm (hy n).1))
    have hzO : z ∉ O := by
      intro hzO
      have hfreq : ∃ᶠ n in atTop, y n ∈ O := hz.frequently (hO.mem_nhds hzO)
      obtain ⟨n, hn⟩ := hfreq.exists
      exact (hy n).2 hn
    exact hzO (hinter z hzclos ▸ hxO)
  exact (Filter.HasBasis.isCountablyGenerated (ι := ℕ) (p := fun _ : ℕ => True)
    (s := fun n => (U n).1)
    ⟨fun s => ⟨fun hs => by
        obtain ⟨O, hOsub, hOopen, hxO⟩ := mem_nhds_iff.mp hs
        obtain ⟨n, hn⟩ := hbasis O hOopen hxO
        exact ⟨n, trivial, hn.trans hOsub⟩,
      fun ⟨n, _, hn⟩ => mem_of_superset ((U n).2.1.mem_nhds (U n).2.2) hn⟩⟩)

/-- 星形有限引理：可数紧空间的任一开覆盖有有限集 S，使每点与 S 中某点同属一覆盖成员。
极大「每成员至多含一点」集必有限，否则聚点给出同成员两点。 -/
theorem cs_star_finite [CountablyCompactSpace X] {ι : Type*} (V : ι → Set X)
    (hV : ∀ i, IsOpen (V i)) (hcover : ∀ x, ∃ i, x ∈ V i) :
    ∃ S : Finset X, ∀ x, ∃ s ∈ S, ∃ i, x ∈ V i ∧ s ∈ V i := by
  classical
  obtain ⟨S, hS⟩ := zorn_subset {S : Set X | ∀ i, ∀ a ∈ S, ∀ b ∈ S,
      a ∈ V i → b ∈ V i → a = b} (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun s hs => subset_sUnion_of_mem hs⟩
    intro i a ha b hb hai hbi
    obtain ⟨s₁, hs₁c, has₁⟩ := mem_sUnion.mp ha
    obtain ⟨s₂, hs₂c, hbs₂⟩ := mem_sUnion.mp hb
    rcases hchain.total hs₁c hs₂c with hle | hle
    · exact hc hs₂c i a (hle has₁) b hbs₂ hai hbi
    · exact hc hs₁c i a has₁ b (hle hbs₂) hai hbi)
  have hSfin : S.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    obtain ⟨z, -, hz⟩ := IsCountablyCompact.seq_clusterPt
      CountablyCompactSpace.isCountablyCompact_univ
      (fun n => ((hinf.natEmbedding S) n : X))
      (Eventually.of_forall fun _ => mem_univ _)
    obtain ⟨i, hzi⟩ := hcover z
    have hfreq : ∃ᶠ n in atTop, ((hinf.natEmbedding S) n : X) ∈ V i :=
      hz.frequently ((hV i).mem_nhds hzi)
    rw [frequently_atTop] at hfreq
    obtain ⟨m, -, hm⟩ := hfreq 0
    obtain ⟨n, hnm, hn⟩ := hfreq (m + 1)
    have heq := hS.prop i _ ((hinf.natEmbedding S) m).2 _ ((hinf.natEmbedding S) n).2 hm hn
    have : m = n := (hinf.natEmbedding S).injective (Subtype.ext heq)
    omega
  refine ⟨hSfin.toFinset, fun x => ?_⟩
  by_cases hxS : x ∈ S
  · obtain ⟨i, hxi⟩ := hcover x
    exact ⟨x, hSfin.mem_toFinset.mpr hxS, i, hxi, hxi⟩
  · -- 极大性：S ∪ {x} 违反性质，违反处必含 x 与 S 中一点
    have hnot : insert x S ∉ {S : Set X | ∀ i, ∀ a ∈ S, ∀ b ∈ S,
        a ∈ V i → b ∈ V i → a = b} :=
      fun hmem => hxS (hS.le_of_ge hmem (subset_insert x S) (mem_insert x S))
    simp only [mem_setOf_eq, not_forall, not_imp] at hnot
    obtain ⟨i, a, ha, b, hb, hai, hbi, hab⟩ := hnot
    rcases mem_insert_iff.mp ha with rfl | haS
    · rcases mem_insert_iff.mp hb with rfl | hbS
      · exact absurd rfl hab
      · exact ⟨b, hSfin.mem_toFinset.mpr hbS, i, hai, hbi⟩
    · rcases mem_insert_iff.mp hb with rfl | hbS
      · exact ⟨a, hSfin.mem_toFinset.mpr haS, i, hbi, hai⟩
      · exact absurd (hS.prop i a haS b hbS hai hbi) hab

/-- 可分性：正则可数紧 CT₂ 空间有可数稠密子集（原文初等证明第二步）。 -/
theorem cs_separable [T2Space X] [RegularSpace X] [CountablyCompactSpace X]
    {φ : DistinctPairs X → NonemptyClosed X × NonemptyClosed X}
    (hφc : Continuous φ)
    (hφ : ∀ p, p.1.1 ∉ (φ p).1.1 ∧ p.1.2 ∉ (φ p).2.1 ∧
      (φ p).1.1 ∪ (φ p).2.1 = univ) :
    ∃ A : Set X, A.Countable ∧ Dense A := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨∅, countable_empty, fun x => (IsEmpty.false x).elim⟩
  obtain ⟨x₀⟩ := h
  haveI := cs_firstCountable hφc hφ
  choose W hWanti hWbasis using fun b : X => (𝓝 b).exists_antitone_seq
  -- 每步数据：邻域族 V 与星形有限集 S
  have stepData : ∀ (n : ℕ) (A : Finset X), ∃ (V : X → Set X) (S : Finset X),
      (∀ b, IsOpen (V b) ∧ b ∈ V b) ∧ (∀ b ∈ A, V b ⊆ W b n) ∧
      (∀ b, ∀ a ∈ A, a ≠ b → a ∉ V b ∧ ∀ p ∈ V b, ∀ q ∈ V b, cs_R (φ := φ) p a q) ∧
      (∀ x, ∃ s ∈ S, ∃ b, x ∈ V b ∧ s ∈ V b) := by
    intro n A
    -- 对 a ≠ b 取开邻域 O a b ∋ b，内含 R p a q 且不含 a
    have hO : ∀ a b : X, a ≠ b → ∃ O : Set X, IsOpen O ∧ b ∈ O ∧ a ∉ O ∧
        ∀ p ∈ O, ∀ q ∈ O, cs_R (φ := φ) p a q := by
      intro a b hab
      obtain ⟨U, V, W', hU, -, hW', hbU, haV, hbW', hR⟩ :=
        cs_R_open hφc (cs_R_self (φ := φ) hφ (Ne.symm hab))
      exact ⟨U ∩ W' ∩ {a}ᶜ, (hU.inter hW').inter isClosed_singleton.isOpen_compl,
        ⟨⟨hbU, hbW'⟩, fun h => hab h.symm⟩, fun h => h.2 rfl,
        fun p hp q hq => hR p hp.1.1 a haV q hq.1.2⟩
    choose! O hOopen hOb hOa hOR using hO
    let V : X → Set X := fun b =>
      (if b ∈ A then interior (W b n) else univ) ∩
        ⋂ a ∈ A, (if a = b then univ else O a b)
    have hVopen : ∀ b, IsOpen (V b) := by
      intro b
      refine IsOpen.inter ?_ (isOpen_biInter_finset fun a _ => ?_)
      · split_ifs with hb
        · exact isOpen_interior
        · exact isOpen_univ
      · split_ifs with hab
        · exact isOpen_univ
        · exact hOopen a b hab
    have hbV : ∀ b, b ∈ V b := by
      intro b
      constructor
      · split_ifs with hb
        · exact mem_interior_iff_mem_nhds.mpr
            ((hWbasis b).mpr ⟨n, Subset.rfl⟩)
        · exact mem_univ b
      · simp only [mem_iInter]
        intro a _
        split_ifs with hab
        · exact mem_univ b
        · exact hOb a b hab
    obtain ⟨S, hS⟩ := cs_star_finite V hVopen (fun x => ⟨x, hbV x⟩)
    refine ⟨V, S, fun b => ⟨hVopen b, hbV b⟩, ?_, ?_, hS⟩
    · intro b hb p hp
      exact interior_subset (by simpa [V, hb] using hp.1)
    · intro b a haA hab
      have hsub : V b ⊆ O a b := by
        intro p hp
        have := hp.2
        simp only [mem_iInter] at this
        have := this a haA
        rwa [if_neg hab] at this
      exact ⟨fun h => hOa a b hab (hsub h),
        fun p hp q hq => hOR a b hab p (hsub hp) q (hsub hq)⟩
  choose Vfn Sfn stepSpec using stepData
  let Aseq : ℕ → Finset X := fun n => Nat.rec (motive := fun _ => Finset X)
    {x₀} (fun m A => A ∪ Sfn m A) n
  have hAstep : ∀ n, Aseq (n + 1) = Aseq n ∪ Sfn n (Aseq n) := fun n => rfl
  have hAmono : ∀ m n, m ≤ n → Aseq m ⊆ Aseq n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact Finset.Subset.rfl
    | succ n _ ih => exact ih.trans (by rw [hAstep]; exact Finset.subset_union_left)
  refine ⟨⋃ n, ↑(Aseq n), countable_iUnion fun n => (Aseq n).finite_toSet.countable, ?_⟩
  intro x
  -- 每步取 y n ∈ S n 与 b n 使 x, y n ∈ V n (b n)
  have hchoice : ∀ n, ∃ y ∈ Sfn n (Aseq n), ∃ b,
      x ∈ Vfn n (Aseq n) b ∧ y ∈ Vfn n (Aseq n) b :=
    fun n => (stepSpec n (Aseq n)).2.2.2 x
  choose y hyS b hxb hyb using hchoice
  obtain ⟨z, ψ, hψmono, hzlim⟩ := SeqCompactSpace.tendsto_subseq y
  have hzA : z ∈ closure (⋃ n, ↑(Aseq n)) := by
    apply mem_closure_of_tendsto hzlim (Eventually.of_forall fun k => ?_)
    refine mem_iUnion.mpr ⟨ψ k + 1, ?_⟩
    rw [hAstep]
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ (hyS (ψ k)))
  -- 关键：∀ a ∈ ⋃ Aseq, ¬ S x a z
  have hkey : ∀ a ∈ ⋃ n, ↑(Aseq n), ¬ cs_S (φ := φ) x a z := by
    intro a ha hS
    by_cases hax : a = x
    · subst hax; exact hS.1 rfl
    obtain ⟨N, haN⟩ := mem_iUnion.mp ha
    have haA : ∀ n ≥ N, a ∈ Aseq n := fun n hn =>
      hAmono N n hn (Finset.mem_coe.mp haN)
    -- b n 最终 ≠ a：否则 x ∈ W a n 对无穷多 n，与局部基矛盾（x ≠ a 时）
    have hbne : ∀ᶠ n in atTop, b n ≠ a := by
      obtain ⟨M, hM⟩ := (hWbasis a).mp (isClosed_singleton.isOpen_compl.mem_nhds
          (fun h => hax h))
      filter_upwards [eventually_ge_atTop (max N M)] with n hn hba
      have hxW : x ∈ W a n := by
        have hsub := (stepSpec n (Aseq n)).2.1 a (haA n (le_trans (le_max_left N M) hn))
        exact hsub (hba ▸ hxb n)
      exact hM (hWanti a (le_trans (le_max_right N M) hn) hxW) rfl
    -- R x a (y n) 最终成立
    have hR : ∀ᶠ n in atTop, cs_R (φ := φ) x a (y n) := by
      filter_upwards [hbne, eventually_ge_atTop N] with n hbn hn
      exact ((stepSpec n (Aseq n)).2.2.1 (b n) a (haA n hn) (Ne.symm hbn)).2
        x (hxb n) (y n) (hyb n)
    -- S 开性给出 S x a (y (ψ k)) 最终成立，与 R 矛盾
    obtain ⟨U, V, W', hU, hV, hW', hxU, haV, hzW', hSopen⟩ := cs_S_open hφc hS
    have hSlim : ∀ᶠ k in atTop, cs_S (φ := φ) x a (y (ψ k)) := by
      filter_upwards [hzlim.eventually (hW'.mem_nhds hzW')] with k hk
      exact hSopen x hxU a haV _ hk
    have hRlim : ∀ᶠ k in atTop, cs_R (φ := φ) x a (y (ψ k)) :=
      hψmono.tendsto_atTop.eventually hR
    obtain ⟨k, hkR, hkS⟩ := (hRlim.and hSlim).exists
    exact cs_not_R_and_S hφ hkR hkS
  -- z = x，否则由 S x z z 开性在 A 中找到 a 使 S x a z
  have hzx : z = x := by
    by_contra hzx
    obtain ⟨U, V, W', hU, hV, hW', hxU, hzV, hzW', hSopen⟩ :=
      cs_S_open hφc (cs_S_self (φ := φ) hφ (Ne.symm hzx))
    obtain ⟨a, haV, haA⟩ := mem_closure_iff.mp hzA V hV hzV
    exact hkey a haA (hSopen x hxU a haV z hzW')
  rwa [hzx] at hzA


end ContinuousSeparation
