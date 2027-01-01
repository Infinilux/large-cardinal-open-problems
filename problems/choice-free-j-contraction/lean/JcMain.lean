/-
整题形式化（§4–§5）：原文 problems/choice-free-j-contraction/PaperProof.md
《A choice-free topological Banach fixed-point theorem》。

本文件覆盖：
  * §4 完整不动点定理与一致吸引：连续统上 J-压缩有唯一不动点，
    且任一邻域被全部轨道在统一有限时间内进入；
  * §5 满射 J-压缩的精确刻画：同胚 + 周期 clopen 基
    （含有限 clopen 原子划分构造）。
逆极限表示在 JcLimit。§1 在 JContractionElementary，§2–§3 在 JcBackward。
注：原文在 ZF 中审计选择公理用量；Lean 逻辑含选择公理，
此处验证的是数学内容，不是无选择性。
-/
import JcBackward
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Regular

open Set Function

namespace JContraction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- 递减非空闭集列的交非空（紧致性有限交性质）。 -/
theorem jc_nonempty_iInter_decreasing {s : ℕ → Set X}
    (hdec : ∀ n, s (n + 1) ⊆ s n) (hne : ∀ n, (s n).Nonempty)
    (hcl : ∀ n, IsClosed (s n)) : (⋂ n, s n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    s hdec hne (hcl 0).isCompact hcl

/-- 递减闭集列的交含于开集 W，则某一项已含于 W。 -/
theorem jc_eventually_subset {s : ℕ → Set X}
    (hdec : ∀ n, s (n + 1) ⊆ s n) (hcl : ∀ n, IsClosed (s n))
    {W : Set X} (hW : IsOpen W) (h : (⋂ n, s n) ⊆ W) :
    ∃ n, s n ⊆ W := by
  by_contra hcon
  push_neg at hcon
  have hne : ∀ n, (s n ∩ Wᶜ).Nonempty := by
    intro n
    obtain ⟨x, hx, hxW⟩ := not_subset.mp (hcon n)
    exact ⟨x, hx, hxW⟩
  obtain ⟨x, hx⟩ := jc_nonempty_iInter_decreasing
    (fun n => inter_subset_inter (hdec n) Subset.rfl) hne
    (fun n => (hcl n).inter hW.isClosed_compl)
  exact (mem_iInter.mp hx 0).2 (h (mem_iInter.mpr fun n => (mem_iInter.mp hx n).1))

/-- §4：连续统上 J-压缩有唯一不动点，且一致吸引：
任一不动点邻域 O，全部轨道在统一时间 N 后进入 O（并留在其中）。 -/
theorem jc_fixed_point [Nonempty X] [ConnectedSpace X] {f : X → X}
    (hf : IsJContraction f) :
    ∃ p, f p = p ∧ (∀ q, f q = q → q = p) ∧
      ∀ O : Set X, IsOpen O → p ∈ O →
        ∃ N, ∀ n ≥ N, f^[n] '' univ ⊆ O := by
  -- Bₙ = f^[n] '' univ 非空紧连通闭、递减；B = ⋂ Bₙ 非空闭。
  set B : ℕ → Set X := fun n => f^[n] '' univ with hB
  have hBcl : ∀ n, IsClosed (B n) := fun n =>
    (isCompact_univ.image (hf.1.iterate n)).isClosed
  have hBne : ∀ n, (B n).Nonempty := fun n =>
    ⟨f^[n] (Classical.arbitrary X), mem_image_of_mem _ trivial⟩
  have hBdec : ∀ n, B (n + 1) ⊆ B n := by
    rintro n _ ⟨x, -, rfl⟩
    exact ⟨f x, trivial, iterate_succ_apply f n x⟩
  have hBconn : ∀ n, IsConnected (B n) := fun n =>
    isConnected_univ.image _ (hf.1.iterate n).continuousOn
  obtain ⟨p₀, hp₀⟩ := jc_nonempty_iInter_decreasing hBdec hBne hBcl
  set B' : Set X := ⋂ n, B n with hB'
  have hB'ne : B'.Nonempty := ⟨p₀, hp₀⟩
  have hB'cl : IsClosed B' := isClosed_iInter hBcl
  -- B 连通：若被开集 U V 分离，用正规性取不交邻域 U' V'，
  -- 某 Bₙ ⊆ U' ∪ V' 与 Bₙ 连通矛盾（原文 §4）。
  have hB'pre : IsPreconnected B' := by
    intro U V hUo hVo hBUV hBU hBV
    by_contra hcon
    have hdisjB : ∀ x ∈ B', x ∈ U → x ∉ V := by
      intro x hxB hxU hxV
      exact hcon ⟨x, hxB, hxU, hxV⟩
    obtain ⟨b, hbB, hbV⟩ := hBV
    obtain ⟨c, hcB, hcU⟩ := hBU
    obtain ⟨U', V', hU'o, hV'o, hCU', hDV', hdisj⟩ := normal_separation
      (hB'cl.sdiff hUo) (hB'cl.sdiff hVo)
      (disjoint_left.mpr fun x hxC hxD =>
        (hBUV hxC.1).elim hxC.2 hxD.2)
    have hBsub : B' ⊆ U' ∪ V' := by
      intro x hxB
      by_cases hxU : x ∈ U
      · exact Or.inr (hDV' ⟨hxB, hdisjB x hxB hxU⟩)
      · exact Or.inl (hCU' ⟨hxB, hxU⟩)
    obtain ⟨n, hn⟩ := jc_eventually_subset hBdec hBcl (hU'o.union hV'o) hBsub
    obtain ⟨x, -, hxU', hxV'⟩ := (hBconn n).isPreconnected U' V' hU'o hV'o hn
      ⟨b, mem_iInter.mp hbB n, hCU' ⟨hbB, fun hbU => hdisjB b hbB hbU hbV⟩⟩
      ⟨c, mem_iInter.mp hcB n, hDV' ⟨hcB, hdisjB c hcB hcU⟩⟩
    exact disjoint_left.mp hdisj hxU' hxV'
  -- f '' B = B：⊆ 由递减，⊇ 由 Bₙ ∩ f ⁻¹' {y} 的有限交性质。
  have hfB : f '' B' = B' := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine mem_iInter.mpr fun n => ?_
      cases n with
      | zero => exact ⟨f x, trivial, rfl⟩
      | succ n =>
        obtain ⟨x₀, -, rfl⟩ := mem_iInter.mp hx n
        exact ⟨x₀, trivial, iterate_succ_apply' f n x₀⟩
    · intro y hy
      have hne : ∀ n, (B n ∩ f ⁻¹' {y}).Nonempty := by
        intro n
        obtain ⟨x₀, -, hx₀⟩ := mem_iInter.mp hy (n + 1)
        exact ⟨f^[n] x₀, mem_image_of_mem _ trivial, by
          show f (f^[n] x₀) = y
          rw [← iterate_succ_apply' f n x₀]; exact hx₀⟩
      obtain ⟨x, hx⟩ := jc_nonempty_iInter_decreasing
        (fun n => inter_subset_inter (hBdec n) Subset.rfl) hne
        (fun n => (hBcl n).inter (isClosed_singleton.preimage hf.1))
      exact ⟨x, mem_iInter.mpr fun n => (mem_iInter.mp hx n).1,
        (mem_iInter.mp hx 0).2⟩
  -- f 在 B 上的限制是满射 J-压缩（§1），B 是连续统，故 B 单点（§3）。
  haveI : CompactSpace B' := isCompact_iff_compactSpace.mp hB'cl.isCompact
  haveI : Nonempty B' := ⟨⟨p₀, hp₀⟩⟩
  haveI : ConnectedSpace B' :=
    isConnected_iff_connectedSpace.mp ⟨hB'ne, hB'pre⟩
  have hJ : IsJContraction (fun x : B' => (⟨f x.1,
      hfB.subset ⟨x.1, x.2, rfl⟩⟩ : B')) :=
    isJContraction_restrict hf hB'cl fun x hx => hfB.subset ⟨x, hx, rfl⟩
  have honto : Surjective (fun x : B' => (⟨f x.1,
      hfB.subset ⟨x.1, x.2, rfl⟩⟩ : B')) := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, hfx⟩ : y ∈ f '' B' := hfB.symm ▸ hy
    exact ⟨⟨x, hx⟩, Subtype.ext hfx⟩
  haveI : Subsingleton B' := jc_subsingleton_of_connected hJ honto
  obtain ⟨p, hpB⟩ := hB'ne
  have hBp : B' = {p} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hpB, fun x hx => ?_⟩
    exact congrArg Subtype.val (Subsingleton.elim ⟨x, hx⟩ ⟨p, hpB⟩)
  refine ⟨p, ?_, ?_, ?_⟩
  · have : f p ∈ B' := hfB.subset ⟨p, hpB, rfl⟩
    rw [hBp] at this
    exact this
  · intro q hq
    have hqB : q ∈ B' := mem_iInter.mpr fun n => by
      have hfix : ∀ n, f^[n] q = q := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply', ih, hq]
      exact ⟨q, trivial, hfix n⟩
    rw [hBp] at hqB
    exact hqB
  · intro O hOo hpO
    have hsub : B' ⊆ O := hBp.subset.trans (singleton_subset_iff.mpr hpO)
    obtain ⟨N, hN⟩ := jc_eventually_subset hBdec hBcl hOo hsub
    exact ⟨N, fun n hn =>
      ((antitone_nat_of_succ_le hBdec) hn).trans hN⟩

/-- 周期 clopen 集：clopen 且被某个正迭代的原像固定（原文 §5）。 -/
def JcPeriodic (f : X → X) (U : Set X) : Prop :=
  IsClopen U ∧ ∃ m, 0 < m ∧ f^[m] ⁻¹' U = U

/-- §5 必要性核心：满射 J-压缩在每点每邻域内有周期 clopen 子邻域
（覆盖 {O, {x}ᶜ} 的循环子覆盖成员）。 -/
theorem jc_periodic_basis_of_onto {f : X → X} (hf : IsJContraction f)
    (honto : Surjective f) (x : X) {O : Set X} (hOo : IsOpen O) (hxO : x ∈ O) :
    ∃ U, JcPeriodic f U ∧ x ∈ U ∧ U ⊆ O := by
  obtain ⟨𝒲, h𝒲mem, h𝒲cover, h𝒲ref, h𝒲per⟩ := jc_cyclic_subcover hf honto
    (𝒰 := {O, {x}ᶜ}) (by
      rintro W (rfl | rfl)
      · exact hOo
      · exact isClosed_singleton.isOpen_compl) (by
      apply eq_univ_of_forall
      intro y
      by_cases hy : y = x
      · exact mem_sUnion.mpr ⟨O, by simp, hy ▸ hxO⟩
      · exact mem_sUnion.mpr ⟨{x}ᶜ, by simp, by simp [hy]⟩)
  have hxW : x ∈ ⋃₀ (𝒲 : Set (Set X)) := h𝒲cover ▸ trivial
  obtain ⟨W, hW, hxW'⟩ := mem_sUnion.mp hxW
  have hW𝒲 : W ∈ 𝒲 := Finset.mem_coe.mp hW
  obtain ⟨U, hU, hWU⟩ := h𝒲ref W hW𝒲
  have hWO : W ⊆ O := by
    rcases (by simpa using hU : U = O ∨ U = {x}ᶜ) with rfl | rfl
    · exact hWU
    · exact absurd (hWU hxW') (by simp)
  obtain ⟨m, hm, hpre, -⟩ := h𝒲per W hW𝒲
  exact ⟨W, ⟨(h𝒲mem W hW𝒲).2, m, hm, hpre⟩, hxW', hWO⟩

/-- 满射 J-压缩单射：x ≠ y 时周期 clopen 邻域分离（原文 §5）。 -/
theorem jc_injective_of_onto {f : X → X} (hf : IsJContraction f)
    (honto : Surjective f) : Injective f := by
  intro x y hxy
  by_contra hne
  obtain ⟨U, ⟨-, m, hm, hpre⟩, hxU, hUO⟩ := jc_periodic_basis_of_onto hf honto x
    isClosed_singleton.isOpen_compl hne
  have hyU : y ∉ U := fun h => hUO h rfl
  have hfx : f^[m] x ∈ U := by
    have : x ∈ f^[m] ⁻¹' U := hpre.symm.subset hxU
    exact this
  have hfy : f^[m] y ∈ U := by
    have hiter : f^[m] x = f^[m] y := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [iterate_succ_apply, iterate_succ_apply, hxy]
    exact hiter ▸ hfx
  exact hyU (hpre.subset hfy)

/-- 有限 clopen 划分被 f 置换（原文 §5 的有限置换因子）。 -/
def JcPermPartition (f : X → X) (𝒱 : Finset (Set X)) : Prop :=
  (∀ V ∈ 𝒱, IsClopen V ∧ V.Nonempty) ∧ ⋃₀ (𝒱 : Set (Set X)) = univ ∧
  (∀ V ∈ 𝒱, ∀ W ∈ 𝒱, V ≠ W → Disjoint V W) ∧ ∀ V ∈ 𝒱, f '' V ∈ 𝒱

/-- 原子构造：有限 clopen 族 𝒢 在 f⁻¹' 与 f '' 下不变、f 双射，
则符号模式原子构成被 f 置换的有限 clopen 划分，且每原子含于
每个 G 或其补（原文 §5 逆向的布尔代数原子）。 -/
theorem jc_atoms {f : X → X} (hbij : Bijective f) {𝒢 : Finset (Set X)}
    (hcl : ∀ G ∈ 𝒢, IsClopen G) (hpre : ∀ G ∈ 𝒢, f ⁻¹' G ∈ 𝒢)
    (himg : ∀ G ∈ 𝒢, f '' G ∈ 𝒢) :
    ∃ 𝒱, JcPermPartition f 𝒱 ∧ ∀ V ∈ 𝒱, ∀ G ∈ 𝒢, V ⊆ G ∨ V ⊆ Gᶜ := by
  classical
  set atom : (𝒢 → Bool) → Set X :=
    fun ε => ⋂ G : 𝒢, (if ε G then G.1 else G.1ᶜ) with hatom
  have hatom_clopen : ∀ ε, IsClopen (atom ε) := by
    intro ε
    constructor
    · exact isClosed_iInter fun G => by
        by_cases h : ε G <;>
          simp [h, (hcl G.1 G.2).1, (hcl G.1 G.2).2.isClosed_compl]
    · exact isOpen_iInter_of_finite fun G => by
        by_cases h : ε G <;>
          simp [h, (hcl G.1 G.2).2, (hcl G.1 G.2).1.isOpen_compl]
  have hatom_sub : ∀ (ε : 𝒢 → Bool) (G : 𝒢),
      atom ε ⊆ (if ε G then G.1 else G.1ᶜ) := fun ε G => iInter_subset _ G
  have hmem : ∀ {V : Set X}, V ∈ (Finset.univ.image atom).filter Set.Nonempty ↔
      ∃ ε, atom ε = V ∧ V.Nonempty := by
    intro V
    constructor
    · intro hV
      obtain ⟨hVimg, hVne⟩ := Finset.mem_filter.mp hV
      obtain ⟨ε, -, hε⟩ := Finset.mem_image.mp hVimg
      exact ⟨ε, hε, hVne⟩
    · rintro ⟨ε, rfl, hVne⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨ε, Finset.mem_univ _, rfl⟩, hVne⟩
  refine ⟨(Finset.univ.image atom).filter Set.Nonempty, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro V hV
    obtain ⟨ε, rfl, hVne⟩ := hmem.mp hV
    exact ⟨hatom_clopen ε, hVne⟩
  · apply eq_univ_of_forall
    intro x
    set ε : 𝒢 → Bool := fun G => decide (x ∈ G.1) with hε
    have hxatom : x ∈ atom ε := mem_iInter.mpr fun G => by
      by_cases h : x ∈ G.1 <;> simp [hε, h]
    exact mem_sUnion.mpr ⟨atom ε, Finset.mem_coe.mpr
      (hmem.mpr ⟨ε, rfl, ⟨x, hxatom⟩⟩), hxatom⟩
  · intro V hV W hW hne
    obtain ⟨ε, rfl, -⟩ := hmem.mp hV
    obtain ⟨δ, rfl, -⟩ := hmem.mp hW
    have hεδ : ∃ G, ε G ≠ δ G := by
      by_contra hcon
      push_neg at hcon
      exact hne (by rw [funext hcon])
    obtain ⟨G, hG⟩ := hεδ
    cases hε : ε G <;> cases hδ : δ G
    · exact absurd (hε.trans hδ.symm) hG
    · refine disjoint_left.mpr fun x hxV hxW => ?_
      have h1 : x ∈ G.1ᶜ := by simpa [hε] using hatom_sub ε G hxV
      have h2 : x ∈ G.1 := by simpa [hδ] using hatom_sub δ G hxW
      exact h1 h2
    · refine disjoint_left.mpr fun x hxV hxW => ?_
      have h1 : x ∈ G.1 := by simpa [hε] using hatom_sub ε G hxV
      have h2 : x ∈ G.1ᶜ := by simpa [hδ] using hatom_sub δ G hxW
      exact h2 h1
    · exact absurd (hε.trans hδ.symm) hG
  · intro V hV
    obtain ⟨ε, rfl, hVne⟩ := hmem.mp hV
    set δ : 𝒢 → Bool := fun G => ε ⟨f ⁻¹' G.1, hpre G.1 G.2⟩ with hδ
    have hδG : ∀ G : 𝒢, δ G = ε ⟨f ⁻¹' G.1, hpre G.1 G.2⟩ := fun G => rfl
    have key : f '' atom ε = atom δ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine mem_iInter.mpr fun G => ?_
        have hxG := mem_iInter.mp hx ⟨f ⁻¹' G.1, hpre G.1 G.2⟩
        rw [← hδG G] at hxG
        by_cases h : δ G <;> simp [h] at hxG ⊢
        · exact hxG
        · exact hxG
      · intro hy
        set x : X := (Equiv.ofBijective f hbij).symm y with hx
        have hfx : f x = y := (Equiv.ofBijective f hbij).apply_symm_apply y
        refine ⟨x, mem_iInter.mpr fun G => ?_, hfx⟩
        have hyG := mem_iInter.mp hy ⟨f '' G.1, himg G.1 G.2⟩
        have hδeq : δ ⟨f '' G.1, himg G.1 G.2⟩ = ε G := by
          show ε ⟨f ⁻¹' (f '' G.1), _⟩ = ε G
          exact congrArg ε (Subtype.ext
            (preimage_image_eq G.1 hbij.injective))
        rw [hδeq] at hyG
        by_cases h : ε G <;> simp [h] at hyG ⊢
        · obtain ⟨x', hx', hfx'⟩ := hyG
          have hxx : x' = x := hbij.injective (hfx'.trans hfx.symm)
          exact hxx ▸ hx'
        · intro hxG
          exact hyG x hxG hfx
    exact hmem.mpr ⟨δ, key.symm, hVne.image f⟩
  · intro V hV G hG
    obtain ⟨ε, rfl, -⟩ := hmem.mp hV
    by_cases h : ε ⟨G, hG⟩
    · exact Or.inl ((hatom_sub ε ⟨G, hG⟩).trans (by simp [h]))
    · exact Or.inr ((hatom_sub ε ⟨G, hG⟩).trans (by simp [h]))

/-- 有限个周期 clopen 集的共同原子划分：被 f 置换，
每原子含于每个周期集或其补（𝒢 取全部原像迭代，原文 §5）。 -/
theorem jc_partition_of_periodic {f : X → X} (hf : Continuous f)
    (hbij : Bijective f) {ι : Type*} (t : Finset ι) (U : ι → Set X)
    (hU : ∀ i ∈ t, JcPeriodic f (U i)) :
    ∃ 𝒱, JcPermPartition f 𝒱 ∧
      ∀ V ∈ 𝒱, ∀ i ∈ t, V ⊆ U i ∨ V ⊆ (U i)ᶜ := by
  classical
  have hex : ∀ i, ∃ m, i ∈ t → 0 < m ∧ f^[m] ⁻¹' U i = U i := by
    intro i
    by_cases hi : i ∈ t
    · obtain ⟨-, m, hm, hpre⟩ := hU i hi
      exact ⟨m, fun _ => ⟨hm, hpre⟩⟩
    · exact ⟨1, fun h => absurd h hi⟩
  choose m hm using hex
  set 𝒢 : Finset (Set X) :=
    t.biUnion fun i => (Finset.range (m i)).image fun j => f^[j] ⁻¹' U i with h𝒢
  have h𝒢mem : ∀ {G : Set X}, G ∈ 𝒢 ↔
      ∃ i ∈ t, ∃ j < m i, f^[j] ⁻¹' U i = G := by
    intro G
    simp [h𝒢]
  have hcomp : ∀ (j : ℕ) (s : Set X),
      f ⁻¹' (f^[j] ⁻¹' s) = f^[j + 1] ⁻¹' s := by
    intro j s
    have h : f^[j + 1] = f^[j] ∘ f := funext fun x => iterate_succ_apply f j x
    rw [h]
    exact Set.preimage_comp.symm
  obtain ⟨𝒱, h𝒱, h𝒱ref⟩ := jc_atoms hbij
    (fun G hG => by
      obtain ⟨i, hi, j, -, rfl⟩ := h𝒢mem.mp hG
      exact (hU i hi).1.preimage (hf.iterate j))
    (fun G hG => by
      obtain ⟨i, hi, j, hj, rfl⟩ := h𝒢mem.mp hG
      rw [hcomp]
      by_cases hj1 : j + 1 < m i
      · exact h𝒢mem.mpr ⟨i, hi, j + 1, hj1, rfl⟩
      · have hjm : j + 1 = m i := by omega
        rw [hjm, (hm i hi).2]
        exact h𝒢mem.mpr ⟨i, hi, 0, (hm i hi).1, rfl⟩)
    (fun G hG => by
      obtain ⟨i, hi, j, hj, rfl⟩ := h𝒢mem.mp hG
      have key : ∀ {k : ℕ}, 0 < k →
          f '' (f^[k] ⁻¹' U i) = f^[k - 1] ⁻¹' U i := by
        intro k hk
        obtain ⟨j', rfl⟩ : ∃ j', k = j' + 1 := ⟨k - 1, by omega⟩
        rw [← hcomp, image_preimage_eq _ hbij.surjective]
        simp
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have h0 : f '' (f^[0] ⁻¹' U i) = f^[m i - 1] ⁻¹' U i := by
          show f '' U i = f^[m i - 1] ⁻¹' U i
          conv_lhs => rw [← (hm i hi).2]
          exact key (hm i hi).1
        rw [h0]
        exact h𝒢mem.mpr ⟨i, hi, m i - 1,
          by have h1 := (hm i hi).1; omega, rfl⟩
      · rw [key hjpos]
        exact h𝒢mem.mpr ⟨i, hi, j - 1, by omega, rfl⟩)
  exact ⟨𝒱, h𝒱, fun V hV i hi => h𝒱ref V hV (U i)
    (h𝒢mem.mpr ⟨i, hi, 0, (hm i hi).1, rfl⟩)⟩

/-- §5：非空紧 Hausdorff 空间上连续满射是 J-压缩，
当且仅当它是同胚且有周期 clopen 基。 -/
theorem jc_onto_characterization [Nonempty X] {f : X → X} :
    (IsJContraction f ∧ Surjective f) ↔
    (∃ e : X ≃ₜ X, ∀ x, e x = f x) ∧
      TopologicalSpace.IsTopologicalBasis {U | JcPeriodic f U} := by
  constructor
  · rintro ⟨hf, honto⟩
    have hbij : Bijective f := ⟨jc_injective_of_onto hf honto, honto⟩
    refine ⟨⟨⟨Equiv.ofBijective f hbij, hf.1, ?_⟩, fun x => rfl⟩, ?_⟩
    · rw [continuous_iff_isClosed]
      intro s hs
      have hpre : (Equiv.ofBijective f hbij).symm ⁻¹' s = f '' s := by
        ext y
        constructor
        · intro hy
          exact ⟨(Equiv.ofBijective f hbij).symm y, hy,
            (Equiv.ofBijective f hbij).apply_symm_apply y⟩
        · rintro ⟨x, hx, rfl⟩
          show (Equiv.ofBijective f hbij).symm
            ((Equiv.ofBijective f hbij) x) ∈ s
          rw [Equiv.symm_apply_apply]
          exact hx
      show IsClosed ((Equiv.ofBijective f hbij).symm ⁻¹' s)
      rw [hpre]
      exact (hs.isCompact.image hf.1).isClosed
    · apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      · intro U hU
        exact hU.1.2
      · intro x O hxO hOo
        obtain ⟨U, hU, hxU, hUO⟩ :=
          jc_periodic_basis_of_onto hf honto x hOo hxO
        exact ⟨U, hU, hxU, hUO⟩
  · rintro ⟨⟨e, he⟩, hbasis⟩
    have hfe : f = e := funext fun x => (he x).symm
    subst hfe
    refine ⟨?_, e.surjective⟩
    show Continuous (⇑e) ∧ _
    refine ⟨e.continuous, ?_⟩
    intro 𝒰 h𝒰open h𝒰cover
    -- 有限周期 clopen 子覆盖加细 𝒰，再取原子划分（原文 §5 逆向）。
    set ι := {U // JcPeriodic (⇑e) U ∧ ∃ W ∈ 𝒰, U ⊆ W} with hι
    have hcoverι : univ ⊆ ⋃ i : ι, i.1 := by
      intro x _
      have hx𝒰 : x ∈ ⋃₀ 𝒰 := h𝒰cover ▸ trivial
      obtain ⟨W, hW𝒰, hxW⟩ := mem_sUnion.mp hx𝒰
      obtain ⟨U, hUper, hxU, hUW⟩ := hbasis.mem_nhds_iff.mp
        ((h𝒰open W hW𝒰).mem_nhds hxW)
      exact mem_iUnion.mpr ⟨⟨U, hUper, W, hW𝒰, hUW⟩, hxU⟩
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i : ι => i.1)
      (fun i => i.2.1.1.2) hcoverι
    obtain ⟨𝒱, h𝒱, h𝒱ref⟩ := jc_partition_of_periodic e.continuous
      ⟨e.injective, e.surjective⟩ t (fun i => i.1) (fun i _ => i.2.1)
    refine ⟨𝒱, 𝒱.finite_toSet, fun V hV => (h𝒱.1 V hV).1.2, h𝒱.2.1, ?_, ?_⟩
    · intro V hV
      obtain ⟨x, hxV⟩ := (h𝒱.1 V hV).2
      have hxcover : x ∈ ⋃ i ∈ t, i.1 := ht trivial
      obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp hxcover
      rcases h𝒱ref V hV i hit with h | h
      · obtain ⟨W, hW𝒰, hUW⟩ := i.2.2
        exact ⟨W, hW𝒰, h.trans hUW⟩
      · exact absurd (h hxV) (fun hnot => hnot hxi)
    · intro V hV
      exact ⟨e '' V, h𝒱.2.2.2 V hV, by
        rw [(h𝒱.1 V hV).1.1.closure_eq]⟩

end JContraction
