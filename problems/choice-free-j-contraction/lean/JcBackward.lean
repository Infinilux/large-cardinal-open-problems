/-
整题形式化（§2–§3）：原文 problems/choice-free-j-contraction/PaperProof.md
《A choice-free topological Banach fixed-point theorem》。

本文件覆盖：
  * §2 向后极限引理：满射 J-压缩 f、开集 U、f '' U ⊆ U ⇒ f ⁻¹' U = U；
    特别 f '' closure U ⊆ U ⇒ U clopen；
  * §3 有限循环子覆盖（clopen、周期）与连通空间上满射 J-压缩定义域为单点。
§1 定义与初等事实在 JContractionElementary；§4–§5 在 JcMain。
注：原文在 ZF 中审计选择公理用量；Lean 逻辑含选择公理，
此处验证的是数学内容，不是无选择性。
-/
import JContractionElementary
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Fintype.Pigeonhole

open Set Function

namespace JContraction

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- §2 向后极限引理：满射 J-压缩把开的正向不变集的原像也固定。
证明按原文：取全部有限原像集 Kₙ 的尾闭包交 A（正向不变闭集），
用 J-压缩性得到含 A、不含 y=f(z) 的正向不变开集 O，与 Kₖ 相交矛盾。 -/
theorem jc_preimage_eq_of_image_subset {f : X → X} (hf : IsJContraction f)
    (honto : Surjective f) {U : Set X} (hU : IsOpen U) (hUU : f '' U ⊆ U) :
    f ⁻¹' U = U := by
  refine Subset.antisymm ?_ fun x hx => hUU ⟨x, hx, rfl⟩
  intro z hz
  by_contra hzU
  -- Kₙ = f^[n] ⁻¹' {z}：非空（满射），且含于 Uᶜ（U 正向不变、z ∉ U）。
  set K : ℕ → Set X := fun n => f^[n] ⁻¹' {z} with hK
  have hiterU : ∀ (n : ℕ) {x : X}, x ∈ U → f^[n] x ∈ U := by
    intro n
    induction n with
    | zero => exact fun hx => hx
    | succ n ih => exact fun hx => hUU ⟨f^[n] _, ih hx, (iterate_succ_apply' f n _).symm⟩
  have hKsub : ∀ n, K n ⊆ Uᶜ := fun n x hx hxU =>
    hzU (hx ▸ hiterU n hxU)
  have hKne : ∀ n, (K n).Nonempty := fun n => by
    obtain ⟨a, ha⟩ := honto.iterate n z
    exact ⟨a, by simp [hK, ha]⟩
  -- Fₙ = 尾部 ⋃_{k≥n} Kₖ 的闭包，递减非空闭集；A = ⋂ Fₙ 非空。
  set F : ℕ → Set X := fun n => closure (⋃ k ∈ Ici n, K k) with hF
  have hFdec : ∀ n, F (n + 1) ⊆ F n := fun n =>
    closure_mono (biUnion_subset_biUnion_left (Ici_subset_Ici.mpr (Nat.le_succ n)))
  have hFne : ∀ n, (F n).Nonempty := fun n =>
    (hKne n).mono (subset_closure.trans' (subset_biUnion_of_mem (mem_Ici.mpr le_rfl)))
  have hFcl : ∀ n, IsClosed (F n) := fun _ => isClosed_closure
  set A : Set X := ⋂ n, F n with hA
  obtain ⟨a, haA⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hFdec hFne (hFcl 0).isCompact hFcl
  have hAcl : IsClosed A := isClosed_iInter hFcl
  have hAsub : A ⊆ Uᶜ := (iInter_subset F 0).trans
    ((closure_mono (iUnion₂_subset fun k _ => hKsub k)).trans_eq
      hU.isClosed_compl.closure_eq)
  have hyA : f z ∉ A := fun h => hAsub h hz
  -- f '' A ⊆ A：f '' Fₙ₊₁ ⊆ Fₙ。
  have hfF : ∀ n, f '' F (n + 1) ⊆ F n := by
    intro n
    refine (image_closure_subset_closure_image hf.1).trans (closure_mono ?_)
    rw [image_subset_iff]
    refine iUnion₂_subset fun k hk => ?_
    intro x hx
    have hk1 : n + 1 ≤ k := mem_Ici.mp hk
    have hfx : f x ∈ K (k - 1) := by
      have : f^[k] x = f^[k - 1] (f x) := by
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        simp [iterate_succ_apply]
      have hxk : f^[k] x = z := hx
      show f^[k - 1] (f x) = z
      rw [← this]; exact hxk
    exact mem_biUnion (mem_Ici.mpr (by omega : n ≤ k - 1)) hfx
  have hfA : f '' A ⊆ A := by
    rintro _ ⟨b, hb, rfl⟩
    exact mem_iInter.mpr fun n => hfF n ⟨b, mem_iInter.mp hb (n + 1), rfl⟩
  -- 覆盖 {Aᶜ, {f z}ᶜ} 的 J-压缩有限加细 𝒱；O = 与 A 相交的成员之并。
  obtain ⟨𝒱, -, h𝒱open, h𝒱cover, h𝒱ref, h𝒱contr⟩ :=
    hf.2 {Aᶜ, {f z}ᶜ} (by
      rintro W (rfl | rfl)
      · exact hAcl.isOpen_compl
      · exact isClosed_singleton.isOpen_compl) (by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x ∈ A
      · exact mem_sUnion.mpr ⟨{f z}ᶜ, by simp, fun h => hyA (h ▸ hx)⟩
      · exact mem_sUnion.mpr ⟨Aᶜ, by simp, hx⟩)
  set O : Set X := ⋃₀ {V | V ∈ 𝒱 ∧ (V ∩ A).Nonempty} with hO
  have hOopen : IsOpen O := isOpen_sUnion fun V hV => h𝒱open V hV.1
  have hAO : A ⊆ O := by
    intro b hb
    have hbV : b ∈ ⋃₀ 𝒱 := h𝒱cover ▸ trivial
    obtain ⟨V, hV, hbV'⟩ := mem_sUnion.mp hbV
    exact mem_sUnion.mpr ⟨V, ⟨hV, ⟨b, hbV', hb⟩⟩, hbV'⟩
  have hyO : f z ∉ O := by
    rintro ⟨V, ⟨hV, hVA⟩, hyV⟩
    obtain ⟨W, hW, hVW⟩ := h𝒱ref V hV
    rcases (by simpa using hW : W = Aᶜ ∨ W = {f z}ᶜ) with rfl | rfl
    · obtain ⟨b, hbV, hbA⟩ := hVA
      exact hVW hbV hbA
    · exact hVW hyV rfl
  have hfO : f '' O ⊆ O := by
    rintro _ ⟨x, hxO, rfl⟩
    obtain ⟨V, ⟨hV, ⟨b, hbV, hbA⟩⟩, hxV⟩ := mem_sUnion.mp hxO
    obtain ⟨W, hW, hVW⟩ := h𝒱contr V hV
    exact mem_sUnion.mpr ⟨W, ⟨hW, ⟨f b, hVW ⟨b, subset_closure hbV, rfl⟩,
      hfA ⟨b, hbA, rfl⟩⟩⟩, hVW ⟨x, subset_closure hxV, rfl⟩⟩
  -- O 与 ⋃ Kₖ 相交（a ∈ A ⊆ O ∩ closure ⋃ Kₖ），迭代把交点送到 f z ∈ O，矛盾。
  obtain ⟨x, hxO, hxK⟩ := mem_closure_iff.mp (mem_iInter.mp haA 0) O hOopen (hAO haA)
  obtain ⟨k, -, hxk⟩ := mem_iUnion₂.mp hxK
  have hOiter : ∀ (m : ℕ) {x : X}, x ∈ O → f^[m] x ∈ O := by
    intro m
    induction m with
    | zero => exact fun hx => hx
    | succ m ih => exact fun hx => hfO ⟨f^[m] _, ih hx, (iterate_succ_apply' f m _).symm⟩
  have hfin : f^[k + 1] x = f z := by
    rw [iterate_succ_apply', show f^[k] x = z from hxk]
  have h2 := hOiter (k + 1) hxO
  rw [hfin] at h2
  exact hyO h2

/-- §2 推论：f '' closure U ⊆ U（U 开）⇒ U clopen。 -/
theorem jc_isClopen_of_image_closure_subset {f : X → X} (hf : IsJContraction f)
    (honto : Surjective f) {U : Set X} (hU : IsOpen U)
    (h : f '' closure U ⊆ U) : IsClopen U := by
  have hpre := jc_preimage_eq_of_image_subset hf honto hU
    ((image_mono subset_closure).trans h)
  refine ⟨?_, hU⟩
  rw [← closure_eq_iff_isClosed]
  exact Subset.antisymm (fun x hx => hpre ▸ h ⟨x, hx, rfl⟩) subset_closure

/-- §3/§5 共用：满射 J-压缩的任一开覆盖有有限子覆盖 𝒲，
成员皆非空 clopen、加细原覆盖、且被某个正迭代的原像固定
（同时 f^[m] '' closure W ⊆ W）。证明按原文：后继映射 σ 的像
σ^[n][𝒱] 稳定在循环子覆盖上，每成员 σ-周期。 -/
theorem jc_cyclic_subcover {f : X → X} (hf : IsJContraction f)
    (honto : Surjective f) {𝒰 : Set (Set X)} (h𝒰open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰cover : ⋃₀ 𝒰 = univ) :
    ∃ 𝒲 : Finset (Set X), (∀ W ∈ 𝒲, W.Nonempty ∧ IsClopen W) ∧
      ⋃₀ (𝒲 : Set (Set X)) = univ ∧ (∀ W ∈ 𝒲, ∃ U ∈ 𝒰, W ⊆ U) ∧
      ∀ W ∈ 𝒲, ∃ m, 0 < m ∧ f^[m] ⁻¹' W = W ∧ f^[m] '' closure W ⊆ W := by
  classical
  obtain ⟨𝒱, h𝒱fin, h𝒱open, h𝒱cover, h𝒱ref, h𝒱contr⟩ := hf.2 𝒰 h𝒰open h𝒰cover
  haveI : Fintype 𝒱 := h𝒱fin.fintype
  -- 后继映射 σ : 𝒱 → 𝒱，f '' closure V ⊆ σ V。
  have hsucc : ∀ V : 𝒱, ∃ W : 𝒱, f '' closure V.1 ⊆ W.1 := by
    intro V
    obtain ⟨W, hW, hVW⟩ := h𝒱contr V.1 V.2
    exact ⟨⟨W, hW⟩, hVW⟩
  choose σ hσ using hsucc
  have hkey : ∀ (k : ℕ) (V : 𝒱), f^[k + 1] '' closure V.1 ⊆ (σ^[k + 1] V).1 := by
    intro k
    induction k with
    | zero => exact fun V => hσ V
    | succ k ih =>
      intro V
      have himg : f^[k + 2] '' closure V.1 = f '' (f^[k + 1] '' closure V.1) := by
        have hcomp : f^[k + 2] = f ∘ f^[k + 1] :=
          funext fun x => iterate_succ_apply' f (k + 1) x
        rw [hcomp]; exact (image_image f f^[k + 1] (closure V.1)).symm
      rw [himg, show σ^[k + 2] V = σ (σ^[k + 1] V) from iterate_succ_apply' σ (k + 1) V]
      exact (image_mono ((ih V).trans subset_closure)).trans (hσ (σ^[k + 1] V))
  -- s n = σ^[n] ''ˢ univ 递减，取基数最小处稳定：s (n+1) = s n。
  set s : ℕ → Finset 𝒱 := fun n => Finset.univ.image σ^[n] with hs
  have hsdec : ∀ n, s (n + 1) ⊆ s n := by
    intro n a ha
    obtain ⟨V, -, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨σ V, Finset.mem_univ _,
      (iterate_succ_apply σ n V).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, ∀ m, (s n).card ≤ (s m).card := by
    have hne : (Set.range fun m => (s m).card).Nonempty := ⟨_, 0, rfl⟩
    obtain ⟨n, hn⟩ := Nat.sInf_mem hne
    exact ⟨n, fun m => hn.le.trans (Nat.sInf_le ⟨m, rfl⟩)⟩
  have hstable : s (n + 1) = s n :=
    Finset.eq_of_subset_of_card_le (hsdec n) (hn (n + 1))
  have hσimg : (s n).image σ = s n := by
    have : (s n).image σ = s (n + 1) := by
      simp only [hs, Finset.image_image]
      congr 1
      funext V
      exact (iterate_succ_apply' σ n V).symm
    rw [this, hstable]
  have hσmaps : ∀ V ∈ s n, σ V ∈ s n := fun V hV =>
    hσimg ▸ Finset.mem_image.mpr ⟨V, hV, rfl⟩
  have hσinj : InjOn σ (s n : Set 𝒱) :=
    Finset.injOn_of_card_image_eq (by rw [hσimg])
  -- 每成员 σ-周期：迭代落在有限集 s n 中，鸽巢 + σ 在 s n 上单射消去。
  have hperiod : ∀ V ∈ s n, ∃ m, 0 < m ∧ σ^[m] V = V := by
    intro V hV
    have hmem : ∀ k, σ^[k] V ∈ s n := by
      intro k
      induction k with
      | zero => exact hV
      | succ k ih =>
        rw [iterate_succ_apply']
        exact hσmaps _ ih
    obtain ⟨i, j, hij, hEq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun k : ℕ => (⟨σ^[k] V, hmem k⟩ : s n))
    have hinj : ∀ k, InjOn σ^[k] (s n : Set 𝒱) := by
      intro k
      induction k with
      | zero => simpa using injOn_id
      | succ k ih =>
        have hcomp : σ^[k + 1] = σ^[k] ∘ σ :=
          funext fun x => iterate_succ_apply σ k x
        rw [hcomp]
        exact ih.comp hσinj (fun W hW => hσmaps W hW)
    have cancel : ∀ {i j : ℕ}, i < j → σ^[i] V = σ^[j] V →
        ∃ m, 0 < m ∧ σ^[m] V = V := by
      intro i j hij hEq
      refine ⟨j - i, by omega, hinj i (hmem (j - i)) hV ?_⟩
      have : σ^[j] V = σ^[i] (σ^[j - i] V) := by
        conv_lhs => rw [show j = i + (j - i) by omega]
        exact iterate_add_apply σ i (j - i) V
      rw [← this, hEq]
    rcases lt_or_gt_of_ne hij with h | h
    · exact cancel h (Subtype.ext_iff.mp hEq)
    · exact cancel h (Subtype.ext_iff.mp hEq).symm
  -- 𝒲 = s n 成员中非空者；逐成员事实一次证好三处复用。
  set 𝒲 : Finset (Set X) := ((s n).image Subtype.val).filter Set.Nonempty with h𝒲
  have hmemW : ∀ W ∈ 𝒲, W.Nonempty ∧ IsClopen W ∧ (∃ U ∈ 𝒰, W ⊆ U) ∧
      ∃ m, 0 < m ∧ f^[m] ⁻¹' W = W ∧ f^[m] '' closure W ⊆ W := by
    intro W hW
    obtain ⟨hWimg, hWne⟩ := Finset.mem_filter.mp hW
    obtain ⟨V, hVsn, rfl⟩ := Finset.mem_image.mp hWimg
    obtain ⟨m, hm, hσm⟩ := hperiod V hVsn
    have himg : f^[m] '' closure V.1 ⊆ V.1 := by
      have h := hkey (m - 1) V
      rwa [show m - 1 + 1 = m by omega, hσm] at h
    have hclopen : IsClopen V.1 := jc_isClopen_of_image_closure_subset
      (isJContraction_iterate hf hm) (honto.iterate m) (h𝒱open V.1 V.2) himg
    exact ⟨hWne, hclopen, h𝒱ref V.1 V.2, m, hm,
      jc_preimage_eq_of_image_subset (isJContraction_iterate hf hm)
        (honto.iterate m) hclopen.2 ((image_mono subset_closure).trans himg), himg⟩
  refine ⟨𝒲, fun W hW => ⟨(hmemW W hW).1, (hmemW W hW).2.1⟩, ?_,
    fun W hW => (hmemW W hW).2.2.1, fun W hW => (hmemW W hW).2.2.2⟩
  -- 𝒲 覆盖：x = f^[n] x₀，x₀ ∈ V₀，则 x ∈ (σ^[n] V₀).1 ∈ 𝒲。
  apply eq_univ_of_forall
  intro x
  obtain ⟨x₀, hx₀⟩ := honto.iterate n x
  have hx₀V : x₀ ∈ ⋃₀ 𝒱 := h𝒱cover ▸ trivial
  obtain ⟨V₀, hV₀, hx₀V₀⟩ := mem_sUnion.mp hx₀V
  set W : Set X := (σ^[n] ⟨V₀, hV₀⟩).1 with hW
  have hxW : x ∈ W := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa [hW, ← hx₀] using hx₀V₀
    · have h := hkey (n - 1) ⟨V₀, hV₀⟩
      rw [show n - 1 + 1 = n by omega] at h
      exact hx₀ ▸ h ⟨x₀, subset_closure hx₀V₀, rfl⟩
  have hW𝒲 : W ∈ 𝒲 := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨σ^[n] ⟨V₀, hV₀⟩,
      Finset.mem_image.mpr ⟨⟨V₀, hV₀⟩, Finset.mem_univ _, rfl⟩, rfl⟩,
     ⟨x, hxW⟩⟩
  exact mem_sUnion.mpr ⟨W, Finset.mem_coe.mpr hW𝒲, hxW⟩

/-- §3：连通空间上满射 J-压缩的定义域是单点。
覆盖 {{a}ᶜ, {b}ᶜ} 的循环子覆盖成员 clopen 非空，连通性迫使为 univ，矛盾。 -/
theorem jc_subsingleton_of_connected [Nonempty X] [ConnectedSpace X]
    {f : X → X} (hf : IsJContraction f) (honto : Surjective f) :
    Subsingleton X := by
  constructor
  intro a b
  by_contra hab
  obtain ⟨𝒲, h𝒲mem, h𝒲cover, h𝒲ref, -⟩ := jc_cyclic_subcover hf honto
    (𝒰 := {{a}ᶜ, {b}ᶜ}) (by
      rintro W (rfl | rfl) <;> exact isClosed_singleton.isOpen_compl) (by
      apply eq_univ_of_forall
      intro x
      by_cases hx : x = a
      · exact mem_sUnion.mpr ⟨{b}ᶜ, by simp, by simp [hx, hab]⟩
      · exact mem_sUnion.mpr ⟨{a}ᶜ, by simp, by simp [hx]⟩)
  have haW : a ∈ ⋃₀ (𝒲 : Set (Set X)) := h𝒲cover ▸ trivial
  obtain ⟨W, hW, haW'⟩ := mem_sUnion.mp haW
  have hW𝒲 : W ∈ 𝒲 := Finset.mem_coe.mp hW
  have hWuniv : W = univ := (h𝒲mem W hW𝒲).2.eq_univ ⟨a, haW'⟩
  obtain ⟨U, hU, hWU⟩ := h𝒲ref W hW𝒲
  rcases (by simpa using hU : U = {a}ᶜ ∨ U = {b}ᶜ) with rfl | rfl
  · exact hWU haW' rfl
  · exact hWU (hWuniv ▸ trivial) rfl

end JContraction
