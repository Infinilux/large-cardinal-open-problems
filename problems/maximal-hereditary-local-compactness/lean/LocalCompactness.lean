/-
覆盖范围：原文 §3 局部紧判据 (5)、Theorem 4（式 (6) 一致有界见证判据）
及 (6) 的有限集版本等价。依赖 MaximalTree.lean 的 Lemma 1、代码、
有限测试树与 Theorem 2 同胚。
-/
import MaximalTree
import Mathlib.Topology.Compactness.LocallyCompact

open scoped Topology

namespace MaximalHereditary

/-! ## 乘积子空间的有限坐标邻域 -/

/-- pi 拓扑中邻域含有限坐标柱集：s ∈ 𝓝 x 则某 k 使前 k 坐标与 x
一致者皆在 s 中。 -/
theorem mh_exists_agree_subset {α : Type*} [TopologicalSpace α]
    {x : ℕ → α} {s : Set (ℕ → α)} (hs : s ∈ 𝓝 x) :
    ∃ k, {y | ∀ i < k, y i = x i} ⊆ s := by
  rw [nhds_pi] at hs
  obtain ⟨I, t, ht, hsub⟩ := Filter.mem_pi'.mp hs
  refine ⟨I.sup id + 1, fun y hy => hsub (fun i hi => ?_)⟩
  have hiI : i ∈ I := hi
  have hik : i < I.sup id + 1 :=
    Nat.lt_succ_of_le (by simpa using Finset.le_sup (f := id) hiI)
  rw [hy i hik]
  exact mem_of_mem_nhds (ht i)

/-- 子空间版：s ∈ 𝓝 x 则某有限坐标柱集含于 s。 -/
theorem mh_exists_agree_subset_subtype {α : Type*} [TopologicalSpace α]
    {p : Set (ℕ → α)} {x : p} {s : Set p} (hs : s ∈ 𝓝 x) :
    ∃ k, {y : p | ∀ i < k, y.1 i = x.1 i} ⊆ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp hs
  obtain ⟨k, hk⟩ := mh_exists_agree_subset ht
  exact ⟨k, fun y hy => hsub (hk hy)⟩

/-- 有限坐标柱集在离散坐标子空间中是开集。 -/
theorem mh_isOpen_agree_subtype {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {p : Set (ℕ → α)} (x : p) (k : ℕ) :
    IsOpen {y : p | ∀ i < k, y.1 i = x.1 i} := by
  have heq : {y : p | ∀ i < k, y.1 i = x.1 i}
      = ⋂ i ∈ Finset.range k, {y : p | y.1 i = x.1 i} := by
    ext y
    simp [Finset.mem_range]
  rw [heq]
  refine isOpen_biInter_finset (fun i _ => ?_)
  have hcont : Continuous (fun y : p => y.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  show IsOpen ((fun y : p => y.1 i) ⁻¹' {x.1 i})
  exact (isOpen_discrete _).preimage hcont

/-- 柱集在分支子空间中的像恰为树柱集 cylinder。 -/
theorem mh_image_agree_branch {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {c : ℕ → ℕ} (hc : c ∈ mh_branch W hW) (k : ℕ) :
    Subtype.val '' {y : mh_branch W hW | ∀ i < k, y.1 i = c i}
      = cylinder (mh_tree W hW) (branchPrefix c k) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    rw [prefix_length]
    apply List.ext_getElem
    · rw [prefix_length, prefix_length]
    · intro i hi1 hi2
      rw [prefix_length] at hi1
      rw [prefix_getElem _ hi1, prefix_getElem _ hi1, hy i hi1]
  · intro hz
    have hzbranch : z ∈ mh_branch W hW := hz.1
    refine ⟨⟨z, hzbranch⟩, fun i hi => ?_, rfl⟩
    have h := congrArg (fun l : List ℕ => l.getD i 0) hz.2
    rw [prefix_length] at h
    rw [branchPrefix_getD z hi, branchPrefix_getD c hi] at h
    exact h

/-! ## 局部紧判据 (5) -/

/-- **判据 (5)**：G^max 局部紧，当且仅当每条分支 c 有某有限前缀，
其上每个节点只有有限个后继。经 Theorem 2 同胚与 Lemma 3。 -/
theorem mh_locallyCompact_iff_tree {W : Set (Finset ℕ)} (hW : IsHereditary W) :
    LocallyCompactSpace (mh_max W) ↔
    ∀ c ∈ mh_branch W hW, ∃ k, ∀ q ∈ (mh_tree W hW).nodes,
      branchPrefix c k <+: q → (successors (mh_tree W hW) q).Finite := by
  have htransfer : LocallyCompactSpace (mh_max W) ↔
      LocallyCompactSpace (mh_branch W hW) := by
    constructor
    · intro h
      haveI := h
      exact (mh_homeomorph W hW).symm.isOpenEmbedding.locallyCompactSpace
    · intro h
      haveI := h
      exact (mh_homeomorph W hW).isOpenEmbedding.locallyCompactSpace
  rw [htransfer]
  constructor
  · intro h c hc
    -- 紧邻域内含某柱集；柱集闭，故紧；Lemma 3 给有限后继。
    obtain ⟨s, hs_mem, -, hs_compact⟩ :=
      local_compact_nhds (x := (⟨c, hc⟩ : mh_branch W hW)) Filter.univ_mem
    obtain ⟨k, hk⟩ := mh_exists_agree_subset_subtype hs_mem
    refine ⟨k, ?_⟩
    have hclosed : IsClosed {y : mh_branch W hW | ∀ i < k, y.1 i = c i} := by
      have heq : {y : mh_branch W hW | ∀ i < k, y.1 i = c i}
          = Subtype.val ⁻¹' cylinder (mh_tree W hW) (branchPrefix c k) := by
        ext y
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, cylinder]
        constructor
        · intro hy
          refine ⟨y.2, ?_⟩
          rw [prefix_length]
          apply List.ext_getElem
          · rw [prefix_length, prefix_length]
          · intro i hi1 _
            rw [prefix_length] at hi1
            rw [prefix_getElem _ hi1, prefix_getElem _ hi1, hy i hi1]
        · rintro ⟨-, hpre⟩ i hi
          have h := congrArg (fun l : List ℕ => l.getD i 0) hpre
          rw [prefix_length, branchPrefix_getD _ hi, branchPrefix_getD _ hi] at h
          exact h
      rw [heq]
      exact (isClosed_cylinder _ _).preimage continuous_subtype_val
    have hcyl_compact : IsCompact (cylinder (mh_tree W hW) (branchPrefix c k)) := by
      rw [← mh_image_agree_branch hW hc k]
      exact (hs_compact.of_isClosed_subset hclosed hk).image continuous_subtype_val
    exact (isCompact_cylinder_iff _ (hc k)).mp hcyl_compact
  · intro h
    refine ⟨fun x s hs => ?_⟩
    obtain ⟨k, hk⟩ := h x.1 x.2
    obtain ⟨k₀, hk₀⟩ := mh_exists_agree_subset_subtype hs
    set K := max k k₀ with hK
    refine ⟨{y : mh_branch W hW | ∀ i < K, y.1 i = x.1 i},
      (mh_isOpen_agree_subtype x K).mem_nhds (fun i _ => rfl),
      fun y hy => hk₀ (fun i hi => hy i (lt_of_lt_of_le hi (le_max_right _ _))), ?_⟩
    -- 柱集紧：像为树柱集，K ≥ k 使 Lemma 3 条件成立。
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,
      mh_image_agree_branch hW x.2 K]
    refine (isCompact_cylinder_iff _ (x.2 K)).mpr (fun q hq hpq => ?_)
    exact hk q hq ((prefix_prefix x.1 (le_max_left k k₀)).trans hpq)

/-- 有限坐标柱集在离散坐标子空间中也是闭集（clopen 柱集）。 -/
theorem mh_isClosed_agree_subtype {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {p : Set (ℕ → α)} (x : p) (k : ℕ) :
    IsClosed {y : p | ∀ i < k, y.1 i = x.1 i} := by
  have heq : {y : p | ∀ i < k, y.1 i = x.1 i}
      = ⋂ i ∈ Finset.range k, {y : p | y.1 i = x.1 i} := by
    ext y
    simp [Finset.mem_range]
  rw [heq]
  refine isClosed_biInter (fun i _ => ?_)
  have hcont : Continuous (fun y : p => y.1 i) :=
    (continuous_apply i).comp continuous_subtype_val
  show IsClosed ((fun y : p => y.1 i) ⁻¹' {x.1 i})
  exact (isClosed_discrete _).preimage hcont

/-- 初始段相等当且仅当前 d 坐标一致。 -/
theorem mh_initial_eq_iff_agree {x y : ℕ → Bool} {d : ℕ} :
    initial x d = initial y d ↔ ∀ i < d, x i = y i := by
  constructor
  · intro h i hi
    cases hxi : x i with
    | true =>
      have : i ∈ initial y d := h ▸ mh_mem_initial.mpr ⟨hi, hxi⟩
      rw [(mh_mem_initial.mp this).2]
    | false =>
      cases hyi : y i with
      | false => rfl
      | true =>
        have : i ∈ initial x d := h.symm ▸ mh_mem_initial.mpr ⟨hi, hyi⟩
        rw [(mh_mem_initial.mp this).2] at hxi
        exact absurd hxi (by simp)
  · intro h
    ext i
    simp only [mh_mem_initial]
    exact ⟨fun ⟨hi, hx⟩ => ⟨hi, by rw [← h i hi]; exact hx⟩,
      fun ⟨hi, hy⟩ => ⟨hi, by rw [h i hi]; exact hy⟩⟩

/-! ## Theorem 4：一致有界见证判据 (6) -/

/-- **Theorem 4**：G^max 局部紧，当且仅当每个极大元 A 有有限成员
邻域（由 d 定），其中每个被省略的 n 有一致有界的排除见证（式 (6)）。 -/
theorem mh_theorem4 {W : Set (Finset ℕ)} (hW : IsHereditary W) :
    LocallyCompactSpace (mh_max W) ↔
    ∀ A, Maximal (· ∈ G W) A → ∃ d, ∀ n, ∃ m, ∀ M,
      Maximal (· ∈ G W) M → initial M d = initial A d → M n = false →
      insert n (initial M m) ∉ W := by
  constructor
  · intro h A hA
    haveI := h
    -- 紧邻域内取 clopen 柱集 C_{A,d}，它紧；代码坐标像有限给界。
    obtain ⟨s, hs_mem, -, hs_compact⟩ :=
      local_compact_nhds (x := (⟨A, hA⟩ : mh_max W)) Filter.univ_mem
    obtain ⟨d, hd⟩ := mh_exists_agree_subset_subtype hs_mem
    have hcyl : IsCompact {M : mh_max W | ∀ i < d, M.1 i = A i} :=
      hs_compact.of_isClosed_subset (mh_isClosed_agree_subtype ⟨A, hA⟩ d) hd
    refine ⟨d, fun n => ?_⟩
    have hfin : ((fun M : mh_max W => mh_code W M.1 n) ''
        {M : mh_max W | ∀ i < d, M.1 i = A i}).Finite :=
      isCompact_iff_finite.mp (hcyl.image (mh_continuous_code_coord hW n))
    obtain ⟨B, hB⟩ := hfin.bddAbove
    refine ⟨B, fun M hM hMd hnM => ?_⟩
    have hmem : (⟨M, hM⟩ : mh_max W) ∈ {M : mh_max W | ∀ i < d, M.1 i = A i} :=
      mh_initial_eq_iff_agree.mp hMd
    have hcode : mh_code W M n ≤ B :=
      hB ⟨⟨M, hM⟩, hmem, rfl⟩
    rw [mh_code_of_false hnM] at hcode
    exact mh_obstruction_mono hW (by omega)
      (mh_obs_spec hW hM hnM).1
  · intro h
    refine ⟨fun x s hs => ?_⟩
    obtain ⟨d₀, hd₀⟩ := h x.1 x.2
    choose m hm using hd₀
    obtain ⟨k₀, hk₀⟩ := mh_exists_agree_subset_subtype hs
    set d := max d₀ k₀ with hd
    refine ⟨{M : mh_max W | ∀ i < d, M.1 i = x.1 i},
      (mh_isOpen_agree_subtype x d).mem_nhds (fun i _ => rfl),
      fun M hM => hk₀ (fun i hi => hM i (lt_of_lt_of_le hi (le_max_right _ _))), ?_⟩
    -- 柱集在同胚下的像闭且逐坐标有限，故紧（原文后半）。
    set e := mh_homeomorph W hW with he
    have hclosed_branch : IsClosed (e '' {M : mh_max W | ∀ i < d, M.1 i = x.1 i}) :=
      e.isClosed_image.mpr (mh_isClosed_agree_subtype x d)
    have hclosed_ambient : IsClosed
        (Subtype.val '' (e '' {M : mh_max W | ∀ i < d, M.1 i = x.1 i})) :=
      hclosed_branch.trans (mh_branch_eq_cylinder hW ▸ isClosed_cylinder _ _)
    have hcoord : ∀ n, {v : ℕ | ∃ z ∈ Subtype.val ''
        (e '' {M : mh_max W | ∀ i < d, M.1 i = x.1 i}), z n = v}
        ⊆ ↑(Finset.range (m n + 2)) := by
      intro n v hv
      obtain ⟨z, ⟨y, ⟨M, hM, rfl⟩, rfl⟩, rfl⟩ := hv
      simp only [Finset.coe_range, Set.mem_Iio]
      have hMd₀ : initial M.1 d₀ = initial x.1 d₀ :=
        mh_initial_eq_iff_agree.mpr
          (fun i hi => hM i (lt_of_lt_of_le hi (le_max_left _ _)))
      cases hMn : M.1 n with
      | true =>
        show mh_code W M.1 n < m n + 2
        rw [mh_code_of_true hMn]; omega
      | false =>
        show mh_code W M.1 n < m n + 2
        rw [mh_code_of_false hMn]
        have hobs : mh_obs W M.1 n ≤ m n :=
          Nat.sInf_le (s := {j | insert n (initial M.1 j) ∉ W})
            (hm n M.1 M.2 hMd₀ hMn)
        omega
    have hcompact_ambient : IsCompact
        (Subtype.val '' (e '' {M : mh_max W | ∀ i < d, M.1 i = x.1 i})) := by
      refine (isCompact_univ_pi (s := fun n => ↑(Finset.range (m n + 2)))
        (fun n => (Finset.finite_toSet _).isCompact)).of_isClosed_subset
        hclosed_ambient (fun z hz => ?_)
      simp only [Set.mem_pi, Set.mem_univ, forall_const]
      exact fun n => hcoord n ⟨z, hz, rfl⟩
    have hcompact_branch : IsCompact
        (e '' {M : mh_max W | ∀ i < d, M.1 i = x.1 i}) :=
      Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr hcompact_ambient
    exact e.isEmbedding.isCompact_iff.mpr hcompact_branch

/-- (6) 的有限集版本（原文 Theorem 4 后一段）：固定 A、d、n、m，
D = max(d, n+1, m)，式 (6) 在该组参数的断言等价于只涉及有限集
F、H 的测试。经 Lemma 1。 -/
theorem mh_finite_test_iff {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {A : ℕ → Bool} {d n m : ℕ} :
    (∀ M, Maximal (· ∈ G W) M → initial M d = initial A d → M n = false →
      insert n (initial M m) ∉ W) ↔
    ∀ F : Finset ℕ, F ⊆ Finset.range (max d (max (n + 1) m)) →
      F ∩ Finset.range d = initial A d → n ∉ F →
      (∃ H ∈ W, H ∩ Finset.range (max d (max (n + 1) m)) = F ∧
        ∀ e < max d (max (n + 1) m), e ∉ F → insert e H ∉ W) →
      insert n (F ∩ Finset.range m) ∉ W := by
  set D := max d (max (n + 1) m) with hD
  have hdD : d ≤ D := le_max_left _ _
  have hnD : n < D :=
    lt_of_lt_of_le (Nat.lt_succ_self n)
      (le_trans (le_max_left _ _) (le_max_right _ _))
  have hmD : m ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  constructor
  · intro h F hF hFd hnF hH
    obtain ⟨M, hM, hMF⟩ := (mh_lemma1 hW hF).mpr hH
    have hMd : initial M d = initial A d := by
      rw [mh_initial_inter hdD, hMF]; exact hFd
    have hnM : M n = false := by
      cases h' : M n with
      | false => rfl
      | true => exact absurd (hMF ▸ mh_mem_initial.mpr ⟨hnD, h'⟩) hnF
    have := h M hM hMd hnM
    rwa [mh_initial_inter hmD, hMF] at this
  · intro h M hM hMd hnM
    have hsub : initial M D ⊆ Finset.range D :=
      fun i hi => Finset.mem_range.mpr (mh_mem_initial.mp hi).1
    have hfin := h (initial M D) hsub
      (by rw [← mh_initial_inter hdD]; exact hMd)
      (fun hnF => by
        rw [(mh_mem_initial.mp hnF).2] at hnM
        exact absurd hnM (by simp))
      ((mh_lemma1 hW hsub).mp ⟨M, hM, rfl⟩)
    rwa [← mh_initial_inter hmD] at hfin

end MaximalHereditary
