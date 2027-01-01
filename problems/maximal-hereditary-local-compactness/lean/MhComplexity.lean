/-
原文 §4–§5 形式化（下半），对应
`problems/maximal-hereditary-local-compactness/paper/MaximalHereditaryLocalCompactness.md`。
本文件（MhComplexity）：Her 码空间与 LCMax 定义、解析集定义、
branch 空间局部紧判据 (5)（由已有 Lemma 3 `isCompact_cylinder_iff` 推出）、
坏前缀 B(T) 与 (7) 的 branch 侧等价、T_W 的自带等价定义（原文 §2 有限检验，
不依赖上半 §§1–3 的 Theorem 2 交付）、p ∈ T_W 在 W 中开、
关系 {(W,c) : c 为 B(T_W) 的 branch} 为 Borel 集，
以及上界：补集解析——其中 (7) 左侧与 G^max 的等价原以接口假设
`mh_h7` 形式给出，现已在 MhMain.lean 由 Theorem 2 同胚 + 判据 (5) +
两套 T_W 节点定义等价证出、接口消去（无接口版结论
`mh_compl_LCMax_analytic'` 在该文件）。全篇外部引用仅两处具名明示：
良基树集 Π¹₁-完全（Kechris《Classical Descriptive Set Theory》§27），
在 MhReduction 中以「Π¹₁-完全 := 解析补集 + 从良基树集连续归约」的
定义明示，不假装证明；§5 零维 Polish 表示 `mh_ext_zeroDimPolish`。
经典逻辑用于选择/排中（注明于各处），无 noncomputable 构造实例
（除固定双射 List ℕ ≃ ℕ 的 Denumerable.eqv，见 MhReduction）。
-/
import HereditaryFamilyTree
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Regular

namespace MaximalHereditary

open Filter Topology

/-! ## 码空间、极大成员空间、branch 空间 -/

/-- 一般可数集 Ω 上的闭遗传族（与已有 `G` 同式，Ω = ℕ 时即 `G`）。 -/
def mh_G {Ω : Type*} (W : Set (Finset Ω)) : Set (Ω → Bool) :=
  {x | ∀ F : Finset Ω, (∀ n ∈ F, x n = true) → F ∈ W}

/-- 极大成员空间 G^max（子空间拓扑）。 -/
abbrev mh_Max (Ω : Type*) (W : Set (Finset Ω)) : Type _ :=
  {x : Ω → Bool // x ∈ mh_G W ∧ Maximal (· ∈ mh_G W) x}



/-- 码 W : Finset ℕ → Bool 对应的有限集族。 -/
def mh_codeSet (W : Finset ℕ → Bool) : Set (Finset ℕ) := {F | W F = true}

/-- Her 码空间：遗传的码，2^[ω]^<ω 的闭子空间（此处取子类型）。 -/
abbrev mh_HerCode : Type _ :=
  {W : Finset ℕ → Bool // IsHereditary (mh_codeSet W)}




/-- LCMax：G^max 局部紧的码。 -/
def mh_LCMax : Set mh_HerCode :=
  {W | LocallyCompactSpace (mh_Max ℕ (mh_codeSet W.1))}

/-- 解析集：Borel 集在第一坐标下的投影（Borel σ-代数即 MeasurableSet，
各空间均有 BorelSpace 实例）。 -/
def mh_IsAnalytic {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (A : Set X) : Prop :=
  ∃ B : Set (X × (ℕ → ℕ)), MeasurableSet B ∧ A = Prod.fst '' B

/-- pruned 树的 branch 空间 [T]。 -/
abbrev mh_Branch (T : PrunedTree) : Type _ :=
  {x : ℕ → ℕ // ∀ k, branchPrefix x k ∈ T.nodes}



/-! ## 柱体开性与基 -/

/-- 前缀柱体 {x | x↾k = p} 开（有限个坐标条件）。 -/
theorem mh_isOpen_prefixEq (k : ℕ) (p : List ℕ) :
    IsOpen {x : ℕ → ℕ | branchPrefix x k = p} := by
  by_cases hlen : p.length = k
  · have heq : {x : ℕ → ℕ | branchPrefix x k = p}
        = ⋂ i ∈ Finset.range k, {x : ℕ → ℕ | x i = p.getD i 0} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range]
      constructor
      · intro h i hi
        rw [← branchPrefix_getD x hi, h]
      · intro h
        apply List.ext_getElem
        · rw [prefix_length, hlen]
        · intro i hi1 hi2
          have hi : i < k := by rwa [prefix_length] at hi1
          rw [prefix_getElem x hi, h i hi]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < p.length)]
    rw [heq]
    refine isOpen_biInter_finset (fun i _ => ?_)
    show IsOpen ((fun x : ℕ → ℕ => x i) ⁻¹' {p.getD i 0})
    exact IsOpen.preimage (continuous_apply i) (isOpen_discrete _)
  · have : {x : ℕ → ℕ | branchPrefix x k = p} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hlen (by rw [← h, prefix_length])
    rw [this]
    exact isOpen_empty

/-- branch 空间中每个邻域含一个前缀柱体（柱体成基）。 -/
theorem mh_exists_cylinder_subset {T : PrunedTree} {x : mh_Branch T}
    {U : Set (mh_Branch T)} (hU : U ∈ 𝓝 x) :
    ∃ k, {y : mh_Branch T | branchPrefix y.1 k = branchPrefix x.1 k} ⊆ U := by
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  obtain ⟨V', hV'open, rfl⟩ := isOpen_induced_iff.mp hVopen
  have hx' : x.1 ∈ V' := hxV
  have hnhds : V' ∈ 𝓝 x.1 := hV'open.mem_nhds hx'
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hsub⟩ := hnhds
  refine ⟨I.sup id + 1, fun y hy => hVU ?_⟩
  show y.1 ∈ V'
  refine hsub (fun i hi => ?_)
  have hiI : i ∈ I := hi
  have hilt : i < I.sup id + 1 :=
    Nat.lt_succ_of_le (by simpa using Finset.le_sup (f := id) hiI)
  have hcoord : y.1 i = x.1 i := by
    rw [← branchPrefix_getD y.1 hilt, ← branchPrefix_getD x.1 hilt, hy]
  rw [hcoord]
  exact mem_of_mem_nhds (ht i)

/-! ## 判据 (5)：branch 空间局部紧 ⟺ 每 branch 有有限后继柱体 -/

/-- 柱体在 branch 空间中的像即已有 `cylinder`。 -/
theorem mh_val_image_cylinder (T : PrunedTree) (p : List ℕ) :
    Subtype.val '' {y : mh_Branch T | branchPrefix y.1 p.length = p}
      = cylinder T p := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · intro hx
    exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩

/-- **判据 (5)**：[T] 局部紧 ⟺ 每条 branch 有一柱体，其上每个结点
只有有限个后继。由 Lemma 3 与柱体成基推出。 -/
theorem mh_branch_locallyCompact_iff (T : PrunedTree) :
    LocallyCompactSpace (mh_Branch T) ↔
      ∀ x : mh_Branch T, ∃ k, ∀ q ∈ T.nodes,
        branchPrefix x.1 k <+: q → (successors T q).Finite := by
  constructor
  · intro h x
    -- 弱局部紧给出紧邻域，内含一柱体；柱体闭，故紧。
    obtain ⟨K, hKcomp, hKnhds⟩ :=
      WeaklyLocallyCompactSpace.exists_compact_mem_nhds x
    obtain ⟨k, hk⟩ := mh_exists_cylinder_subset hKnhds
    set p := branchPrefix x.1 k with hp
    have hpk : p.length = k := prefix_length x.1 k
    have hcylclosed : IsClosed {y : mh_Branch T | branchPrefix y.1 k = p} := by
      have h1 : IsClosed {z : ℕ → ℕ | branchPrefix z k = p} := by
        have hopen := mh_isOpen_prefixEq k p
        -- 柱体亦闭：补集是其余前缀柱体之并
        have hcompl : {z : ℕ → ℕ | branchPrefix z k = p}ᶜ
            = ⋃ q : List ℕ, ⋃ _ : q ≠ p, {z : ℕ → ℕ | branchPrefix z k = q} := by
          ext z
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, ne_eq]
          constructor
          · intro h
            exact ⟨branchPrefix z k, h, rfl⟩
          · rintro ⟨q, hq, hz⟩ hzp
            exact hq (hz ▸ hzp)
        rw [← isOpen_compl_iff, hcompl]
        exact isOpen_iUnion fun q => isOpen_iUnion fun _ => mh_isOpen_prefixEq k q
      exact IsClosed.preimage continuous_subtype_val h1
    have hcylcomp : IsCompact {y : mh_Branch T | branchPrefix y.1 k = p} :=
      hKcomp.of_isClosed_subset hcylclosed hk
    have hcomp : IsCompact (cylinder T p) := by
      have h2 := hcylcomp.image continuous_subtype_val
      simpa only [← hpk, mh_val_image_cylinder] using h2
    exact ⟨k, (isCompact_cylinder_iff T (x.2 k)).mp hcomp⟩
  · intro h
    -- 每点有紧柱体邻域 ⇒ 弱局部紧；正则空间中弱局部紧 ⇒ 局部紧
    -- （Mathlib 实例，branch 空间为 pi 离散空间的子空间，故正则）。
    haveI : WeaklyLocallyCompactSpace (mh_Branch T) := by
      refine ⟨fun x => ?_⟩
      obtain ⟨k, hk⟩ := h x
      set p := branchPrefix x.1 k with hp
      have hpk : p.length = k := prefix_length x.1 k
      have hcomp : IsCompact (cylinder T p) :=
        (isCompact_cylinder_iff T (x.2 k)).mpr hk
      refine ⟨{y : mh_Branch T | branchPrefix y.1 k = p}, ?_, ?_⟩
      · have heq : {y : mh_Branch T | branchPrefix y.1 k = p}
            = Subtype.val ⁻¹' cylinder T p := by
          ext y
          simp only [Set.mem_setOf_eq, Set.mem_preimage, cylinder]
          constructor
          · intro hy
            exact ⟨y.2, by rw [hpk]; exact hy⟩
          · intro hy
            rw [← hpk]
            exact hy.2
        rw [heq]
        refine Topology.IsInducing.isCompact_preimage'
          (Topology.IsInducing.subtypeVal (t := {x : ℕ → ℕ | ∀ k, branchPrefix x k ∈ T.nodes})) hcomp ?_
        rintro z ⟨hz, -⟩
        exact ⟨⟨z, hz⟩, rfl⟩
      · exact (IsOpen.preimage continuous_subtype_val
          (mh_isOpen_prefixEq k p)).mem_nhds rfl
    infer_instance

/-! ## 坏前缀 B(T) 与 (7) 的 branch 侧 -/

/-- 坏前缀集 B(T)：其上有无限后继结点的结点（原文 §4）。 -/
def mh_Bad (T : PrunedTree) : Set (List ℕ) :=
  {p | p ∈ T.nodes ∧ ∃ q ∈ T.nodes, p <+: q ∧ ¬ (successors T q).Finite}

/-- (7) 的 branch 侧：[T] 不局部紧 ⟺ B(T) 有 branch。
由判据 (5) 直接推出。 -/
theorem mh_not_locallyCompact_iff_bad_branch (T : PrunedTree) :
    ¬ LocallyCompactSpace (mh_Branch T) ↔
      ∃ c : ℕ → ℕ, ∀ k, branchPrefix c k ∈ mh_Bad T := by
  rw [mh_branch_locallyCompact_iff]
  constructor
  · intro h
    -- 反证：若无坏 branch，则每 branch 有一前缀不在 B(T)，
    -- 即其上后继皆有限，与判据 (5) 的否定矛盾。
    by_contra hcon
    push Not at hcon
    apply h
    intro x
    obtain ⟨k, hk⟩ := hcon x.1
    refine ⟨k, fun q hq hpq => ?_⟩
    by_contra hfin
    exact hk ⟨x.2 k, q, hq, hpq, hfin⟩
  · rintro ⟨c, hc⟩ h
    obtain ⟨k, hk⟩ := h ⟨c, fun k => (hc k).1⟩
    obtain ⟨-, q, hq, hpq, hfin⟩ := hc k
    exact hfin (hk q hq hpq)

/-! ## §4 上界：T_W、坏 branch 关系 Borel、补集解析 -/

/-- 原文 §2 的 d(p) = max({k} ∪ {p(n)-1})。 -/
def mh_d (p : List ℕ) : ℕ :=
  p.foldr (fun a acc => max (a - 1) acc) p.length

/-- 原文 §2 的 T_W 有限检验（自带等价定义；与上半 `mh_inTree` 的
等价在 MhMain.lean `mh_node_iff_inTree`）。 -/
def mh_node (W : Finset ℕ → Bool) (p : List ℕ) : Prop :=
  ∃ F H : Finset ℕ,
    F ⊆ Finset.range (mh_d p) ∧ H.filter (· < mh_d p) = F ∧ W H = true ∧
    (∀ e < mh_d p, e ∉ F → W (insert e H) = false) ∧
    (∀ n (hn : n < p.length), (p[n]'hn = 0 ↔ n ∈ F)) ∧
    (∀ n (hn : n < p.length), p[n]'hn > 0 →
      W (insert n (F.filter (· < p[n]'hn - 1))) = false ∧
      (p[n]'hn > 1 → W (insert n (F.filter (· < p[n]'hn - 2))) = true))

/-- 固定 p 时 p ∈ T_W 在 W 中开：可数并（F、H）套有限坐标 clopen 条件。 -/
theorem mh_isOpen_node (p : List ℕ) :
    IsOpen {W : mh_HerCode | mh_node W.1 p} := by
  have heq : {W : mh_HerCode | mh_node W.1 p}
      = ⋃ F : Finset ℕ, ⋃ H : Finset ℕ,
        {W : mh_HerCode |
          (F ⊆ Finset.range (mh_d p) ∧ H.filter (· < mh_d p) = F ∧
           (∀ n (hn : n < p.length), (p[n]'hn = 0 ↔ n ∈ F))) ∧
          W.1 H = true ∧
          (∀ e < mh_d p, e ∉ F → W.1 (insert e H) = false) ∧
          (∀ n (hn : n < p.length), p[n]'hn > 0 →
            W.1 (insert n (F.filter (· < p[n]'hn - 1))) = false ∧
            (p[n]'hn > 1 → W.1 (insert n (F.filter (· < p[n]'hn - 2))) = true))} := by
    ext W
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, mh_node]
    constructor
    · rintro ⟨F, H, h1, h2, h3, h4, h5, h6⟩
      exact ⟨F, H, ⟨h1, h2, h5⟩, h3, h4, h6⟩
    · rintro ⟨F, H, ⟨h1, h2, h5⟩, h3, h4, h6⟩
      exact ⟨F, H, h1, h2, h3, h4, h5, h6⟩
  rw [heq]
  refine isOpen_iUnion fun F => isOpen_iUnion fun H => ?_
  by_cases hP : F ⊆ Finset.range (mh_d p) ∧ H.filter (· < mh_d p) = F ∧
      (∀ n (hn : n < p.length), (p[n]'hn = 0 ↔ n ∈ F))
  · have heq2 : {W : mh_HerCode |
          (F ⊆ Finset.range (mh_d p) ∧ H.filter (· < mh_d p) = F ∧
           (∀ n (hn : n < p.length), (p[n]'hn = 0 ↔ n ∈ F))) ∧
          W.1 H = true ∧
          (∀ e < mh_d p, e ∉ F → W.1 (insert e H) = false) ∧
          (∀ n (hn : n < p.length), p[n]'hn > 0 →
            W.1 (insert n (F.filter (· < p[n]'hn - 1))) = false ∧
            (p[n]'hn > 1 → W.1 (insert n (F.filter (· < p[n]'hn - 2))) = true))}
        = {W : mh_HerCode | W.1 H = true}
          ∩ (⋂ e ∈ (Finset.range (mh_d p)).filter (· ∉ F),
              {W : mh_HerCode | W.1 (insert e H) = false})
          ∩ (⋂ n ∈ Finset.range p.length,
              {W : mh_HerCode | ∀ hn : n < p.length, p[n]'hn > 0 →
                W.1 (insert n (F.filter (· < p[n]'hn - 1))) = false ∧
                (p[n]'hn > 1 → W.1 (insert n (F.filter (· < p[n]'hn - 2))) = true)}) := by
      ext W
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨-, h3, h4, h6⟩
        exact ⟨⟨h3, fun e he => h4 e he.1 he.2⟩, fun n _ => h6 n⟩
      · rintro ⟨⟨h3, h4⟩, h6⟩
        exact ⟨hP, h3, fun e he heF => h4 e ⟨he, heF⟩,
          fun n hn => h6 n hn hn⟩
    rw [heq2]
    refine IsOpen.inter (IsOpen.inter ?_ ?_) ?_
    · show IsOpen ((fun W : mh_HerCode => W.1 H) ⁻¹' {true})
      exact IsOpen.preimage ((continuous_apply H).comp continuous_subtype_val)
        (isOpen_discrete _)
    · refine isOpen_biInter_finset fun e _ => ?_
      show IsOpen ((fun W : mh_HerCode => W.1 (insert e H)) ⁻¹' {false})
      exact IsOpen.preimage ((continuous_apply _).comp continuous_subtype_val)
        (isOpen_discrete _)
    · refine isOpen_biInter_finset fun n hn => ?_
      rw [Finset.mem_range] at hn
      by_cases hpos : p[n]'hn > 0
      · have heq3 : {W : mh_HerCode | ∀ hn' : n < p.length, p[n]'hn' > 0 →
              W.1 (insert n (F.filter (· < p[n]'hn' - 1))) = false ∧
              (p[n]'hn' > 1 → W.1 (insert n (F.filter (· < p[n]'hn' - 2))) = true)}
            = {W : mh_HerCode |
                W.1 (insert n (F.filter (· < p[n]'hn - 1))) = false}
              ∩ {W : mh_HerCode | p[n]'hn > 1 →
                W.1 (insert n (F.filter (· < p[n]'hn - 2))) = true} := by
          ext W
          simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
          constructor
          · intro h
            exact (h hn hpos)
          · rintro ⟨h1, h2⟩ hn' _
            exact ⟨h1, h2⟩
        rw [heq3]
        refine IsOpen.inter ?_ ?_
        · show IsOpen ((fun W : mh_HerCode =>
              W.1 (insert n (F.filter (· < p[n]'hn - 1)))) ⁻¹' {false})
          exact IsOpen.preimage ((continuous_apply _).comp continuous_subtype_val)
            (isOpen_discrete _)
        · by_cases h1 : p[n]'hn > 1
          · have : {W : mh_HerCode | p[n]'hn > 1 →
                W.1 (insert n (F.filter (· < p[n]'hn - 2))) = true}
              = {W : mh_HerCode |
                W.1 (insert n (F.filter (· < p[n]'hn - 2))) = true} := by
              ext W
              simp [h1]
            rw [this]
            show IsOpen ((fun W : mh_HerCode =>
                W.1 (insert n (F.filter (· < p[n]'hn - 2)))) ⁻¹' {true})
            exact IsOpen.preimage ((continuous_apply _).comp continuous_subtype_val)
              (isOpen_discrete _)
          · have : {W : mh_HerCode | p[n]'hn > 1 →
                W.1 (insert n (F.filter (· < p[n]'hn - 2))) = true}
              = Set.univ := by
              ext W
              simp [h1]
            rw [this]
            exact isOpen_univ
      · have : {W : mh_HerCode | ∀ hn' : n < p.length, p[n]'hn' > 0 →
            W.1 (insert n (F.filter (· < p[n]'hn' - 1))) = false ∧
            (p[n]'hn' > 1 → W.1 (insert n (F.filter (· < p[n]'hn' - 2))) = true)}
          = Set.univ := by
          ext W
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          intro hn' hpos'
          omega
        rw [this]
        exact isOpen_univ
  · have : {W : mh_HerCode |
          (F ⊆ Finset.range (mh_d p) ∧ H.filter (· < mh_d p) = F ∧
           (∀ n (hn : n < p.length), (p[n]'hn = 0 ↔ n ∈ F))) ∧
          W.1 H = true ∧
          (∀ e < mh_d p, e ∉ F → W.1 (insert e H) = false) ∧
          (∀ n (hn : n < p.length), p[n]'hn > 0 →
            W.1 (insert n (F.filter (· < p[n]'hn - 1))) = false ∧
            (p[n]'hn > 1 → W.1 (insert n (F.filter (· < p[n]'hn - 2))) = true))}
        = ∅ := by
      ext W
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩
      exact hP h
    rw [this]
    exact isOpen_empty

/-- 坏 branch：每前缀在 B(T_W) 中（无限后继以 ∀b∃j≥b 写）。 -/
def mh_badBranch (W : Finset ℕ → Bool) (c : ℕ → ℕ) : Prop :=
  ∀ k, mh_node W (branchPrefix c k) ∧
    ∃ q, branchPrefix c k <+: q ∧ mh_node W q ∧
      ∀ b, ∃ j ≥ b, mh_node W (q ++ [j])

/-- {c | c↾k <+: q} 开。 -/
theorem mh_isOpen_prefix_prefix (k : ℕ) (q : List ℕ) :
    IsOpen {c : ℕ → ℕ | branchPrefix c k <+: q} := by
  by_cases hk : k ≤ q.length
  · have heq : {c : ℕ → ℕ | branchPrefix c k <+: q}
        = {c : ℕ → ℕ | branchPrefix c k = q.take k} := by
      ext c
      simp only [Set.mem_setOf_eq]
      constructor
      · intro h
        exact prefix_eq_of_length h (List.take_prefix k q)
          (by rw [prefix_length, List.length_take, Nat.min_eq_left hk])
      · intro h
        rw [h]
        exact List.take_prefix k q
    rw [heq]
    exact mh_isOpen_prefixEq k (q.take k)
  · have : {c : ℕ → ℕ | branchPrefix c k <+: q} = ∅ := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have := h.length_le
      rw [prefix_length] at this
      omega
    rw [this]
    exact isOpen_empty

/-- 关系 {(W,c) : c 为 B(T_W) 的 branch} 是 Borel 集：
可数交并套开条件（p ∈ T_W 开、前缀柱体开）。 -/
theorem mh_measurable_badBranch :
    MeasurableSet {p : mh_HerCode × (ℕ → ℕ) | mh_badBranch p.1.1 p.2} := by
  have hnode : ∀ r : List ℕ,
      MeasurableSet {p : mh_HerCode × (ℕ → ℕ) | mh_node p.1.1 r} := by
    intro r
    have : {p : mh_HerCode × (ℕ → ℕ) | mh_node p.1.1 r}
        = Prod.fst ⁻¹' {W : mh_HerCode | mh_node W.1 r} := rfl
    rw [this]
    exact measurable_fst (mh_isOpen_node r).measurableSet
  have heq : {p : mh_HerCode × (ℕ → ℕ) | mh_badBranch p.1.1 p.2}
      = ⋂ k : ℕ,
        (⋃ r : List ℕ, {p : mh_HerCode × (ℕ → ℕ) |
            mh_node p.1.1 r ∧ branchPrefix p.2 k = r})
        ∩ (⋃ q : List ℕ,
            {p : mh_HerCode × (ℕ → ℕ) |
              branchPrefix p.2 k <+: q ∧ mh_node p.1.1 q}
            ∩ ⋂ b : ℕ, ⋃ j : ℕ, ⋃ _ : j ≥ b,
              {p : mh_HerCode × (ℕ → ℕ) | mh_node p.1.1 (q ++ [j])}) := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_inter_iff,
      Set.mem_iUnion, mh_badBranch]
    constructor
    · intro h k
      obtain ⟨hnodek, q, hq, hnodeq, hsucc⟩ := h k
      refine ⟨⟨branchPrefix p.2 k, hnodek, rfl⟩, q, ⟨⟨hq, hnodeq⟩, fun b => ?_⟩⟩
      obtain ⟨j, hj, hnodej⟩ := hsucc b
      exact ⟨j, hj, hnodej⟩
    · intro h k
      obtain ⟨⟨r, hnoder, hr⟩, q, ⟨hq, hnodeq⟩, hsucc⟩ := h k
      refine ⟨hr ▸ hnoder, q, hq, hnodeq, fun b => ?_⟩
      obtain ⟨j, hj, hnodej⟩ := hsucc b
      exact ⟨j, hj, hnodej⟩
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iUnion fun r => ?_
    have h2 : MeasurableSet {p : mh_HerCode × (ℕ → ℕ) |
        branchPrefix p.2 k = r} := by
      have : {p : mh_HerCode × (ℕ → ℕ) | branchPrefix p.2 k = r}
          = Prod.snd ⁻¹' {c : ℕ → ℕ | branchPrefix c k = r} := rfl
      rw [this]
      exact measurable_snd (mh_isOpen_prefixEq k r).measurableSet
    exact (hnode r).inter h2
  · refine MeasurableSet.iUnion fun q => MeasurableSet.inter ?_ ?_
    · have h2 : MeasurableSet {p : mh_HerCode × (ℕ → ℕ) |
          branchPrefix p.2 k <+: q} := by
        have : {p : mh_HerCode × (ℕ → ℕ) | branchPrefix p.2 k <+: q}
            = Prod.snd ⁻¹' {c : ℕ → ℕ | branchPrefix c k <+: q} := rfl
        rw [this]
        exact measurable_snd (mh_isOpen_prefix_prefix k q).measurableSet
      exact h2.inter (hnode q)
    · exact MeasurableSet.iInter fun b => MeasurableSet.iUnion fun j =>
        MeasurableSet.iUnion fun _ => hnode (q ++ [j])

/-- **上界**：LCMax 补集解析。参数 `mh_h7` 即原文 (7)：
W ∉ LCMax ⟺ B(T_W) 有 branch，已在 MhMain.lean 证出并代入，
无接口版为 `mh_compl_LCMax_analytic'`。 -/
theorem mh_compl_LCMax_analytic
    (mh_h7 : ∀ W : mh_HerCode, W ∉ mh_LCMax ↔ ∃ c, mh_badBranch W.1 c) :
    mh_IsAnalytic mh_LCMaxᶜ := by
  refine ⟨{p : mh_HerCode × (ℕ → ℕ) | mh_badBranch p.1.1 p.2},
    mh_measurable_badBranch, ?_⟩
  ext W
  simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := (mh_h7 W).mp h
    exact ⟨(W, c), hc, rfl⟩
  · rintro ⟨⟨W', c⟩, hc, rfl⟩
    exact (mh_h7 W').mpr ⟨c, hc⟩

end MaximalHereditary
