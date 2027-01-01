/-
原文 §4 归约与 §5 形式化（下半），对应
`problems/maximal-hereditary-local-compactness/paper/MaximalHereditaryLocalCompactness.md`。
覆盖：链族 W_T（Ω = List ℕ 上的等价版本，经固定双射
`Denumerable.eqv : List ℕ ≃ ℕ` 搬运到 ℕ，经典选择注明）、
极大链 ⟺ branch 的同胚、任意树 S ↦ T(S)（式 (8) 偶编码+奇出口，
以 shape/decode 等价编码实现）、两映射连续、S 良基 ⟺ G^max 局部紧、
Π¹₁-完全（定义 := 解析补集 + 从良基树集连续归约；良基树集本身
Π¹₁-完全是原文引 Kechris《Classical Descriptive Set Theory》§27 的
外部定理，此处明示不证）、§5 链构造实现任意非空 pruned 树 branch 空间
（零维 Polish = pruned 树 branch 集是原文引的经典事实，
以具名外部假设 `mh_ext_zeroDimPolish` 明示，不假装证明）。
全篇外部引用仅此两处具名明示。上界接口 `mh_h7` 已在 MhMain.lean
证出消去，无接口版结论 `mh_LCMax_pi11Complete'` 在该文件。
-/
import MhComplexity
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Data.List.GetD

namespace MaximalHereditary

open Filter Topology

/-- 同胚保持局部紧（正则空间中经弱局部紧转移）。 -/
theorem mh_homeo_locallyCompact_iff {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [RegularSpace X] [RegularSpace Y] (h : X ≃ₜ Y) :
    LocallyCompactSpace X ↔ LocallyCompactSpace Y := by
  have transfer : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      [RegularSpace Y], (X ≃ₜ Y) → LocallyCompactSpace X →
      LocallyCompactSpace Y := by
    intro X Y _ _ _ h hX
    haveI := hX
    haveI : WeaklyLocallyCompactSpace Y := by
      refine ⟨fun y => ?_⟩
      obtain ⟨K, hKcomp, hKnhds⟩ :=
        WeaklyLocallyCompactSpace.exists_compact_mem_nhds (h.symm y)
      refine ⟨h '' K, hKcomp.image h.continuous, ?_⟩
      have := h.isOpenMap.image_mem_nhds hKnhds
      rwa [Homeomorph.apply_symm_apply] at this
    infer_instance
  exact ⟨transfer h, transfer h.symm⟩

/-! ## 链族 W_T 与极大链 ⟺ branch -/

/-- Ω = List ℕ 上的链族 W_T：有限链（两两可比的结点集）。 -/
def mh_chainW (T : PrunedTree) : Set (Finset (List ℕ)) :=
  {F | (∀ p ∈ F, p ∈ T.nodes) ∧
    ∀ p ∈ F, ∀ q ∈ F, p <+: q ∨ q <+: p}

/-- 一般 Ω 上的遗传性（Ω = ℕ 时即已有 `IsHereditary`）。 -/
def mh_her {Ω : Type*} (W : Set (Finset Ω)) : Prop :=
  ∀ F ∈ W, ∀ E : Finset Ω, E ⊆ F → E ∈ W

theorem mh_chainW_hereditary (T : PrunedTree) :
    mh_her (mh_chainW T) := by
  rintro F ⟨h1, h2⟩ E hE
  exact ⟨fun p hp => h1 p (hE hp),
    fun p hp q hq => h2 p (hE hp) q (hE hq)⟩

/-- 两前缀可比。 -/
theorem mh_prefix_comparable {p q r : List ℕ} (hp : p <+: r)
    (hq : q <+: r) : p <+: q ∨ q <+: p := by
  by_cases hlen : p.length ≤ q.length
  · left
    have h1 : p = q.take p.length :=
      prefix_eq_of_length hp ((List.take_prefix p.length q).trans hq)
        (by rw [List.length_take, Nat.min_eq_left hlen])
    rw [h1]
    exact List.take_prefix _ _
  · right
    have hlen' : q.length ≤ p.length := by omega
    have h1 : q = p.take q.length :=
      prefix_eq_of_length hq ((List.take_prefix q.length p).trans hp)
        (by rw [List.length_take, Nat.min_eq_left hlen'])
    rw [h1]
    exact List.take_prefix _ _

/-- branch 的前缀链（指示函数）。 -/
def mh_chainOf (x : ℕ → ℕ) : List ℕ → Bool :=
  fun p => decide (branchPrefix x p.length = p)

theorem mh_bool_eq_true_of_le {a b : Bool} (h : a ≤ b) (ha : a = true) :
    b = true := by
  cases b with
  | false => rw [ha] at h; exact absurd h (by decide)
  | true => rfl

theorem mh_chainOf_mem {T : PrunedTree} {x : ℕ → ℕ}
    (hx : ∀ k, branchPrefix x k ∈ T.nodes) :
    mh_chainOf x ∈ mh_G (mh_chainW T) := by
  intro F hF
  have hnode : ∀ p ∈ F, branchPrefix x p.length = p := by
    intro p hp
    have h := hF p hp
    simp only [mh_chainOf, decide_eq_true_eq] at h
    exact h
  refine ⟨fun p hp => hnode p hp ▸ hx p.length, fun p hp q hq => ?_⟩
  -- p、q 都是 x 的前缀，故可比
  by_cases hlen : p.length ≤ q.length
  · left
    have h1 : branchPrefix x p.length <+: branchPrefix x q.length :=
      prefix_prefix x hlen
    rwa [hnode p hp, hnode q hq] at h1
  · right
    have h1 : branchPrefix x q.length <+: branchPrefix x p.length :=
      prefix_prefix x (by omega)
    rwa [hnode p hp, hnode q hq] at h1

theorem mh_chainOf_maximal {T : PrunedTree} {x : ℕ → ℕ}
    (hx : ∀ k, branchPrefix x k ∈ T.nodes) :
    Maximal (· ∈ mh_G (mh_chainW T)) (mh_chainOf x) := by
  refine ⟨mh_chainOf_mem hx, fun {y} hy hle p => ?_⟩
  by_cases hyp : y p = true
  · -- {p, x↾|p|} 是有限链，两者同长可比故相等
    have hpre : y (branchPrefix x p.length) = true := by
      apply mh_bool_eq_true_of_le (hle (branchPrefix x p.length))
      show decide (branchPrefix x (branchPrefix x p.length).length
        = branchPrefix x p.length) = true
      rw [prefix_length]
      simp
    have hF := hy {p, branchPrefix x p.length} (by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hyp
      · exact hpre)
    have hcomp := hF.2 p (by simp) (branchPrefix x p.length) (by simp)
    have heq : p = branchPrefix x p.length := by
      rcases hcomp with h | h
      · exact prefix_eq_of_length h (⟨[], by simp⟩) (by rw [prefix_length])
      · exact (prefix_eq_of_length h (⟨[], by simp⟩)
          (by rw [prefix_length])).symm
    have hchain : mh_chainOf x p = true := by
      simp only [mh_chainOf, decide_eq_true_eq, ← heq]
    rw [hyp, hchain]
  · cases h : y p with
    | false => simp
    | true => exact absurd h hyp

/-- 极大链的支撑含于 T 且两两可比。 -/
theorem mh_maxChain_node {T : PrunedTree} {y : List ℕ → Bool}
    (hy : y ∈ mh_G (mh_chainW T)) {p : List ℕ} (hp : y p = true) :
    p ∈ T.nodes :=
  (hy {p} (by intro r hr; simp at hr; rwa [hr])).1 p (by simp)

theorem mh_maxChain_comparable {T : PrunedTree} {y : List ℕ → Bool}
    (hy : y ∈ mh_G (mh_chainW T)) {p q : List ℕ}
    (hp : y p = true) (hq : y q = true) : p <+: q ∨ q <+: p :=
  (hy {p, q} (by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq)).2 p (by simp) q (by simp)

/-- 可添加则已在链中（极大性）。 -/
theorem mh_maxChain_mem_of_addable {T : PrunedTree} {y : List ℕ → Bool}
    (hmax : Maximal (· ∈ mh_G (mh_chainW T)) y) {q : List ℕ}
    (hadd : Function.update y q true ∈ mh_G (mh_chainW T)) :
    y q = true := by
  have hle : y ≤ Function.update y q true := by
    intro r
    by_cases hr : r = q
    · subst hr
      simp [Function.update_self]
    · simp [Function.update_of_ne hr]
  have h := hmax.2 hadd hle q
  simp only [Function.update_self] at h
  exact mh_bool_eq_true_of_le h rfl

/-- 极大链向下封闭：结点的前缀也在链中。 -/
theorem mh_maxChain_downward {T : PrunedTree} {y : List ℕ → Bool}
    (hmax : Maximal (· ∈ mh_G (mh_chainW T)) y)
    {p q : List ℕ} (hp : y p = true) (hq : q <+: p) : y q = true := by
  have hqT : q ∈ T.nodes :=
    T.downward p (mh_maxChain_node hmax.1 hp) q hq
  have hcompq : ∀ s : List ℕ, y s = true → q <+: s ∨ s <+: q := by
    intro s hs
    rcases mh_maxChain_comparable hmax.1 hp hs with h | h
    · exact Or.inl (hq.trans h)
    · exact mh_prefix_comparable hq h
  apply mh_maxChain_mem_of_addable hmax
  intro F hF
  have hmem : ∀ r ∈ F, r = q ∨ y r = true := by
    intro r hr
    have h := hF r hr
    by_cases hrq : r = q
    · exact Or.inl hrq
    · right
      simpa [Function.update_of_ne hrq] using h
  refine ⟨fun r hr => ?_, fun r hr s hs => ?_⟩
  · rcases hmem r hr with rfl | hr'
    · exact hqT
    · exact mh_maxChain_node hmax.1 hr'
  · rcases hmem r hr with rfl | hr' <;> rcases hmem s hs with rfl | hs'
    · exact Or.inl (⟨[], by simp⟩)
    · exact hcompq s hs'
    · exact (hcompq r hr').symm
    · exact mh_maxChain_comparable hmax.1 hr' hs'

/-- 极大链在每层都有结点（T 含根时）。 -/
theorem mh_maxChain_exists_length {T : PrunedTree} (hroot : [] ∈ T.nodes)
    {y : List ℕ → Bool} (hmax : Maximal (· ∈ mh_G (mh_chainW T)) y) :
    ∀ k, ∃ p, y p = true ∧ p.length = k := by
  intro k
  induction k with
  | zero =>
    refine ⟨[], ?_, rfl⟩
    apply mh_maxChain_mem_of_addable hmax
    intro F hF
    refine ⟨fun r hr => ?_, fun r hr s hs => ?_⟩
    · rcases (by
        have h := hF r hr
        by_cases hrq : r = []
        · exact Or.inl hrq
        · exact Or.inr (by simpa [Function.update_of_ne hrq] using h) :
        r = [] ∨ y r = true) with rfl | hr'
      · exact hroot
      · exact mh_maxChain_node hmax.1 hr'
    · have key : ∀ r ∈ F, r = [] ∨ y r = true := by
        intro r hr
        have h := hF r hr
        by_cases hrq : r = []
        · exact Or.inl hrq
        · exact Or.inr (by simpa [Function.update_of_ne hrq] using h)
      rcases key r hr with rfl | hr' <;> rcases key s hs with rfl | hs'
      · exact Or.inl (⟨[], by simp⟩)
      · exact Or.inl List.nil_prefix
      · exact Or.inr List.nil_prefix
      · exact mh_maxChain_comparable hmax.1 hr' hs'
  | succ k ih =>
    obtain ⟨p, hp, hplen⟩ := ih
    by_cases hex : ∃ s, y s = true ∧ s.length = k + 1
    · exact hex
    · -- 否则 p 的 pruned 后继可添加，与极大性矛盾
      obtain ⟨x, hxbranch, hxpref⟩ := T.pruned p (mh_maxChain_node hmax.1 hp)
      set r := branchPrefix x (k + 1) with hr
      have hrlen : r.length = k + 1 := prefix_length x (k + 1)
      have hpr : p <+: r := by
        have h1 : branchPrefix x p.length <+: branchPrefix x (k + 1) :=
          prefix_prefix x (by omega)
        rwa [hxpref] at h1
      have hcompr : ∀ s : List ℕ, y s = true → s <+: r ∨ r <+: s := by
        intro s hs
        rcases mh_maxChain_comparable hmax.1 hp hs with h | h
        · -- p <+: s，s 长 ≠ k+1
          by_cases hslen : s.length ≤ k
          · have hsp : s = p :=
              (prefix_eq_of_length h (⟨[], by simp⟩) (by
                have hle := h.length_le
                omega)).symm
            exact Or.inl (hsp ▸ hpr)
          · by_cases hslen2 : s.length = k + 1
            · exact absurd ⟨s, hs, hslen2⟩ hex
            · exfalso
              apply hex
              refine ⟨s.take (k + 1), ?_, by
                rw [List.length_take, Nat.min_eq_left (by omega)]⟩
              exact mh_maxChain_downward hmax hs (List.take_prefix _ _)
        · exact Or.inl (h.trans hpr)
      refine ⟨r, ?_, hrlen⟩
      apply mh_maxChain_mem_of_addable hmax
      intro F hF
      have key : ∀ t ∈ F, t = r ∨ y t = true := by
        intro t ht
        have h := hF t ht
        by_cases htq : t = r
        · exact Or.inl htq
        · exact Or.inr (by simpa [Function.update_of_ne htq] using h)
      refine ⟨fun t ht => ?_, fun t ht s hs => ?_⟩
      · rcases key t ht with rfl | ht'
        · exact hxbranch (k + 1)
        · exact mh_maxChain_node hmax.1 ht'
      · rcases key t ht with rfl | ht' <;> rcases key s hs with rfl | hs'
        · exact Or.inl (⟨[], by simp⟩)
        · exact (hcompr s hs').symm
        · exact hcompr t ht'
        · exact mh_maxChain_comparable hmax.1 ht' hs'

/-- 极大链第 k 层结点（经典选择）。 -/
noncomputable def mh_nodeAt (T : PrunedTree) (y : List ℕ → Bool) (k : ℕ) :
    List ℕ :=
  open Classical in
  if h : ∃ p, y p = true ∧ p.length = k then h.choose else []

theorem mh_nodeAt_spec {T : PrunedTree} (hroot : [] ∈ T.nodes)
    {y : List ℕ → Bool} (hmax : Maximal (· ∈ mh_G (mh_chainW T)) y)
    (k : ℕ) :
    y (mh_nodeAt T y k) = true ∧ (mh_nodeAt T y k).length = k := by
  have hex := mh_maxChain_exists_length hroot hmax k
  unfold mh_nodeAt
  rw [dif_pos hex]
  exact hex.choose_spec

/-- 极大链确定的 branch。 -/
noncomputable def mh_branchOf (T : PrunedTree) (y : List ℕ → Bool) :
    ℕ → ℕ :=
  fun n => (mh_nodeAt T y (n + 1)).getD n 0

theorem mh_prefix_branchOf {T : PrunedTree} (hroot : [] ∈ T.nodes)
    {y : List ℕ → Bool} (hmax : Maximal (· ∈ mh_G (mh_chainW T)) y)
    (k : ℕ) :
    branchPrefix (mh_branchOf T y) k = mh_nodeAt T y k := by
  apply List.ext_getElem
  · rw [prefix_length, (mh_nodeAt_spec hroot hmax k).2]
  · intro i hi1 hi2
    have hi : i < k := by rwa [prefix_length] at hi1
    rw [prefix_getElem _ hi]
    show (mh_nodeAt T y (i + 1)).getD i 0 = (mh_nodeAt T y k)[i]'hi2
    have hcomp := mh_maxChain_comparable hmax.1
      (mh_nodeAt_spec hroot hmax (i + 1)).1 (mh_nodeAt_spec hroot hmax k).1
    have hpre : mh_nodeAt T y (i + 1) <+: mh_nodeAt T y k := by
      rcases hcomp with h | h
      · exact h
      · have hlen := h.length_le
        rw [(mh_nodeAt_spec hroot hmax (i + 1)).2,
          (mh_nodeAt_spec hroot hmax k).2] at hlen
        have : i + 1 = k := by omega
        subst this
        exact ⟨[], by simp⟩
    obtain ⟨t, ht⟩ := hpre
    have hlen1 : (mh_nodeAt T y (i + 1)).length = i + 1 :=
      (mh_nodeAt_spec hroot hmax (i + 1)).2
    have hgetD : (mh_nodeAt T y k).getD i 0
        = (mh_nodeAt T y (i + 1)).getD i 0 := by
      rw [← ht]
      exact List.getD_append _ _ _ _ (by omega)
    rw [← List.getD_eq_getElem _ _ hi2, hgetD]

theorem mh_chainOf_branchOf {T : PrunedTree} (hroot : [] ∈ T.nodes)
    {y : List ℕ → Bool} (hmax : Maximal (· ∈ mh_G (mh_chainW T)) y) :
    mh_chainOf (mh_branchOf T y) = y := by
  funext p
  by_cases hyp : y p = true
  · have hcomp := mh_maxChain_comparable hmax.1 hyp
      (mh_nodeAt_spec hroot hmax p.length).1
    have heq : p = mh_nodeAt T y p.length := by
      rcases hcomp with h | h
      · exact prefix_eq_of_length h (⟨[], by simp⟩)
          (by rw [(mh_nodeAt_spec hroot hmax p.length).2])
      · exact (prefix_eq_of_length h (⟨[], by simp⟩)
          (by rw [(mh_nodeAt_spec hroot hmax p.length).2])).symm
    rw [hyp]
    show decide (branchPrefix (mh_branchOf T y) p.length = p) = true
    rw [mh_prefix_branchOf hroot hmax, ← heq]
    simp
  · cases h : y p with
    | false =>
      simp only [mh_chainOf, decide_eq_false_iff_not]
      intro hcon
      apply hyp
      rw [mh_prefix_branchOf hroot hmax] at hcon
      rw [← hcon]
      exact (mh_nodeAt_spec hroot hmax p.length).1
    | true => exact absurd h hyp

theorem mh_branchOf_chainOf {T : PrunedTree} (hroot : [] ∈ T.nodes)
    {x : ℕ → ℕ} (hx : ∀ k, branchPrefix x k ∈ T.nodes) :
    mh_branchOf T (mh_chainOf x) = x := by
  funext n
  show (mh_nodeAt T (mh_chainOf x) (n + 1)).getD n 0 = x n
  have hspec := mh_nodeAt_spec hroot (mh_chainOf_maximal hx) (n + 1)
  have hnode : branchPrefix x (mh_nodeAt T (mh_chainOf x) (n + 1)).length
      = mh_nodeAt T (mh_chainOf x) (n + 1) := by
    have h := hspec.1
    simp only [mh_chainOf, decide_eq_true_eq] at h
    exact h
  rw [hspec.2] at hnode
  rw [← hnode]
  exact branchPrefix_getD x (Nat.lt_succ_self n)

/-- 前缀柱体既开又闭。 -/
theorem mh_isClosed_prefixEq (k : ℕ) (p : List ℕ) :
    IsClosed {x : ℕ → ℕ | branchPrefix x k = p} := by
  have hcompl : {x : ℕ → ℕ | branchPrefix x k = p}ᶜ
      = ⋃ q : List ℕ, ⋃ _ : q ≠ p, {x : ℕ → ℕ | branchPrefix x k = q} := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_iUnion, ne_eq]
    constructor
    · intro h
      exact ⟨branchPrefix z k, h, rfl⟩
    · rintro ⟨q, hq, hz⟩ hzp
      exact hq (hz ▸ hzp)
  rw [← isOpen_compl_iff, hcompl]
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ => mh_isOpen_prefixEq k q

/-- **极大链 ⟺ branch 同胚**（原文 §4）：[T] ≅ G_{W_T}^max。 -/
noncomputable def mh_chainHomeo (T : PrunedTree) (hroot : [] ∈ T.nodes) :
    mh_Branch T ≃ₜ mh_Max (List ℕ) (mh_chainW T) where
  toFun x := ⟨mh_chainOf x.1, mh_chainOf_mem x.2, mh_chainOf_maximal x.2⟩
  invFun y := ⟨mh_branchOf T y.1, fun k => by
    rw [mh_prefix_branchOf hroot y.2.2]
    exact mh_maxChain_node y.2.1 (mh_nodeAt_spec hroot y.2.2 k).1⟩
  left_inv x := Subtype.ext (mh_branchOf_chainOf hroot x.2)
  right_inv y := Subtype.ext (mh_chainOf_branchOf hroot y.2.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun p => ?_
    rw [continuous_discrete_rng]
    intro b
    cases b with
    | true =>
      have heq : (fun x : mh_Branch T => mh_chainOf x.1 p) ⁻¹' {true}
          = Subtype.val ⁻¹' {z : ℕ → ℕ | branchPrefix z p.length = p} := by
        ext x
        simp [mh_chainOf]
      rw [heq]
      exact IsOpen.preimage continuous_subtype_val (mh_isOpen_prefixEq _ _)
    | false =>
      have heq : (fun x : mh_Branch T => mh_chainOf x.1 p) ⁻¹' {false}
          = (Subtype.val ⁻¹' {z : ℕ → ℕ | branchPrefix z p.length = p})ᶜ := by
        ext x
        simp [mh_chainOf]
      rw [heq, isOpen_compl_iff]
      exact IsClosed.preimage continuous_subtype_val (mh_isClosed_prefixEq _ _)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun n => ?_
    rw [continuous_discrete_rng]
    intro j
    have heq : (fun y : mh_Max (List ℕ) (mh_chainW T) =>
          mh_branchOf T y.1 n) ⁻¹' {j}
        = ⋃ p : List ℕ, ⋃ _ : p.length = n + 1 ∧ p.getD n 0 = j,
          {y : mh_Max (List ℕ) (mh_chainW T) | y.1 p = true} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
        Set.mem_setOf_eq]
      constructor
      · intro h
        exact ⟨mh_nodeAt T y.1 (n + 1),
          ⟨(mh_nodeAt_spec hroot y.2.2 (n + 1)).2, h⟩,
          (mh_nodeAt_spec hroot y.2.2 (n + 1)).1⟩
      · rintro ⟨p, ⟨hplen, hpget⟩, hyp⟩
        have hcomp := mh_maxChain_comparable y.2.1 hyp
          (mh_nodeAt_spec hroot y.2.2 (n + 1)).1
        have heq2 : p = mh_nodeAt T y.1 (n + 1) := by
          rcases hcomp with h | h
          · exact prefix_eq_of_length h (⟨[], by simp⟩)
              (by rw [hplen, (mh_nodeAt_spec hroot y.2.2 (n + 1)).2])
          · exact (prefix_eq_of_length h (⟨[], by simp⟩)
              (by rw [hplen, (mh_nodeAt_spec hroot y.2.2 (n + 1)).2])).symm
        show (mh_nodeAt T y.1 (n + 1)).getD n 0 = j
        rw [← heq2]
        exact hpget
    rw [heq]
    refine isOpen_iUnion fun p => isOpen_iUnion fun _ => ?_
    show IsOpen ((fun y : mh_Max (List ℕ) (mh_chainW T) => y.1 p) ⁻¹' {true})
    exact IsOpen.preimage
      ((continuous_apply p).comp continuous_subtype_val) (isOpen_discrete _)

/-! ## 经固定双射 List ℕ ≃ ℕ 搬运 -/

/-- 固定双射 Ω = List ℕ ≃ ℕ（经典选择，Denumerable.eqv）。 -/
noncomputable def mh_enc : List ℕ ≃ ℕ := Denumerable.eqv (List ℕ)

/-- 链族搬运到 ℕ 上的有限集族。 -/
def mh_transportW (W : Set (Finset (List ℕ))) : Set (Finset ℕ) :=
  {F | F.image mh_enc.symm ∈ W}

theorem mh_transportW_hereditary {W : Set (Finset (List ℕ))}
    (hW : mh_her W) : mh_her (mh_transportW W) := by
  intro F hF E hE
  exact hW _ hF _ (Finset.image_subset_image hE)

/-- 搬运前后极大成员空间同胚（坐标重标）。 -/
noncomputable def mh_transportHomeo (W : Set (Finset (List ℕ))) :
    mh_Max ℕ (mh_transportW W) ≃ₜ mh_Max (List ℕ) W where
  toFun z := ⟨z.1 ∘ mh_enc, by
    intro F hF
    have h := z.2.1 (F.image mh_enc) (by
      intro n hn
      simp only [Finset.mem_image] at hn
      obtain ⟨p, hp, rfl⟩ := hn
      exact hF p hp)
    have himg : (F.image mh_enc).image mh_enc.symm = F := by
      rw [Finset.image_image]
      simp
    exact himg ▸ h, by
    refine ⟨by
      intro F hF
      have h := z.2.1 (F.image mh_enc) (by
        intro n hn
        simp only [Finset.mem_image] at hn
        obtain ⟨p, hp, rfl⟩ := hn
        exact hF p hp)
      have himg : (F.image mh_enc).image mh_enc.symm = F := by
        rw [Finset.image_image]
        simp
      exact himg ▸ h, fun {w} hw hle => ?_⟩
    -- w∘enc⁻¹ 是 ℕ 侧的扩张，由 z 极大性压回
    have hz' : w ∘ mh_enc.symm ∈ mh_G (mh_transportW W) := by
      intro F hF
      refine hw _ (fun p hp => ?_)
      simp only [Finset.mem_image] at hp
      obtain ⟨n, hn, rfl⟩ := hp
      have h := hF n hn
      simpa using h
    have hle' : z.1 ≤ w ∘ mh_enc.symm := by
      intro n
      have h := hle (mh_enc.symm n)
      simpa using h
    have hback := z.2.2.2 hz' hle'
    intro p
    have h := hback (mh_enc p)
    simpa using h⟩
  invFun w := ⟨w.1 ∘ mh_enc.symm, by
    intro F hF
    refine w.2.1 _ (fun p hp => ?_)
    simp only [Finset.mem_image] at hp
    obtain ⟨n, hn, rfl⟩ := hp
    have h := hF n hn
    simpa using h, by
    refine ⟨by
      intro F hF
      refine w.2.1 _ (fun p hp => ?_)
      simp only [Finset.mem_image] at hp
      obtain ⟨n, hn, rfl⟩ := hp
      have h := hF n hn
      simpa using h, fun {z} hz hle => ?_⟩
    have hw' : z ∘ mh_enc ∈ mh_G W := by
      intro F hF
      have h := hz (F.image mh_enc) (by
        intro n hn
        simp only [Finset.mem_image] at hn
        obtain ⟨p, hp, rfl⟩ := hn
        exact hF p hp)
      have himg : (F.image mh_enc).image mh_enc.symm = F := by
        rw [Finset.image_image]
        simp
      exact himg ▸ h
    have hle' : w.1 ≤ z ∘ mh_enc := by
      intro p
      have h := hle (mh_enc p)
      simpa using h
    have hback := w.2.2.2 hw' hle'
    intro n
    have h := hback (mh_enc.symm n)
    simpa using h⟩
  left_inv z := Subtype.ext (by
    funext n
    simp)
  right_inv w := Subtype.ext (by
    funext p
    simp)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun p => ?_
    exact (continuous_apply (mh_enc p)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun n => ?_
    exact (continuous_apply (mh_enc.symm n)).comp continuous_subtype_val


/-! ## 归约 S ↦ T(S)：偶编码 + 奇出口（式 (8)） -/

/-- 树码空间：向下封闭的结点指示函数（根可缺）。 -/
abbrev mh_TreeCode : Type :=
  {S : List ℕ → Bool // ∀ q, S q = true → ∀ p : List ℕ, p <+: q → S p = true}

/-- 良基：无无限 branch。 -/
def mh_wf (S : List ℕ → Bool) : Prop :=
  ¬ ∃ x : ℕ → ℕ, ∀ k, S (branchPrefix x k) = true

/-- 形状检验：state=false 未出口（偶数继续、奇数出口），
state=true 已出口（其后全零）。 -/
def mh_shape : Bool → List ℕ → Bool
  | _, [] => true
  | false, a :: l => if a % 2 = 0 then mh_shape false l else mh_shape true l
  | true, a :: l => decide (a = 0) && mh_shape true l

/-- 出口后的状态。 -/
def mh_state : Bool → List ℕ → Bool
  | st, [] => st
  | false, a :: l => if a % 2 = 0 then mh_state false l else true
  | true, _ :: _ => true

/-- 解码：出口前偶数条目减半。 -/
def mh_decode : List ℕ → List ℕ
  | [] => []
  | a :: l => if a % 2 = 0 then (a / 2) :: mh_decode l else []

/-- T(S) 结点集：形状合格且解码在 Ŝ = S ∪ {[]} 中。
等价于原文 (8)：见 `mh_Tnodes_iff`。 -/
def mh_Tnodes (S : List ℕ → Bool) : Set (List ℕ) :=
  {p | mh_shape false p = true ∧ (mh_decode p = [] ∨ S (mh_decode p) = true)}

theorem mh_state_true (l : List ℕ) : mh_state true l = true := by
  cases l <;> rfl

theorem mh_shape_append (st : Bool) (l1 l2 : List ℕ) :
    mh_shape st (l1 ++ l2) = true ↔
      mh_shape st l1 = true ∧ mh_shape (mh_state st l1) l2 = true := by
  induction l1 generalizing st with
  | nil => simp [mh_shape, mh_state]
  | cons a l1 ih =>
    cases st with
    | false =>
      by_cases ha : a % 2 = 0 <;> simp [mh_shape, mh_state, mh_state_true, ha, ih]
    | true =>
      by_cases ha : a = 0 <;> simp [mh_shape, mh_state, mh_state_true, ha, ih]

theorem mh_state_append (st : Bool) (l1 l2 : List ℕ) :
    mh_state st (l1 ++ l2) = mh_state (mh_state st l1) l2 := by
  induction l1 generalizing st with
  | nil => rfl
  | cons a l1 ih =>
    cases st with
    | false =>
      by_cases ha : a % 2 = 0 <;> simp [mh_state, mh_state_true, ha, ih]
    | true => simp [mh_state, mh_state_true]

theorem mh_shape_true_all_zero {l : List ℕ} (h : mh_shape true l = true) :
    ∀ a ∈ l, a = 0 := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons a l ih =>
    intro b hb
    simp only [mh_shape, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact h.1
    · exact ih h.2 b hb

theorem mh_shape_true_replicate (k : ℕ) :
    mh_shape true (List.replicate k 0) = true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, mh_shape, ih]

theorem mh_state_false_all_even {l : List ℕ}
    (h : mh_state false l = false) : ∀ a ∈ l, a % 2 = 0 := by
  induction l with
  | nil => intro a ha; simp at ha
  | cons a l ih =>
    intro b hb
    by_cases ha : a % 2 = 0
    · simp only [mh_state, ha, if_true] at h
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ha
      · exact ih h b hb
    · simp [mh_state, ha] at h

theorem mh_decode_append_all_even {l : List ℕ}
    (h : ∀ a ∈ l, a % 2 = 0) (l2 : List ℕ) :
    mh_decode (l ++ l2) = mh_decode l ++ mh_decode l2 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a % 2 = 0 := h a (by simp)
    have hl : ∀ b ∈ l, b % 2 = 0 := fun b hb => h b (by simp [hb])
    simp [mh_decode, ha, ih hl]

theorem mh_decode_append_of_state_true {l : List ℕ}
    (h : mh_state false l = true) (l2 : List ℕ) :
    mh_decode (l ++ l2) = mh_decode l := by
  induction l with
  | nil => simp [mh_state] at h
  | cons a l ih =>
    by_cases ha : a % 2 = 0
    · simp only [mh_state, ha, if_true] at h
      simp [mh_decode, ha, ih h]
    · simp [mh_decode, ha]

theorem mh_decode_prefix {q p : List ℕ} (h : q <+: p) :
    mh_decode q <+: mh_decode p := by
  obtain ⟨t, rfl⟩ := h
  induction q with
  | nil => exact List.nil_prefix
  | cons a q ih =>
    by_cases ha : a % 2 = 0
    · simp only [List.cons_append, mh_decode, ha, if_true]
      obtain ⟨t', ht'⟩ := ih
      exact ⟨t', by rw [← ht']; rfl⟩
    · simp [mh_decode, ha]

theorem mh_eq_replicate_zero {p : List ℕ} (h : ∀ b ∈ p, b = 0) :
    p = List.replicate p.length 0 := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    have hb : b = 0 := h b (by simp)
    have h' : ∀ c ∈ p, c = 0 := fun c hc => h c (by simp [hc])
    rw [hb]
    show 0 :: p = List.replicate (p.length + 1) 0
    rw [List.replicate_succ]
    congr 1
    exact ih h'

/-- 形状合格的列表分解：偶编码段 + 可选奇出口零尾。 -/
theorem mh_shape_decomp {p : List ℕ} (h : mh_shape false p = true) :
    p = (mh_decode p).map (fun a => 2 * a) ∨
      ∃ j k : ℕ, p = (mh_decode p).map (fun a => 2 * a) ++
        (2 * j + 1) :: List.replicate k 0 := by
  induction p with
  | nil => exact Or.inl rfl
  | cons a p ih =>
    by_cases ha : a % 2 = 0
    · have h' : mh_shape false p = true := by
        simpa [mh_shape, ha] using h
      have hdec : mh_decode (a :: p) = (a / 2) :: mh_decode p := by
        simp [mh_decode, ha]
      have hmap : ((a / 2) :: mh_decode p).map (fun b => 2 * b)
          = a :: (mh_decode p).map (fun b => 2 * b) := by
        simp only [List.map_cons]
        congr 1
        omega
      rcases ih h' with h1 | ⟨j, k, h1⟩
      · exact Or.inl (by rw [hdec, hmap, ← h1])
      · exact Or.inr ⟨j, k, by rw [hdec, hmap, List.cons_append, ← h1]⟩
    · have h' : mh_shape true p = true := by
        simpa [mh_shape, ha] using h
      have hp : p = List.replicate p.length 0 :=
        mh_eq_replicate_zero (mh_shape_true_all_zero h')
      refine Or.inr ⟨a / 2, p.length, ?_⟩
      have hdec : mh_decode (a :: p) = [] := by simp [mh_decode, ha]
      rw [hdec]
      simp only [List.map_nil, List.nil_append]
      exact List.cons_eq_cons.mpr ⟨by omega, hp⟩

theorem mh_shape_map_double (s : List ℕ) :
    mh_shape false (s.map (fun a => 2 * a)) = true ∧
    mh_state false (s.map (fun a => 2 * a)) = false ∧
    mh_decode (s.map (fun a => 2 * a)) = s := by
  induction s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons a s ih =>
    have ha : (2 * a) % 2 = 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, mh_shape, ha, if_true, ih.1]
    · simp only [List.map_cons, mh_state, ha, if_true, ih.2.1]
    · simp only [List.map_cons, mh_decode, ha, if_true, ih.2.2]
      congr 1
      omega

/-- 式 (8) 的等价刻画：T(S) 结点恰为偶编码结点与奇出口零尾结点。 -/
theorem mh_Tnodes_iff (S : List ℕ → Bool) (p : List ℕ) :
    p ∈ mh_Tnodes S ↔
      ∃ s : List ℕ, (s = [] ∨ S s = true) ∧
        (p = s.map (fun a => 2 * a) ∨
          ∃ j k : ℕ, p = s.map (fun a => 2 * a) ++ (2 * j + 1) ::
            List.replicate k 0) := by
  constructor
  · intro hp
    refine ⟨mh_decode p, hp.2, mh_shape_decomp hp.1⟩
  · rintro ⟨s, hs, rfl | ⟨j, k, rfl⟩⟩
    · exact ⟨(mh_shape_map_double s).1,
        by rw [(mh_shape_map_double s).2.2]; exact hs⟩
    · have hshape : mh_shape false
          (s.map (fun a => 2 * a) ++ (2 * j + 1) :: List.replicate k 0)
          = true := by
        rw [mh_shape_append]
        refine ⟨(mh_shape_map_double s).1, ?_⟩
        rw [(mh_shape_map_double s).2.1]
        have hj : (2 * j + 1) % 2 ≠ 0 := by omega
        simp [mh_shape, hj, mh_shape_true_replicate]
      have hdec : mh_decode
          (s.map (fun a => 2 * a) ++ (2 * j + 1) :: List.replicate k 0)
          = s := by
        rw [mh_decode_append_all_even (fun a ha => by
          simp only [List.mem_map] at ha
          obtain ⟨b, -, rfl⟩ := ha
          omega)]
        have hj : (2 * j + 1) % 2 ≠ 0 := by omega
        simp [mh_decode, hj, (mh_shape_map_double s).2.2]
      exact ⟨hshape, by rw [hdec]; exact hs⟩

theorem mh_Tnodes_downward {S : List ℕ → Bool}
    (hS : ∀ q, S q = true → ∀ p : List ℕ, p <+: q → S p = true)
    {p q : List ℕ} (hp : p ∈ mh_Tnodes S) (hq : q <+: p) :
    q ∈ mh_Tnodes S := by
  obtain ⟨t, rfl⟩ := hq
  refine ⟨(mh_shape_append false q t).mp hp.1 |>.1, ?_⟩
  by_cases hd : mh_decode q = []
  · exact Or.inl hd
  · right
    rcases hp.2 with h | h
    · exfalso
      apply hd
      have hpre := mh_decode_prefix (⟨t, rfl⟩ : q <+: q ++ t)
      rw [h] at hpre
      have hle := hpre.length_le
      simp at hle
      cases hq' : mh_decode q with
      | nil => rfl
      | cons a t => simp [hq'] at hle
    · exact hS _ h _ (mh_decode_prefix ⟨t, rfl⟩)

/-- getD 支集 branch 的前缀公式。 -/
theorem mh_prefix_getD_branch (l : List ℕ) (k : ℕ) :
    branchPrefix (fun n => l.getD n 0) k
      = l.take k ++ List.replicate (k - l.length) 0 := by
  apply List.ext_getElem
  · rw [prefix_length, List.length_append, List.length_take,
      List.length_replicate]
    omega
  · intro i hi1 hi2
    have hi : i < k := by rwa [prefix_length] at hi1
    rw [prefix_getElem _ hi]
    by_cases hil : i < l.length
    · rw [List.getElem_append_left (by
        rw [List.length_take]; omega), List.getElem_take,
        List.getD_eq_getElem _ _ hil]
    · rw [List.getElem_append_right (by
        rw [List.length_take]; omega)]
      rw [List.getElem_replicate]
      exact List.getD_eq_default _ _ (by omega)

theorem mh_Tnodes_append_replicate {S : List ℕ → Bool} {p : List ℕ}
    (hp : p ∈ mh_Tnodes S) (hstate : mh_state false p = true) (k : ℕ) :
    p ++ List.replicate k 0 ∈ mh_Tnodes S := by
  refine ⟨?_, ?_⟩
  · rw [mh_shape_append, hstate]
    exact ⟨hp.1, mh_shape_true_replicate k⟩
  · rw [mh_decode_append_of_state_true hstate]
    exact hp.2

/-- T(S) 是 pruned 树（原文 (8)：每结点有奇出口零尾 branch）。 -/
def mh_Tpruned (S : mh_TreeCode) : PrunedTree where
  nodes := mh_Tnodes S.1
  downward := fun _ hp _ hq => mh_Tnodes_downward S.2 hp hq
  pruned := by
    intro p hp
    by_cases hstate : mh_state false p = true
    · refine ⟨fun n => p.getD n 0, fun k => ?_, ?_⟩
      · rw [mh_prefix_getD_branch]
        by_cases hk : k ≤ p.length
        · have : k - p.length = 0 := by omega
          rw [this]
          simp only [List.replicate_zero, List.append_nil]
          exact mh_Tnodes_downward S.2 hp (List.take_prefix k p)
        · have htake : p.take k = p := List.take_of_length_le (by omega)
          rw [htake]
          exact mh_Tnodes_append_replicate hp hstate _
      · rw [mh_prefix_getD_branch]
        simp
    · have hstate' : mh_state false p = false := by
        cases h : mh_state false p with
        | false => rfl
        | true => exact absurd h hstate
      set l := p ++ [1] with hl
      have hlnode : l ∈ mh_Tnodes S.1 := by
        refine ⟨?_, ?_⟩
        · rw [hl, mh_shape_append, hstate']
          exact ⟨hp.1, by decide⟩
        · rw [hl, mh_decode_append_all_even
            (mh_state_false_all_even hstate')]
          have hdec1 : mh_decode [1] = [] := rfl
          rw [hdec1, List.append_nil]
          exact hp.2
      have hlstate : mh_state false l = true := by
        rw [hl, mh_state_append, hstate']
        decide
      refine ⟨fun n => l.getD n 0, fun k => ?_, ?_⟩
      · rw [mh_prefix_getD_branch]
        by_cases hk : k ≤ l.length
        · have : k - l.length = 0 := by omega
          rw [this]
          simp only [List.replicate_zero, List.append_nil]
          exact mh_Tnodes_downward S.2 hlnode (List.take_prefix k l)
        · have htake : l.take k = l := List.take_of_length_le (by omega)
          rw [htake]
          exact mh_Tnodes_append_replicate hlnode hlstate _
      · rw [mh_prefix_getD_branch]
        have h1 : p.length - l.length = 0 := by
          simp [hl]
        rw [h1]
        simp [hl]

theorem mh_root_Tnodes (S : List ℕ → Bool) : [] ∈ mh_Tnodes S :=
  ⟨rfl, Or.inl rfl⟩

/-- 偶编码结点有无限多个奇出口后继。 -/
theorem mh_successors_map_double_infinite (S : mh_TreeCode)
    {s : List ℕ} (hs : s = [] ∨ S.1 s = true) :
    ¬ (successors (mh_Tpruned S) (s.map (fun a => 2 * a))).Finite := by
  intro hfin
  have hsub : Set.range (fun j : ℕ => 2 * j + 1)
      ⊆ successors (mh_Tpruned S) (s.map (fun a => 2 * a)) := by
    rintro n ⟨j, rfl⟩
    show s.map (fun a => 2 * a) ++ [2 * j + 1] ∈ mh_Tnodes S.1
    refine (mh_Tnodes_iff S.1 _).mpr ⟨s, hs, Or.inr ⟨j, 0, by simp⟩⟩
  exact (Set.infinite_range_of_injective
    (fun a b h => by dsimp only at h; omega :
      Function.Injective fun j : ℕ => 2 * j + 1))
    (hfin.subset hsub)

/-- branch 一旦奇出口，其后结点后继至多 {0}。 -/
theorem mh_finite_successors_of_odd (S : mh_TreeCode) {c : ℕ → ℕ}
    {i : ℕ} (hi : c i % 2 ≠ 0) :
    ∀ q ∈ mh_Tnodes S.1, branchPrefix c (i + 1) <+: q →
      (successors (mh_Tpruned S) q).Finite := by
  intro q _ hq
  refine Set.Finite.subset (Set.finite_singleton 0) (fun j hj => ?_)
  obtain ⟨t, rfl⟩ := hq
  have hnode : branchPrefix c (i + 1) ++ t ++ [j] ∈ mh_Tnodes S.1 := hj
  have hstate : mh_state false (branchPrefix c (i + 1)) = true := by
    show mh_state false (branchPrefix c i ++ [c i]) = true
    rw [mh_state_append]
    cases h : mh_state false (branchPrefix c i) with
    | true => rfl
    | false => simp [mh_state, hi]
  have hshape := (mh_shape_append false (branchPrefix c (i + 1))
    (t ++ [j])).mp (by
      have h := hnode.1
      rwa [List.append_assoc] at h) |>.2
  rw [hstate] at hshape
  have hj0 := mh_shape_true_all_zero hshape j (by simp)
  simp [hj0]

theorem mh_mem_branchPrefix {c : ℕ → ℕ} {k a : ℕ}
    (ha : a ∈ branchPrefix c k) : ∃ i < k, a = c i := by
  induction k with
  | zero => simp [branchPrefix] at ha
  | succ k ih =>
    simp only [branchPrefix, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨i, hi, rfl⟩ := ih ha
      exact ⟨i, by omega, rfl⟩
    · exact ⟨k, by omega, rfl⟩

theorem mh_decode_branchPrefix_even {c : ℕ → ℕ}
    (hc : ∀ n, c n % 2 = 0) (k : ℕ) :
    mh_decode (branchPrefix c k) = branchPrefix (fun n => c n / 2) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show mh_decode (branchPrefix c k ++ [c k])
      = branchPrefix (fun n => c n / 2) k ++ [c k / 2]
    rw [mh_decode_append_all_even (fun a ha => by
      obtain ⟨i, -, rfl⟩ := mh_mem_branchPrefix ha
      exact hc i), ih]
    simp [mh_decode, hc k]

/-- **S 良基 ⟺ [T(S)] 局部紧**（原文 §4 归约核心）。 -/
theorem mh_branch_T_locallyCompact_iff (S : mh_TreeCode) :
    LocallyCompactSpace (mh_Branch (mh_Tpruned S)) ↔ mh_wf S.1 := by
  rw [mh_branch_locallyCompact_iff]
  constructor
  · intro h hbranch
    obtain ⟨x, hx⟩ := hbranch
    set c : ℕ → ℕ := fun n => 2 * x n with hcdef
    have hprefix : ∀ k, branchPrefix c k
        = (branchPrefix x k).map (fun a => 2 * a) := by
      intro k
      apply List.ext_getElem
      · simp [prefix_length]
      · intro i hi1 hi2
        have hi : i < k := by rwa [prefix_length] at hi1
        rw [prefix_getElem _ hi]
        simp [hcdef, prefix_getElem x hi]
    have hcbranch : ∀ k, branchPrefix c k ∈ mh_Tnodes S.1 := by
      intro k
      rw [hprefix k]
      exact (mh_Tnodes_iff S.1 _).mpr
        ⟨branchPrefix x k, Or.inr (hx k), Or.inl rfl⟩
    obtain ⟨k, hk⟩ := h ⟨c, hcbranch⟩
    have hfin := hk (branchPrefix c k) (hcbranch k) (⟨[], by simp⟩)
    rw [hprefix k] at hfin
    exact mh_successors_map_double_infinite S (Or.inr (hx k)) hfin
  · intro hwf x
    -- branch 必有奇出口，否则减半得 S 的 branch
    have hexodd : ∃ i, x.1 i % 2 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hwf
      refine ⟨fun n => x.1 n / 2, fun k => ?_⟩
      have hnode : ∀ m, branchPrefix x.1 m ∈ mh_Tnodes S.1 := x.2
      have hSdec : ∀ m, 0 < m →
          S.1 (branchPrefix (fun n => x.1 n / 2) m) = true := by
        intro m hm
        have h := (hnode m).2
        rw [mh_decode_branchPrefix_even hcon m] at h
        rcases h with h | h
        · exfalso
          have hlen := congrArg List.length h
          rw [prefix_length] at hlen
          simp at hlen
          omega
        · exact h
      cases k with
      | zero =>
        exact S.2 _ (hSdec 1 (by omega)) [] List.nil_prefix
      | succ k => exact hSdec (k + 1) (by omega)
    obtain ⟨i, hi⟩ := hexodd
    exact ⟨i + 1, mh_finite_successors_of_odd S hi⟩

/-! ## 归约映射连续与 Π¹₁-完全 -/

/-- 归约码 S ↦ W_{T(S)}（搬运到 ℕ）。 -/
noncomputable def mh_redCode (S : mh_TreeCode) : Finset ℕ → Bool :=
  open Classical in
  fun F => decide (F.image mh_enc.symm ∈ mh_chainW (mh_Tpruned S))

theorem mh_redCode_hereditary (S : mh_TreeCode) :
    IsHereditary (mh_codeSet (mh_redCode S)) := by
  intro F hF E hE
  simp only [mh_codeSet, mh_redCode, decide_eq_true_eq, Set.mem_setOf_eq]
    at hF ⊢
  exact mh_chainW_hereditary _ _ hF _ (Finset.image_subset_image hE)

noncomputable def mh_red (S : mh_TreeCode) : mh_HerCode :=
  ⟨mh_redCode S, mh_redCode_hereditary S⟩

/-- 归约映射连续：每坐标只依赖有限个 S 坐标
（F 中每结点 p 只问 S 在 decode p 处，原文 §4）。 -/
theorem mh_red_continuous : Continuous mh_red := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun F => ?_
  rw [continuous_discrete_rng]
  intro b
  set G := F.image mh_enc.symm with hG
  by_cases hgood : (∀ p ∈ G, mh_shape false p = true) ∧
      (∀ p ∈ G, ∀ q ∈ G, p <+: q ∨ q <+: p)
  · cases b with
    | true =>
      have heq : (fun S : mh_TreeCode => mh_redCode S F) ⁻¹' {true}
          = ⋂ p ∈ G.filter (fun p => mh_decode p ≠ []),
            {S : mh_TreeCode | S.1 (mh_decode p) = true} := by
        ext S
        simp only [Set.mem_preimage, Set.mem_singleton_iff, mh_redCode,
          decide_eq_true_eq, Set.mem_iInter, Set.mem_setOf_eq,
          Finset.mem_filter]
        constructor
        · intro h p ⟨hp, hd⟩
          have hnode : p ∈ mh_Tnodes S.1 := h.1 p hp
          rcases hnode.2 with h1 | h1
          · exact absurd h1 hd
          · exact h1
        · intro h
          refine ⟨fun p hp => ⟨hgood.1 p hp, ?_⟩, hgood.2⟩
          by_cases hd : mh_decode p = []
          · exact Or.inl hd
          · exact Or.inr (h p ⟨hp, hd⟩)
      rw [heq]
      refine isOpen_biInter_finset fun p _ => ?_
      show IsOpen ((fun S : mh_TreeCode => S.1 (mh_decode p)) ⁻¹' {true})
      exact IsOpen.preimage
        ((continuous_apply _).comp continuous_subtype_val) (isOpen_discrete _)
    | false =>
      have heq : (fun S : mh_TreeCode => mh_redCode S F) ⁻¹' {false}
          = ⋃ p ∈ G.filter (fun p => mh_decode p ≠ []),
            {S : mh_TreeCode | S.1 (mh_decode p) = false} := by
        ext S
        simp only [Set.mem_preimage, Set.mem_singleton_iff, mh_redCode,
          decide_eq_false_iff_not, Set.mem_iUnion, Set.mem_setOf_eq,
          Finset.mem_filter, exists_prop]
        constructor
        · intro h
          by_contra hcon
          push Not at hcon
          apply h
          refine ⟨fun p hp => ⟨hgood.1 p hp, ?_⟩, hgood.2⟩
          by_cases hd : mh_decode p = []
          · exact Or.inl hd
          · right
            cases hval : S.1 (mh_decode p) with
            | true => rfl
            | false => exact absurd hval (hcon p ⟨hp, hd⟩)
        · rintro ⟨p, ⟨hp, hd⟩, hval⟩ h
          have hnode : p ∈ mh_Tnodes S.1 := h.1 p hp
          rcases hnode.2 with h1 | h1
          · exact hd h1
          · rw [h1] at hval
            exact Bool.noConfusion hval
      rw [heq]
      refine isOpen_biUnion fun p _ => ?_
      show IsOpen ((fun S : mh_TreeCode => S.1 (mh_decode p)) ⁻¹' {false})
      exact IsOpen.preimage
        ((continuous_apply _).comp continuous_subtype_val) (isOpen_discrete _)
  · -- 形状或可比性已坏：码恒为 false
    have hconst : ∀ S : mh_TreeCode, mh_redCode S F = false := by
      intro S
      simp only [mh_redCode, decide_eq_false_iff_not]
      intro h
      apply hgood
      exact ⟨fun p hp => (h.1 p hp).1, h.2⟩
    cases b with
    | true =>
      have : (fun S : mh_TreeCode => mh_redCode S F) ⁻¹' {true} = ∅ := by
        ext S
        simp [hconst S]
      rw [this]
      exact isOpen_empty
    | false =>
      have : (fun S : mh_TreeCode => mh_redCode S F) ⁻¹' {false}
          = Set.univ := by
        ext S
        simp [hconst S]
      rw [this]
      exact isOpen_univ

/-- 归约正确性：S 良基 ⟺ W_{T(S)} ∈ LCMax。 -/
theorem mh_red_mem_LCMax_iff (S : mh_TreeCode) :
    mh_red S ∈ mh_LCMax ↔ mh_wf S.1 := by
  have hcode : mh_codeSet (mh_redCode S)
      = mh_transportW (mh_chainW (mh_Tpruned S)) := by
    ext F
    simp [mh_codeSet, mh_redCode, mh_transportW]
  have hhomeo : mh_Max ℕ (mh_codeSet (mh_redCode S))
      ≃ₜ mh_Branch (mh_Tpruned S) := by
    rw [hcode]
    exact (mh_transportHomeo _).trans
      (mh_chainHomeo _ (mh_root_Tnodes S.1)).symm
  show LocallyCompactSpace (mh_Max ℕ (mh_codeSet (mh_redCode S))) ↔ _
  rw [mh_homeo_locallyCompact_iff hhomeo,
    mh_branch_T_locallyCompact_iff]

/-- Π¹₁-完全 := 解析补集 + 从良基树集连续归约
（良基树集本身 Π¹₁-完全为 Kechris §27 外部定理，明示不证）。 -/
def mh_Pi11Complete (A : Set mh_HerCode) : Prop :=
  mh_IsAnalytic Aᶜ ∧ ∃ f : mh_TreeCode → mh_HerCode,
    Continuous f ∧ ∀ S, mh_wf S.1 ↔ f S ∈ A

/-- **Theorem 5**（§4）：LCMax Π¹₁-完全，上界经参数 `mh_h7`
（已在 MhMain.lean 证出代入，无接口版 `mh_LCMax_pi11Complete'`）。 -/
theorem mh_LCMax_pi11Complete
    (mh_h7 : ∀ W : mh_HerCode, W ∉ mh_LCMax ↔ ∃ c, mh_badBranch W.1 c) :
    mh_Pi11Complete mh_LCMax :=
  ⟨mh_compl_LCMax_analytic mh_h7, mh_red, mh_red_continuous,
    fun S => (mh_red_mem_LCMax_iff S).symm⟩

/-! ## §5：链构造实现任意 branch 空间 -/

/-- 任意含根 pruned 树的 branch 空间由链族实现（原文 §5 构造）。 -/
theorem mh_realize_branch (T : PrunedTree) (hroot : [] ∈ T.nodes) :
    ∃ W : mh_HerCode, ∅ ∈ mh_codeSet W.1 ∧
      Nonempty (mh_Max ℕ (mh_codeSet W.1)) ∧
      Nonempty (mh_Branch T ≃ₜ mh_Max ℕ (mh_codeSet W.1)) := by
  set code : Finset ℕ → Bool :=
    open Classical in
    fun F => decide (F.image mh_enc.symm ∈ mh_chainW T) with hcode
  have hher : IsHereditary (mh_codeSet code) := by
    intro F hF E hE
    simp only [mh_codeSet, hcode, decide_eq_true_eq, Set.mem_setOf_eq]
      at hF ⊢
    exact mh_chainW_hereditary _ _ hF _ (Finset.image_subset_image hE)
  have hcodeSet : mh_codeSet code = mh_transportW (mh_chainW T) := by
    ext F
    simp [mh_codeSet, hcode, mh_transportW]
  refine ⟨⟨code, hher⟩, ?_, ?_, ?_⟩
  · simp [mh_codeSet, hcode, mh_chainW]
  · rw [hcodeSet]
    obtain ⟨x, hxbranch, -⟩ := T.pruned [] hroot
    exact ⟨(mh_transportHomeo _).symm
      ((mh_chainHomeo T hroot) ⟨x, hxbranch⟩)⟩
  · rw [hcodeSet]
    exact ⟨(mh_chainHomeo T hroot).trans (mh_transportHomeo _).symm⟩

/-- 外部经典事实（原文 §5 引）：非空零维 Polish 空间同胚于
非空 pruned 树的 branch 集。此处具名明示，不假装证明。 -/
def mh_ext_zeroDimPolish : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [PolishSpace X],
    (∀ x : X, ∃ B : Set (Set X),
      (∀ U ∈ B, IsOpen U ∧ IsClosed U) ∧ (𝓝 x).HasBasis (· ∈ B) id) →
    Nonempty X →
    ∃ T : PrunedTree, T.nodes.Nonempty ∧ Nonempty (X ≃ₜ mh_Branch T)

/-- **§5**：非空零维 Polish 空间实现为极大成员空间
（外部事实 `mh_ext_zeroDimPolish` + 链构造）。 -/
theorem mh_zeroDimPolish_realized (hext : mh_ext_zeroDimPolish)
    (X : Type) [TopologicalSpace X] [PolishSpace X]
    (hzd : ∀ x : X, ∃ B : Set (Set X),
      (∀ U ∈ B, IsOpen U ∧ IsClosed U) ∧ (𝓝 x).HasBasis (· ∈ B) id)
    (hne : Nonempty X) :
    ∃ W : mh_HerCode, ∅ ∈ mh_codeSet W.1 ∧
      Nonempty (mh_Max ℕ (mh_codeSet W.1)) ∧
      Nonempty (X ≃ₜ mh_Max ℕ (mh_codeSet W.1)) := by
  obtain ⟨T, ⟨p, hp⟩, ⟨h⟩⟩ := hext X hzd hne
  have hroot : [] ∈ T.nodes := T.downward p hp [] List.nil_prefix
  obtain ⟨W, h1, h2, ⟨h3⟩⟩ := mh_realize_branch T hroot
  exact ⟨W, h1, h2, ⟨h.trans h3⟩⟩

/-- 空空间由空遗传族实现（原文 §5）。 -/
theorem mh_empty_realized :
    ∃ W : mh_HerCode, IsEmpty (mh_Max ℕ (mh_codeSet W.1)) := by
  refine ⟨⟨fun _ => false, ?_⟩, ⟨fun x => ?_⟩⟩
  · intro F hF
    simp [mh_codeSet] at hF
  · have h := x.2.1 ∅ (by simp)
    simp [mh_codeSet] at h

end MaximalHereditary
