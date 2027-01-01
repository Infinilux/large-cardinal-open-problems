/-
覆盖范围：原文 §§1–2 缺失部分 + §3 判据 (5) 的树侧准备。
Lemma 1（有限前缀可实现判据 (2)）、代码 c_M（式 (3)）、树 T_W 的有限
测试定义、Theorem 2（T_W 恰为极大元代码前缀集，M ↦ c_M 是 G^max 到
[T_W] 的同胚；T_W 做成 PrunedTree，空情形自动成立）。
局部紧判据 (5) 与 Theorem 4 在 LocalCompactness.lean。
与下半（MhComplexity / MhReduction）的接合在 MhMain.lean：两套 T_W
有限测试定义等价、原文 (7) `mh_h7` 证出，原接口假设已消去。
全篇外部引用仅两处具名明示：Kechris 良基树集 Π¹₁-完全
（`mh_Pi11Complete` 定义中）、§5 零维 Polish 表示
（`mh_ext_zeroDimPolish`）。
-/
import HereditaryFamilyTree
import Mathlib.Topology.LocallyConstant.Basic

open scoped Topology

namespace MaximalHereditary

/-- G^max：G W 的极大元集合（子空间取其 subtype）。 -/
def mh_max (W : Set (Finset ℕ)) : Set (ℕ → Bool) :=
  {x | Maximal (· ∈ G W) x}

theorem mh_mem_max {W : Set (Finset ℕ)} {x : ℕ → Bool} :
    x ∈ mh_max W ↔ Maximal (· ∈ G W) x := Iff.rfl

/-- 初始段单调性。 -/
theorem mh_initial_mono {x : ℕ → Bool} {a b : ℕ} (h : a ≤ b) :
    initial x a ⊆ initial x b := by
  intro n hn
  simp only [initial, Finset.mem_filter, Finset.mem_range] at hn ⊢
  exact ⟨lt_of_lt_of_le hn.1 h, hn.2⟩

/-- 初始段的截断：m ≤ d 时 initial x m = initial x d ∩ range m。 -/
theorem mh_initial_inter {x : ℕ → Bool} {m d : ℕ} (h : m ≤ d) :
    initial x m = initial x d ∩ Finset.range m := by
  ext n
  simp only [initial, Finset.mem_filter, Finset.mem_range, Finset.mem_inter]
  constructor
  · rintro ⟨hn, hx⟩; exact ⟨⟨lt_of_lt_of_le hn h, hx⟩, hn⟩
  · rintro ⟨⟨-, hx⟩, hn⟩; exact ⟨hn, hx⟩

theorem mh_mem_initial {x : ℕ → Bool} {n d : ℕ} :
    n ∈ initial x d ↔ n < d ∧ x n = true := by
  simp [initial]

/-- 有限集有上界。 -/
theorem mh_finset_bound (F : Finset ℕ) : ∃ k, ∀ n ∈ F, n < k :=
  ⟨F.sup id + 1, fun n hn => Nat.lt_succ_of_le (by simpa using Finset.le_sup (f := id) hn)⟩

/-! ## 极大元的有限阻碍 -/

/-- 翻转一位：把 x 在 n 处改成 true。 -/
def mh_flip (x : ℕ → Bool) (n : ℕ) : ℕ → Bool :=
  Function.update x n true

theorem mh_le_flip (x : ℕ → Bool) (n : ℕ) : x ≤ mh_flip x n := by
  intro i
  by_cases hi : i = n
  · subst hi; simp [mh_flip]
  · simp [mh_flip, Function.update_of_ne hi]

/-- 极大元 x 在 n∉x 处有有限阻碍：某 m 使 insert n (initial x m) ∉ W。
这是式 (3) 中 min 存在的理由。 -/
theorem mh_exists_obstruction {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {x : ℕ → Bool} (hx : Maximal (· ∈ G W) x) {n : ℕ} (hn : x n = false) :
    ∃ m, insert n (initial x m) ∉ W := by
  by_contra hcon
  push Not at hcon
  -- 若无阻碍，翻转后仍在 G W 中，与极大性矛盾。
  have hflip : mh_flip x n ∈ G W := by
    intro F hF
    obtain ⟨m, hm⟩ := mh_finset_bound F
    refine hW _ (hcon m) F (fun i hi => ?_)
    by_cases hin : i = n
    · subst hin; exact Finset.mem_insert_self i _
    · refine Finset.mem_insert_of_mem ?_
      rw [mh_mem_initial]
      refine ⟨hm i hi, ?_⟩
      have h := hF i hi
      simp only [mh_flip, Function.update_of_ne hin] at h
      exact h
  have hle := hx.2 hflip (mh_le_flip x n)
  have h := hle n
  simp only [mh_flip, Function.update_self, hn] at h
  exact (by decide : ¬ (true ≤ false)) h

/-- 阻碍向上单调：m 处被阻碍则更大处也被阻碍（遗传性）。 -/
theorem mh_obstruction_mono {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {x : ℕ → Bool} {n a b : ℕ} (h : a ≤ b)
    (ha : insert n (initial x a) ∉ W) : insert n (initial x b) ∉ W :=
  fun hb => ha (hW _ hb _ (Finset.insert_subset_insert n (mh_initial_mono h)))

/-! ## Lemma 1：有限前缀可实现判据 (2) -/

/-- **Lemma 1**：某极大元 M 有 M ∩ d = F，当且仅当存在有限 H ∈ W
满足 H ∩ d = F 且每个 e ∈ d ∖ F 被 H 阻碍（式 (2)）。 -/
theorem mh_lemma1 {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {d : ℕ} {F : Finset ℕ} (hF : F ⊆ Finset.range d) :
    (∃ M, Maximal (· ∈ G W) M ∧ initial M d = F) ↔
    ∃ H ∈ W, H ∩ Finset.range d = F ∧
      ∀ e < d, e ∉ F → insert e H ∉ W := by
  constructor
  · rintro ⟨M, hM, hMF⟩
    -- 每个 e ∈ d∖F 取阻碍长度 m_e，H 为 F 与诸 initial M m_e 之并。
    have hex : ∀ e, ∃ m, e < d → e ∉ F → insert e (initial M m) ∉ W := by
      intro e
      by_cases he : e < d ∧ e ∉ F
      · obtain ⟨m, hm⟩ := mh_exists_obstruction hW hM (x := M) (n := e) (by
          by_contra hne
          have hMe : M e = true := by cases h : M e with
            | false => exact absurd h hne
            | true => rfl
          exact he.2 (hMF ▸ mh_mem_initial.mpr ⟨he.1, hMe⟩))
        exact ⟨m, fun _ _ => hm⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ he⟩
    choose m hm using hex
    refine ⟨F ∪ (Finset.range d \ F).biUnion (fun e => initial M (m e)), ?_, ?_, ?_⟩
    · -- H 的元素在 M 中皆为 true，故 H ∈ W。
      refine hM.1 _ (fun i hi => ?_)
      simp only [Finset.mem_union, Finset.mem_biUnion] at hi
      rcases hi with hi | ⟨e, -, hi⟩
      · have hid : i < d := Finset.mem_range.mp (hF hi)
        exact (mh_mem_initial.mp (hMF ▸ hi)).2
      · exact (mh_mem_initial.mp hi).2
    · ext i
      simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · rintro ⟨hi | ⟨e, -, hi⟩, hid⟩
        · exact hi
        · exact hMF ▸ mh_mem_initial.mpr ⟨hid, (mh_mem_initial.mp hi).2⟩
      · intro hi
        exact ⟨Or.inl hi, Finset.mem_range.mp (hF hi)⟩
    · intro e hed heF hins
      have he : e ∈ Finset.range d \ F := by
        simp [Finset.mem_sdiff, hed, heF]
      refine hm e hed heF (hW _ hins _ ?_)
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_insert_self i _
      · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
        exact Finset.mem_biUnion.mpr ⟨e, he, hi⟩
  · rintro ⟨H, hH, hHF, hblock⟩
    -- 把 H 的示性函数扩成极大元；阻碍测试挡住 d∖F 的元素。
    obtain ⟨M, hle, hM⟩ := exists_maximal_extension
      ((indicator_mem_G_iff hW H).mpr hH)
    refine ⟨M, hM, ?_⟩
    ext i
    rw [mh_mem_initial]
    constructor
    · rintro ⟨hid, hiM⟩
      by_contra hiF
      refine hblock i hid hiF (hM.1 _ (fun j hj => ?_))
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hiM
      · have h := hle j
        simp only [hj, decide_true] at h
        exact le_antisymm le_top h
    · intro hiF
      have hid : i < d := Finset.mem_range.mp (hF hiF)
      refine ⟨hid, ?_⟩
      have hiH : i ∈ H := by
        have : i ∈ H ∩ Finset.range d := hHF ▸ hiF
        exact (Finset.mem_inter.mp this).1
      have h := hle i
      simp only [hiH, decide_true] at h
      exact le_antisymm le_top h

/-! ## 代码 c_M（式 (3)） -/

/-- 最小阻碍长度 min{m : (M∩m)∪{n} ∉ W}。noncomputable：sInf 取最小元
需经典逻辑；极大元在 n∉M 时集合非空（mh_exists_obstruction）。 -/
noncomputable def mh_obs (W : Set (Finset ℕ)) (x : ℕ → Bool) (n : ℕ) : ℕ :=
  sInf {m | insert n (initial x m) ∉ W}

/-- 代码 c_M（式 (3)）：n∈M 时 0，否则 1+最小阻碍长度。
noncomputable 仅因 mh_obs。 -/
noncomputable def mh_code (W : Set (Finset ℕ)) (x : ℕ → Bool) (n : ℕ) : ℕ :=
  if x n then 0 else mh_obs W x n + 1

theorem mh_code_of_true {W : Set (Finset ℕ)} {x : ℕ → Bool} {n : ℕ}
    (h : x n = true) : mh_code W x n = 0 := by simp [mh_code, h]

theorem mh_code_of_false {W : Set (Finset ℕ)} {x : ℕ → Bool} {n : ℕ}
    (h : x n = false) : mh_code W x n = mh_obs W x n + 1 := by
  simp [mh_code, h]

/-- 极大元处 mh_obs 的规格：该长度被阻碍、更小长度皆不被阻碍。 -/
theorem mh_obs_spec {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {x : ℕ → Bool} (hx : Maximal (· ∈ G W) x) {n : ℕ} (hn : x n = false) :
    insert n (initial x (mh_obs W x n)) ∉ W ∧
    ∀ m < mh_obs W x n, insert n (initial x m) ∈ W := by
  obtain ⟨m₀, hm₀⟩ := mh_exists_obstruction hW hx hn
  refine ⟨by simpa [mh_obs] using Nat.sInf_mem (s := {m | insert n (initial x m) ∉ W}) ⟨m₀, hm₀⟩, fun m hm => ?_⟩
  by_contra hnot
  exact absurd (Nat.sInf_le (s := {m | insert n (initial x m) ∉ W}) hnot) (not_le.mpr hm)

theorem mh_code_eq_zero_iff {W : Set (Finset ℕ)} {x : ℕ → Bool} {n : ℕ} :
    mh_code W x n = 0 ↔ x n = true := by
  cases h : x n with
  | true => simp [mh_code_of_true h]
  | false => simp [mh_code_of_false h]

/-- 由阻碍测试定 mh_obs：m 被阻碍且更小处皆不被阻碍，则 obs = m
（原文：只查 m-1 即可，靠遗传性；这里用全称版，应用时由 m-1 推出）。 -/
theorem mh_obs_eq_of {W : Set (Finset ℕ)} {x : ℕ → Bool} {n m : ℕ}
    (hm : insert n (initial x m) ∉ W)
    (hlt : ∀ k < m, insert n (initial x k) ∈ W) :
    mh_obs W x n = m := by
  refine le_antisymm (Nat.sInf_le (s := {m | insert n (initial x m) ∉ W}) hm) ?_
  by_contra hlt'
  push Not at hlt'
  exact absurd (hlt (mh_obs W x n) hlt')
    (by simpa [mh_obs] using Nat.sInf_mem (s := {m | insert n (initial x m) ∉ W}) ⟨m, hm⟩)

/-- 代码的后继规格（正向）：code = m+1 时 n∉x、m 被阻碍、更小处不被。 -/
theorem mh_code_succ_spec {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {x : ℕ → Bool} (hx : Maximal (· ∈ G W) x) {n m : ℕ}
    (h : mh_code W x n = m + 1) :
    x n = false ∧ insert n (initial x m) ∉ W ∧
    ∀ k < m, insert n (initial x k) ∈ W := by
  have hn : x n = false := by
    cases hxn : x n with
    | false => rfl
    | true => rw [mh_code_of_true hxn] at h; omega
  have hobs : mh_obs W x n = m := by
    have := mh_code_of_false (W := W) hn; omega
  obtain ⟨h1, h2⟩ := mh_obs_spec hW hx hn
  exact ⟨hn, hobs ▸ h1, hobs ▸ h2⟩

/-! ## 树 T_W 的有限测试定义 -/

/-- d(p) = max(k, max{p(n)-1 : n<k})（原文只对 p(n)>0 取，p(n)=0 时
p(n)-1=0 不影响 max）。 -/
def mh_bound (p : List ℕ) : ℕ :=
  p.length ⊔ (Finset.range p.length).sup (fun n => p.getD n 0 - 1)

theorem mh_length_le_bound (p : List ℕ) : p.length ≤ mh_bound p :=
  le_sup_left

theorem mh_sub_one_le_bound {p : List ℕ} {n : ℕ} (hn : n < p.length) :
    p.getD n 0 - 1 ≤ mh_bound p :=
  le_sup_right.trans' (Finset.le_sup (f := fun n => p.getD n 0 - 1) (Finset.mem_range.mpr hn))

/-- p ∈ T_W 的有限测试：存在 F ⊆ d(p) 与有限 H ∈ W 满足原文三组测试。 -/
def mh_inTree (W : Set (Finset ℕ)) (p : List ℕ) : Prop :=
  ∃ F H : Finset ℕ, H ∈ W ∧ H ∩ Finset.range (mh_bound p) = F ∧
    (∀ e < mh_bound p, e ∉ F → insert e H ∉ W) ∧
    (∀ n < p.length, (p.getD n 0 = 0 ↔ n ∈ F)) ∧
    ∀ n < p.length, ∀ m, p.getD n 0 = m + 1 →
      insert n (F ∩ Finset.range m) ∉ W ∧
      (0 < m → insert n (F ∩ Finset.range (m - 1)) ∈ W)

/-- Theorem 2 的 ⊇ 向：极大元代码的每个有限前缀都在 T_W 中。
取 F = M ∩ d(p)，Lemma 1 给 H，其余测试由式 (3) 得。 -/
theorem mh_prefix_inTree {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {M : ℕ → Bool} (hM : Maximal (· ∈ G W) M) (k : ℕ) :
    mh_inTree W (branchPrefix (mh_code W M) k) := by
  set p := branchPrefix (mh_code W M) k with hp
  have hlen : p.length = k := prefix_length _ _
  have hget : ∀ n < k, p.getD n 0 = mh_code W M n :=
    fun n hn => branchPrefix_getD _ hn
  obtain ⟨H, hH, hHF, hblock⟩ := (mh_lemma1 hW (d := mh_bound p)
    (F := initial M (mh_bound p)) (fun i hi =>
      Finset.mem_range.mpr (mh_mem_initial.mp hi).1)).mp ⟨M, hM, rfl⟩
  refine ⟨initial M (mh_bound p), H, hH, hHF, hblock, ?_, ?_⟩
  · intro n hn
    rw [hlen] at hn
    rw [hget n hn, mh_code_eq_zero_iff, mh_mem_initial]
    have hkb := mh_length_le_bound p
    exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
  · intro n hn m hm
    rw [hlen] at hn
    rw [hget n hn] at hm
    obtain ⟨-, hobs, hlt⟩ := mh_code_succ_spec hW hM hm
    have hmb : m ≤ mh_bound p := by
      have h := mh_sub_one_le_bound (p := p) (by rw [hlen]; exact hn)
      rw [hget n hn, hm] at h; omega
    have hF : ∀ j ≤ mh_bound p,
        initial M (mh_bound p) ∩ Finset.range j = initial M j :=
      fun j hj => (mh_initial_inter hj).symm
    refine ⟨hF m hmb ▸ hobs, fun hm0 => ?_⟩
    rw [hF (m - 1) (le_trans (Nat.sub_le m 1) hmb)]
    exact hlt (m - 1) (by omega)

/-- Theorem 2 的 ⊆ 向：T_W 的每个节点都是某极大元代码的前缀。
有限测试经 Lemma 1 给极大元 M（M∩d(p)=F），再核代码逐坐标一致。 -/
theorem mh_inTree_exists {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {p : List ℕ} (hp : mh_inTree W p) :
    ∃ M, Maximal (· ∈ G W) M ∧ branchPrefix (mh_code W M) p.length = p := by
  obtain ⟨F, H, hH, hHF, hblock, hzero, hsucc⟩ := hp
  have hFsub : F ⊆ Finset.range (mh_bound p) := by
    intro i hi
    have : i ∈ H ∩ Finset.range (mh_bound p) := hHF ▸ hi
    exact (Finset.mem_inter.mp this).2
  obtain ⟨M, hM, hMF⟩ := (mh_lemma1 hW hFsub).mpr ⟨H, hH, hHF, hblock⟩
  refine ⟨M, hM, ?_⟩
  have hcoord : ∀ n < p.length, mh_code W M n = p.getD n 0 := by
    intro n hn
    have hnb : n < mh_bound p := lt_of_lt_of_le hn (mh_length_le_bound p)
    cases hpn : p.getD n 0 with
    | zero =>
      have hnF : n ∈ F := (hzero n hn).mp hpn
      exact mh_code_of_true (mh_mem_initial.mp (hMF ▸ hnF)).2
    | succ m =>
      have hnF : n ∉ F := fun h => by
        have := (hzero n hn).mpr h; omega
      have hnM : M n = false := by
        cases h : M n with
        | false => rfl
        | true => exact absurd (hMF ▸ mh_mem_initial.mpr ⟨hnb, h⟩) hnF
      obtain ⟨hobs, hpred⟩ := hsucc n hn m hpn
      have hmb : m ≤ mh_bound p := by
        have h := mh_sub_one_le_bound hn
        rw [hpn] at h; omega
      have hF : ∀ j ≤ mh_bound p, F ∩ Finset.range j = initial M j := by
        intro j hj; rw [← hMF]; exact (mh_initial_inter hj).symm
      rw [mh_code_of_false hnM, mh_obs_eq_of (hF m hmb ▸ hobs) (fun k hk => ?_)]
      -- k < m 处：initial M k ⊆ initial M (m-1)，遗传性给 ∈ W。
      have hm0 : 0 < m := by omega
      refine hW _ (hF (m - 1) (le_trans (Nat.sub_le m 1) hmb) ▸ hpred hm0) _
        (Finset.insert_subset_insert n (mh_initial_mono (by omega)))
  apply List.ext_getElem
  · rw [prefix_length]
  · intro i hi1 hi2
    rw [prefix_length] at hi1
    rw [prefix_getElem _ hi1, hcoord i hi1]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]

/-! ## T_W 作为 PrunedTree 与 Theorem 2 -/

/-- 坐标在 K 以下一致则更小初始段相同（局部常值性的关键）。 -/
theorem mh_initial_eq_of_agree {x y : ℕ → Bool} {j K : ℕ} (hj : j ≤ K)
    (h : ∀ i < K, x i = y i) : initial x j = initial y j := by
  ext i
  simp only [mh_mem_initial]
  exact ⟨fun ⟨hi, hx⟩ => ⟨hi, by rw [← h i (lt_of_lt_of_le hi hj)]; exact hx⟩,
    fun ⟨hi, hy⟩ => ⟨hi, by rw [h i (lt_of_lt_of_le hi hj)]; exact hy⟩⟩

/-- 树 T_W：节点集为有限测试集。向下封闭与剪枝性都由 Theorem 2 的
两个方向得；G 为空时节点集为空、两条性质空真（原文：无根）。 -/
def mh_tree (W : Set (Finset ℕ)) (hW : IsHereditary W) : PrunedTree where
  nodes := {p | mh_inTree W p}
  downward := by
    intro q hq p hpq
    obtain ⟨M, hM, hMq⟩ := mh_inTree_exists hW hq
    have heq : branchPrefix (mh_code W M) p.length = p := by
      refine prefix_eq_of_length ?_ hpq (by rw [prefix_length])
      rw [← hMq]
      exact prefix_prefix _ hpq.length_le
    rw [← heq]
    exact mh_prefix_inTree hW hM _
  pruned := by
    intro p hp
    obtain ⟨M, hM, hMp⟩ := mh_inTree_exists hW hp
    exact ⟨mh_code W M, fun k => mh_prefix_inTree hW hM k, hMp⟩

/-- 式 (4)：T_W 恰为极大元代码的有限前缀集。 -/
theorem mh_tree_eq_prefixes {W : Set (Finset ℕ)} (hW : IsHereditary W) :
    (mh_tree W hW).nodes =
      {p | ∃ M, Maximal (· ∈ G W) M ∧ ∃ k, p = branchPrefix (mh_code W M) k} := by
  ext p
  constructor
  · intro hp
    obtain ⟨M, hM, hMp⟩ := mh_inTree_exists hW hp
    exact ⟨M, hM, p.length, hMp.symm⟩
  · rintro ⟨M, hM, k, rfl⟩
    exact mh_prefix_inTree hW hM k

/-- 空情形：T_W 为空当且仅当无极大元（特别 G 空时）。 -/
theorem mh_tree_nodes_empty_iff {W : Set (Finset ℕ)} (hW : IsHereditary W) :
    (mh_tree W hW).nodes = ∅ ↔ ¬ ∃ M, Maximal (· ∈ G W) M := by
  constructor
  · intro hempty ⟨M, hM⟩
    have : branchPrefix (mh_code W M) 0 ∈ (mh_tree W hW).nodes :=
      mh_prefix_inTree hW hM 0
    rw [hempty] at this
    exact this
  · intro hnone
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    obtain ⟨M, hM, -⟩ := mh_inTree_exists hW hp
    exact hnone ⟨M, hM⟩

/-- 分支集 [T_W]。 -/
def mh_branch (W : Set (Finset ℕ)) (hW : IsHereditary W) : Set (ℕ → ℕ) :=
  {c | ∀ k, branchPrefix c k ∈ (mh_tree W hW).nodes}

theorem mh_branch_eq_cylinder {W : Set (Finset ℕ)} (hW : IsHereditary W) :
    mh_branch W hW = cylinder (mh_tree W hW) [] := by
  ext c
  simp [mh_branch, cylinder, branchPrefix]

/-- 分支的有限前缀由某极大元代码实现（逐坐标版）。 -/
theorem mh_branch_prefix_exists {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {c : ℕ → ℕ} (hc : c ∈ mh_branch W hW) (k : ℕ) :
    ∃ M, Maximal (· ∈ G W) M ∧ ∀ n < k, mh_code W M n = c n := by
  obtain ⟨M, hM, hMpre⟩ := mh_inTree_exists hW (hc k)
  refine ⟨M, hM, fun n hn => ?_⟩
  have h1 := branchPrefix_getD (mh_code W M) hn
  have h2 := branchPrefix_getD c hn
  rw [prefix_length] at hMpre
  rw [hMpre] at h1
  rw [h1] at h2
  exact h2

/-- 每条分支 c 都是极大元 M={n:c(n)=0} 的代码（Theorem 2 后半）。 -/
theorem mh_branch_exists {W : Set (Finset ℕ)} (hW : IsHereditary W)
    {c : ℕ → ℕ} (hc : c ∈ mh_branch W hW) :
    Maximal (· ∈ G W) (fun n => decide (c n = 0)) ∧
    mh_code W (fun n => decide (c n = 0)) = c := by
  set M₀ : ℕ → Bool := fun n => decide (c n = 0) with hM₀
  have hM₀true : ∀ n, M₀ n = true ↔ c n = 0 := fun n => by
    simp [hM₀]
  -- M₀ ∈ G：有限子集被某极大元实现。
  have hG : M₀ ∈ G W := by
    intro F hF
    obtain ⟨k, hk⟩ := mh_finset_bound F
    obtain ⟨M, hM, hagree⟩ := mh_branch_prefix_exists hW hc k
    refine hM.1 F (fun n hn => ?_)
    rw [← mh_code_eq_zero_iff, hagree n (hk n hn)]
    exact (hM₀true n).mp (hF n hn)
  -- M₀ 极大：c(n)=m+1 时有限阻碍挡住把 n 加入。
  have hmax : Maximal (· ∈ G W) M₀ := by
    refine ⟨hG, fun {y} hy hle n => ?_⟩
    cases hyn : y n with
    | false => simp
    | true =>
      have hcn : c n = 0 := by
        by_contra hne
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        obtain ⟨M, hM, hagree⟩ := mh_branch_prefix_exists hW hc (n + m + 1)
        obtain ⟨-, hobs, -⟩ := mh_code_succ_spec hW hM
          (by rw [hagree n (by omega)]; exact hm)
        refine hobs (hy _ (fun j hj => ?_))
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hyn
        · have hjM : M j = true := (mh_mem_initial.mp hj).2
          have hjm : j < m := (mh_mem_initial.mp hj).1
          have hcj : c j = 0 := by
            rw [← hagree j (by omega), mh_code_eq_zero_iff]
            exact hjM
          have h := hle j
          rw [(hM₀true j).mpr hcj] at h
          exact le_antisymm le_top h
      rw [(hM₀true n).mpr hcn]
  refine ⟨hmax, funext fun n => ?_⟩
  cases hcn : c n with
  | zero => rw [mh_code_of_true ((hM₀true n).mpr hcn)]
  | succ m =>
    have hnM₀ : M₀ n = false := by
      cases h : M₀ n with
      | false => rfl
      | true => rw [(hM₀true n).mp h] at hcn; omega
    obtain ⟨M, hM, hagree⟩ := mh_branch_prefix_exists hW hc (n + m + 1)
    obtain ⟨-, hobs, hlt⟩ := mh_code_succ_spec hW hM
      (by rw [hagree n (by omega)]; exact hcn)
    have hinit : ∀ j ≤ m, initial M₀ j = initial M j := by
      intro j hj
      ext i
      simp only [mh_mem_initial]
      refine ⟨fun ⟨hi, h⟩ => ⟨hi, ?_⟩, fun ⟨hi, h⟩ => ⟨hi, ?_⟩⟩
      · rw [← mh_code_eq_zero_iff, hagree i (by omega)]
        exact (hM₀true i).mp h
      · refine (hM₀true i).mpr ?_
        rw [← hagree i (by omega), mh_code_eq_zero_iff]
        exact h
    rw [mh_code_of_false hnM₀,
      mh_obs_eq_of (hinit m le_rfl ▸ hobs)
        (fun k hk => hinit k (le_of_lt hk) ▸ hlt k hk)]

/-- 代码坐标局部常值：值 0 只看第 n 位，值 m+1 只看前 m 位与第 n 位
（原文 Theorem 2 末段）。 -/
theorem mh_continuous_code_coord {W : Set (Finset ℕ)} (hW : IsHereditary W)
    (n : ℕ) :
    Continuous (fun M : mh_max W => mh_code W M.1 n) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr fun M0 => ?_)
  set K := max (n + 1) (mh_obs W M0.1 n + 1) with hK
  have hUopen : IsOpen {M : mh_max W | ∀ i < K, M.1 i = M0.1 i} := by
    have heq : {M : mh_max W | ∀ i < K, M.1 i = M0.1 i}
        = ⋂ i ∈ Finset.range K, {M : mh_max W | M.1 i = M0.1 i} := by
      ext M
      simp [Finset.mem_range]
    rw [heq]
    refine isOpen_biInter_finset (fun i _ => ?_)
    have hcont : Continuous (fun M : mh_max W => M.1 i) :=
      (continuous_apply i).comp continuous_subtype_val
    show IsOpen ((fun M : mh_max W => M.1 i) ⁻¹' {M0.1 i})
    exact (isOpen_discrete {M0.1 i}).preimage hcont
  filter_upwards [hUopen.mem_nhds (fun i _ => rfl)] with M hM
  have hnK : n < K := lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _)
  cases h0 : M0.1 n with
  | true => rw [mh_code_of_true (by rw [hM n hnK]; exact h0),
      mh_code_of_true h0]
  | false =>
    have hnM : M.1 n = false := by rw [hM n hnK]; exact h0
    obtain ⟨hobs, hlt⟩ := mh_obs_spec hW M0.2 h0
    have hinit : ∀ j ≤ mh_obs W M0.1 n, initial M.1 j = initial M0.1 j :=
      fun j hj => mh_initial_eq_of_agree
        (le_trans hj (Nat.le_of_succ_le (le_max_right _ _))) hM
    rw [mh_code_of_false hnM, mh_code_of_false h0,
      mh_obs_eq_of (hinit _ le_rfl ▸ hobs)
        (fun k hk => hinit k (le_of_lt hk) ▸ hlt k hk)]

/-- **Theorem 2**：M ↦ c_M 是 G^max 到 [T_W] 的同胚。
noncomputable 仅因代码 mh_code。 -/
noncomputable def mh_homeomorph (W : Set (Finset ℕ)) (hW : IsHereditary W) :
    mh_max W ≃ₜ mh_branch W hW where
  toFun M := ⟨mh_code W M.1, fun k => mh_prefix_inTree hW M.2 k⟩
  invFun c := ⟨fun n => decide (c.1 n = 0), (mh_branch_exists hW c.2).1⟩
  left_inv M := by
    apply Subtype.ext
    funext n
    cases h : M.1 n with
    | true => simp [mh_code_of_true h]
    | false => simp [mh_code_of_false h]
  right_inv c := Subtype.ext (mh_branch_exists hW c.2).2
  continuous_toFun :=
    Continuous.subtype_mk (continuous_pi fun n => mh_continuous_code_coord hW n) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun n =>
      (continuous_of_discreteTopology (f := fun v : ℕ => decide (v = 0))).comp
        ((continuous_apply n).comp continuous_subtype_val)

end MaximalHereditary
