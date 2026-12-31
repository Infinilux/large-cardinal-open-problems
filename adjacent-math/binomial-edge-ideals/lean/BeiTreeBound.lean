import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# 二项式边理想：满 d 叉树 v 数的组合下界（原文 §3）

原文 `FullAryTreeVNumber.md` §3：高度 n 的满 d 叉树（d ≥ 2）中，
任一极小素理想处分离子的列支撑 B 与割集 S 满足支撑约束 (3)
（原文 §2 引理 A、B 证明；本文件以假设形式取用，不重证代数部分）：

* 每个 s ∈ S 至少有两个 S 外邻居（割集定义）；
* 每个 s ∈ S 至少有两个 B 中邻居（引理 B）；
* 每个 v ∉ S ∪ B 至多一个 S 外邻居（引理 A 化简后）。

则 B 必须交每个底部 cherry（深度 n-1 的根及其叶孩子）与每个
深度 n-4, n-7, … 处的高度二块；这些块两两不交，数目为
∑_{n-1-3j ≥ 0} d^{n-1-3j}，故 |B| 不小于该和，分离子次数亦然。

未做：§1 分离子/割集代数预备、§2 引理 A、B 本身（限制观察的
多项式论证）、§4 显式分离子构造与上界、v 数公式的等号组装。
注：约束 (3) 本身已够推出下界，原文 B ∩ S = ∅ 在此步未用到，
故未列入假设（最弱强度）。
-/

namespace Bei

/-- 高度 n 的满 d 叉树顶点：深度 r ≤ n 与从根出发的路径标号。 -/
abbrev bei_Vtx (d n : ℕ) := Σ r : Fin (n + 1), Fin r.val → Fin d

/-- 顶点深度。 -/
def bei_depth {d n : ℕ} (v : bei_Vtx d n) : ℕ := v.1.val

/-- 孩子：路径末端追加标号 a。 -/
def bei_child {d n : ℕ} (v : bei_Vtx d n) (a : Fin d) (h : bei_depth v < n) :
    bei_Vtx d n :=
  ⟨⟨bei_depth v + 1, by omega⟩, Fin.snoc v.2 a⟩

/-- 父亲集合（至多一点；根处为空）。 -/
def bei_parent {d n : ℕ} (v : bei_Vtx d n) : Finset (bei_Vtx d n) :=
  if h : 0 < bei_depth v then
    {⟨⟨bei_depth v - 1, by show v.1.val - 1 < n + 1; have := v.1.2; omega⟩,
      fun i => v.2 ⟨i.val, by show i.val < bei_depth v; have hi : i.val < bei_depth v - 1 := i.2; omega⟩⟩}
  else ∅

/-- 孩子集合（叶处为空）。 -/
def bei_children {d n : ℕ} (v : bei_Vtx d n) : Finset (bei_Vtx d n) :=
  if h : bei_depth v < n then Finset.univ.image (fun a => bei_child v a h)
  else ∅

/-- 邻居集：父亲与孩子。 -/
def bei_nb {d n : ℕ} (v : bei_Vtx d n) : Finset (bei_Vtx d n) :=
  bei_parent v ∪ bei_children v

theorem bei_depth_child {d n : ℕ} (v : bei_Vtx d n) (a : Fin d)
    (h : bei_depth v < n) : bei_depth (bei_child v a h) = bei_depth v + 1 := rfl

/-- 孩子在邻居集中。 -/
theorem bei_child_mem_nb {d n : ℕ} (v : bei_Vtx d n) (a : Fin d)
    (h : bei_depth v < n) : bei_child v a h ∈ bei_nb v := by
  simp [bei_nb, bei_children, h]

/-- 同一父亲的孩子由标号唯一决定。 -/
theorem bei_child_inj {d n : ℕ} {v : bei_Vtx d n} {a b : Fin d}
    {h h' : bei_depth v < n} (e : bei_child v a h = bei_child v b h') : a = b := by
  have e2 : Fin.snoc v.2 a = Fin.snoc v.2 b := eq_of_heq (α := Fin (bei_depth v + 1) → Fin d) (Sigma.mk.inj_iff.mp e).2
  have h3 := congrFun e2 (Fin.last v.1.val)
  have h4 : Fin.snoc (α := fun _ => Fin d) v.2 a (Fin.last v.1.val) = a :=
    Fin.snoc_last (α := fun _ => Fin d) a v.2
  have h5 : Fin.snoc (α := fun _ => Fin d) v.2 b (Fin.last v.1.val) = b :=
    Fin.snoc_last (α := fun _ => Fin d) b v.2
  exact h4.symm.trans (h3.trans h5)

/-- 父亲集合至多一点。 -/
theorem bei_parent_card_le {d n : ℕ} (v : bei_Vtx d n) :
    (bei_parent v).card ≤ 1 := by
  unfold bei_parent; split <;> simp

/-- 邻居要么是父亲，要么是孩子。 -/
theorem bei_mem_nb {d n : ℕ} {v u : bei_Vtx d n} (hu : u ∈ bei_nb v) :
    u ∈ bei_parent v ∨ ∃ a h, u = bei_child v a h := by
  rcases Finset.mem_union.mp hu with h | h
  · exact Or.inl h
  · right
    unfold bei_children at h
    split at h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp h
      exact ⟨a, ‹_›, rfl⟩
    · simp at h

/-- 孩子的父亲就是原顶点。 -/
theorem bei_parent_child {d n : ℕ} (v : bei_Vtx d n) (a : Fin d)
    (h : bei_depth v < n) : bei_parent (bei_child v a h) = {v} := by
  obtain ⟨⟨r, hr⟩, f⟩ := v
  show (if _ : 0 < r + 1 then
      ({⟨⟨r, by omega⟩, fun i => Fin.snoc (α := fun _ => Fin d) f a
        ⟨i.val, by show i.val < r + 1; have hi : i.val < r := i.2; omega⟩⟩} :
        Finset (bei_Vtx d n)) else ∅) = {⟨⟨r, hr⟩, f⟩}
  rw [dif_pos (by omega : 0 < r + 1)]
  congr 2
  funext i
  show Fin.snoc (α := fun _ => Fin d) f a ⟨i.val, _⟩ = f i
  exact Fin.snoc_castSucc (α := fun _ => Fin d) a f i

/-- 路径延拓：w 的路径以 v 的路径为前缀。 -/
def bei_ext {d n : ℕ} (v w : bei_Vtx d n) : Prop :=
  ∀ i (hi : i < bei_depth v) (hw : i < bei_depth w),
    w.2 ⟨i, hw⟩ = v.2 ⟨i, hi⟩

theorem bei_ext_refl {d n : ℕ} (v : bei_Vtx d n) : bei_ext v v :=
  fun _ _ _ => rfl

/-- 孩子延拓父亲。 -/
theorem bei_ext_child {d n : ℕ} (v : bei_Vtx d n) (a : Fin d)
    (h : bei_depth v < n) : bei_ext v (bei_child v a h) := by
  intro i hi _
  show Fin.snoc (α := fun _ => Fin d) v.2 a ⟨i, _⟩ = v.2 ⟨i, hi⟩
  exact Fin.snoc_castSucc (α := fun _ => Fin d) a v.2 ⟨i, hi⟩

/-- 延拓传递。 -/
theorem bei_ext_trans {d n : ℕ} {u v w : bei_Vtx d n}
    (h₁ : bei_ext u v) (h₂ : bei_ext v w) (h : bei_depth u ≤ bei_depth v) :
    bei_ext u w := by
  intro i hi hw
  rw [h₂ i (by omega) hw, h₁ i hi (by omega)]

/-- 块的高度：cherry 为 1，其余高度二块为 2。 -/
def bei_h {n : ℕ} (r : ℕ) : ℕ := if r = n - 1 then 1 else 2

/-- 以 v 为根的块：延拓 v 且深度不超过 bei_h。 -/
def bei_block {d n : ℕ} (v : bei_Vtx d n) : Set (bei_Vtx d n) :=
  {w | bei_depth v ≤ bei_depth w ∧ bei_depth w ≤ bei_depth v + bei_h (n := n) (bei_depth v)
    ∧ bei_ext v w}

/-- 块根深度集 {n-1, n-4, n-7, …}。 -/
def bei_depths (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun r => (n - 1 - r) % 3 = 0)

/-- 孩子在块中。 -/
theorem bei_child_mem_block {d n : ℕ} (v : bei_Vtx d n) (a : Fin d)
    (h : bei_depth v < n) : bei_child v a h ∈ bei_block v := by
  simp only [bei_block, Set.mem_setOf_eq]
  refine ⟨by rw [bei_depth_child]; omega, ?_, bei_ext_child v a h⟩
  rw [bei_depth_child]
  unfold bei_h; split <;> omega

/-- 高度二块中孙子在块中。 -/
theorem bei_grandchild_mem_block {d n : ℕ} {v : bei_Vtx d n}
    (hr : bei_depth v ≠ n - 1) (a b : Fin d)
    (h : bei_depth v < n) (h' : bei_depth (bei_child v a h) < n) :
    bei_child (bei_child v a h) b h' ∈ bei_block v := by
  simp only [bei_block, Set.mem_setOf_eq]
  refine ⟨by rw [bei_depth_child, bei_depth_child]; omega, ?_,
    bei_ext_trans (bei_ext_child v a h) (bei_ext_child _ b h')
      (by rw [bei_depth_child]; omega)⟩
  rw [bei_depth_child, bei_depth_child]
  unfold bei_h; rw [if_neg hr]

/-- 核心一步（原文 §3）：满足支撑约束 (3) 时，每块交 B。 -/
theorem bei_block_meets {d n : ℕ} (hd : 2 ≤ d) {S B : Finset (bei_Vtx d n)}
    (hcut : ∀ s ∈ S, 2 ≤ (bei_nb s \ S).card)
    (hB : ∀ s ∈ S, 2 ≤ (bei_nb s ∩ B).card)
    (hU : ∀ v, v ∉ S → v ∉ B → (bei_nb v \ S).card ≤ 1)
    {v : bei_Vtx d n} (hv : bei_depth v ∈ bei_depths n) :
    ∃ w ∈ bei_block v, w ∈ B := by
  by_contra hcon
  push Not at hcon
  -- 块根深度 r < n 且 r ≡ n-1 (mod 3)
  have hr : bei_depth v < n ∧ (n - 1 - bei_depth v) % 3 = 0 := by
    simpa [bei_depths] using hv
  have hvB : v ∉ B := hcon v ⟨le_rfl, by unfold bei_h; split <;> omega,
    bei_ext_refl v⟩
  -- 孩子均不在 B 中
  have hchildB : ∀ a, bei_child v a hr.1 ∉ B :=
    fun a => hcon _ (bei_child_mem_block v a hr.1)
  by_cases hvS : v ∈ S
  · -- v ∈ S：B 中邻居只能是父亲，至多一个，与引理 B 矛盾
    have hsub : bei_nb v ∩ B ⊆ bei_parent v := by
      intro u hu
      rcases bei_mem_nb (Finset.mem_inter.mp hu).1 with h | ⟨a, h, rfl⟩
      · exact h
      · exact absurd (Finset.mem_inter.mp hu).2 (hchildB a)
    have := Finset.card_le_card hsub
    have := bei_parent_card_le v
    have := hB v hvS
    omega
  · -- v ∈ U：至多一个 S 外邻居
    have hU' := hU v hvS hvB
    -- 两个不同标号的孩子
    obtain ⟨a, b, hab⟩ : ∃ a b : Fin d, a ≠ b :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    by_cases hcherry : bei_depth v = n - 1
    · -- cherry：孩子是叶，不能在割集中，故两个孩子都是 S 外邻居
      have hleaf : ∀ c : Fin d, bei_child v c hr.1 ∉ S := by
        intro c hc
        have hsub : bei_nb (bei_child v c hr.1) \ S ⊆
            bei_parent (bei_child v c hr.1) := by
          intro u hu
          rcases bei_mem_nb (Finset.mem_sdiff.mp hu).1 with h | ⟨e, he, rfl⟩
          · exact h
          · rw [bei_depth_child] at he; omega
        have h1 := Finset.card_le_card hsub
        have h2 := bei_parent_card_le (bei_child v c hr.1)
        have h3 := hcut _ hc
        omega
      have hsub : ({bei_child v a hr.1, bei_child v b hr.1} : Finset _) ⊆
          bei_nb v \ S := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;>
          exact Finset.mem_sdiff.mpr ⟨bei_child_mem_nb v _ hr.1, hleaf _⟩
      have hcard : ({bei_child v a hr.1, bei_child v b hr.1} :
          Finset (bei_Vtx d n)).card = 2 := by
        rw [Finset.card_pair]
        exact fun e => hab (bei_child_inj e)
      have := Finset.card_le_card hsub
      omega
    · -- 高度二块：孩子不全在 S 外，否则同上矛盾；取 c ∈ S 的孩子，
      -- 其邻居（v 与孙子）均不在 B 中，与引理 B 矛盾
      have hr4 : bei_depth v + 3 ≤ n := by omega
      by_cases hall : ∀ c : Fin d, bei_child v c hr.1 ∉ S
      · have hsub : ({bei_child v a hr.1, bei_child v b hr.1} : Finset _) ⊆
            bei_nb v \ S := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;>
            exact Finset.mem_sdiff.mpr ⟨bei_child_mem_nb v _ hr.1, hall _⟩
        have hcard : ({bei_child v a hr.1, bei_child v b hr.1} :
            Finset (bei_Vtx d n)).card = 2 := by
          rw [Finset.card_pair]
          exact fun e => hab (bei_child_inj e)
        have := Finset.card_le_card hsub
        omega
      · push Not at hall
        obtain ⟨c, hcS⟩ := hall
        have hcB : bei_nb (bei_child v c hr.1) ∩ B = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro u hu
          rcases bei_mem_nb (Finset.mem_inter.mp hu).1 with h | ⟨e, he, rfl⟩
          · rw [bei_parent_child] at h
            exact hvB (Finset.mem_singleton.mp h ▸ (Finset.mem_inter.mp hu).2)
          · exact hcon _ (bei_grandchild_mem_block hcherry c e hr.1 he)
              (Finset.mem_inter.mp hu).2
        have := hB _ hcS
        rw [hcB] at this
        simp at this

/-- 不同块根的块不交：深度层区间互不相交，同深度前缀唯一。 -/
theorem bei_block_inj {d n : ℕ} {v₁ v₂ w : bei_Vtx d n}
    (h₁ : bei_depth v₁ ∈ bei_depths n) (h₂ : bei_depth v₂ ∈ bei_depths n)
    (hw₁ : w ∈ bei_block v₁) (hw₂ : w ∈ bei_block v₂) : v₁ = v₂ := by
  have hr₁ : bei_depth v₁ < n ∧ (n - 1 - bei_depth v₁) % 3 = 0 := by
    simpa [bei_depths] using h₁
  have hr₂ : bei_depth v₂ < n ∧ (n - 1 - bei_depth v₂) % 3 = 0 := by
    simpa [bei_depths] using h₂
  -- 深度相等：否则层区间 [r, r+2] 与相差 ≥3 的另一根深度冲突
  have hdepth : bei_depth v₁ = bei_depth v₂ := by
    have hh₁ : bei_h (n := n) (bei_depth v₁) ≤ 2 := by unfold bei_h; split <;> omega
    have hh₂ : bei_h (n := n) (bei_depth v₂) ≤ 2 := by unfold bei_h; split <;> omega
    have a1 := hw₁.1; have a2 := hw₁.2.1
    have b1 := hw₂.1; have b2 := hw₂.2.1
    omega
  -- 同深度且同为 w 的前缀，故相等
  obtain ⟨⟨r₁, _⟩, f₁⟩ := v₁
  obtain ⟨⟨r₂, _⟩, f₂⟩ := v₂
  simp only [bei_depth] at hdepth
  subst hdepth
  congr 1
  funext i
  have e1 := hw₁.2.2 i.val i.2 (by have := hw₁.1; simp [bei_depth] at this ⊢; omega)
  have e2 := hw₂.2.2 i.val i.2 (by have := hw₂.1; simp [bei_depth] at this ⊢; omega)
  simpa using e1.symm.trans e2

/-- 深度恰为 r 的顶点数是 d^r。 -/
theorem bei_card_depth {d n r : ℕ} (hr : r < n) :
    (Finset.univ.filter (fun v : bei_Vtx d n => bei_depth v = r)).card = d ^ r := by
  rw [← Fintype.card_subtype]
  have e : {v : bei_Vtx d n // bei_depth v = r} ≃ (Fin r → Fin d) := {
    toFun := fun v => fun i => v.1.2 ⟨i.val, by have h := v.2; have hi := i.2; simp [bei_depth] at h; omega⟩
    invFun := fun f => ⟨⟨⟨r, by omega⟩, f⟩, rfl⟩
    left_inv := by
      rintro ⟨⟨⟨r', _⟩, f⟩, hv⟩
      simp only [bei_depth] at hv
      subst hv
      rfl
    right_inv := fun f => rfl }
  rw [Fintype.card_congr e]
  simp

/-- 主定理（原文 §3 下界）：支撑约束 (3) 下 |B| ≥ ∑_{n-1-3j≥0} d^{n-1-3j}。 -/
theorem bei_card_B_ge {d n : ℕ} (hd : 2 ≤ d) {S B : Finset (bei_Vtx d n)}
    (hcut : ∀ s ∈ S, 2 ≤ (bei_nb s \ S).card)
    (hB : ∀ s ∈ S, 2 ≤ (bei_nb s ∩ B).card)
    (hU : ∀ v, v ∉ S → v ∉ B → (bei_nb v \ S).card ≤ 1) :
    ∑ r ∈ bei_depths n, d ^ r ≤ B.card := by
  -- 块根集
  set R := Finset.univ.filter (fun v : bei_Vtx d n => bei_depth v ∈ bei_depths n)
    with hR
  -- 每块选一个 B 中点
  have hchoice : ∀ v, ∃ w, v ∈ R → w ∈ B ∧ w ∈ bei_block v := by
    intro v
    by_cases hv : v ∈ R
    · obtain ⟨w, hw, hwB⟩ := bei_block_meets hd hcut hB hU
        (Finset.mem_filter.mp hv).2
      exact ⟨w, fun _ => ⟨hwB, hw⟩⟩
    · exact ⟨v, fun h => absurd h hv⟩
  choose φ hφ using hchoice
  have hφB : ∀ v ∈ R, φ v ∈ B := fun v hv => (hφ v hv).1
  have hφblock : ∀ v ∈ R, φ v ∈ bei_block v := fun v hv => (hφ v hv).2
  -- φ 在 R 上单射（块不交）
  have hinj : Set.InjOn φ ↑R := by
    intro v₁ hv₁ v₂ hv₂ he
    exact bei_block_inj (Finset.mem_filter.mp (Finset.mem_coe.mp hv₁)).2
      (Finset.mem_filter.mp (Finset.mem_coe.mp hv₂)).2
      (hφblock v₁ (Finset.mem_coe.mp hv₁))
      (he ▸ hφblock v₂ (Finset.mem_coe.mp hv₂))
  have hle : R.card ≤ B.card :=
    Finset.card_le_card_of_injOn φ
      (fun v hv => Finset.mem_coe.mpr (hφB v (Finset.mem_coe.mp hv))) hinj
  -- 数块根：按深度纤维求和
  have hcount : R.card = ∑ r ∈ bei_depths n, d ^ r := by
    rw [Finset.card_eq_sum_card_fiberwise
      (s := R) (t := bei_depths n) (f := bei_depth)
      (fun v hv => (Finset.mem_filter.mp hv).2)]
    apply Finset.sum_congr rfl
    intro r hr
    have hr' : r < n := by
      have := Finset.mem_filter.mp hr
      exact Finset.mem_range.mp this.1
    have : R.filter (fun v => bei_depth v = r) =
        Finset.univ.filter (fun v : bei_Vtx d n => bei_depth v = r) := by
      ext v
      simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
    rw [this, bei_card_depth hr']
  omega

end Bei
