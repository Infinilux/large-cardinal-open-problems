/-
形式化范围：小题狂做 adjacent-math/map-spanning-trees 原文
（RepresentativeTreeHardness.md）§1 的归约核心。
集合覆盖实例：m 个站点（集合）、n 个元素，元素 e 只能选 allowed e 中的站点；
骨干点 b_j=(Mj,0)，元素点 p_{ej}=(Mj,1+εe)，其中 M=m+1、ε=1/(10mn)
（原文 e 从 1 数起，这里 e : Fin n 的高度取 1+ε(e+1)，与原文一致）。
主定理 mst_equiv：存在至多 k 个集合的覆盖 ⟺ 存在代表选择 c 与生成树，
其欧氏权重 ≤ T=(m-1)M+k+1/2。完全按原文路线：
正向骨干链 + 每站竖直链（链费按最高点望远镜求和）；
反向跨站边每条 ≥M、站内边数 ≤ 站内点数-1 迫使跨站边恰 m-1 条、
每站站内边成树，占据站内路径权重 ≥1，故占据站数 ≤k。
未做：§2 地图区域实现、§3 精确算术/NP 完全性、顶点覆盖特例。
注：wt/treeWt 为实值欧氏权重定义，因 Real.sqrt 不可计算而标 noncomputable，
不构造任何不可计算实例；选择 c、父指针均在证明内以存在性取得。
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace Mst

variable {m n k : ℕ}

/-- 通用引理：路径边权和 ≥ 端点势差（原文站内路径贡献 ≥1 的抽象步）。 -/
theorem mst_walk_weight_ge {V : Type*} {G : SimpleGraph V} {φ : V → ℝ}
    {ew : Sym2 V → ℝ} (h : ∀ u v, G.Adj u v → |φ u - φ v| ≤ ew s(u, v))
    {a b : V} (p : G.Walk a b) : |φ a - φ b| ≤ (p.edges.map ew).sum := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
      exact le_trans (abs_sub_le (φ _) (φ _) (φ _)) (add_le_add (h _ _ hadj) ih)

/-- 通用引理：无重复列表的 toFinset 求和等于列表求和。 -/
theorem mst_sum_toFinset {ι : Type*} [DecidableEq ι] {l : List ι} (hl : l.Nodup)
    (f : ι → ℝ) : ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using hl.1),
        ih hl.2, List.map_cons, List.sum_cons]

/-- 通用引理：像集上的非负求和不超过原集求和（父指针边去重）。 -/
theorem mst_sum_image_le {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (g : ι → κ)
    {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.image g, f x ≤ ∑ i ∈ s, f (g i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.image_insert, Finset.sum_insert ha]
      by_cases hga : g a ∈ s.image g
      · rw [Finset.insert_eq_of_mem hga]
        exact ih.trans (le_add_of_nonneg_left (hf _))
      · rw [Finset.sum_insert hga]
        exact add_le_add le_rfl ih

/-- ε = 1/(10mn)，原文 §1。 -/
noncomputable def eps (m n : ℕ) : ℝ := 1 / (10 * m * n)

/-- 元素 e 的高度 1+ε(e+1)。 -/
noncomputable def ht (m n : ℕ) (e : Fin n) : ℝ := 1 + eps m n * (e.val + 1)

/-- 顶点所属站点：骨干点 j 属站 j，元素 e 属所选站 c e。 -/
def site (c : Fin n → Fin m) : Fin m ⊕ Fin n → Fin m := Sum.elim id c

/-- 顶点坐标：骨干点 (Mj,0)，元素点 (M(c e), 1+ε(e+1))，M=m+1。 -/
noncomputable def coord (c : Fin n → Fin m) : Fin m ⊕ Fin n → ℝ × ℝ
  | .inl j => (((m : ℝ) + 1) * j.val, 0)
  | .inr e => (((m : ℝ) + 1) * (c e).val, ht m n e)

/-- 欧氏边权。 -/
noncomputable def wt (c : Fin n → Fin m) : Sym2 (Fin m ⊕ Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => Real.sqrt (((coord c u).1 - (coord c v).1) ^ 2 +
      ((coord c u).2 - (coord c v).2) ^ 2),
    fun u v => by show Real.sqrt _ = Real.sqrt _; congr 1; ring⟩

theorem wt_mk (c : Fin n → Fin m) (u v : Fin m ⊕ Fin n) :
    wt c s(u, v) = Real.sqrt (((coord c u).1 - (coord c v).1) ^ 2 +
      ((coord c u).2 - (coord c v).2) ^ 2) := rfl

theorem wt_nonneg (c : Fin n → Fin m) (e : Sym2 (Fin m ⊕ Fin n)) : 0 ≤ wt c e :=
  Sym2.inductionOn e fun u v => by rw [wt_mk]; exact Real.sqrt_nonneg _

/-- 边权 ≥ 横坐标差绝对值。 -/
theorem abs_fst_le_wt (c : Fin n → Fin m) (u v : Fin m ⊕ Fin n) :
    |(coord c u).1 - (coord c v).1| ≤ wt c s(u, v) := by
  rw [wt_mk, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- 边权 ≥ 纵坐标差绝对值。 -/
theorem abs_snd_le_wt (c : Fin n → Fin m) (u v : Fin m ⊕ Fin n) :
    |(coord c u).2 - (coord c v).2| ≤ wt c s(u, v) := by
  rw [wt_mk, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by
    have : (0:ℝ) ≤ ((coord c u).1 - (coord c v).1) ^ 2 := sq_nonneg _
    linarith)

/-- 横坐标只由站点决定：x = M·(站点编号)。 -/
theorem coord_fst (c : Fin n → Fin m) (v : Fin m ⊕ Fin n) :
    (coord c v).1 = ((m : ℝ) + 1) * (site c v).val := by
  cases v <;> rfl

/-- 跨站边权重 ≥ M（原文反向第一步）。 -/
theorem wt_cross_ge (c : Fin n → Fin m) {u v : Fin m ⊕ Fin n}
    (h : site c u ≠ site c v) : (m : ℝ) + 1 ≤ wt c s(u, v) := by
  refine le_trans ?_ (abs_fst_le_wt c u v)
  rw [coord_fst, coord_fst, ← mul_sub, abs_mul]
  have h1 : (1:ℝ) ≤ |((site c u).val : ℝ) - ((site c v).val : ℝ)| := by
    have hne : (site c u).val ≠ (site c v).val := fun hh => h (Fin.ext hh)
    rcases lt_or_gt_of_ne hne with hh | hh
    · rw [abs_of_neg (sub_neg.mpr (show ((site c u).val : ℝ) < (site c v).val by exact_mod_cast hh))]
      have h2 : ((site c u).val : ℝ) + 1 ≤ (site c v).val := by exact_mod_cast hh
      linarith
    · rw [abs_of_pos (sub_pos.mpr (show ((site c v).val : ℝ) < (site c u).val by exact_mod_cast hh))]
      have h2 : ((site c v).val : ℝ) + 1 ≤ (site c u).val := by exact_mod_cast hh
      linarith
  have hm : (0:ℝ) ≤ (m : ℝ) + 1 := by positivity
  calc (m : ℝ) + 1 = ((m : ℝ) + 1) * 1 := by ring
    _ ≤ |(m : ℝ) + 1| * |((site c u).val : ℝ) - ((site c v).val : ℝ)| := by
        rw [abs_of_nonneg hm]; exact mul_le_mul_of_nonneg_left h1 hm

/-- 同横坐标时边权 = 纵坐标差绝对值（竖直链边）。 -/
theorem wt_of_fst_eq (c : Fin n → Fin m) {u v : Fin m ⊕ Fin n}
    (h : (coord c u).1 = (coord c v).1) :
    wt c s(u, v) = |(coord c u).2 - (coord c v).2| := by
  rw [wt_mk, h, sub_self]; simp [Real.sqrt_sq_eq_abs]

/-- 同纵坐标时边权 = 横坐标差绝对值（骨干链边）。 -/
theorem wt_of_snd_eq (c : Fin n → Fin m) {u v : Fin m ⊕ Fin n}
    (h : (coord c u).2 = (coord c v).2) :
    wt c s(u, v) = |(coord c u).1 - (coord c v).1| := by
  rw [wt_mk, h, sub_self]; simp [Real.sqrt_sq_eq_abs]

/-- 生成树总权重。 -/
noncomputable def treeWt (c : Fin n → Fin m) (G : SimpleGraph (Fin m ⊕ Fin n)) : ℝ :=
  letI : DecidableRel G.Adj := Classical.decRel _
  ∑ e ∈ G.edgeFinset, wt c e

theorem treeWt_eq (c : Fin n → Fin m) (G : SimpleGraph (Fin m ⊕ Fin n))
    [DecidableRel G.Adj] : treeWt c G = ∑ e ∈ G.edgeFinset, wt c e := by
  unfold treeWt
  congr 1
  ext e
  simp [SimpleGraph.mem_edgeFinset]

/-- 阈值 T = (m-1)M + k + 1/2，原文 §1。 -/
noncomputable def T (m k : ℕ) : ℝ := ((m : ℝ) - 1) * ((m : ℝ) + 1) + k + 1 / 2

/-- 反向（原文 §1 后半）：权重 ≤T 的代表生成树迫使占据站数 ≤k。 -/
theorem occupied_card_le_of_treeWt_le (hm : 1 ≤ m) (hn : 1 ≤ n) (_hk : 1 ≤ k)
    (hkm : k ≤ m) (c : Fin n → Fin m) (G : SimpleGraph (Fin m ⊕ Fin n))
    (hG : G.IsTree) (hW : treeWt c G ≤ T m k) :
    (Finset.univ.image c).card ≤ k := by
  classical
  -- 边分类：跨站边记 none，站内边记 some j
  set cl : Sym2 (Fin m ⊕ Fin n) → Option (Fin m) :=
    Sym2.lift ⟨fun u v => if site c u = site c v then some (site c u) else none,
      fun u v => by by_cases h : site c u = site c v <;> simp [h, eq_comm]⟩ with hcl
  have cl_mk : ∀ u v, cl s(u, v) =
      if site c u = site c v then some (site c u) else none := fun u v => rfl
  set E := G.edgeFinset with hE
  set s : Fin m → Finset (Fin m ⊕ Fin n) :=
    fun j => Finset.univ.filter (fun v => site c v = j) with hs
  -- 站内边集的两种刻画
  have within_eq : ∀ j, E.filter (fun e => cl e = some j) =
      {e ∈ E | e.toFinset ⊆ s j} := by
    intro j
    ext e
    refine Sym2.inductionOn e fun u v => ?_
    simp only [Finset.mem_filter, cl_mk, Sym2.toFinset_mk_eq, hs, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : site c u = site c v
    · simp only [if_pos h, Option.some.injEq]
      constructor
      · rintro ⟨he, rfl⟩; exact ⟨he, rfl, h.symm⟩
      · rintro ⟨he, h1, -⟩; exact ⟨he, h1⟩
    · simp only [if_neg h, reduceCtorEq, and_false, false_iff]
      rintro ⟨-, h1, h2⟩; exact h (h1.trans h2.symm)
  -- 每站站内边数 ≤ 站内点数 - 1（导出子图无圈）
  have within_card_le : ∀ j, (E.filter (fun e => cl e = some j)).card + 1 ≤ (s j).card := by
    intro j
    haveI : Nonempty (s j) := ⟨⟨.inl j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have h1 := (hG.isAcyclic.induce (↑(s j))).ncard_edgeSet_add_one_le_card
    rw [within_eq, SimpleGraph.card_filter_edgeFinset_toFinset_subset] at *
    have h2 : (G.induce (↑(s j))).edgeSet.ncard = (G.induce (↑(s j))).edgeFinset.card := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        ← SimpleGraph.edgeFinset_card]
    have h3 : Nat.card (↑(s j) : Set (Fin m ⊕ Fin n)) = (s j).card := by
      rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    omega
  -- 边数与权重按分类拆分
  have card_split : (E.filter (fun e => cl e = none)).card +
      ∑ j, (E.filter (fun e => cl e = some j)).card = E.card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := E) (f := cl)
      (t := Finset.univ) (by intro x _; simp)
    rw [Fintype.sum_option] at h
    omega
  have wt_split : treeWt c G = (∑ e ∈ E.filter (fun e => cl e = none), wt c e) +
      ∑ j, ∑ e ∈ E.filter (fun e => cl e = some j), wt c e := by
    rw [treeWt_eq]
    have h := Finset.sum_fiberwise_of_maps_to (s := E) (t := Finset.univ) (g := cl)
      (by intro x _; simp) (wt c)
    rw [Fintype.sum_option] at h
    rw [← h]
  have card_E : E.card + 1 = m + n := by
    have h := hG.card_edgeFinset
    simp [Fintype.card_sum] at h; exact h
  have sum_s : ∑ j, (s j).card = m + n := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin m ⊕ Fin n)))
      (f := site c) (t := Finset.univ) (by intro x _; simp)
    simp [hs, Fintype.card_sum] at h ⊢
    omega
  have sum_within_le : (∑ j, (E.filter (fun e => cl e = some j)).card) + m ≤ m + n := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => within_card_le j)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, sum_s] at h
    exact h
  -- 跨站边权重下界：每条 ≥ M
  have cross_key : ∀ e, cl e = none → (m : ℝ) + 1 ≤ wt c e := by
    intro e
    refine Sym2.inductionOn e fun u v h => ?_
    rw [cl_mk] at h
    by_cases hsite : site c u = site c v
    · rw [if_pos hsite] at h; exact absurd h (by simp)
    · exact wt_cross_ge c hsite
  have cross_wt_ge : ((E.filter (fun e => cl e = none)).card : ℝ) * ((m : ℝ) + 1) ≤
      ∑ e ∈ E.filter (fun e => cl e = none), wt c e := by
    calc ((E.filter (fun e => cl e = none)).card : ℝ) * ((m : ℝ) + 1)
        = ∑ _e ∈ E.filter (fun e => cl e = none), ((m : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ e ∈ E.filter (fun e => cl e = none), wt c e :=
          Finset.sum_le_sum fun e he => cross_key e (Finset.mem_filter.mp he).2
  have within_wt_nonneg : ∀ j, 0 ≤ ∑ e ∈ E.filter (fun e => cl e = some j), wt c e :=
    fun j => Finset.sum_nonneg fun e _ => wt_nonneg c e
  -- 跨站边至少 m-1 条；若 ≥ m 条则权重超过 T
  by_cases hX : m ≤ (E.filter (fun e => cl e = none)).card
  · exfalso
    have h1 : (m : ℝ) * ((m : ℝ) + 1) ≤ treeWt c G := by
      rw [wt_split]
      have h2 : (m : ℝ) * ((m : ℝ) + 1) ≤
          ((E.filter (fun e => cl e = none)).card : ℝ) * ((m : ℝ) + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hX
      have h3 : 0 ≤ ∑ j, ∑ e ∈ E.filter (fun e => cl e = some j), wt c e :=
        Finset.sum_nonneg fun j _ => within_wt_nonneg j
      linarith [cross_wt_ge]
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    unfold T at hW
    nlinarith [h1, hW, hkm']
  · have hXeq : (E.filter (fun e => cl e = none)).card + 1 = m := by omega
    have sum_within_eq : ∑ j, (E.filter (fun e => cl e = some j)).card = n := by omega
    -- 等号迫使每站站内边数恰为站内点数 - 1
    have within_eq_card : ∀ j, (E.filter (fun e => cl e = some j)).card + 1 = (s j).card := by
      have h := (Finset.sum_eq_sum_iff_of_le (fun j _ => within_card_le j)).mp (by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one, sum_within_eq, sum_s]; omega)
      exact fun j => h j (Finset.mem_univ j)
    -- 占据站的站内权重 ≥ 1：站内导出子图是树，骨干到元素路径权重 ≥ 高度 ≥ 1
    have occ_wt : ∀ j ∈ Finset.univ.image c,
        1 ≤ ∑ e ∈ E.filter (fun e => cl e = some j), wt c e := by
      intro j hj
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hj
      set H := G.induce (↑(s (c e))) with hH
      have hcard := within_eq_card (c e)
      rw [within_eq, SimpleGraph.card_filter_edgeFinset_toFinset_subset] at hcard
      have h2 : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
          ← SimpleGraph.edgeFinset_card]
      have h3 : Nat.card (↑(s (c e)) : Set (Fin m ⊕ Fin n)) = (s (c e)).card := by
        rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
      change H.edgeFinset.card + 1 = (s (c e)).card at hcard
      have htree : H.IsTree := by
        rw [SimpleGraph.isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]
        exact ⟨hG.isAcyclic.induce _, by omega⟩
      obtain ⟨p, hp⟩ := htree.connected.exists_isPath
        ⟨.inl (c e), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        ⟨.inr e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hpath := mst_walk_weight_ge (G := H)
        (φ := fun v => (coord c v.val).2)
        (ew := fun e' => wt c (Sym2.map Subtype.val e'))
        (fun u v _ => abs_snd_le_wt c u.val v.val) p
      have hsub : p.edges.toFinset ⊆ H.edgeFinset := by
        intro x hx
        rw [SimpleGraph.mem_edgeFinset]
        exact p.edges_subset_edgeSet (List.mem_toFinset.mp hx)
      have hsum_le : (p.edges.map (fun e' => wt c (Sym2.map Subtype.val e'))).sum ≤
          ∑ e' ∈ H.edgeFinset, wt c (Sym2.map Subtype.val e') := by
        rw [← mst_sum_toFinset hp.edges_nodup]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun x _ _ => wt_nonneg c _)
      have hsum_eq : (∑ e' ∈ H.edgeFinset, wt c (Sym2.map Subtype.val e')) =
          ∑ x ∈ E.filter (fun x => cl x = some (c e)), wt c x := by
        have hmap := SimpleGraph.map_edgeFinset_induce (G := G) (s := ↑(s (c e)))
        simp only [Finset.toFinset_coe] at hmap
        rw [within_eq, SimpleGraph.filter_edgeFinset_toFinset_subset, ← hmap,
          Finset.sum_map]
        apply Finset.sum_congr _ (fun x _ => rfl)
        ext x
        simp [SimpleGraph.mem_edgeFinset, hH]
      have hht : (1 : ℝ) ≤ ht m n e := by
        unfold ht eps
        have : (0 : ℝ) ≤ 1 / (10 * m * n) * (e.val + 1) := by positivity
        linarith
      have hφ : |(coord c (Sum.inl (c e))).2 - (coord c (Sum.inr e)).2| = ht m n e := by
        simp [coord, abs_of_nonneg (le_trans zero_le_one hht)]
      linarith [hpath, hsum_le, hsum_eq.le, hht, hφ.ge]
    -- 总权重 ≥ (m-1)M + 占据站数，与 ≤ T 比较得占据站数 ≤ k
    have htotal : ((m : ℝ) - 1) * ((m : ℝ) + 1) + (Finset.univ.image c).card ≤
        treeWt c G := by
      rw [wt_split]
      have hcross : ((m : ℝ) - 1) * ((m : ℝ) + 1) ≤
          ∑ e ∈ E.filter (fun e => cl e = none), wt c e := by
        have hXcast : ((E.filter (fun e => cl e = none)).card : ℝ) = (m : ℝ) - 1 := by
          have h : ((E.filter (fun e => cl e = none)).card : ℝ) + 1 = m := by
            exact_mod_cast hXeq
          linarith
        rw [← hXcast]; exact cross_wt_ge
      have hwithin : ((Finset.univ.image c).card : ℝ) ≤
          ∑ j, ∑ e ∈ E.filter (fun e => cl e = some j), wt c e := by
        calc ((Finset.univ.image c).card : ℝ)
            = ∑ _j ∈ Finset.univ.image c, (1 : ℝ) := by simp
          _ ≤ ∑ j ∈ Finset.univ.image c,
                ∑ e ∈ E.filter (fun e => cl e = some j), wt c e :=
              Finset.sum_le_sum occ_wt
          _ ≤ ∑ j, ∑ e ∈ E.filter (fun e => cl e = some j), wt c e :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                (fun j _ _ => within_wt_nonneg j)
      linarith
    by_contra h
    push_neg at h
    have hq : (k : ℝ) + 1 ≤ (Finset.univ.image c).card := by exact_mod_cast h
    unfold T at hW
    linarith

/-- 高度至少 1。 -/
theorem ht_ge_one (e : Fin n) : (1 : ℝ) ≤ ht m n e := by
  unfold ht eps
  have : (0 : ℝ) ≤ 1 / (10 * m * n) * (e.val + 1) := by positivity
  linarith

/-- 高度随元素编号单调。 -/
theorem ht_mono {e e' : Fin n} (h : e'.val ≤ e.val) : ht m n e' ≤ ht m n e := by
  unfold ht eps
  have hε : (0 : ℝ) ≤ 1 / (10 * m * n) := by positivity
  have hcast : ((e'.val : ℝ) + 1) ≤ (e.val : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  linarith [mul_le_mul_of_nonneg_left hcast hε]

/-- 高度至多 1+εn。 -/
theorem ht_le (e : Fin n) : ht m n e ≤ 1 + eps m n * n := by
  unfold ht eps
  have hε : (0 : ℝ) ≤ 1 / (10 * m * n) := by positivity
  have hcast : ((e.val : ℝ) + 1) ≤ n := by
    have : e.val + 1 ≤ n := e.isLt
    exact_mod_cast this
  linarith [mul_le_mul_of_nonneg_left hcast hε]

/-- 处理前 t 个元素后，站 j 上已出现元素的最大高度（无则 0）：
竖直链费望远镜求和的势函数。 -/
noncomputable def lastHt (c : Fin n → Fin m) (t : ℕ) (j : Fin m) : ℝ :=
  (insert 0 ((Finset.univ.filter fun e => e.val < t ∧ c e = j).image (ht m n))).max'
    (by simp)

theorem lastHt_le (c : Fin n → Fin m) (t : ℕ) (j : Fin m) :
    lastHt c t j ≤ 1 + eps m n * n := by
  unfold lastHt
  apply Finset.max'_le
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · have hε : (0 : ℝ) ≤ eps m n * n := by unfold eps; positivity
    linarith
  · obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hx
    exact ht_le e

theorem lastHt_eq_zero_of (c : Fin n → Fin m) (t : ℕ) {j : Fin m}
    (h : ∀ e, c e ≠ j) : lastHt c t j = 0 := by
  have hfilter : (Finset.univ.filter fun e => e.val < t ∧ c e = j) = ∅ := by
    ext e
    simp [h e]
  unfold lastHt
  simp only [hfilter]
  simp

/-- 元素 e 处理后，其站最大高度恰为 ht e（高度递增）。 -/
theorem lastHt_succ_self (c : Fin n → Fin m) (e : Fin n) :
    lastHt c (e.val + 1) (c e) = ht m n e := by
  unfold lastHt
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · linarith [ht_ge_one (m := m) e]
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp hx
      have hlt : e'.val < e.val + 1 := (Finset.mem_filter.mp he').2.1
      exact ht_mono (by omega)
  · apply Finset.le_max'
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Nat.lt_succ_self e.val, rfl⟩, rfl⟩

/-- 处理元素 e 不改变其他站的最大高度。 -/
theorem lastHt_succ_of_ne (c : Fin n → Fin m) (e : Fin n) {j : Fin m} (hj : j ≠ c e) :
    lastHt c (e.val + 1) j = lastHt c e.val j := by
  have hfilter : (Finset.univ.filter fun e' => e'.val < e.val + 1 ∧ c e' = j) =
      (Finset.univ.filter fun e' => e'.val < e.val ∧ c e' = j) := by
    ext e'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hle
      push_neg at hle
      have : e' = e := Fin.ext (by omega)
      rw [this] at h2
      exact hj h2.symm
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  unfold lastHt
  simp only [hfilter]

/-- 竖直链一步费用 = 全站最大高度和的增量。 -/
theorem sum_lastHt_succ (c : Fin n → Fin m) (e : Fin n) :
    (∑ j, lastHt c (e.val + 1) j) =
      (∑ j, lastHt c e.val j) + (ht m n e - lastHt c e.val (c e)) := by
  have h1 := Finset.add_sum_erase Finset.univ (fun j => lastHt c (e.val + 1) j)
    (Finset.mem_univ (c e))
  have h2 := Finset.add_sum_erase Finset.univ (fun j => lastHt c e.val j)
    (Finset.mem_univ (c e))
  have herase : (∑ j ∈ Finset.univ.erase (c e), lastHt c (e.val + 1) j) =
      ∑ j ∈ Finset.univ.erase (c e), lastHt c e.val j :=
    Finset.sum_congr rfl fun j hj =>
      lastHt_succ_of_ne c e (Finset.mem_erase.mp hj).1
  rw [lastHt_succ_self] at h1
  linarith

/-- 竖直链总费望远镜求和 = 各站最终最大高度之和。 -/
theorem sum_delta_eq (c : Fin n → Fin m) :
    (∑ e, (ht m n e - lastHt c e.val (c e))) = ∑ j, lastHt c n j := by
  have h0 : (∑ j, lastHt c 0 j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    unfold lastHt
    simp
  calc (∑ e, (ht m n e - lastHt c e.val (c e)))
      = ∑ e : Fin n, ((∑ j, lastHt c (e.val + 1) j) - ∑ j, lastHt c e.val j) :=
        Finset.sum_congr rfl fun e _ => by rw [sum_lastHt_succ]; ring
    _ = ∑ t ∈ Finset.range n,
          ((∑ j, lastHt c (t + 1) j) - ∑ j, lastHt c t j) :=
        Fin.sum_univ_eq_sum_range (fun t => (∑ j, lastHt c (t + 1) j) - ∑ j, lastHt c t j) n
    _ = (∑ j, lastHt c n j) - ∑ j, lastHt c 0 j :=
        Finset.sum_range_sub _ n
    _ = ∑ j, lastHt c n j := by rw [h0, sub_zero]

/-- 正向（原文 §1 前半）：至多 k 个集合的覆盖给出权重 < T 的代表生成树。 -/
theorem exists_tree_of_cover (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m)
    (allowed : Fin n → Finset (Fin m)) (Q : Finset (Fin m)) (hQcard : Q.card ≤ k)
    (hQ : ∀ e, ∃ j ∈ Q, j ∈ allowed e) :
    ∃ c, (∀ e, c e ∈ allowed e) ∧
      ∃ G, G.IsTree ∧ treeWt c G ≤ T m k := by
  classical
  choose c hcQ hcA using hQ
  refine ⟨c, hcA, ?_⟩
  -- 竖直链总费 ≤ k + 1/10（原文：≤ k(1+εn) ≤ k+1/10）
  have hvert : (∑ e, (ht m n e - lastHt c e.val (c e))) ≤ k + 1 / 10 := by
    rw [sum_delta_eq]
    have hsumQ : (∑ j, lastHt c n j) = ∑ j ∈ Q, lastHt c n j :=
      (Finset.sum_subset (Finset.subset_univ Q)
        (fun j _ hjQ => lastHt_eq_zero_of c n
          (fun e he => hjQ (by rw [← he]; exact hcQ e)))).symm
    rw [hsumQ]
    have heps : eps m n * n = 1 / (10 * m) := by
      unfold eps
      field_simp
    have hQk : (Q.card : ℝ) ≤ k := by exact_mod_cast hQcard
    have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hcard_eps : (Q.card : ℝ) * (eps m n * n) ≤ 1 / 10 := by
      rw [heps]
      rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 10 * m)]
      nlinarith [hQk, hkm', hm']
    calc (∑ j ∈ Q, lastHt c n j) ≤ ∑ _j ∈ Q, (1 + eps m n * n) :=
          Finset.sum_le_sum fun j _ => lastHt_le c n j
      _ = Q.card * (1 + eps m n * n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k + 1 / 10 := by nlinarith [hcard_eps, hQk]
  -- 父指针：骨干链向左，元素连到同站前一最高元素或骨干点
  set root : Fin m ⊕ Fin n := .inl ⟨0, hm⟩ with hroot
  set Φ : Fin m ⊕ Fin n → ℕ := Sum.elim Fin.val (fun e => m + e.val) with hΦ
  set bound : Fin m ⊕ Fin n → ℝ :=
    Sum.elim (fun j => if j.val = 0 then 0 else (m : ℝ) + 1)
      (fun e => ht m n e - lastHt c e.val (c e)) with hbound
  have parent_exists : ∀ v, ∃ u, (v = root → u = root) ∧
      (v ≠ root → Φ u < Φ v ∧ wt c s(v, u) ≤ bound v) := by
    intro v
    cases v with
    | inl j =>
        by_cases hj : j.val = 0
        · refine ⟨.inl j, fun _ => ?_, fun hne => absurd ?_ hne⟩
          · exact congrArg Sum.inl (Fin.ext hj)
          · exact congrArg Sum.inl (Fin.ext hj)
        · have hj1 : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr hj
          refine ⟨.inl ⟨j.val - 1, by have := j.isLt; omega⟩,
            fun h => absurd h (by
              intro heq
              apply hj
              have := congrArg Φ heq
              simp [hΦ, hroot] at this
              exact this), fun _ => ⟨?_, ?_⟩⟩
          · simp [hΦ]; omega
          · have hwt : wt c s(Sum.inl j, Sum.inl ⟨j.val - 1, by have := j.isLt; omega⟩) = (m : ℝ) + 1 := by
              have hsnd : (coord c (Sum.inl j)).2 =
                  (coord c (Sum.inl ⟨j.val - 1, by have := j.isLt; omega⟩)).2 := rfl
              rw [wt_of_snd_eq c hsnd]
              have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
                rw [Nat.cast_sub hj1, Nat.cast_one]
              have hdiff : (coord c (Sum.inl j)).1 -
                  (coord c (Sum.inl ⟨j.val - 1, by have := j.isLt; omega⟩)).1 = (m : ℝ) + 1 := by
                simp [coord, hcast]; ring
              rw [hdiff, abs_of_nonneg (by positivity)]
            rw [hwt]
            simp [hbound, hj]
    | inr e =>
        have hmem : lastHt c e.val (c e) ∈
            insert 0 ((Finset.univ.filter
              fun e' => e'.val < e.val ∧ c e' = c e).image (ht m n)) :=
          Finset.max'_mem _ _
        rcases Finset.mem_insert.mp hmem with h0 | himg
        · refine ⟨.inl (c e), fun h => by simp [hroot] at h, fun _ => ⟨?_, ?_⟩⟩
          · simp [hΦ]
            exact lt_of_lt_of_le (c e).isLt (Nat.le_add_right m e.val)
          · have hfst : (coord c (Sum.inr e)).1 = (coord c (Sum.inl (c e))).1 := rfl
            rw [wt_of_fst_eq c hfst]
            simp only [coord, hbound]
            show |ht m n e - 0| ≤ ht m n e - lastHt c e.val (c e)
            rw [h0]
            simp [abs_of_nonneg (le_trans zero_le_one (ht_ge_one e))]
        · obtain ⟨e', he', hht⟩ := Finset.mem_image.mp himg
          obtain ⟨-, he'lt, he'c⟩ := Finset.mem_filter.mp he'
          refine ⟨.inr e', fun h => by simp [hroot] at h, fun _ => ⟨?_, ?_⟩⟩
          · simp [hΦ]; omega
          · have hfst : (coord c (Sum.inr e)).1 = (coord c (Sum.inr e')).1 := by
              simp [coord, he'c]
            rw [wt_of_fst_eq c hfst]
            simp [coord, hbound, ← hht,
              abs_of_nonneg (sub_nonneg.mpr (ht_mono (le_of_lt he'lt)))]
  choose p hp using parent_exists
  -- 父指针图连通（沿 Φ 下降到 root），取其生成树
  set G₀ : SimpleGraph (Fin m ⊕ Fin n) :=
    ⟨fun u v => u ≠ v ∧ (p u = v ∨ p v = u),
      ⟨fun {u v} h => ⟨h.1.symm, h.2.symm⟩⟩,
      ⟨fun u h => h.1 rfl⟩⟩ with hG₀
  have hconn : G₀.Connected := by
    have reach : ∀ t, ∀ v, Φ v ≤ t → G₀.Reachable v root := by
      intro t
      induction t with
      | zero =>
          intro v hv
          have hvr : v = root := by
            cases v with
            | inl j =>
                simp [hΦ] at hv
                congr 1
                exact Fin.ext (by omega)
            | inr e =>
                simp [hΦ] at hv
                omega
          subst hvr
          exact SimpleGraph.Reachable.refl root
      | succ t ih =>
          intro v hv
          by_cases hvr : v = root
          · subst hvr
            exact SimpleGraph.Reachable.refl root
          · obtain ⟨hΦlt, -⟩ := (hp v).2 hvr
            have hadj : G₀.Adj v (p v) :=
              ⟨fun h => by have h2 := congrArg Φ h; omega, Or.inl rfl⟩
            obtain ⟨w⟩ := ih (p v) (by omega)
            exact ⟨SimpleGraph.Walk.cons hadj w⟩
    haveI : Nonempty (Fin m ⊕ Fin n) := ⟨root⟩
    exact ⟨fun u v => (reach _ u le_rfl).trans (reach _ v le_rfl).symm⟩
  obtain ⟨G, hGle, hGtree⟩ := hconn.exists_isTree_le
  refine ⟨G, hGtree, ?_⟩
  -- 权重 ≤ 父指针边费和 = (m-1)M + 竖直链费 ≤ T
  have hwtG : treeWt c G ≤ ∑ v ∈ Finset.univ.erase root, bound v := by
    calc treeWt c G = ∑ e ∈ G.edgeFinset, wt c e := treeWt_eq c G
      _ ≤ ∑ e ∈ G₀.edgeFinset, wt c e :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro e
              refine Sym2.inductionOn e fun u v he => ?_
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
              show G₀.Adj u v
              exact hGle he)
            (fun e _ _ => wt_nonneg c e)
      _ ≤ ∑ e ∈ (Finset.univ.erase root).image (fun v => s(v, p v)), wt c e :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (by
              intro e
              refine Sym2.inductionOn e fun u v he => ?_
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
              obtain ⟨hne, hp'⟩ := he
              rcases hp' with rfl | rfl
              · apply Finset.mem_image.mpr
                refine ⟨u, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ u⟩, rfl⟩
                intro hu
                subst hu
                exact hne ((hp root).1 rfl).symm
              · apply Finset.mem_image.mpr
                refine ⟨v, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩, Sym2.eq_swap⟩
                intro hv
                subst hv
                exact hne ((hp root).1 rfl))
            (fun e _ _ => wt_nonneg c e)
      _ ≤ ∑ v ∈ Finset.univ.erase root, bound v :=
          le_trans (mst_sum_image_le _ _ (fun e => wt_nonneg c e))
            (Finset.sum_le_sum fun v hv =>
              ((hp v).2 (Finset.mem_erase.mp hv).1).2)
  have hbound_sum : (∑ v ∈ Finset.univ.erase root, bound v) =
      ((m : ℝ) - 1) * ((m : ℝ) + 1) +
        ∑ e, (ht m n e - lastHt c e.val (c e)) := by
    have hroot_bound : bound root = 0 := by simp [hbound, hroot]
    have h := Finset.add_sum_erase Finset.univ bound (Finset.mem_univ root)
    rw [hroot_bound, zero_add] at h
    rw [h, Fintype.sum_sum_type]
    congr 1
    · have hsum : (∑ j, bound (Sum.inl j)) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin m => j.val ≠ 0), ((m : ℝ) + 1) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j.val = 0 <;> simp [hbound, hj]
      rw [hsum, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun j : Fin m => j.val ≠ 0)).card = m - 1 := by
        have hset : Finset.univ.filter (fun j : Fin m => j.val ≠ 0) =
            Finset.univ.erase ⟨0, hm⟩ := by
          ext j
          simp [Fin.ext_iff]
        rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub hm, Nat.cast_one]
      rw [hm']
  unfold T
  linarith [hwtG, hbound_sum.le, hvert]

/-- 主定理（原文 §1）：覆盖 ≤k ⟺ 代表生成树权重 ≤T。 -/
theorem mst_equiv (hm : 1 ≤ m) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkm : k ≤ m)
    (allowed : Fin n → Finset (Fin m)) :
    (∃ Q : Finset (Fin m), Q.card ≤ k ∧ ∀ e, ∃ j ∈ Q, j ∈ allowed e) ↔
    (∃ c : Fin n → Fin m, (∀ e, c e ∈ allowed e) ∧
      ∃ G : SimpleGraph (Fin m ⊕ Fin n), G.IsTree ∧ treeWt c G ≤ T m k) := by
  constructor
  · rintro ⟨Q, hQcard, hQ⟩
    exact exists_tree_of_cover hm hn hk hkm allowed Q hQcard hQ
  · rintro ⟨c, hc, G, hG, hW⟩
    exact ⟨Finset.univ.image c,
      occupied_card_le_of_treeWt_le hm hn hk hkm c G hG hW,
      fun e => ⟨c e, Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩, hc e⟩⟩


end Mst
