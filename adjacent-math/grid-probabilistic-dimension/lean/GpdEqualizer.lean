/-
  网格概率度量维数（GridProbabilisticDimension.md）Proof I 的
  equalizer 几何核心，及任务指定坐标构型的欧氏几何。

  形式化范围：
  * 原文 Proof I 的直接代入恒等式：整数格点中，顶点 (c,d) 与
    (c+1,d+1) 的曼哈顿 equalizer 恰为对角相对矩形之并
    ([1,c]×[d+1,b]) ∪ ([c+1,a]×[1,d]) 在全整数格上的形式；
    两条相接垂直边的中点 (c+1/2,d) 与 (c,d+1/2) 的 equalizer
    恰为另一对角方向（原文 Proof I 末段）。
  * 任务指定构型 a=(-p,0)、b=(p,0)、c=(0,1)、d=(0,-1) 的欧氏
    几何：a,b 的中垂线为纵轴、c,d 的中垂线为横轴，两线交于
    原点；相邻点距离 √(p²+1)（p=1 时为 √2）；c 到线段 ab 的
    距离为 1。此构型未见于原文（原文 equalizer 为曼哈顿距离），
    在此按任务陈述形式化并明示，不冒充原文结论。
  未做：equalizer 含于对角矩形的一般分类、Proof II 的矩阵直和
  分解与计数多项式 (1)(2)、Proof III 混合情形、Proof IV 期望
  公式 (3) 与退化棋盘。
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Gpd

/-- 平面欧氏点。 -/
abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-- 坐标构造点。 -/
def pt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

/-- 两坐标点的欧氏距离公式。 -/
theorem gpd_dist_pt (x y u v : ℝ) :
    dist (pt x y) (pt u v) = Real.sqrt ((x - u) ^ 2 + (y - v) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp [Real.dist_eq, sq_abs]

/-- 任意点到坐标点的距离公式。 -/
theorem gpd_dist_pt' (z : Pt) (u v : ℝ) :
    dist z (pt u v) = Real.sqrt ((z 0 - u) ^ 2 + (z 1 - v) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  congr 1
  simp [Real.dist_eq, sq_abs]

/-- 中垂线即等距点集。 -/
def gpd_bisector (a b : Pt) : Set Pt := {z | dist z a = dist z b}

/-- a=(-p,0)、b=(p,0)（p≠0）的中垂线为纵轴 {z | z 0 = 0}。 -/
theorem gpd_bisector_ab {p : ℝ} (hp : p ≠ 0) :
    gpd_bisector (pt (-p) 0) (pt p 0) = {z | z 0 = 0} := by
  ext z
  simp only [gpd_bisector, Set.mem_ofPred_eq, gpd_dist_pt']
  rw [Real.sqrt_inj (by positivity) (by positivity)]
  constructor
  · intro h
    have : 4 * p * z 0 = 0 := by linarith [h]
    rcases mul_eq_zero.mp this with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · norm_num at h''
      · exact absurd h'' hp
    · exact h'
  · intro h; rw [h]; ring_nf

/-- c=(0,1)、d=(0,-1) 的中垂线为横轴 {z | z 1 = 0}。 -/
theorem gpd_bisector_cd :
    gpd_bisector (pt 0 1) (pt 0 (-1)) = {z | z 1 = 0} := by
  ext z
  simp only [gpd_bisector, Set.mem_ofPred_eq, gpd_dist_pt']
  rw [Real.sqrt_inj (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith [h]

/-- 两条中垂线交于原点。 -/
theorem gpd_bisector_inter {p : ℝ} (hp : p ≠ 0) :
    gpd_bisector (pt (-p) 0) (pt p 0) ∩ gpd_bisector (pt 0 1) (pt 0 (-1))
      = {0} := by
  rw [gpd_bisector_ab hp, gpd_bisector_cd]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]
  · intro h; rw [h]; exact ⟨rfl, rfl⟩

/-- 相邻点 a、c 的距离为 √(p²+1)。 -/
theorem gpd_dist_ac (p : ℝ) :
    dist (pt (-p) 0) (pt 0 1) = Real.sqrt (p ^ 2 + 1) := by
  rw [gpd_dist_pt]; congr 1; ring

/-- p=1 时相邻点距离为 √2。 -/
theorem gpd_dist_ac_one :
    dist (pt (-1) 0) (pt 0 1) = Real.sqrt 2 := by
  rw [gpd_dist_ac]; norm_num

/-- c=(0,1) 到线段 ab（a=(-p,0)、b=(p,0)）的距离为 1：
    原点在线段上且距 c 为 1，线段上每点纵坐标为 0 故距 c 至少 1。 -/
theorem gpd_infDist_c_segment (p : ℝ) :
    Metric.infDist (pt 0 1) (segment ℝ (pt (-p) 0) (pt p 0)) = 1 := by
  apply le_antisymm
  · calc Metric.infDist (pt 0 1) (segment ℝ (pt (-p) 0) (pt p 0))
        ≤ dist (pt 0 1) (0 : Pt) :=
          Metric.infDist_le_dist_of_mem (by
            have h := midpoint_mem_segment (𝕜 := ℝ) (pt (-p) 0) (pt p 0)
            have hm : midpoint ℝ (pt (-p) 0) (pt p 0) = 0 := by
              ext i
              fin_cases i <;> simp [midpoint, AffineMap.lineMap_apply_module, pt]
              ring
            rwa [hm] at h)
      _ = 1 := by
          rw [show (0 : Pt) = pt 0 0 from by ext i; fin_cases i <;> rfl, gpd_dist_pt]; norm_num
  · rw [Metric.le_infDist ⟨pt (-p) 0, left_mem_segment ℝ _ _⟩]
    intro z hz
    rw [segment_eq_image] at hz
    obtain ⟨θ, -, rfl⟩ := hz
    dsimp only
    have h1 : ((1 - θ) • pt (-p) 0 + θ • pt p 0) 1 = 0 := by simp [pt]
    rw [dist_comm, gpd_dist_pt', h1]
    calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ ≤ Real.sqrt ((((1 - θ) • pt (-p) 0 + θ • pt p 0) 0 - 0) ^ 2 + (0 - 1) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have := sq_nonneg (((1 - θ) • pt (-p) 0 + θ • pt p 0) 0 - 0)
            linarith [this])

/-! ## 原文 Proof I 的曼哈顿 equalizer 恒等式 -/

/-- 一维符号步：整数 t 到 s 与 s+1 的距离差。 -/
theorem gpd_step (t s : ℤ) :
    |t - s| - |t - (s + 1)| = if t ≤ s then -1 else 1 := by
  by_cases h : t ≤ s
  · simp only [h, ite_true]; rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)]; ring
  · simp only [h, ite_false]; rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; ring

/-- 顶点 (c,d) 与 (c+1,d+1) 的曼哈顿 equalizer 恰为对角相对
    矩形之并（原文 Proof I 末段，限制到棋盘即式 (4)）。 -/
theorem gpd_vertex_equalizer (c d x y : ℤ) :
    |x - c| + |y - d| = |x - (c + 1)| + |y - (d + 1)|
      ↔ (x ≤ c ∧ d < y) ∨ (c < x ∧ y ≤ d) := by
  have hx := gpd_step x c
  have hy := gpd_step y d
  by_cases hxc : x ≤ c <;> by_cases hyd : y ≤ d <;>
    simp only [hxc, hyd, ite_true, ite_false] at hx hy <;>
    (constructor
     · intro h
       first
         | (exfalso; linarith [hx, hy, h])
         | exact Or.inl ⟨by omega, by omega⟩
         | exact Or.inr ⟨by omega, by omega⟩
     · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith [hx, hy])

/-- 一维半步：整数 t 到 s+1/2 与 s 的距离差（有理数）。 -/
theorem gpd_half_step (t s : ℤ) :
    |(t : ℚ) - (s + 1 / 2)| - |(t : ℚ) - s| = if t ≤ s then 1 / 2 else -1 / 2 := by
  by_cases h : t ≤ s
  · have h' : (t : ℚ) ≤ s := by exact_mod_cast h
    simp only [h, ite_true]
    rw [abs_of_nonpos (by linarith [h']), abs_of_nonpos (by linarith [h'])]
    ring
  · have h' : (s : ℚ) + 1 ≤ t := by
      have h1 : s + 1 ≤ t := by omega
      exact_mod_cast h1
    simp only [h, ite_false]
    rw [abs_of_nonneg (by linarith [h']), abs_of_nonneg (by linarith [h'])]
    ring

/-- 边中点 (c+1/2,d) 与 (c,d+1/2) 的曼哈顿 equalizer 恰为另一
    对角方向的矩形之并（原文 Proof I 末段）。 -/
theorem gpd_edge_equalizer (c d x y : ℤ) :
    |(x : ℚ) - (c + 1 / 2)| + |(y : ℚ) - d|
      = |(x : ℚ) - c| + |(y : ℚ) - (d + 1 / 2)|
      ↔ (x ≤ c ∧ y ≤ d) ∨ (c < x ∧ d < y) := by
  have hx := gpd_half_step x c
  have hy := gpd_half_step y d
  by_cases hxc : x ≤ c <;> by_cases hyd : y ≤ d <;>
    simp only [hxc, hyd, ite_true, ite_false] at hx hy <;>
    (constructor
     · intro h
       first
         | (exfalso; linarith [hx, hy, h])
         | exact Or.inl ⟨by omega, by omega⟩
         | exact Or.inr ⟨by omega, by omega⟩
     · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith [hx, hy])

end Gpd
