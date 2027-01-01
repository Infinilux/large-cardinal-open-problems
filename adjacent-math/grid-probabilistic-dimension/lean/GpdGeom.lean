/-
  网格概率度量维数 Proof I 与 Proof III 的几何刻画：
  顶点/边分辨 ⟺ 跨至少一轴、无同序/逆序对角障碍、不含于内部线；
  混合分辨 ⟺ 顶点分辨且跨两轴。坐标 0 起，棋盘 a×b（a,b≥2）。
  路线：非分辨 ⟺ 含于某对 equalizer；equalizer 按 f+g=0 分类
  （同坐标落入内部线；两坐标皆异用 f 的符号切口分离左右组，
  得对角并）。反向每条内部线、每个对角并都是某顶点对及某边对
  的 equalizer（步长恒等式同 GpdEqualizer 的 gpd_step/gpd_half_step，
  此处写有理数版以直接对接 mdist/edist）。
-/
import GpdDefs
import GpdEqualizer
import Mathlib.Data.Finset.Max

namespace Gpd

/-- 整数到半整数点距离减 1/2 等于到两相邻整数距离的较小者。 -/
theorem gpd_abs_half (x i : ℕ) :
    |(x : ℚ) - ((i : ℚ) + 1 / 2)| - 1 / 2
      = min |(x : ℚ) - i| |(x : ℚ) - ((i : ℚ) + 1)| := by
  by_cases h : x ≤ i
  · have hx : (x : ℚ) ≤ i := by exact_mod_cast h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), min_eq_left (by linarith)]; ring
  · have hx : (i : ℚ) + 1 ≤ x := by
      have : i + 1 ≤ x := by omega
      exact_mod_cast this
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith), min_eq_right (by linarith)]; ring

/-- 横边距离等于到两端点距离的较小者（原文 Proof I 首段）。 -/
theorem edist_horiz {a b : ℕ} (w : Vtx a b) (i : Fin (a - 1)) (j : Fin b) :
    edist w (Edge.horiz i j)
      = min (mdist (vcoord w) (i.val, j.val))
          (mdist (vcoord w) ((i.val : ℚ) + 1, j.val)) := by
  have h := gpd_abs_half w.1.val i.val
  simp only [edist, mdist, vcoord, mid]
  rw [min_add_add_right]
  linarith [h]

/-- 竖边距离等于到两端点距离的较小者。 -/
theorem edist_vert {a b : ℕ} (w : Vtx a b) (i : Fin a) (j : Fin (b - 1)) :
    edist w (Edge.vert i j)
      = min (mdist (vcoord w) (i.val, j.val))
          (mdist (vcoord w) (i.val, (j.val : ℚ) + 1)) := by
  have h := gpd_abs_half w.2.val j.val
  simp only [edist, mdist, vcoord, mid]
  rw [min_add_add_left]
  linarith [h]

/-- 一维步（有理数版 gpd_step）：整数 x 到 c 与 c+1 的距离差。 -/
theorem gpd_stepQ (x c : ℕ) :
    |(x : ℚ) - c| - |(x : ℚ) - ((c : ℚ) + 1)| = if x ≤ c then -1 else 1 := by
  by_cases h : x ≤ c
  · have hx : (x : ℚ) ≤ c := by exact_mod_cast h
    rw [if_pos h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · have hx : (c : ℚ) + 1 ≤ x := by
      have : c + 1 ≤ x := by omega
      exact_mod_cast this
    rw [if_neg h, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

/-- 一维半步（有理数版 gpd_half_step）：x 到 c+1/2 与 c 的距离差。 -/
theorem gpd_halfQ (x c : ℕ) :
    |(x : ℚ) - ((c : ℚ) + 1 / 2)| - |(x : ℚ) - c|
      = if x ≤ c then 1 / 2 else -1 / 2 := by
  by_cases h : x ≤ c
  · have hx : (x : ℚ) ≤ c := by exact_mod_cast h
    rw [if_pos h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · have hx : (c : ℚ) + 1 ≤ x := by
      have : c + 1 ≤ x := by omega
      exact_mod_cast this
    rw [if_neg h, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

/-- 半步变体：x 到 c+1 与 c+1/2 的距离差。 -/
theorem gpd_halfQ' (x c : ℕ) :
    |(x : ℚ) - ((c : ℚ) + 1)| - |(x : ℚ) - ((c : ℚ) + 1 / 2)|
      = if x ≤ c then 1 / 2 else -1 / 2 := by
  by_cases h : x ≤ c
  · have hx : (x : ℚ) ≤ c := by exact_mod_cast h
    rw [if_pos h, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  · have hx : (c : ℚ) + 1 ≤ x := by
      have : c + 1 ≤ x := by omega
      exact_mod_cast this
    rw [if_neg h, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

/-! ## equalizer 分类（原文 Proof I） -/

/-- φ(t)=|t-u|-|t-v|（u≤v）单调：截断线性函数。 -/
theorem gpd_phi_mono {u v : ℚ} (h : u ≤ v) :
    Monotone fun t : ℚ => |t - u| - |t - v| := by
  have hform : ∀ t : ℚ, |t - u| - |t - v|
      = min (max (2 * t - u - v) (-(v - u))) (v - u) := by
    intro t
    rcases le_total t u with ht | ht
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    · rcases le_total t v with ht2 | ht2
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          max_eq_left (by linarith), min_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  intro s t hst
  show |s - u| - |s - v| ≤ |t - u| - |t - v|
  rw [hform s, hform t]
  exact min_le_min (max_le_max (by linarith) le_rfl) le_rfl

/-- φ(t)=|t-u|-|t-v|（v≤u）反单调。 -/
theorem gpd_phi_anti {u v : ℚ} (h : v ≤ u) :
    Antitone fun t : ℚ => |t - u| - |t - v| := by
  intro s t hst
  have hm : |s - v| - |s - u| ≤ |t - v| - |t - u| := gpd_phi_mono h hst
  show |t - u| - |t - v| ≤ |s - u| - |s - v|
  linarith [hm]

/-- 符号切口：f 0<0<f(a-1) 时有 c<a-1 使 f c<0≤f(c+1)。 -/
theorem gpd_sign_cut {a : ℕ} (ha : 2 ≤ a) (f : ℕ → ℚ)
    (hf0 : f 0 < 0) (hf1 : 0 < f (a - 1)) :
    ∃ c, c < a - 1 ∧ f c < 0 ∧ 0 ≤ f (c + 1) := by
  set T := (Finset.range (a - 1)).filter (fun c => f c < 0) with hT
  have hTne : T.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hf0⟩⟩
  obtain ⟨c, hcT, hcmax⟩ := T.exists_max_image id hTne
  have hcT' : c ∈ (Finset.range (a - 1)).filter (fun c => f c < 0) := hcT
  rw [Finset.mem_filter, Finset.mem_range] at hcT'
  refine ⟨c, hcT'.1, hcT'.2, ?_⟩
  by_cases h : c + 1 < a - 1
  · by_contra hcon
    push_neg at hcon
    have hmem : c + 1 ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h, hcon⟩
    have hle := hcmax (c + 1) hmem
    simp only [id] at hle
    omega
  · have heq : c + 1 = a - 1 := by omega
    rw [heq]; exact le_of_lt hf1

/-- f,g 皆单调、端点异号时，f+g=0 的点含于 D1 对角并：
    符号切口左组 y 严格高于右组（原文 Proof I 分离论证，
    切口取 f 变号处则单侧情形亦成立，无需 dx≤dy）。 -/
theorem gpd_diag1_of_mono {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Vtx a b)) (f g : ℕ → ℚ)
    (hf : Monotone f) (hg : Monotone g)
    (hf0 : f 0 < 0) (hf1 : 0 < f (a - 1)) (hg0 : g 0 < 0) (hg1 : 0 < g (b - 1))
    (heq : ∀ w ∈ S, f w.1.val + g w.2.val = 0) : diag1 S := by
  obtain ⟨c, hca, hfc, hfc1⟩ := gpd_sign_cut ha f hf0 hf1
  have hleft : ∀ w ∈ S, w.1.val ≤ c → 1 ≤ w.2.val ∧ f w.1.val < 0 := by
    intro w hw hx
    have hfx : f w.1.val ≤ f c := hf hx
    have hgpos : 0 < g w.2.val := by have h := heq w hw; linarith
    refine ⟨?_, by linarith⟩
    by_contra hy
    push_neg at hy
    have hy0 : w.2.val = 0 := by omega
    rw [hy0] at hgpos; linarith
  have hright : ∀ w ∈ S, c < w.1.val → w.2.val ≤ b - 2 ∧ 0 ≤ f w.1.val := by
    intro w hw hx
    have hfx : f (c + 1) ≤ f w.1.val := hf (by omega)
    have hgnonpos : g w.2.val ≤ 0 := by have h := heq w hw; linarith
    refine ⟨?_, by linarith⟩
    by_contra hy
    push_neg at hy
    have hyb : w.2.val < b := w.2.isLt
    have hy1 : w.2.val = b - 1 := by omega
    rw [hy1] at hgnonpos; linarith
  by_cases hL : ∃ w ∈ S, w.1.val ≤ c
  · by_cases hR : ∃ w ∈ S, c < w.1.val
    · -- 两侧皆有：取左组最低点定横切口
      have hLne : (S.filter fun w => w.1.val ≤ c).Nonempty := by
        obtain ⟨w, hw, hx⟩ := hL
        exact ⟨w, Finset.mem_filter.mpr ⟨hw, hx⟩⟩
      obtain ⟨l0, hl0, hl0min⟩ :=
        (S.filter fun w => w.1.val ≤ c).exists_min_image (fun w => w.2.val) hLne
      rw [Finset.mem_filter] at hl0
      obtain ⟨hl0S, hl0x⟩ := hl0
      have hl0y := (hleft l0 hl0S hl0x).1
      refine ⟨c, l0.2.val - 1, hca, by have := l0.2.isLt; omega, ?_⟩
      intro w hw
      by_cases hx : w.1.val ≤ c
      · left
        have hmin : l0.2.val ≤ w.2.val :=
          hl0min w (Finset.mem_filter.mpr ⟨hw, hx⟩)
        exact ⟨hx, by omega⟩
      · right
        have hfw := (hright w hw (by omega)).2
        have hfl := (hleft l0 hl0S hl0x).2
        have hgw : g w.2.val ≤ 0 := by have h := heq w hw; linarith
        have hgl : 0 < g l0.2.val := by have h := heq l0 hl0S; linarith
        refine ⟨by omega, ?_⟩
        by_contra hy
        push_neg at hy
        have hle : l0.2.val ≤ w.2.val := by omega
        have hmono := hg hle
        linarith
    · -- 只有左组：横切口取 0
      push_neg at hR
      exact ⟨c, 0, hca, by omega, fun w hw =>
        Or.inl ⟨hR w hw, (hleft w hw (hR w hw)).1⟩⟩
  · -- 只有右组（或空）：横切口取 b-2
    push_neg at hL
    exact ⟨c, b - 2, hca, by omega, fun w hw =>
      Or.inr ⟨hL w hw, (hright w hw (hL w hw)).1⟩⟩

/-- f 单调、g 反单调、端点异号时，f+g=0 的点含于 D2 对角并。 -/
theorem gpd_diag2_of_anti {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Vtx a b)) (f g : ℕ → ℚ)
    (hf : Monotone f) (hg : Antitone g)
    (hf0 : f 0 < 0) (hf1 : 0 < f (a - 1)) (hg0 : 0 < g 0) (hg1 : g (b - 1) < 0)
    (heq : ∀ w ∈ S, f w.1.val + g w.2.val = 0) : diag2 S := by
  obtain ⟨c, hca, hfc, hfc1⟩ := gpd_sign_cut ha f hf0 hf1
  have hleft : ∀ w ∈ S, w.1.val ≤ c → w.2.val ≤ b - 2 ∧ f w.1.val < 0 := by
    intro w hw hx
    have hfx : f w.1.val ≤ f c := hf hx
    have hgpos : 0 < g w.2.val := by have h := heq w hw; linarith
    refine ⟨?_, by linarith⟩
    by_contra hy
    push_neg at hy
    have hyb : w.2.val < b := w.2.isLt
    have hy1 : w.2.val = b - 1 := by omega
    rw [hy1] at hgpos; linarith
  have hright : ∀ w ∈ S, c < w.1.val → 1 ≤ w.2.val ∧ 0 ≤ f w.1.val := by
    intro w hw hx
    have hfx : f (c + 1) ≤ f w.1.val := hf (by omega)
    have hgnonpos : g w.2.val ≤ 0 := by have h := heq w hw; linarith
    refine ⟨?_, by linarith⟩
    by_contra hy
    push_neg at hy
    have hy0 : w.2.val = 0 := by omega
    rw [hy0] at hgnonpos; linarith
  by_cases hR : ∃ w ∈ S, c < w.1.val
  · by_cases hL : ∃ w ∈ S, w.1.val ≤ c
    · -- 两侧皆有：取右组最低点定横切口
      have hRne : (S.filter fun w => c < w.1.val).Nonempty := by
        obtain ⟨w, hw, hx⟩ := hR
        exact ⟨w, Finset.mem_filter.mpr ⟨hw, hx⟩⟩
      obtain ⟨r0, hr0, hr0min⟩ :=
        (S.filter fun w => c < w.1.val).exists_min_image (fun w => w.2.val) hRne
      rw [Finset.mem_filter] at hr0
      obtain ⟨hr0S, hr0x⟩ := hr0
      have hr0y := (hright r0 hr0S hr0x).1
      refine ⟨c, r0.2.val - 1, hca, by have := r0.2.isLt; omega, ?_⟩
      intro w hw
      by_cases hx : w.1.val ≤ c
      · left
        have hfl := (hleft w hw hx).2
        have hfr := (hright r0 hr0S hr0x).2
        have hgw : 0 < g w.2.val := by have h := heq w hw; linarith
        have hgr : g r0.2.val ≤ 0 := by have h := heq r0 hr0S; linarith
        refine ⟨hx, ?_⟩
        by_contra hy
        push_neg at hy
        have hle : r0.2.val ≤ w.2.val := by omega
        have hmono := hg hle
        linarith
      · right
        have hmin : r0.2.val ≤ w.2.val :=
          hr0min w (Finset.mem_filter.mpr ⟨hw, by omega⟩)
        exact ⟨by omega, by omega⟩
    · -- 只有右组：横切口取 0
      push_neg at hL
      exact ⟨c, 0, hca, by omega, fun w hw =>
        Or.inr ⟨hL w hw, (hright w hw (hL w hw)).1⟩⟩
  · -- 只有左组（或空）：横切口取 b-2
    push_neg at hR
    exact ⟨c, b - 2, hca, by omega, fun w hw =>
      Or.inl ⟨hR w hw, (hleft w hw (hR w hw)).1⟩⟩

/-- cast 辅助：((a-1:ℕ):ℚ)=(a:ℚ)-1（a≥2）。 -/
theorem gpd_cast_sub_one {a : ℕ} (ha : 2 ≤ a) : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
  rw [Nat.cast_sub (by omega)]; norm_num

/-- p1<q1、p2<q2 时 equalizer 含于 D1。 -/
theorem gpd_diag1_case {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Vtx a b)) {p q : ℚ × ℚ}
    (hp1 : 0 ≤ p.1) (hp1' : p.1 ≤ (a : ℚ) - 1)
    (hp2 : 0 ≤ p.2) (hp2' : p.2 ≤ (b : ℚ) - 1)
    (hq1 : 0 ≤ q.1) (hq1' : q.1 ≤ (a : ℚ) - 1)
    (hq2 : 0 ≤ q.2) (hq2' : q.2 ≤ (b : ℚ) - 1)
    (h1 : p.1 < q.1) (h2 : p.2 < q.2)
    (heq : ∀ w ∈ S, (|(w.1.val : ℚ) - p.1| - |(w.1.val : ℚ) - q.1|)
      + (|(w.2.val : ℚ) - p.2| - |(w.2.val : ℚ) - q.2|) = 0) : diag1 S := by
  apply gpd_diag1_of_mono ha hb S
    (fun x : ℕ => |(x : ℚ) - p.1| - |(x : ℚ) - q.1|)
    (fun y : ℕ => |(y : ℚ) - p.2| - |(y : ℚ) - q.2|)
  · intro x y hxy
    exact gpd_phi_mono h1.le (by exact_mod_cast hxy : (x : ℚ) ≤ y)
  · intro x y hxy
    exact gpd_phi_mono h2.le (by exact_mod_cast hxy : (x : ℚ) ≤ y)
  · show |((0 : ℕ) : ℚ) - p.1| - |((0 : ℕ) : ℚ) - q.1| < 0
    rw [Nat.cast_zero, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · show |((a - 1 : ℕ) : ℚ) - p.1| - |((a - 1 : ℕ) : ℚ) - q.1| > 0
    rw [gpd_cast_sub_one ha, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · show |((0 : ℕ) : ℚ) - p.2| - |((0 : ℕ) : ℚ) - q.2| < 0
    rw [Nat.cast_zero, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · show |((b - 1 : ℕ) : ℚ) - p.2| - |((b - 1 : ℕ) : ℚ) - q.2| > 0
    rw [gpd_cast_sub_one hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · exact heq

/-- p1<q1、q2<p2 时 equalizer 含于 D2。 -/
theorem gpd_diag2_case {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Vtx a b)) {p q : ℚ × ℚ}
    (hp1 : 0 ≤ p.1) (hp1' : p.1 ≤ (a : ℚ) - 1)
    (hp2 : 0 ≤ p.2) (hp2' : p.2 ≤ (b : ℚ) - 1)
    (hq1 : 0 ≤ q.1) (hq1' : q.1 ≤ (a : ℚ) - 1)
    (hq2 : 0 ≤ q.2) (hq2' : q.2 ≤ (b : ℚ) - 1)
    (h1 : p.1 < q.1) (h2 : q.2 < p.2)
    (heq : ∀ w ∈ S, (|(w.1.val : ℚ) - p.1| - |(w.1.val : ℚ) - q.1|)
      + (|(w.2.val : ℚ) - p.2| - |(w.2.val : ℚ) - q.2|) = 0) : diag2 S := by
  apply gpd_diag2_of_anti ha hb S
    (fun x : ℕ => |(x : ℚ) - p.1| - |(x : ℚ) - q.1|)
    (fun y : ℕ => |(y : ℚ) - p.2| - |(y : ℚ) - q.2|)
  · intro x y hxy
    exact gpd_phi_mono h1.le (by exact_mod_cast hxy : (x : ℚ) ≤ y)
  · intro x y hxy
    exact gpd_phi_anti h2.le (by exact_mod_cast hxy : (x : ℚ) ≤ y)
  · show |((0 : ℕ) : ℚ) - p.1| - |((0 : ℕ) : ℚ) - q.1| < 0
    rw [Nat.cast_zero, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · show |((a - 1 : ℕ) : ℚ) - p.1| - |((a - 1 : ℕ) : ℚ) - q.1| > 0
    rw [gpd_cast_sub_one ha, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · show |((0 : ℕ) : ℚ) - p.2| - |((0 : ℕ) : ℚ) - q.2| > 0
    rw [Nat.cast_zero, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · show |((b - 1 : ℕ) : ℚ) - p.2| - |((b - 1 : ℕ) : ℚ) - q.2| < 0
    rw [gpd_cast_sub_one hb, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · exact heq

/-- 同横坐标（p1=q1、p2≠q2）时 equalizer 含于内部横线（空集含于对角并）。 -/
theorem gpd_lineY_case {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Vtx a b)) {p q : ℚ × ℚ}
    (hp2 : 0 ≤ p.2) (hp2' : p.2 ≤ (b : ℚ) - 1)
    (hq2 : 0 ≤ q.2) (hq2' : q.2 ≤ (b : ℚ) - 1)
    (h1 : p.1 = q.1) (h2 : p.2 ≠ q.2)
    (heq : ∀ w ∈ S, (|(w.1.val : ℚ) - p.1| - |(w.1.val : ℚ) - q.1|)
      + (|(w.2.val : ℚ) - p.2| - |(w.2.val : ℚ) - q.2|) = 0) :
    lineCont S ∨ diag1 S ∨ diag2 S := by
  by_cases hS : S.Nonempty
  · obtain ⟨w0, hw0⟩ := hS
    have key : ∀ w ∈ S, 2 * (w.2.val : ℚ) = p.2 + q.2 := by
      intro w hw
      have h := heq w hw
      rw [h1] at h
      have habs : |(w.2.val : ℚ) - p.2| = |(w.2.val : ℚ) - q.2| := by linarith [h]
      rcases abs_eq_abs.mp habs with h' | h'
      · exfalso; exact h2 (by linarith)
      · linarith
    have h0 := key w0 hw0
    have hy0 : 0 < w0.2.val ∧ w0.2.val < b - 1 := by
      constructor
      · by_contra hc
        push_neg at hc
        have hz : w0.2.val = 0 := by omega
        rw [hz] at h0
        norm_num at h0
        exact h2 (by linarith)
      · by_contra hc
        push_neg at hc
        have hyb : w0.2.val < b := w0.2.isLt
        have hz : w0.2.val = b - 1 := by omega
        rw [hz, gpd_cast_sub_one hb] at h0
        exact h2 (by linarith)
    refine Or.inl (Or.inr ⟨w0.2.val, hy0.1, hy0.2, ?_⟩)
    intro w hw
    have hw' := key w hw
    have hcast : (w.2.val : ℚ) = (w0.2.val : ℚ) := by linarith
    exact_mod_cast hcast
  · refine Or.inr (Or.inl ⟨0, 0, by omega, by omega, ?_⟩)
    intro w hw
    exact absurd ⟨w, hw⟩ hS

/-- 同纵坐标（p2=q2、p1≠q1）时 equalizer 含于内部竖线（空集含于对角并）。 -/
theorem gpd_lineX_case {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Vtx a b)) {p q : ℚ × ℚ}
    (hp1 : 0 ≤ p.1) (hp1' : p.1 ≤ (a : ℚ) - 1)
    (hq1 : 0 ≤ q.1) (hq1' : q.1 ≤ (a : ℚ) - 1)
    (h2 : p.2 = q.2) (h1 : p.1 ≠ q.1)
    (heq : ∀ w ∈ S, (|(w.1.val : ℚ) - p.1| - |(w.1.val : ℚ) - q.1|)
      + (|(w.2.val : ℚ) - p.2| - |(w.2.val : ℚ) - q.2|) = 0) :
    lineCont S ∨ diag1 S ∨ diag2 S := by
  by_cases hS : S.Nonempty
  · obtain ⟨w0, hw0⟩ := hS
    have key : ∀ w ∈ S, 2 * (w.1.val : ℚ) = p.1 + q.1 := by
      intro w hw
      have h := heq w hw
      rw [h2] at h
      have habs : |(w.1.val : ℚ) - p.1| = |(w.1.val : ℚ) - q.1| := by linarith [h]
      rcases abs_eq_abs.mp habs with h' | h'
      · exfalso; exact h1 (by linarith)
      · linarith
    have h0 := key w0 hw0
    have hx0 : 0 < w0.1.val ∧ w0.1.val < a - 1 := by
      constructor
      · by_contra hc
        push_neg at hc
        have hz : w0.1.val = 0 := by omega
        rw [hz] at h0
        norm_num at h0
        exact h1 (by linarith)
      · by_contra hc
        push_neg at hc
        have hxb : w0.1.val < a := w0.1.isLt
        have hz : w0.1.val = a - 1 := by omega
        rw [hz, gpd_cast_sub_one ha] at h0
        exact h1 (by linarith)
    refine Or.inl (Or.inl ⟨w0.1.val, hx0.1, hx0.2, ?_⟩)
    intro w hw
    have hw' := key w hw
    have hcast : (w.1.val : ℚ) = (w0.1.val : ℚ) := by linarith
    exact_mod_cast hcast
  · refine Or.inr (Or.inl ⟨0, 0, by omega, by omega, ?_⟩)
    intro w hw
    exact absurd ⟨w, hw⟩ hS

/-- 一般分类：矩形内两不同点 p,q 的 equalizer 含于内部线或对角并。 -/
theorem gpd_classify {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (S : Finset (Vtx a b)) {p q : ℚ × ℚ}
    (hp1 : 0 ≤ p.1) (hp1' : p.1 ≤ (a : ℚ) - 1)
    (hp2 : 0 ≤ p.2) (hp2' : p.2 ≤ (b : ℚ) - 1)
    (hq1 : 0 ≤ q.1) (hq1' : q.1 ≤ (a : ℚ) - 1)
    (hq2 : 0 ≤ q.2) (hq2' : q.2 ≤ (b : ℚ) - 1)
    (hne : p ≠ q)
    (heq : ∀ w ∈ S, mdist (vcoord w) p = mdist (vcoord w) q) :
    lineCont S ∨ diag1 S ∨ diag2 S := by
  have heq' : ∀ w ∈ S, (|(w.1.val : ℚ) - p.1| - |(w.1.val : ℚ) - q.1|)
      + (|(w.2.val : ℚ) - p.2| - |(w.2.val : ℚ) - q.2|) = 0 := by
    intro w hw
    have h := heq w hw
    simp only [mdist, vcoord] at h
    linarith [h]
  have heq'' : ∀ w ∈ S, (|(w.1.val : ℚ) - q.1| - |(w.1.val : ℚ) - p.1|)
      + (|(w.2.val : ℚ) - q.2| - |(w.2.val : ℚ) - p.2|) = 0 := by
    intro w hw
    have h := heq' w hw
    linarith [h]
  rcases lt_trichotomy p.1 q.1 with h1 | h1 | h1 <;>
    rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
  · exact Or.inr (Or.inl (gpd_diag1_case ha hb S hp1 hp1' hp2 hp2'
      hq1 hq1' hq2 hq2' h1 h2 heq'))
  · exact gpd_lineX_case ha hb S hp1 hp1' hq1 hq1' h2 (ne_of_lt h1) heq'
  · exact Or.inr (Or.inr (gpd_diag2_case ha hb S hp1 hp1' hp2 hp2'
      hq1 hq1' hq2 hq2' h1 h2 heq'))
  · exact gpd_lineY_case ha hb S hp2 hp2' hq2 hq2' h1 (ne_of_lt h2) heq'
  · exact absurd (Prod.ext h1 h2) hne
  · exact gpd_lineY_case ha hb S hp2 hp2' hq2 hq2' h1 (ne_of_gt h2) heq'
  · exact Or.inr (Or.inr (gpd_diag2_case ha hb S hq1 hq1' hq2 hq2'
      hp1 hp1' hp2 hp2' h1 h2 heq''))
  · exact gpd_lineX_case ha hb S hp1 hp1' hq1 hq1' h2 (ne_of_gt h1) heq'
  · exact Or.inr (Or.inl (gpd_diag1_case ha hb S hq1 hq1' hq2 hq2'
      hp1 hp1' hp2 hp2' h1 h2 heq''))

/-! ## 障碍反向：内部线与对角并都是 equalizer -/

theorem gpd_not_vRes_of_eq {a b : ℕ} {S : Finset (Vtx a b)}
    (u v : Vtx a b) (hne : u ≠ v)
    (heq : ∀ w ∈ S, mdist (vcoord w) (vcoord u) = mdist (vcoord w) (vcoord v)) :
    ¬ vRes S := by
  intro h
  obtain ⟨w, hw, hne'⟩ := h u v hne
  exact hne' (heq w hw)

theorem gpd_not_eRes_of_eq {a b : ℕ} {S : Finset (Vtx a b)}
    (e₁ e₂ : Edge a b) (hne : e₁ ≠ e₂)
    (heq : ∀ w ∈ S, edist w e₁ = edist w e₂) : ¬ eRes S := by
  intro h
  obtain ⟨w, hw, hne'⟩ := h e₁ e₂ hne
  exact hne' (heq w hw)

/-- D1 是顶点 (c,d),(c+1,d+1) 的 equalizer（同 gpd_vertex_equalizer）。 -/
theorem gpd_diag1_not_vRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : diag1 S) : ¬ vRes S := by
  obtain ⟨c, d, hc, hd, hS⟩ := h
  apply gpd_not_vRes_of_eq (⟨c, by omega⟩, ⟨d, by omega⟩)
    (⟨c + 1, by omega⟩, ⟨d + 1, by omega⟩)
  · intro hcon
    have h1 := congrArg (fun w : Vtx a b => w.1.val) hcon
    dsimp only at h1
    omega
  · intro w hw
    have hx := gpd_stepQ w.1.val c
    have hy := gpd_stepQ w.2.val d
    simp only [mdist, vcoord]
    push_cast
    rcases hS w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1] at hx
      rw [if_neg (by omega : ¬ w.2.val ≤ d)] at hy
      linarith [hx, hy]
    · rw [if_neg (by omega : ¬ w.1.val ≤ c)] at hx
      rw [if_pos h2] at hy
      linarith [hx, hy]

/-- D2 是顶点 (c+1,d),(c,d+1) 的 equalizer。 -/
theorem gpd_diag2_not_vRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : diag2 S) : ¬ vRes S := by
  obtain ⟨c, d, hc, hd, hS⟩ := h
  apply gpd_not_vRes_of_eq (⟨c + 1, by omega⟩, ⟨d, by omega⟩)
    (⟨c, by omega⟩, ⟨d + 1, by omega⟩)
  · intro hcon
    have h1 := congrArg (fun w : Vtx a b => w.1.val) hcon
    dsimp only at h1
    omega
  · intro w hw
    have hx := gpd_stepQ w.1.val c
    have hy := gpd_stepQ w.2.val d
    simp only [mdist, vcoord]
    push_cast
    rcases hS w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1] at hx
      rw [if_pos h2] at hy
      linarith [hx, hy]
    · rw [if_neg (by omega : ¬ w.1.val ≤ c)] at hx
      rw [if_neg (by omega : ¬ w.2.val ≤ d)] at hy
      linarith [hx, hy]

/-- D1 是边中点 (c+1/2,d),(c+1,d+1/2) 的 equalizer。 -/
theorem gpd_diag1_not_eRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : diag1 S) : ¬ eRes S := by
  obtain ⟨c, d, hc, hd, hS⟩ := h
  apply gpd_not_eRes_of_eq (Edge.horiz ⟨c, hc⟩ ⟨d, by omega⟩)
    (Edge.vert ⟨c + 1, by omega⟩ ⟨d, hd⟩)
  · intro hcon; simp at hcon
  · intro w hw
    have hx := gpd_halfQ' w.1.val c
    have hy := gpd_halfQ w.2.val d
    simp only [edist, mdist, vcoord, mid]
    push_cast
    rcases hS w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1] at hx
      rw [if_neg (by omega : ¬ w.2.val ≤ d)] at hy
      linarith [hx, hy]
    · rw [if_neg (by omega : ¬ w.1.val ≤ c)] at hx
      rw [if_pos h2] at hy
      linarith [hx, hy]

/-- D2 是边中点 (c+1/2,d),(c,d+1/2) 的 equalizer（同 gpd_edge_equalizer）。 -/
theorem gpd_diag2_not_eRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : diag2 S) : ¬ eRes S := by
  obtain ⟨c, d, hc, hd, hS⟩ := h
  apply gpd_not_eRes_of_eq (Edge.horiz ⟨c, hc⟩ ⟨d, by omega⟩)
    (Edge.vert ⟨c, by omega⟩ ⟨d, hd⟩)
  · intro hcon; simp at hcon
  · intro w hw
    have hx := gpd_halfQ w.1.val c
    have hy := gpd_halfQ w.2.val d
    simp only [edist, mdist, vcoord, mid]
    push_cast
    rcases hS w hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos h1] at hx
      rw [if_pos h2] at hy
      linarith [hx, hy]
    · rw [if_neg (by omega : ¬ w.1.val ≤ c)] at hx
      rw [if_neg (by omega : ¬ w.2.val ≤ d)] at hy
      linarith [hx, hy]

/-- 内部竖线 x=c 是顶点 (c-1,0),(c+1,0) 的 equalizer。 -/
theorem gpd_lineX_not_vRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : lineX S) : ¬ vRes S := by
  obtain ⟨c, hc0, hc, hS⟩ := h
  have hcast : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  apply gpd_not_vRes_of_eq (⟨c - 1, by omega⟩, ⟨0, by omega⟩)
    (⟨c + 1, by omega⟩, ⟨0, by omega⟩)
  · intro hcon
    have h1 := congrArg (fun w : Vtx a b => w.1.val) hcon
    dsimp only at h1
    omega
  · intro w hw
    have hx : w.1.val = c := hS w hw
    simp only [mdist, vcoord, hcast]
    rw [hx]
    push_cast
    rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ c - (c - 1)),
      abs_of_nonpos (by linarith : (c:ℚ) - (c + 1) ≤ 0)]
    ring

/-- 内部竖线 x=c 是横边中点 (c-1/2,0),(c+1/2,0) 的 equalizer。 -/
theorem gpd_lineX_not_eRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : lineX S) : ¬ eRes S := by
  obtain ⟨c, hc0, hc, hS⟩ := h
  have hcast : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  apply gpd_not_eRes_of_eq (Edge.horiz ⟨c - 1, by omega⟩ ⟨0, by omega⟩)
    (Edge.horiz ⟨c, hc⟩ ⟨0, by omega⟩)
  · intro hcon
    simp only [Edge.horiz.injEq] at hcon
    have h1 := congrArg Fin.val hcon.1
    dsimp only at h1
    omega
  · intro w hw
    have hx : w.1.val = c := hS w hw
    simp only [edist, mdist, vcoord, mid, hcast]
    rw [hx]
    push_cast
    rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ c - (c - 1 + 1 / 2)),
      abs_of_nonpos (by linarith : (c:ℚ) - (c + 1 / 2) ≤ 0)]
    ring

/-- 内部横线 y=c 是顶点 (0,c-1),(0,c+1) 的 equalizer。 -/
theorem gpd_lineY_not_vRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : lineY S) : ¬ vRes S := by
  obtain ⟨c, hc0, hc, hS⟩ := h
  have hcast : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  apply gpd_not_vRes_of_eq (⟨0, by omega⟩, ⟨c - 1, by omega⟩)
    (⟨0, by omega⟩, ⟨c + 1, by omega⟩)
  · intro hcon
    have h1 := congrArg (fun w : Vtx a b => w.2.val) hcon
    dsimp only at h1
    omega
  · intro w hw
    have hy : w.2.val = c := hS w hw
    simp only [mdist, vcoord, hcast]
    rw [hy]
    push_cast
    rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ c - (c - 1)),
      abs_of_nonpos (by linarith : (c:ℚ) - (c + 1) ≤ 0)]
    ring

/-- 内部横线 y=c 是竖边中点 (0,c-1/2),(0,c+1/2) 的 equalizer。 -/
theorem gpd_lineY_not_eRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : lineY S) : ¬ eRes S := by
  obtain ⟨c, hc0, hc, hS⟩ := h
  have hcast : ((c - 1 : ℕ) : ℚ) = (c : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  apply gpd_not_eRes_of_eq (Edge.vert ⟨0, by omega⟩ ⟨c - 1, by omega⟩)
    (Edge.vert ⟨0, by omega⟩ ⟨c, hc⟩)
  · intro hcon
    simp only [Edge.vert.injEq] at hcon
    have h1 := congrArg Fin.val hcon.2
    dsimp only at h1
    omega
  · intro w hw
    have hy : w.2.val = c := hS w hw
    simp only [edist, mdist, vcoord, mid, hcast]
    rw [hy]
    push_cast
    rw [abs_of_nonneg (by linarith : (0:ℚ) ≤ c - (c - 1 + 1 / 2)),
      abs_of_nonpos (by linarith : (c:ℚ) - (c + 1 / 2) ≤ 0)]
    ring

theorem gpd_obstruction_not_vRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : lineCont S ∨ diag1 S ∨ diag2 S) : ¬ vRes S := by
  rcases h with hl | hd1 | hd2
  · rcases hl with hl | hl
    · exact gpd_lineX_not_vRes ha hb hl
    · exact gpd_lineY_not_vRes ha hb hl
  · exact gpd_diag1_not_vRes ha hb hd1
  · exact gpd_diag2_not_vRes ha hb hd2

theorem gpd_obstruction_not_eRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : lineCont S ∨ diag1 S ∨ diag2 S) : ¬ eRes S := by
  rcases h with hl | hd1 | hd2
  · rcases hl with hl | hl
    · exact gpd_lineX_not_eRes ha hb hl
    · exact gpd_lineY_not_eRes ha hb hl
  · exact gpd_diag1_not_eRes ha hb hd1
  · exact gpd_diag2_not_eRes ha hb hd2

/-! ## 非分辨 ⟹ 障碍；spans 组合 -/

/-- 顶点坐标在矩形内。 -/
theorem gpd_vcoord_bounds {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (u : Vtx a b) :
    0 ≤ (vcoord u).1 ∧ (vcoord u).1 ≤ (a : ℚ) - 1
      ∧ 0 ≤ (vcoord u).2 ∧ (vcoord u).2 ≤ (b : ℚ) - 1 := by
  have h1 : u.1.val ≤ a - 1 := by have := u.1.isLt; omega
  have h2 : u.2.val ≤ b - 1 := by have := u.2.isLt; omega
  refine ⟨by show (0:ℚ) ≤ u.1.val; positivity, ?_, by show (0:ℚ) ≤ u.2.val; positivity, ?_⟩
  · have h : (u.1.val : ℚ) ≤ ((a - 1 : ℕ) : ℚ) := by exact_mod_cast h1
    rwa [gpd_cast_sub_one ha] at h
  · have h : (u.2.val : ℚ) ≤ ((b - 1 : ℕ) : ℚ) := by exact_mod_cast h2
    rwa [gpd_cast_sub_one hb] at h

theorem gpd_vcoord_ne {a b : ℕ} {u v : Vtx a b} (h : u ≠ v) :
    vcoord u ≠ vcoord v := by
  intro hcon
  apply h
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  simp only [vcoord, Prod.mk.injEq] at hcon
  exact Prod.ext (Fin.ext (by exact_mod_cast hcon.1))
    (Fin.ext (by exact_mod_cast hcon.2))

/-- 边中点在矩形内。 -/
theorem gpd_mid_bounds {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (e : Edge a b) :
    0 ≤ (mid e).1 ∧ (mid e).1 ≤ (a : ℚ) - 1
      ∧ 0 ≤ (mid e).2 ∧ (mid e).2 ≤ (b : ℚ) - 1 := by
  cases e with
  | horiz i j =>
    have hi : i.val ≤ a - 2 := by have := i.isLt; omega
    have hj : j.val ≤ b - 1 := by have := j.isLt; omega
    have hiq : (i.val : ℚ) ≤ (a : ℚ) - 2 := by
      have h : (i.val : ℚ) ≤ ((a - 2 : ℕ) : ℚ) := by exact_mod_cast hi
      rwa [show ((a - 2 : ℕ) : ℚ) = (a : ℚ) - 2 by
        rw [Nat.cast_sub (by omega)]; norm_num] at h
    have hjq : (j.val : ℚ) ≤ (b : ℚ) - 1 := by
      have h : (j.val : ℚ) ≤ ((b - 1 : ℕ) : ℚ) := by exact_mod_cast hj
      rwa [gpd_cast_sub_one hb] at h
    simp only [mid]
    refine ⟨by positivity, by linarith, by positivity, hjq⟩
  | vert i j =>
    have hi : i.val ≤ a - 1 := by have := i.isLt; omega
    have hj : j.val ≤ b - 2 := by have := j.isLt; omega
    have hiq : (i.val : ℚ) ≤ (a : ℚ) - 1 := by
      have h : (i.val : ℚ) ≤ ((a - 1 : ℕ) : ℚ) := by exact_mod_cast hi
      rwa [gpd_cast_sub_one ha] at h
    have hjq : (j.val : ℚ) ≤ (b : ℚ) - 2 := by
      have h : (j.val : ℚ) ≤ ((b - 2 : ℕ) : ℚ) := by exact_mod_cast hj
      rwa [show ((b - 2 : ℕ) : ℚ) = (b : ℚ) - 2 by
        rw [Nat.cast_sub (by omega)]; norm_num] at h
    simp only [mid]
    refine ⟨by positivity, hiq, by positivity, by linarith⟩

/-- 边中点单射：横边中点横坐标半整数、纵坐标整数，竖边反之。 -/
theorem gpd_mid_ne {a b : ℕ} {e₁ e₂ : Edge a b} (h : e₁ ≠ e₂) :
    mid e₁ ≠ mid e₂ := by
  intro hcon
  apply h
  cases e₁ with
  | horiz i j =>
    cases e₂ with
    | horiz i' j' =>
      simp only [mid, Prod.mk.injEq] at hcon
      have hi : i = i' := Fin.ext (by
        have h1 : (i.val : ℚ) = i'.val := by linarith [hcon.1]
        exact_mod_cast h1)
      have hj : j = j' := Fin.ext (by exact_mod_cast hcon.2)
      rw [hi, hj]
    | vert i' j' =>
      simp only [mid, Prod.mk.injEq] at hcon
      have h2 : 2 * (i.val : ℚ) + 1 = 2 * (i'.val : ℚ) := by linarith [hcon.1]
      have h3 : 2 * i.val + 1 = 2 * i'.val := by exact_mod_cast h2
      omega
  | vert i j =>
    cases e₂ with
    | horiz i' j' =>
      simp only [mid, Prod.mk.injEq] at hcon
      have h2 : 2 * (i.val : ℚ) = 2 * (i'.val : ℚ) + 1 := by linarith [hcon.1]
      have h3 : 2 * i.val = 2 * i'.val + 1 := by exact_mod_cast h2
      omega
    | vert i' j' =>
      simp only [mid, Prod.mk.injEq] at hcon
      have hi : i = i' := Fin.ext (by exact_mod_cast hcon.1)
      have hj : j = j' := Fin.ext (by
        have h1 : (j.val : ℚ) = j'.val := by linarith [hcon.2]
        exact_mod_cast h1)
      rw [hi, hj]

theorem gpd_obstruction_of_not_vRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : ¬ vRes S) :
    lineCont S ∨ diag1 S ∨ diag2 S := by
  have h' : ¬ (∀ u v : Vtx a b, u ≠ v → ∃ w ∈ S,
      mdist (vcoord w) (vcoord u) ≠ mdist (vcoord w) (vcoord v)) := h
  push_neg at h'
  obtain ⟨u, v, hne, heq⟩ := h'
  have hu := gpd_vcoord_bounds ha hb u
  have hv := gpd_vcoord_bounds ha hb v
  exact gpd_classify ha hb S hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
    hv.1 hv.2.1 hv.2.2.1 hv.2.2.2 (gpd_vcoord_ne hne) heq

theorem gpd_obstruction_of_not_eRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : ¬ eRes S) :
    lineCont S ∨ diag1 S ∨ diag2 S := by
  have h' : ¬ (∀ e₁ e₂ : Edge a b, e₁ ≠ e₂ → ∃ w ∈ S,
      edist w e₁ ≠ edist w e₂) := h
  push_neg at h'
  obtain ⟨e₁, e₂, hne, heq⟩ := h'
  have h1 := gpd_mid_bounds ha hb e₁
  have h2 := gpd_mid_bounds ha hb e₂
  apply gpd_classify ha hb S h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
    h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 (gpd_mid_ne hne)
  intro w hw
  have h' := heq w hw
  simp only [edist] at h'
  linarith [h']

/-- 不跨横轴 ⟹ 缺左极端或缺右极端。 -/
theorem gpd_spansX_cases {a b : ℕ} {S : Finset (Vtx a b)} (h : ¬ spansX S) :
    (∀ w ∈ S, w.1.val ≠ 0) ∨ (∀ w ∈ S, w.1.val ≠ a - 1) := by
  by_cases h0 : ∃ w ∈ S, w.1.val = 0
  · right
    intro w hw hcon
    exact h ⟨h0, w, hw, hcon⟩
  · left
    push_neg at h0
    exact h0

theorem gpd_spansY_cases {a b : ℕ} {S : Finset (Vtx a b)} (h : ¬ spansY S) :
    (∀ w ∈ S, w.2.val ≠ 0) ∨ (∀ w ∈ S, w.2.val ≠ b - 1) := by
  by_cases h0 : ∃ w ∈ S, w.2.val = 0
  · right
    intro w hw hcon
    exact h ⟨h0, w, hw, hcon⟩
  · left
    push_neg at h0
    exact h0

/-- 两轴皆不跨 ⟹ 含于角矩形 ⟹ 含于对角并（原文 Proof II 首段）。 -/
theorem gpd_obstruction_of_not_spans {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (hx : ¬ spansX S) (hy : ¬ spansY S) :
    lineCont S ∨ diag1 S ∨ diag2 S := by
  rcases gpd_spansX_cases hx with hx0 | hx1 <;>
    rcases gpd_spansY_cases hy with hy0 | hy1
  · exact Or.inr (Or.inr ⟨0, 0, by omega, by omega, fun w hw =>
      Or.inr ⟨by have := hx0 w hw; omega, by have := hy0 w hw; omega⟩⟩)
  · exact Or.inr (Or.inl ⟨0, b - 2, by omega, by omega, fun w hw =>
      Or.inr ⟨by have := hx0 w hw; omega,
        by have h1 := hy1 w hw; have h2 := w.2.isLt; omega⟩⟩)
  · exact Or.inr (Or.inl ⟨a - 2, 0, by omega, by omega, fun w hw =>
      Or.inl ⟨by have h1 := hx1 w hw; have h2 := w.1.isLt; omega,
        by have := hy0 w hw; omega⟩⟩)
  · exact Or.inr (Or.inr ⟨a - 2, b - 2, by omega, by omega, fun w hw =>
      Or.inl ⟨by have h1 := hx1 w hw; have h2 := w.1.isLt; omega,
        by have h1 := hy1 w hw; have h2 := w.2.isLt; omega⟩⟩)

/-- 跨一轴且含于 D2 ⟹ 两块非空（同序障碍）。 -/
theorem gpd_sameDiag_of_diag2_spans {a b : ℕ} {S : Finset (Vtx a b)}
    (h : diag2 S) (hs : spansX S ∨ spansY S) : sameDiag S := by
  obtain ⟨c, d, hc, hd, hS⟩ := h
  refine ⟨c, d, hc, hd, hS, ?_, ?_⟩
  · rcases hs with (⟨⟨w, hw, hx⟩, -⟩ | ⟨⟨w, hw, hx⟩, -⟩) <;>
      refine ⟨w, hw, ?_⟩
    · rcases hS w hw with h' | h'
      · exact h'
      · exfalso; omega
    · rcases hS w hw with h' | h'
      · exact h'
      · exfalso; omega
  · rcases hs with (⟨-, ⟨w, hw, hx⟩⟩ | ⟨-, ⟨w, hw, hx⟩⟩) <;>
      refine ⟨w, hw, ?_⟩
    · rcases hS w hw with h' | h'
      · exfalso; omega
      · exact h'
    · rcases hS w hw with h' | h'
      · exfalso; omega
      · exact h'

/-- 跨一轴且含于 D1 ⟹ 两块非空（逆序障碍）。 -/
theorem gpd_revDiag_of_diag1_spans {a b : ℕ} {S : Finset (Vtx a b)}
    (h : diag1 S) (hs : spansX S ∨ spansY S) : revDiag S := by
  obtain ⟨c, d, hc, hd, hS⟩ := h
  refine ⟨c, d, hc, hd, hS, ?_, ?_⟩
  · rcases hs with (⟨⟨w, hw, hx⟩, -⟩ | ⟨-, ⟨w, hw, hx⟩⟩) <;>
      refine ⟨w, hw, ?_⟩
    · rcases hS w hw with h' | h'
      · exact h'
      · exfalso; omega
    · rcases hS w hw with h' | h'
      · exact h'
      · exfalso; omega
  · rcases hs with (⟨-, ⟨w, hw, hx⟩⟩ | ⟨⟨w, hw, hx⟩, -⟩) <;>
      refine ⟨w, hw, ?_⟩
    · rcases hS w hw with h' | h'
      · exfalso; omega
      · exact h'
    · rcases hS w hw with h' | h'
      · exfalso; omega
      · exact h'

/-- 顶点/边分辨的统一刻画（原文 Proof I+II）。 -/
theorem gpd_res_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} {P : Prop}
    (hnot : P → ¬ (lineCont S ∨ diag1 S ∨ diag2 S))
    (hof : ¬ P → lineCont S ∨ diag1 S ∨ diag2 S) :
    P ↔ (spansX S ∨ spansY S) ∧ ¬ sameDiag S ∧ ¬ revDiag S ∧ ¬ lineCont S := by
  constructor
  · intro hP
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hs
      push_neg at hs
      exact hnot hP (gpd_obstruction_of_not_spans ha hb hs.1 hs.2)
    · rintro ⟨c, d, hc, hd, hS, -, -⟩
      exact hnot hP (Or.inr (Or.inr ⟨c, d, hc, hd, hS⟩))
    · rintro ⟨c, d, hc, hd, hS, -, -⟩
      exact hnot hP (Or.inr (Or.inl ⟨c, d, hc, hd, hS⟩))
    · intro hl
      exact hnot hP (Or.inl hl)
  · rintro ⟨hs, hsame, hrev, hline⟩
    by_contra hP
    rcases hof hP with hl | hd1 | hd2
    · exact hline hl
    · exact hrev (gpd_revDiag_of_diag1_spans hd1 hs)
    · exact hsame (gpd_sameDiag_of_diag2_spans hd2 hs)

theorem vRes_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset (Vtx a b)) :
    vRes S ↔ (spansX S ∨ spansY S) ∧ ¬ sameDiag S ∧ ¬ revDiag S ∧ ¬ lineCont S :=
  gpd_res_iff ha hb
    (fun hP hobs => gpd_obstruction_not_vRes ha hb hobs hP)
    (gpd_obstruction_of_not_vRes ha hb)

theorem eRes_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset (Vtx a b)) :
    eRes S ↔ (spansX S ∨ spansY S) ∧ ¬ sameDiag S ∧ ¬ revDiag S ∧ ¬ lineCont S :=
  gpd_res_iff ha hb
    (fun hP hobs => gpd_obstruction_not_eRes ha hb hobs hP)
    (gpd_obstruction_of_not_eRes ha hb)

/-! ## 混合分辨（原文 Proof III） -/

theorem gpd_not_mRes_of_eq {a b : ℕ} {S : Finset (Vtx a b)}
    (o₁ o₂ : Vtx a b ⊕ Edge a b) (hne : o₁ ≠ o₂)
    (heq : ∀ w ∈ S, odist w o₁ = odist w o₂) : ¬ mRes S := by
  intro h
  obtain ⟨w, hw, hne'⟩ := h o₁ o₂ hne
  exact hne' (heq w hw)

/-- slab equalizer 迫使跨横轴：缺一侧极端则顶点与相邻横边在 slab 内等距。 -/
theorem gpd_spansX_of_mRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : mRes S) : spansX S := by
  by_contra hx
  rcases gpd_spansX_cases hx with hx0 | hx1
  · apply gpd_not_mRes_of_eq (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩))
      (Sum.inr (Edge.horiz ⟨0, by omega⟩ ⟨0, by omega⟩)) (by simp) _ h
    intro w hw
    have hxq : (1 : ℚ) ≤ w.1.val := by
      have h1 : 1 ≤ w.1.val := by have := hx0 w hw; omega
      exact_mod_cast h1
    have hyq : (0 : ℚ) ≤ w.2.val := by positivity
    simp only [odist, edist, mdist, vcoord, mid]
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring
  · have hcast : ((a - 2 : ℕ) : ℚ) = (a : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    apply gpd_not_mRes_of_eq (Sum.inl (⟨a - 2, by omega⟩, ⟨0, by omega⟩))
      (Sum.inr (Edge.horiz ⟨a - 2, by omega⟩ ⟨0, by omega⟩)) (by simp) _ h
    intro w hw
    have hxq : (w.1.val : ℚ) ≤ (a : ℚ) - 2 := by
      have h1 : w.1.val ≤ a - 2 := by
        have h2 := hx1 w hw; have h3 := w.1.isLt; omega
      have h' : (w.1.val : ℚ) ≤ ((a - 2 : ℕ) : ℚ) := by exact_mod_cast h1
      rwa [hcast] at h'
    have hyq : (0 : ℚ) ≤ w.2.val := by positivity
    simp only [odist, edist, mdist, vcoord, mid, hcast]
    push_cast
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonpos (by linarith)]
    ring

/-- slab equalizer 迫使跨纵轴。 -/
theorem gpd_spansY_of_mRes {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (h : mRes S) : spansY S := by
  by_contra hy
  rcases gpd_spansY_cases hy with hy0 | hy1
  · apply gpd_not_mRes_of_eq (Sum.inl (⟨0, by omega⟩, ⟨1, by omega⟩))
      (Sum.inr (Edge.vert ⟨0, by omega⟩ ⟨0, by omega⟩)) (by simp) _ h
    intro w hw
    have hyq : (1 : ℚ) ≤ w.2.val := by
      have h1 : 1 ≤ w.2.val := by have := hy0 w hw; omega
      exact_mod_cast h1
    have hxq : (0 : ℚ) ≤ w.1.val := by positivity
    simp only [odist, edist, mdist, vcoord, mid]
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    ring
  · have hcast : ((b - 2 : ℕ) : ℚ) = (b : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    apply gpd_not_mRes_of_eq (Sum.inl (⟨0, by omega⟩, ⟨b - 2, by omega⟩))
      (Sum.inr (Edge.vert ⟨0, by omega⟩ ⟨b - 2, by omega⟩)) (by simp) _ h
    intro w hw
    have hyq : (w.2.val : ℚ) ≤ (b : ℚ) - 2 := by
      have h1 : w.2.val ≤ b - 2 := by
        have h2 := hy1 w hw; have h3 := w.2.isLt; omega
      have h' : (w.2.val : ℚ) ≤ ((b - 2 : ℕ) : ℚ) := by exact_mod_cast h1
      rwa [hcast] at h'
    have hxq : (0 : ℚ) ≤ w.1.val := by positivity
    simp only [odist, edist, mdist, vcoord, mid, hcast]
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]
    ring

/-- |t-p|-|t-q| ≤ |p-q|（三角不等式）。 -/
theorem gpd_abs_sub_le (t p q : ℚ) : |t - p| - |t - q| ≤ |p - q| := by
  have h := abs_add_le (t - q) (q - p)
  rw [show t - q + (q - p) = t - p by ring, abs_sub_comm q p] at h
  linarith [h]

theorem gpd_phi_zero {p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    |(0 : ℚ) - p| - |(0 : ℚ) - q| = p - q := by
  rw [zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg hp, abs_of_nonneg hq]

theorem gpd_phi_top {p q A : ℚ} (hp : p ≤ A) (hq : q ≤ A) :
    |A - p| - |A - q| = q - p := by
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

/-- 跨两轴时 f+g=±1/2 不可能在所有地标成立：
    横轴极端迫使 dy≥dx+1/2，纵轴极端迫使 dx≥dy+1/2（原文 Proof III）。 -/
theorem gpd_mixed_ne {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {S : Finset (Vtx a b)} (hsx : spansX S) (hsy : spansY S)
    {p q : ℚ × ℚ}
    (hp1 : 0 ≤ p.1) (hp1' : p.1 ≤ (a : ℚ) - 1)
    (hp2 : 0 ≤ p.2) (hp2' : p.2 ≤ (b : ℚ) - 1)
    (hq1 : 0 ≤ q.1) (hq1' : q.1 ≤ (a : ℚ) - 1)
    (hq2 : 0 ≤ q.2) (hq2' : q.2 ≤ (b : ℚ) - 1)
    {ε : ℚ} (hε : ε = 1 / 2 ∨ ε = -1 / 2) :
    ∃ w ∈ S, (|(w.1.val : ℚ) - p.1| - |(w.1.val : ℚ) - q.1|)
      + (|(w.2.val : ℚ) - p.2| - |(w.2.val : ℚ) - q.2|) ≠ ε := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨⟨wL, hwL, hxL⟩, ⟨wR, hwR, hxR⟩⟩ := hsx
  obtain ⟨⟨wB, hwB, hyB⟩, ⟨wT, hwT, hyT⟩⟩ := hsy
  have hfL : |(wL.1.val : ℚ) - p.1| - |(wL.1.val : ℚ) - q.1| = p.1 - q.1 := by
    rw [hxL]
    simp only [Nat.cast_zero]
    exact gpd_phi_zero hp1 hq1
  have hfR : |(wR.1.val : ℚ) - p.1| - |(wR.1.val : ℚ) - q.1| = q.1 - p.1 := by
    rw [hxR, gpd_cast_sub_one ha]
    exact gpd_phi_top hp1' hq1'
  have hgB : |(wB.2.val : ℚ) - p.2| - |(wB.2.val : ℚ) - q.2| = p.2 - q.2 := by
    rw [hyB]
    simp only [Nat.cast_zero]
    exact gpd_phi_zero hp2 hq2
  have hgT : |(wT.2.val : ℚ) - p.2| - |(wT.2.val : ℚ) - q.2| = q.2 - p.2 := by
    rw [hyT, gpd_cast_sub_one hb]
    exact gpd_phi_top hp2' hq2'
  have eL := hcon wL hwL
  rw [hfL] at eL
  have eR := hcon wR hwR
  rw [hfR] at eR
  have eB := hcon wB hwB
  rw [hgB] at eB
  have eT := hcon wT hwT
  rw [hgT] at eT
  have hgL1 := gpd_abs_sub_le (wL.2.val : ℚ) p.2 q.2
  have hgL2 : -|p.2 - q.2|
      ≤ |(wL.2.val : ℚ) - p.2| - |(wL.2.val : ℚ) - q.2| := by
    have h := gpd_abs_sub_le (wL.2.val : ℚ) q.2 p.2
    rw [abs_sub_comm q.2 p.2] at h
    linarith [h]
  have hgR1 := gpd_abs_sub_le (wR.2.val : ℚ) p.2 q.2
  have hgR2 : -|p.2 - q.2|
      ≤ |(wR.2.val : ℚ) - p.2| - |(wR.2.val : ℚ) - q.2| := by
    have h := gpd_abs_sub_le (wR.2.val : ℚ) q.2 p.2
    rw [abs_sub_comm q.2 p.2] at h
    linarith [h]
  have hfB1 := gpd_abs_sub_le (wB.1.val : ℚ) p.1 q.1
  have hfB2 : -|p.1 - q.1|
      ≤ |(wB.1.val : ℚ) - p.1| - |(wB.1.val : ℚ) - q.1| := by
    have h := gpd_abs_sub_le (wB.1.val : ℚ) q.1 p.1
    rw [abs_sub_comm q.1 p.1] at h
    linarith [h]
  have hfT1 := gpd_abs_sub_le (wT.1.val : ℚ) p.1 q.1
  have hfT2 : -|p.1 - q.1|
      ≤ |(wT.1.val : ℚ) - p.1| - |(wT.1.val : ℚ) - q.1| := by
    have h := gpd_abs_sub_le (wT.1.val : ℚ) q.1 p.1
    rw [abs_sub_comm q.1 p.1] at h
    linarith [h]
  have key1 : |p.1 - q.1| + 1 / 2 ≤ |p.2 - q.2| := by
    rcases hε with rfl | rfl <;> rcases le_total 0 (p.1 - q.1) with ht | ht
    · rw [abs_of_nonneg ht]; linarith [eL, eR, hgL1, hgL2, hgR1, hgR2]
    · rw [abs_of_nonpos ht]; linarith [eL, eR, hgL1, hgL2, hgR1, hgR2]
    · rw [abs_of_nonneg ht]; linarith [eL, eR, hgL1, hgL2, hgR1, hgR2]
    · rw [abs_of_nonpos ht]; linarith [eL, eR, hgL1, hgL2, hgR1, hgR2]
  have key2 : |p.2 - q.2| + 1 / 2 ≤ |p.1 - q.1| := by
    rcases hε with rfl | rfl <;> rcases le_total 0 (p.2 - q.2) with ht | ht
    · rw [abs_of_nonneg ht]; linarith [eB, eT, hfB1, hfB2, hfT1, hfT2]
    · rw [abs_of_nonpos ht]; linarith [eB, eT, hfB1, hfB2, hfT1, hfT2]
    · rw [abs_of_nonneg ht]; linarith [eB, eT, hfB1, hfB2, hfT1, hfT2]
    · rw [abs_of_nonpos ht]; linarith [eB, eT, hfB1, hfB2, hfT1, hfT2]
  linarith [key1, key2]

theorem mRes_iff {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (S : Finset (Vtx a b)) :
    mRes S ↔ vRes S ∧ spansX S ∧ spansY S := by
  constructor
  · intro h
    refine ⟨?_, gpd_spansX_of_mRes ha hb h, gpd_spansY_of_mRes ha hb h⟩
    intro u v hne
    obtain ⟨w, hw, hne'⟩ := h (Sum.inl u) (Sum.inl v) (by simp [hne])
    exact ⟨w, hw, by simpa only [odist] using hne'⟩
  · rintro ⟨hv, hsx, hsy⟩
    have he : eRes S := (eRes_iff ha hb S).mpr ((vRes_iff ha hb S).mp hv)
    intro o₁ o₂ hne
    cases o₁ with
    | inl u =>
      cases o₂ with
      | inl v =>
        have huv : u ≠ v := fun hh => hne (by rw [hh])
        obtain ⟨w, hw, hne'⟩ := hv u v huv
        exact ⟨w, hw, by simpa only [odist] using hne'⟩
      | inr e =>
        obtain ⟨w, hw, hne'⟩ := gpd_mixed_ne ha hb hsx hsy
          (gpd_vcoord_bounds ha hb u).1 (gpd_vcoord_bounds ha hb u).2.1
          (gpd_vcoord_bounds ha hb u).2.2.1 (gpd_vcoord_bounds ha hb u).2.2.2
          (gpd_mid_bounds ha hb e).1 (gpd_mid_bounds ha hb e).2.1
          (gpd_mid_bounds ha hb e).2.2.1 (gpd_mid_bounds ha hb e).2.2.2
          (Or.inr rfl)
        simp only [vcoord] at hne'
        refine ⟨w, hw, ?_⟩
        intro heq
        apply hne'
        simp only [odist, edist, mdist, vcoord] at heq
        linarith [heq]
    | inr e =>
      cases o₂ with
      | inl u =>
        obtain ⟨w, hw, hne'⟩ := gpd_mixed_ne ha hb hsx hsy
          (gpd_vcoord_bounds ha hb u).1 (gpd_vcoord_bounds ha hb u).2.1
          (gpd_vcoord_bounds ha hb u).2.2.1 (gpd_vcoord_bounds ha hb u).2.2.2
          (gpd_mid_bounds ha hb e).1 (gpd_mid_bounds ha hb e).2.1
          (gpd_mid_bounds ha hb e).2.2.1 (gpd_mid_bounds ha hb e).2.2.2
          (Or.inr rfl)
        simp only [vcoord] at hne'
        refine ⟨w, hw, ?_⟩
        intro heq
        apply hne'
        simp only [odist, edist, mdist, vcoord] at heq
        linarith [heq]
      | inr e' =>
        have hee : e ≠ e' := fun hh => hne (by rw [hh])
        obtain ⟨w, hw, hne'⟩ := he e e' hee
        exact ⟨w, hw, by simpa only [odist] using hne'⟩

end Gpd
