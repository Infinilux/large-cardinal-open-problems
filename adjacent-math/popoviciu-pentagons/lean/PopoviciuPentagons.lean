import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Constructions.SumProd
import MathlibEnv.PopoviciuK10

/-!
# Popoviciu 五边形猜想的反例（整题）

原文 `paper/Conjecture1Counterexample.md` 全部结论：
§1 有理五边形在 k=10 时面积比超过源方程 (7) 的一切根
（`PopoviciuK10.lean`，仓库已有精确证书）；
§2 正五边形面积比当 k→∞ 趋于 (7-3√5)/2，而源多项式最大根
M(k) 趋于 (5√5-11)/2，前者更大，故充分大 k 时正五边形也违反
所提上界。内五边形顶点由相邻内线交点给出，严格凸且严格内含
在充分大 k 时一并证明。§2 按原文路线：内线趋于对角线、交点与
面积连续、与 M(k) 的极限比较；M(k) 的极限由源多项式系数极限
直接证明，不引用源 Lemma 3。
`noncomputable def` 仅因 Real.sqrt 与实数除法本身不可计算，非构造实例。
-/

open Filter Topology

/-- cos 72°。 -/
noncomputable def pp_a : ℝ := (Real.sqrt 5 - 1) / 4

/-- sin 72°。 -/
noncomputable def pp_b : ℝ := Real.sqrt (1 - pp_a ^ 2)

lemma pp_sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

lemma pp_sqrt5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  constructor <;> nlinarith [pp_sqrt5_sq, Real.sqrt_nonneg 5]

lemma pp_a_bounds : 1 / 4 < pp_a ∧ pp_a < 1 / 2 := by
  unfold pp_a; constructor <;> linarith [pp_sqrt5_bounds.1, pp_sqrt5_bounds.2]

lemma pp_a_pos : 0 < pp_a := by linarith [pp_a_bounds.1]

lemma pp_a_lt : pp_a < 1 / 3 := by
  unfold pp_a
  have h : Real.sqrt 5 < 7 / 3 := by nlinarith [pp_sqrt5_sq, Real.sqrt_nonneg 5]
  linarith

lemma pp_a_rel : 4 * pp_a ^ 2 + 2 * pp_a - 1 = 0 := by
  unfold pp_a; nlinarith [pp_sqrt5_sq]

lemma pp_b_pos : 0 < pp_b := by
  unfold pp_b
  apply Real.sqrt_pos.mpr
  nlinarith [pp_a_bounds.1, pp_a_bounds.2]

lemma pp_b_rel : pp_b ^ 2 = 1 - pp_a ^ 2 := by
  unfold pp_b
  apply Real.sq_sqrt
  nlinarith [pp_a_bounds.1, pp_a_bounds.2]

/-- 逆时针旋转 72°。 -/
noncomputable def pp_rot (p : ℝ × ℝ) : ℝ × ℝ :=
  (pp_a * p.1 - pp_b * p.2, pp_b * p.1 + pp_a * p.2)

/-- 二维行列式（有向面积二倍的被加项）。 -/
def pp_wedge (p q : ℝ × ℝ) : ℝ := p.1 * q.2 - p.2 * q.1

def pp_normSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

def pp_next (i : Fin 5) : Fin 5 := ⟨(i.val + 1) % 5, by omega⟩

/-- 单位外接圆正五边形顶点，逆时针。 -/
noncomputable def pp_v (i : Fin 5) : ℝ × ℝ := pp_rot^[i.val] (1, 0)

lemma pp_rot5 (p : ℝ × ℝ) : pp_rot^[5] p = p := by
  obtain ⟨x, y⟩ := p
  show pp_rot (pp_rot (pp_rot (pp_rot (pp_rot (x, y))))) = (x, y)
  apply Prod.ext <;> simp [pp_rot] <;> grind [pp_a_rel, pp_b_rel]

lemma pp_rot_next_v (i : Fin 5) : pp_rot (pp_v i) = pp_v (pp_next i) := by
  fin_cases i <;> simp [pp_v, pp_next, Function.iterate_succ_apply']
  · exact pp_rot5 (1, 0)

lemma pp_wedge_rot (p q : ℝ × ℝ) : pp_wedge (pp_rot p) (pp_rot q) = pp_wedge p q := by
  simp [pp_wedge, pp_rot]; grind [pp_b_rel]

lemma pp_wedge_rot_iterate (n : ℕ) (p q : ℝ × ℝ) :
    pp_wedge (pp_rot^[n] p) (pp_rot^[n] q) = pp_wedge p q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pp_wedge_rot, ih]

lemma pp_normSq_rot (p : ℝ × ℝ) : pp_normSq (pp_rot p) = pp_normSq p := by
  simp [pp_normSq, pp_rot]; grind [pp_b_rel]

lemma pp_normSq_rot_iterate (n : ℕ) (p : ℝ × ℝ) :
    pp_normSq (pp_rot^[n] p) = pp_normSq p := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', pp_normSq_rot, ih]

lemma pp_wedge_self_rot (p : ℝ × ℝ) : pp_wedge p (pp_rot p) = pp_b * pp_normSq p := by
  simp [pp_wedge, pp_rot, pp_normSq]; ring

lemma pp_rot_add (p q : ℝ × ℝ) : pp_rot (p + q) = pp_rot p + pp_rot q := by
  apply Prod.ext <;> simp [pp_rot] <;> ring

lemma pp_rot_smul (c : ℝ) (p : ℝ × ℝ) : pp_rot (c • p) = c • pp_rot p := by
  apply Prod.ext <;> simp [pp_rot] <;> ring

lemma pp_rot_sub (p q : ℝ × ℝ) : pp_rot (p - q) = pp_rot p - pp_rot q := by
  apply Prod.ext <;> simp [pp_rot] <;> ring

lemma pp_rot_iterate_add (n : ℕ) (p q : ℝ × ℝ) :
    pp_rot^[n] (p + q) = pp_rot^[n] p + pp_rot^[n] q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, pp_rot_add]

lemma pp_rot_iterate_smul (n : ℕ) (c : ℝ) (p : ℝ × ℝ) :
    pp_rot^[n] (c • p) = c • pp_rot^[n] p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pp_rot_smul]

lemma pp_rot_iterate_sub (n : ℕ) (p q : ℝ × ℝ) :
    pp_rot^[n] (p - q) = pp_rot^[n] p - pp_rot^[n] q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, pp_rot_sub]

/-- 边 v_{i+1}v_{i+2} 上距 v_{i+2} 较近的 k:1 分点。 -/
noncomputable def pp_div (k : ℝ) (i : Fin 5) : ℝ × ℝ :=
  (k + 1)⁻¹ • (pp_v (pp_next i) + k • pp_v (pp_next (pp_next i)))

/-- 内顶点 w₀(k) 的显式公式（线 0 与线 1 的交点）。 -/
noncomputable def pp_w0 (k : ℝ) : ℝ × ℝ :=
  (-pp_a * (k ^ 2 + k - 1) / (2 * (pp_a + 1) * k * (k + 1) + 1),
   pp_b * (k ^ 2 + k + 1 + 4 * pp_a * k) / (2 * (pp_a + 1) * k * (k + 1) + 1))

/-- 内五边形顶点，旋转对称给出其余四个。 -/
noncomputable def pp_w (k : ℝ) (i : Fin 5) : ℝ × ℝ := pp_rot^[i.val] (pp_w0 k)

lemma pp_rot_next_w (k : ℝ) (i : Fin 5) : pp_rot (pp_w k i) = pp_w k (pp_next i) := by
  fin_cases i <;> simp [pp_w, pp_next, Function.iterate_succ_apply']
  · exact pp_rot5 (pp_w0 k)

lemma pp_v_zero : pp_v 0 = (1, 0) := rfl

lemma pp_v_one : pp_v 1 = (pp_a, pp_b) := by
  show pp_rot (1, 0) = (pp_a, pp_b); simp [pp_rot]

lemma pp_v_two : pp_v 2 = (-(2 * pp_a + 1) / 2, 2 * pp_a * pp_b) := by
  show pp_rot (pp_rot (1, 0)) = _
  apply Prod.ext <;> simp [pp_rot] <;> grind [pp_a_rel, pp_b_rel]

lemma pp_v_three : pp_v 3 = (-(2 * pp_a + 1) / 2, -2 * pp_a * pp_b) := by
  show pp_rot (pp_rot (pp_rot (1, 0))) = _
  apply Prod.ext <;> simp [pp_rot] <;> grind [pp_a_rel, pp_b_rel]

lemma pp_den_pos {k : ℝ} (hk : 0 ≤ k) : 0 < 2 * (pp_a + 1) * k * (k + 1) + 1 := by
  have := pp_a_pos; positivity

/-- w₀ 在内线 0 上。 -/
lemma pp_w0_line_zero {k : ℝ} (hk : 0 ≤ k) :
    pp_wedge (pp_w0 k - pp_v 0) (pp_div k 0 - pp_v 0) = 0 := by
  have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (pp_a + 1) * k * (k + 1) + 1 : ℝ) ≠ 0 := ne_of_gt (pp_den_pos hk)
  simp [pp_w0, pp_div, pp_v_zero, pp_v_one, pp_v_two, pp_next, pp_wedge]
  field_simp
  grind [pp_a_rel, pp_b_rel]

/-- w₀ 在内线 1 上。 -/
lemma pp_w0_line_one {k : ℝ} (hk : 0 ≤ k) :
    pp_wedge (pp_w0 k - pp_v 1) (pp_div k 1 - pp_v 1) = 0 := by
  have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (pp_a + 1) * k * (k + 1) + 1 : ℝ) ≠ 0 := ne_of_gt (pp_den_pos hk)
  simp [pp_w0, pp_div, pp_v_one, pp_v_two, pp_v_three, pp_next, pp_wedge]
  field_simp
  grind [pp_a_rel, pp_b_rel]

lemma pp_rot_iterate_v (n : ℕ) (i : Fin 5) :
    pp_rot^[n] (pp_v i) = pp_v ⟨(i.val + n) % 5, by omega⟩ := by
  induction n with
  | zero => simp [pp_v, Nat.mod_eq_of_lt i.isLt]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pp_rot_next_v]
    congr 1
    apply Fin.ext
    simp [pp_next]
    omega

lemma pp_rot_iterate_div (k : ℝ) (n : ℕ) (i : Fin 5) :
    pp_rot^[n] (pp_div k i) = pp_div k ⟨(i.val + n) % 5, by omega⟩ := by
  unfold pp_div
  rw [pp_rot_iterate_smul, pp_rot_iterate_add, pp_rot_iterate_smul,
    pp_rot_iterate_v, pp_rot_iterate_v]
  congr 2
  · congr 1; apply Fin.ext; simp [pp_next]; omega
  · congr 2; apply Fin.ext; simp [pp_next]; omega

lemma pp_w_line {k : ℝ} (hk : 0 ≤ k) (i : Fin 5) :
    pp_wedge (pp_w k i - pp_v i) (pp_div k i - pp_v i) = 0 := by
  have e1 : pp_w k i - pp_v i = pp_rot^[i.val] (pp_w0 k - pp_v 0) := by
    rw [pp_rot_iterate_sub]; rfl
  have e2 : pp_div k i - pp_v i = pp_rot^[i.val] (pp_div k 0 - pp_v 0) := by
    rw [pp_rot_iterate_sub, pp_rot_iterate_div]
    congr 2
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  rw [e1, e2, pp_wedge_rot_iterate, pp_w0_line_zero hk]

lemma pp_w_line_next {k : ℝ} (hk : 0 ≤ k) (i : Fin 5) :
    pp_wedge (pp_w k i - pp_v (pp_next i)) (pp_div k (pp_next i) - pp_v (pp_next i)) = 0 := by
  have e1 : pp_w k i - pp_v (pp_next i) = pp_rot^[i.val] (pp_w0 k - pp_v 1) := by
    rw [pp_rot_iterate_sub, pp_rot_iterate_v]
    congr 2
    congr 1; apply Fin.ext; simp [pp_next]; omega
  have e2 : pp_div k (pp_next i) - pp_v (pp_next i)
      = pp_rot^[i.val] (pp_div k 1 - pp_v 1) := by
    rw [pp_rot_iterate_sub, pp_rot_iterate_div, pp_rot_iterate_v]
    congr 2
    · congr 1; apply Fin.ext; simp [pp_next]; omega
    · congr 1; apply Fin.ext; simp [pp_next]; omega
  rw [e1, e2, pp_wedge_rot_iterate, pp_w0_line_one hk]

lemma pp_dir_wedge_zero {k : ℝ} (hk : 0 ≤ k) :
    pp_wedge (pp_div k 0 - pp_v 0) (pp_div k 1 - pp_v 1) ≠ 0 := by
  have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have heq : pp_wedge (pp_div k 0 - pp_v 0) (pp_div k 1 - pp_v 1)
      = pp_b * (2 * pp_a * k ^ 2 + 2 * pp_a * k - 2 * pp_a + 3 * k ^ 2 + 3 * k + 2)
        / (k + 1) ^ 2 := by
    simp [pp_div, pp_v_zero, pp_v_one, pp_v_two, pp_v_three, pp_next, pp_wedge]
    field_simp
    grind [pp_a_rel, pp_b_rel]
  rw [heq]
  apply ne_of_gt
  apply div_pos _ (by positivity)
  apply mul_pos pp_b_pos
  nlinarith [pp_a_bounds.2, pp_a_pos,
    mul_nonneg (show (0:ℝ) ≤ 2 * pp_a + 3 by linarith [pp_a_pos])
      (show (0:ℝ) ≤ k ^ 2 + k by nlinarith [hk, sq_nonneg k])]

lemma pp_dir_wedge_ne {k : ℝ} (hk : 0 ≤ k) (i : Fin 5) :
    pp_wedge (pp_div k i - pp_v i) (pp_div k (pp_next i) - pp_v (pp_next i)) ≠ 0 := by
  have e1 : pp_div k i - pp_v i = pp_rot^[i.val] (pp_div k 0 - pp_v 0) := by
    rw [pp_rot_iterate_sub, pp_rot_iterate_div]
    congr 2
    congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i.isLt]
  have e2 : pp_div k (pp_next i) - pp_v (pp_next i)
      = pp_rot^[i.val] (pp_div k 1 - pp_v 1) := by
    rw [pp_rot_iterate_sub, pp_rot_iterate_div, pp_rot_iterate_v]
    congr 2
    · congr 1; apply Fin.ext; simp [pp_next]; omega
    · congr 1; apply Fin.ext; simp [pp_next]; omega
  rw [e1, e2, pp_wedge_rot_iterate]
  exact pp_dir_wedge_zero hk

lemma pp_wedge_sub_left (p q r : ℝ × ℝ) :
    pp_wedge (p - q) r = pp_wedge p r - pp_wedge q r := by
  simp [pp_wedge]; ring

lemma pp_eq_zero_of_wedge {u d₁ d₂ : ℝ × ℝ}
    (h₁ : pp_wedge u d₁ = 0) (h₂ : pp_wedge u d₂ = 0)
    (h : pp_wedge d₁ d₂ ≠ 0) : u = 0 := by
  have hid : pp_wedge d₁ d₂ • u = pp_wedge u d₂ • d₁ - pp_wedge u d₁ • d₂ := by
    apply Prod.ext <;> simp [pp_wedge] <;> ring
  rw [h₁, h₂] at hid
  simp at hid
  exact hid.resolve_left h

/-- w_i 是内线 i 与内线 i+1 的唯一交点。 -/
lemma pp_w_unique {k : ℝ} (hk : 0 ≤ k) (i : Fin 5) (x : ℝ × ℝ)
    (h₁ : pp_wedge (x - pp_v i) (pp_div k i - pp_v i) = 0)
    (h₂ : pp_wedge (x - pp_v (pp_next i)) (pp_div k (pp_next i) - pp_v (pp_next i)) = 0) :
    x = pp_w k i := by
  have g₁ : pp_wedge (x - pp_w k i) (pp_div k i - pp_v i) = 0 := by
    have : x - pp_w k i = (x - pp_v i) - (pp_w k i - pp_v i) := by
      apply Prod.ext <;> simp <;> ring
    rw [this, pp_wedge_sub_left, h₁, pp_w_line hk i, sub_zero]
  have g₂ : pp_wedge (x - pp_w k i) (pp_div k (pp_next i) - pp_v (pp_next i)) = 0 := by
    have : x - pp_w k i = (x - pp_v (pp_next i)) - (pp_w k i - pp_v (pp_next i)) := by
      apply Prod.ext <;> simp <;> ring
    rw [this, pp_wedge_sub_left, h₂, pp_w_line_next hk i, sub_zero]
  have := pp_eq_zero_of_wedge g₁ g₂ (pp_dir_wedge_ne hk i)
  exact sub_eq_zero.mp this

/-- 鞋带公式给出的二倍有向面积。 -/
def pp_area2 (f : Fin 5 → ℝ × ℝ) : ℝ := ∑ i, pp_wedge (f i) (f (pp_next i))

lemma pp_area2_outer : pp_area2 pp_v = 5 * pp_b := by
  unfold pp_area2
  rw [Finset.sum_congr rfl (g := fun _ => pp_b) ?_]
  · simp
  · intro i _
    rw [← pp_rot_next_v, pp_wedge_self_rot]
    have : pp_normSq (pp_v i) = 1 := by
      unfold pp_v
      rw [pp_normSq_rot_iterate]
      simp [pp_normSq]
    rw [this, mul_one]

lemma pp_area2_inner (k : ℝ) : pp_area2 (pp_w k) = 5 * pp_b * pp_normSq (pp_w0 k) := by
  unfold pp_area2
  rw [Finset.sum_congr rfl (g := fun _ => pp_b * pp_normSq (pp_w0 k)) ?_]
  · simp; ring
  · intro i _
    rw [← pp_rot_next_w, pp_wedge_self_rot]
    congr 1
    unfold pp_w
    rw [pp_normSq_rot_iterate]

/-- 正五边形内/外面积比。 -/
noncomputable def pp_ratio (k : ℝ) : ℝ := pp_area2 (pp_w k) / pp_area2 pp_v

lemma pp_ratio_eq (k : ℝ) : pp_ratio k = pp_normSq (pp_w0 k) := by
  unfold pp_ratio
  rw [pp_area2_inner, pp_area2_outer]
  field_simp [ne_of_gt pp_b_pos]

/-- 内顶点极限（对角线交点，五角星内五边形顶点）。 -/
noncomputable def pp_wInf : ℝ × ℝ := (-pp_a / (2 * (pp_a + 1)), pp_b / (2 * (pp_a + 1)))

lemma pp_tendsto_w0 : Tendsto pp_w0 atTop (𝓝 pp_wInf) := by
  have hinv : Tendsto (fun k : ℝ => k⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hden : Tendsto (fun k : ℝ => 2 * (pp_a + 1) * (1 + k⁻¹) + (k⁻¹) ^ 2)
      atTop (𝓝 (2 * (pp_a + 1))) := by
    have := (((tendsto_const_nhds (x := 2 * (pp_a + 1))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add hinv)).add (hinv.pow 2))
    simpa using this
  have hden_ne : (2 * (pp_a + 1) : ℝ) ≠ 0 := by
    have := pp_a_pos; positivity
  apply Filter.Tendsto.prodMk_nhds
  · have heq : (fun k : ℝ => (pp_w0 k).1) =ᶠ[atTop]
        fun k : ℝ => -pp_a * (1 + k⁻¹ - (k⁻¹) ^ 2)
          / (2 * (pp_a + 1) * (1 + k⁻¹) + (k⁻¹) ^ 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
      have hk0 : k ≠ 0 := by positivity
      have hd : (2 * (pp_a + 1) * k * (k + 1) + 1 : ℝ) ≠ 0 :=
        ne_of_gt (pp_den_pos (by linarith))
      simp [pp_w0]
      field_simp
    apply Tendsto.congr' heq.symm
    have hnum : Tendsto (fun k : ℝ => -pp_a * (1 + k⁻¹ - (k⁻¹) ^ 2))
        atTop (𝓝 (-pp_a)) := by
      have := (tendsto_const_nhds (x := -pp_a)).mul
        (((tendsto_const_nhds (x := (1:ℝ))).add hinv).sub (hinv.pow 2))
      simpa using this
    have := hnum.div hden hden_ne
    show Tendsto _ atTop (𝓝 (-pp_a / (2 * (pp_a + 1))))
    exact this
  · have heq : (fun k : ℝ => (pp_w0 k).2) =ᶠ[atTop]
        fun k : ℝ => pp_b * (1 + (1 + 4 * pp_a) * k⁻¹ + (k⁻¹) ^ 2)
          / (2 * (pp_a + 1) * (1 + k⁻¹) + (k⁻¹) ^ 2) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
      have hk0 : k ≠ 0 := by positivity
      have hd : (2 * (pp_a + 1) * k * (k + 1) + 1 : ℝ) ≠ 0 :=
        ne_of_gt (pp_den_pos (by linarith))
      simp [pp_w0]
      field_simp
      ring
    apply Tendsto.congr' heq.symm
    have hnum : Tendsto (fun k : ℝ => pp_b * (1 + (1 + 4 * pp_a) * k⁻¹ + (k⁻¹) ^ 2))
        atTop (𝓝 pp_b) := by
      have := (tendsto_const_nhds (x := pp_b)).mul
        (((tendsto_const_nhds (x := (1:ℝ))).add
          ((tendsto_const_nhds (x := 1 + 4 * pp_a)).mul hinv)).add (hinv.pow 2))
      simpa using this
    have := hnum.div hden hden_ne
    show Tendsto _ atTop (𝓝 (pp_b / (2 * (pp_a + 1))))
    exact this

lemma pp_normSq_wInf : pp_normSq pp_wInf = (7 - 3 * Real.sqrt 5) / 2 := by
  have hs : Real.sqrt 5 = 4 * pp_a + 1 := by unfold pp_a; ring
  have h1 : (pp_a + 1 : ℝ) ≠ 0 := by have := pp_a_pos; positivity
  rw [hs]
  simp [pp_normSq, pp_wInf]
  field_simp
  grind [pp_a_rel, pp_b_rel]

lemma pp_tendsto_ratio :
    Tendsto pp_ratio atTop (𝓝 ((7 - 3 * Real.sqrt 5) / 2)) := by
  have hcont : Continuous pp_normSq := by
    unfold pp_normSq; continuity
  have := (hcont.tendsto pp_wInf).comp pp_tendsto_w0
  rw [pp_normSq_wInf] at this
  exact Tendsto.congr (fun k => (pp_ratio_eq k).symm) this

/-- 源多项式系数。 -/
noncomputable def pp_A (k : ℝ) : ℝ := (11 * k ^ 2 + 5 * k - 3) / (k + 1) ^ 2
noncomputable def pp_B (k : ℝ) : ℝ :=
  (k ^ 4 + 10 * k ^ 3 + 19 * k ^ 2 + 10 * k - 3) / (k + 1) ^ 4
noncomputable def pp_C (k : ℝ) : ℝ := (k ^ 3 + 8 * k ^ 2 + 5 * k - 1) / (k + 1) ^ 6

lemma pp_sourcePoly_eq (k x : ℝ) :
    Popoviciu.sourcePoly k x = x ^ 3 + pp_A k * x ^ 2 - pp_B k * x + pp_C k := by
  unfold Popoviciu.sourcePoly pp_A pp_B pp_C; ring

lemma pp_tendsto_of_le_inv {f : ℝ → ℝ} {L C : ℝ}
    (h : ∀ᶠ k : ℝ in atTop, |f k - L| ≤ C / k) :
    Tendsto f atTop (𝓝 L) := by
  have hC : Tendsto (fun k : ℝ => C / k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.const_mul C
  have h0 : Tendsto (fun k => f k - L) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ hC
    filter_upwards [h] with k hk
    simpa [Real.norm_eq_abs] using hk
  simpa using h0.add_const L

lemma pp_tendsto_A : Tendsto pp_A atTop (𝓝 11) := by
  apply pp_tendsto_of_le_inv (C := 31)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have heq : pp_A k - 11 = -(17 * k + 14) / (k + 1) ^ 2 := by
    unfold pp_A; field_simp; ring
  rw [heq, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 17 * k + 14),
    abs_of_pos (by positivity : (0:ℝ) < (k + 1) ^ 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hk, sq_nonneg k]

lemma pp_tendsto_B : Tendsto pp_B atTop (𝓝 1) := by
  apply pp_tendsto_of_le_inv (C := 29)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have heq : pp_B k - 1 = (6 * k ^ 3 + 13 * k ^ 2 + 6 * k - 4) / (k + 1) ^ 4 := by
    unfold pp_B; field_simp; ring
  have hnum : |6 * k ^ 3 + 13 * k ^ 2 + 6 * k - 4| ≤ 29 * k ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [hk, sq_nonneg k, sq_nonneg (k - 1),
      mul_nonneg (show (0:ℝ) ≤ k - 1 by linarith) (show (0:ℝ) ≤ k ^ 2 by positivity)]
  rw [heq, abs_div, abs_of_pos (by positivity : (0:ℝ) < (k + 1) ^ 4),
    div_le_iff₀ (by positivity : (0:ℝ) < (k + 1) ^ 4)]
  have hpow : k ^ 4 ≤ (k + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hk0 : (0:ℝ) < k := by linarith
  calc |6 * k ^ 3 + 13 * k ^ 2 + 6 * k - 4| ≤ 29 * k ^ 3 := hnum
    _ = 29 / k * k ^ 4 := by field_simp
    _ ≤ 29 / k * (k + 1) ^ 4 := by
        apply mul_le_mul_of_nonneg_left hpow (by positivity)

lemma pp_tendsto_C : Tendsto pp_C atTop (𝓝 0) := by
  apply pp_tendsto_of_le_inv (C := 15)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with k hk
  have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hnum : |k ^ 3 + 8 * k ^ 2 + 5 * k - 1| ≤ 15 * k ^ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [hk, sq_nonneg k,
      mul_nonneg (show (0:ℝ) ≤ k - 1 by linarith) (show (0:ℝ) ≤ k ^ 2 by positivity)]
  have heq : pp_C k - 0 = (k ^ 3 + 8 * k ^ 2 + 5 * k - 1) / (k + 1) ^ 6 := by
    unfold pp_C; ring
  rw [heq, abs_div, abs_of_pos (by positivity : (0:ℝ) < (k + 1) ^ 6),
    div_le_iff₀ (by positivity : (0:ℝ) < (k + 1) ^ 6)]
  have hpow : k ^ 4 ≤ (k + 1) ^ 6 := by
    calc k ^ 4 ≤ (k + 1) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ ≤ (k + 1) ^ 6 := by
          apply pow_le_pow_right₀ (by linarith) (by norm_num)
  have hk0 : (0:ℝ) < k := by linarith
  calc |k ^ 3 + 8 * k ^ 2 + 5 * k - 1| ≤ 15 * k ^ 3 := hnum
    _ = 15 / k * k ^ 4 := by field_simp
    _ ≤ 15 / k * (k + 1) ^ 6 := by
        apply mul_le_mul_of_nonneg_left hpow (by positivity)

lemma pp_C_pos {k : ℝ} (hk : 1 ≤ k) : 0 < pp_C k := by
  unfold pp_C
  apply div_pos _ (by positivity)
  nlinarith [hk, sq_nonneg k]

lemma pp_tendsto_sourcePoly (x : ℝ) :
    Tendsto (fun k => Popoviciu.sourcePoly k x) atTop
      (𝓝 (x ^ 3 + 11 * x ^ 2 - x)) := by
  have h := (((tendsto_const_nhds (x := x ^ 3)).add
      (pp_tendsto_A.mul (tendsto_const_nhds (x := x ^ 2)))).sub
    (pp_tendsto_B.mul (tendsto_const_nhds (x := x)))).add pp_tendsto_C
  simp only [add_zero, one_mul] at h
  exact Tendsto.congr (fun k => (pp_sourcePoly_eq k x).symm) h

/-- M(k)：源多项式最大实根（根集上确界）。 -/
noncomputable def pp_M (k : ℝ) : ℝ := sSup {x | Popoviciu.sourcePoly k x = 0}

/-- (5√5-11)/2，M(k) 的极限。 -/
noncomputable def pp_L2 : ℝ := (5 * Real.sqrt 5 - 11) / 2

lemma pp_L2_pos : 0 < pp_L2 := by
  unfold pp_L2
  have h : (11 : ℝ) / 5 < Real.sqrt 5 := by
    nlinarith [pp_sqrt5_sq, Real.sqrt_nonneg 5]
  linarith

lemma pp_L2_rel : pp_L2 ^ 2 + 11 * pp_L2 - 1 = 0 := by
  unfold pp_L2; nlinarith [pp_sqrt5_sq]

noncomputable def pp_poly (k : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 3 + Polynomial.C (pp_A k) * Polynomial.X ^ 2
    - Polynomial.C (pp_B k) * Polynomial.X + Polynomial.C (pp_C k)

lemma pp_poly_eval (k x : ℝ) :
    (pp_poly k).eval x = Popoviciu.sourcePoly k x := by
  simp [pp_poly, pp_sourcePoly_eq]

lemma pp_poly_ne (k : ℝ) : pp_poly k ≠ 0 := by
  intro h
  have := congrArg (fun p : Polynomial ℝ => p.coeff 3) h
  simp [pp_poly] at this

lemma pp_roots_finite (k : ℝ) : {x | Popoviciu.sourcePoly k x = 0}.Finite := by
  have h := (pp_poly k).finite_setOfPred_isRoot (pp_poly_ne k)
  convert h using 1
  ext x
  simp [Polynomial.IsRoot, pp_poly_eval]

lemma pp_eventually_root_exists :
    ∀ᶠ k : ℝ in atTop, ∃ r, Popoviciu.sourcePoly k r = 0 := by
  have hlim := pp_tendsto_sourcePoly (-20)
  have hneg : ∀ᶠ k : ℝ in atTop, Popoviciu.sourcePoly k (-20) < 0 := by
    exact hlim.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [hneg, eventually_ge_atTop (1 : ℝ)] with k hkneg hk1
  have hpos : 0 < Popoviciu.sourcePoly k 0 := by
    rw [pp_sourcePoly_eq]; simpa using pp_C_pos hk1
  have hcont : Continuous (fun x => Popoviciu.sourcePoly k x) := by
    have := (pp_poly k).continuous
    simpa [pp_poly_eval] using this
  have hmem : (0 : ℝ) ∈ Set.Icc (Popoviciu.sourcePoly k (-20))
      (Popoviciu.sourcePoly k 0) := ⟨le_of_lt hkneg, le_of_lt hpos⟩
  have := intermediate_value_Icc (by norm_num : (-20 : ℝ) ≤ 0)
    hcont.continuousOn hmem
  obtain ⟨r, _, hr⟩ := this
  exact ⟨r, hr⟩

lemma pp_M_spec_eventually :
    ∀ᶠ k : ℝ in atTop, Popoviciu.sourcePoly k (pp_M k) = 0
      ∧ ∀ x, Popoviciu.sourcePoly k x = 0 → x ≤ pp_M k := by
  filter_upwards [pp_eventually_root_exists] with k ⟨r, hr⟩
  constructor
  · exact Set.Nonempty.csSup_mem ⟨r, hr⟩ (pp_roots_finite k)
  · intro x hx
    exact le_csSup (pp_roots_finite k).bddAbove hx

lemma pp_tendsto_M : Tendsto pp_M atTop (𝓝 pp_L2) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' := min ε (pp_L2 / 2) with hε'
  have hε'pos : 0 < ε' := lt_min hε (by linarith [pp_L2_pos])
  have hε'le : ε' ≤ ε := min_le_left _ _
  have hx0 : 0 < pp_L2 - ε' := by
    have : ε' ≤ pp_L2 / 2 := min_le_right _ _
    linarith [pp_L2_pos]
  -- 左端点函数值最终为负
  have hlim := pp_tendsto_sourcePoly (pp_L2 - ε')
  have hlim_neg : (pp_L2 - ε') ^ 3 + 11 * (pp_L2 - ε') ^ 2 - (pp_L2 - ε') < 0 := by
    have hquad : (pp_L2 - ε') ^ 2 + 11 * (pp_L2 - ε') - 1 < 0 := by
      nlinarith [pp_L2_rel, hε'pos, hx0, pp_L2_pos]
    nlinarith [hquad, hx0]
  have hleft : ∀ᶠ k : ℝ in atTop, Popoviciu.sourcePoly k (pp_L2 - ε') < 0 :=
    hlim.eventually (eventually_lt_nhds hlim_neg)
  -- 右侧一致为正
  set y := pp_L2 + ε with hy
  have hy0 : 0 < y := by linarith [pp_L2_pos, hε]
  set η := y ^ 2 + 11 * y - 1 with hη
  have hηpos : 0 < η := by
    rw [hη, hy]
    nlinarith [pp_L2_rel, hε, pp_L2_pos]
  set δ := min 1 (η / (2 * (y + 1))) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  have hδle1 : δ ≤ 1 := min_le_left _ _
  have hδle : δ * (y + 1) ≤ η / 2 := by
    have h := min_le_right 1 (η / (2 * (y + 1)))
    rw [← hδ] at h
    have : δ * (y + 1) ≤ η / (2 * (y + 1)) * (y + 1) :=
      mul_le_mul_of_nonneg_right h (by linarith)
    refine le_trans this (le_of_eq ?_)
    field_simp
  have hA : ∀ᶠ k : ℝ in atTop, |pp_A k - 11| < δ :=
    pp_tendsto_A.eventually (Metric.ball_mem_nhds 11 hδpos)
  have hB : ∀ᶠ k : ℝ in atTop, |pp_B k - 1| < δ :=
    pp_tendsto_B.eventually (Metric.ball_mem_nhds 1 hδpos)
  have hright : ∀ᶠ k : ℝ in atTop, ∀ x ≥ y, 0 < Popoviciu.sourcePoly k x := by
    filter_upwards [hA, hB, eventually_ge_atTop (1 : ℝ)] with k hkA hkB hk1 x hx
    have hA' : 11 - δ ≤ pp_A k := by linarith [abs_lt.mp hkA |>.1]
    have hB' : pp_B k ≤ 1 + δ := by linarith [abs_lt.mp hkB |>.2]
    have hC : 0 ≤ pp_C k := le_of_lt (pp_C_pos hk1)
    have hbracket : η / 2 ≤ x ^ 2 + (11 - δ) * x - (1 + δ) := by
      have hmono : y ^ 2 + (11 - δ) * y - (1 + δ)
          ≤ x ^ 2 + (11 - δ) * x - (1 + δ) := by
        nlinarith [hx, hy0, hδle1, mul_nonneg (show (0:ℝ) ≤ x - y by linarith)
          (show (0:ℝ) ≤ x + y + 11 - δ by linarith)]
      have hy_eq : y ^ 2 + (11 - δ) * y - (1 + δ) = η - δ * (y + 1) := by
        rw [hη]; ring
      linarith [hmono, hδle, hy_eq ▸ le_refl (y ^ 2 + (11 - δ) * y - (1 + δ))]
    rw [pp_sourcePoly_eq]
    have e1 : (11 - δ) * x ^ 2 ≤ pp_A k * x ^ 2 :=
      mul_le_mul_of_nonneg_right hA' (sq_nonneg x)
    have e2 : pp_B k * x ≤ (1 + δ) * x :=
      mul_le_mul_of_nonneg_right hB' (by linarith)
    nlinarith [hbracket, e1, e2, hC, hy0, hx, hηpos,
      mul_pos (show (0:ℝ) < x by linarith) (show (0:ℝ) < η / 2 by linarith)]
  have hev : ∀ᶠ k : ℝ in atTop, dist (pp_M k) pp_L2 < ε := by
    filter_upwards [hleft, hright] with k hkleft hkright
    -- 区间内有根，最大根落在 (L2-ε', L2+ε)
    have hcont : Continuous (fun x => Popoviciu.sourcePoly k x) := by
      have := (pp_poly k).continuous
      simpa [pp_poly_eval] using this
    have hmem : (0 : ℝ) ∈ Set.Icc (Popoviciu.sourcePoly k (pp_L2 - ε'))
        (Popoviciu.sourcePoly k y) :=
      ⟨le_of_lt hkleft, le_of_lt (hkright y le_rfl)⟩
    have hle : pp_L2 - ε' ≤ y := by rw [hy]; linarith [hε'pos, hε]
    obtain ⟨r, hrIcc, hr⟩ := intermediate_value_Icc hle hcont.continuousOn hmem
    have hr_gt : pp_L2 - ε' < r := by
      rcases eq_or_lt_of_le hrIcc.1 with h | h
      · rw [← h] at hr; linarith [hkleft]
      · exact h
    have hM_mem : pp_M k ∈ {x | Popoviciu.sourcePoly k x = 0} :=
      Set.Nonempty.csSup_mem ⟨r, hr⟩ (pp_roots_finite k)
    have hM_lt : pp_M k < y := by
      by_contra h
      push_neg at h
      have := hkright (pp_M k) h
      rw [hM_mem] at this
      exact lt_irrefl 0 this
    have hM_ge : r ≤ pp_M k :=
      le_csSup (pp_roots_finite k).bddAbove hr
    rw [Real.dist_eq, abs_lt]
    constructor <;> rw [hy] at hM_lt <;> linarith [hr_gt, hM_ge, hM_lt, hε'le]

  exact eventually_atTop.mp hev
/-- 内五边形极限顶点。 -/
noncomputable def pp_wInfV (i : Fin 5) : ℝ × ℝ := pp_rot^[i.val] pp_wInf

lemma pp_tendsto_w (i : Fin 5) :
    Tendsto (fun k => pp_w k i) atTop (𝓝 (pp_wInfV i)) := by
  unfold pp_w pp_wInfV
  induction i.val with
  | zero => simpa using pp_tendsto_w0
  | succ n ih =>
    have hcont : Continuous pp_rot := by
      unfold pp_rot; continuity
    have heq : (fun k => pp_rot^[n + 1] (pp_w0 k))
        = pp_rot ∘ (fun k => pp_rot^[n] (pp_w0 k)) :=
      funext fun k => Function.iterate_succ_apply' pp_rot n (pp_w0 k)
    rw [heq]
    convert (hcont.tendsto _).comp ih using 2
    exact Function.iterate_succ_apply' pp_rot n pp_wInf

lemma pp_wInfV_coords (i : Fin 5) :
    pp_wInfV i = ![(-pp_a / (2 * (pp_a + 1)), pp_b / (2 * (pp_a + 1))),
      (-1 / (2 * (pp_a + 1)), 0),
      (-pp_a / (2 * (pp_a + 1)), -pp_b / (2 * (pp_a + 1))),
      ((pp_b ^ 2 - pp_a ^ 2) / (2 * (pp_a + 1)), -pp_a * pp_b / (pp_a + 1)),
      (pp_a * (3 * pp_b ^ 2 - pp_a ^ 2) / (2 * (pp_a + 1)),
        pp_b * (pp_b ^ 2 - 3 * pp_a ^ 2) / (2 * (pp_a + 1)))] i := by
  have h1 : (2 * (pp_a + 1) : ℝ) ≠ 0 := by have := pp_a_pos; positivity
  fin_cases i <;> simp [pp_wInfV, pp_wInf, pp_rot] <;>
    constructor <;> field_simp <;> grind [pp_a_rel, pp_b_rel]

lemma pp_v_coords (i : Fin 5) :
    pp_v i = ![(1, 0), (pp_a, pp_b), (-(2 * pp_a + 1) / 2, 2 * pp_a * pp_b),
      (-(2 * pp_a + 1) / 2, -2 * pp_a * pp_b), (pp_a, -pp_b)] i := by
  fin_cases i
  · rfl
  · exact pp_v_one
  · exact pp_v_two
  · exact pp_v_three
  · show pp_rot (pp_rot (pp_rot (pp_rot (1, 0)))) = (pp_a, -pp_b)
    apply Prod.ext <;> simp [pp_rot] <;> grind [pp_a_rel, pp_b_rel]

/-- 极限内五边形严格凸（逆时针边测试）。 -/
lemma pp_wInf_strict (i j : Fin 5) (hj1 : j ≠ i) (hj2 : j ≠ pp_next i) :
    0 < pp_wedge (pp_wInfV (pp_next i) - pp_wInfV i) (pp_wInfV j - pp_wInfV i) := by
  have h1 : (2 * (pp_a + 1) : ℝ) ≠ 0 := by have := pp_a_pos; positivity
  have h2 : (pp_a + 1 : ℝ) ≠ 0 := by have := pp_a_pos; positivity
  have ha1 := pp_a_bounds.1
  have ha2 := pp_a_lt
  have hbpos := pp_b_pos
  have harel := pp_a_rel
  have hbrel := pp_b_rel
  fin_cases i <;> fin_cases j <;> simp_all [pp_next] <;>
    simp [pp_wInfV_coords, pp_wedge] <;> try (rw [← sub_pos]) <;>
    field_simp <;>
    (first
      | nlinarith [pp_a_rel, pp_b_rel, pp_a_bounds.1, pp_a_lt, pp_b_pos,
          (show pp_b * ((pp_b ^ 2 - pp_a ^ 2 + pp_a) * (pp_b ^ 2 - 3 * pp_a ^ 2 + 1)
            - pp_a * (-2 * pp_a + 1) * (3 * pp_b ^ 2 - pp_a ^ 2 + 1))
            = pp_b * (2 - 2 * pp_a) by grind [pp_b_rel]),
          (mul_pos pp_b_pos (show (0:ℝ) < 2 - 2 * pp_a by linarith [pp_a_lt])),
          (sq_nonneg pp_a), (sq_nonneg pp_b), (mul_pos pp_b_pos pp_a_pos),
          (mul_pos pp_b_pos (show (0:ℝ) < 4 - 9 * pp_a by linarith [pp_a_lt])),
          (mul_pos pp_b_pos (show (0:ℝ) < 16 * pp_a - 1 by linarith [pp_a_bounds.1]))]
      | grind)


/-- 极限内五边形严格内含于外五边形。 -/
lemma pp_wInf_contained (i j : Fin 5) :
    0 < pp_wedge (pp_v (pp_next i) - pp_v i) (pp_wInfV j - pp_v i) := by
  have h1 : (2 * (pp_a + 1) : ℝ) ≠ 0 := by have := pp_a_pos; positivity
  have h2 : (pp_a + 1 : ℝ) ≠ 0 := by have := pp_a_pos; positivity
  have ha1 := pp_a_bounds.1
  have ha2 := pp_a_lt
  have hbpos := pp_b_pos
  have harel := pp_a_rel
  have hbrel := pp_b_rel
  fin_cases i <;> fin_cases j <;>
    simp [pp_wInfV_coords, pp_v_coords, pp_wedge, pp_next] <;> try (rw [← sub_pos]) <;>
    field_simp <;>
    (first
      | nlinarith [pp_a_rel, pp_b_rel, pp_a_bounds.1, pp_a_lt, pp_b_pos,
          (sq_nonneg pp_a), (sq_nonneg pp_b), (mul_pos pp_b_pos pp_a_pos),
          (mul_pos pp_b_pos (show (0:ℝ) < 4 * pp_a - 1 by linarith [pp_a_bounds.1])),
          (mul_pos pp_b_pos (show (0:ℝ) < 1 - 3 * pp_a by linarith [pp_a_lt])),
          (sq_nonneg (pp_a * pp_b)),
          (mul_nonneg pp_b_pos.le (sq_nonneg pp_a))]
      | grind)

lemma pp_tendsto_wedge_sub {f g h₁ h₂ : ℝ → ℝ × ℝ} {a b c d : ℝ × ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (hh₁ : Tendsto h₁ atTop (𝓝 c)) (hh₂ : Tendsto h₂ atTop (𝓝 d)) :
    Tendsto (fun k => pp_wedge (f k - g k) (h₁ k - h₂ k)) atTop
      (𝓝 (pp_wedge (a - b) (c - d))) := by
  have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => pp_wedge p.1 p.2) := by
    unfold pp_wedge; fun_prop
  exact (hcont.tendsto ((a - b), (c - d))).comp
    ((hf.sub hg).prodMk_nhds (hh₁.sub hh₂))

/-- 充分大 k 时内五边形严格凸且严格内含。 -/
lemma pp_eventually_convex_contained :
    ∀ᶠ k : ℝ in atTop,
      (∀ i j : Fin 5, j ≠ i → j ≠ pp_next i →
        0 < pp_wedge (pp_w k (pp_next i) - pp_w k i) (pp_w k j - pp_w k i))
      ∧ ∀ i j : Fin 5,
        0 < pp_wedge (pp_v (pp_next i) - pp_v i) (pp_w k j - pp_v i) := by
  have h1 : ∀ i j : Fin 5, j ≠ i → j ≠ pp_next i →
      ∀ᶠ k : ℝ in atTop,
        0 < pp_wedge (pp_w k (pp_next i) - pp_w k i) (pp_w k j - pp_w k i) := by
    intro i j hj1 hj2
    exact (pp_tendsto_wedge_sub (pp_tendsto_w (pp_next i)) (pp_tendsto_w i)
      (pp_tendsto_w j) (pp_tendsto_w i)).eventually
      (eventually_gt_nhds (pp_wInf_strict i j hj1 hj2))
  have h2 : ∀ i j : Fin 5, ∀ᶠ k : ℝ in atTop,
      0 < pp_wedge (pp_v (pp_next i) - pp_v i) (pp_w k j - pp_v i) := by
    intro i j
    exact (pp_tendsto_wedge_sub tendsto_const_nhds tendsto_const_nhds
      (pp_tendsto_w j) tendsto_const_nhds).eventually
      (eventually_gt_nhds (pp_wInf_contained i j))
  filter_upwards [eventually_all.2 fun i =>
      eventually_all.2 fun j =>
        if h : j ≠ i ∧ j ≠ pp_next i then
          (h1 i j h.1 h.2).mono fun k hk _ _ => hk
        else Filter.Eventually.of_forall fun k hj1 hj2 => absurd ⟨hj1, hj2⟩ h,
    eventually_all.2 fun i =>
      eventually_all.2 fun j => h2 i j] with k hk1 hk2
  exact ⟨hk1, hk2⟩

/-- §2 主结论：充分大 k 时正五边形面积比超过 M(k)，违反所提上界；
内五边形同时严格凸、严格内含，M(k) 为源多项式最大实根。 -/
theorem pp_large_k_counterexample :
    ∃ K₀ : ℝ, ∀ k ≥ K₀,
      (∀ i j : Fin 5, j ≠ i → j ≠ pp_next i →
        0 < pp_wedge (pp_w k (pp_next i) - pp_w k i) (pp_w k j - pp_w k i))
      ∧ (∀ i j : Fin 5,
        0 < pp_wedge (pp_v (pp_next i) - pp_v i) (pp_w k j - pp_v i))
      ∧ Popoviciu.sourcePoly k (pp_M k) = 0
      ∧ (∀ x, Popoviciu.sourcePoly k x = 0 → x ≤ pp_M k)
      ∧ pp_M k < pp_ratio k := by
  have hlt : pp_L2 < (7 - 3 * Real.sqrt 5) / 2 := by
    unfold pp_L2
    nlinarith [pp_sqrt5_sq, Real.sqrt_nonneg 5, pp_sqrt5_bounds.1]
  have hev := (pp_tendsto_M.eventually_lt pp_tendsto_ratio hlt).and
    (pp_eventually_convex_contained.and pp_M_spec_eventually)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev
  exact ⟨K₀, fun k hk => ⟨(hK₀ k hk).2.1.1, (hK₀ k hk).2.1.2,
    (hK₀ k hk).2.2.1, (hK₀ k hk).2.2.2, (hK₀ k hk).1⟩⟩
