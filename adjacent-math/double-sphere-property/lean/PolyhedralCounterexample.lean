/- Peralta–Saavedra, Problem 10.10；对应 PolyhedralUniformCounterexample.md。 -/
module
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open scoped ZeroAtInfty Topology
open Set Filter Metric Function

namespace Dsp

public abbrev c0 := C₀(ℕ, ℝ)
public abbrev Ambient := c0 × WithLp 1 (ℝ × c0)

private theorem dsp_tail (x : c0) : Tendsto x atTop (𝓝 0) := by
  simpa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] using x.zero_at_infty'

/-- 权重 dₙ=1/(n+2)。 -/
@[expose] public noncomputable def dsp_weight : c0 :=
  ⟨⟨fun n => 1/((n:ℝ)+2), continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h⟩

private theorem dsp_wpos (n : ℕ) : 0 < dsp_weight n := by change 0 < 1/((n:ℝ)+2); positivity
private theorem dsp_wle (n : ℕ) : dsp_weight n ≤ 1/2 := by
  change 1/((n:ℝ)+2) ≤ 1/2
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : 0 ≤ (n:ℝ))])

/-- 将纸稿的等价范数实现为闭线性图子空间，继承实际的积范数与 L¹ 范数。 -/
@[expose] public noncomputable def dsp_graph : Submodule ℝ Ambient where
  carrier := {z | z.2.snd = dsp_weight * z.1}
  zero_mem' := by change 0 = dsp_weight*0; simp
  add_mem' := fun {x y} hx hy => by
    change x.2.snd + y.2.snd = dsp_weight*(x.1+y.1)
    change x.2.snd = dsp_weight*x.1 at hx
    change y.2.snd = dsp_weight*y.1 at hy
    rw [hx, hy, mul_add]
  smul_mem' := fun r x hx => by
    change r • x.2.snd = dsp_weight*(r • x.1)
    change x.2.snd = dsp_weight*x.1 at hx
    rw [hx, mul_smul_comm]

public noncomputable abbrev X := dsp_graph

@[expose] public noncomputable def dsp_pack (t : ℝ) (x : c0) : X :=
  ⟨(x, WithLp.toLp 1 (t,dsp_weight*x)), rfl⟩

private theorem dsp_norm (z : X) :
    ‖z‖ = max ‖z.val.1‖ (|z.val.2.fst| + ‖dsp_weight * z.val.1‖) := by
  change ‖z.val‖ = _
  rw [Prod.norm_def, WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs]
  exact congrArg (fun v => max ‖z.val.1‖ (|z.val.2.fst| + ‖v‖)) z.property

public theorem dsp_pack_norm (t : ℝ) (x : c0) :
    ‖dsp_pack t x‖ = max ‖x‖ (|t| + ‖dsp_weight*x‖) := dsp_norm _

public theorem dsp_eq (z : X) : dsp_pack z.val.2.fst z.val.1 = z := by
  apply Subtype.ext
  change (z.val.1, WithLp.toLp 1 (z.val.2.fst, dsp_weight*z.val.1)) = z.val
  apply Prod.ext
  · rfl
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · rfl
    · exact z.property.symm

private theorem dsp_closed : IsClosed (dsp_graph : Set Ambient) := by
  change IsClosed {z : Ambient | z.2.snd = dsp_weight*z.1}
  exact isClosed_eq ((WithLp.sndL 1 ℝ ℝ c0).continuous.comp continuous_snd)
    (continuous_const.mul continuous_fst)

private theorem dsp_complete : CompleteSpace X :=
  dsp_closed.isComplete.completeSpace_coe

private theorem dsp_norm_le (x : c0) {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ n, |x n| ≤ r :=
  (BoundedContinuousFunction.norm_le hr).trans (by simp only [Real.norm_eq_abs]; rfl)

private theorem dsp_coord (x : c0) (n : ℕ) : |x n| ≤ ‖x‖ :=
  (dsp_norm_le x (norm_nonneg _)).mp le_rfl n

private theorem dsp_weight_inj {x : c0} (h : dsp_weight*x = 0) : x = 0 := by
  ext n
  have hh := DFunLike.congr_fun h n
  change dsp_weight n * x n = 0 at hh
  exact (mul_eq_zero.mp hh).resolve_left (dsp_wpos n).ne'

/-- c₀ 的标准坐标向量。 -/
@[expose] public def dsp_unit (n : ℕ) : c0 :=
  ⟨⟨fun k => if k = n then 1 else 0, continuous_of_discreteTopology⟩, by
    rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine (tendsto_congr' ?_).mpr tendsto_const_nhds
    filter_upwards [eventually_ge_atTop (n+1)] with k hk
    simp [show k ≠ n by omega]⟩

private theorem dsp_unit_norm (n : ℕ) : ‖dsp_unit n‖ = 1 := by
  apply le_antisymm
  · apply (dsp_norm_le _ zero_le_one).mpr
    intro k; change |if k=n then (1:ℝ) else 0| ≤ 1; split <;> norm_num
  · have h := dsp_coord (dsp_unit n) n
    simpa [dsp_unit] using h

private theorem dsp_wunit_norm (n : ℕ) : ‖dsp_weight*dsp_unit n‖ = dsp_weight n := by
  apply le_antisymm
  · apply (dsp_norm_le _ (dsp_wpos n).le).mpr
    intro k
    change |dsp_weight k * (if k=n then 1 else 0)| ≤ dsp_weight n
    by_cases h : k=n
    · subst k; simp [abs_of_pos (dsp_wpos n)]
    · simp [h, (dsp_wpos n).le]
  · have h := dsp_coord (dsp_weight*dsp_unit n) n
    change |dsp_weight n * (if n=n then 1 else 0)| ≤ _ at h
    simpa [abs_of_pos (dsp_wpos n)] using h

@[expose] public noncomputable def dsp_e : X := dsp_pack 1 0
@[expose] public noncomputable def dsp_a (n : ℕ) : X :=
  dsp_pack (1-dsp_weight n) (dsp_unit n)

private theorem dsp_e_norm : ‖dsp_e‖ = 1 := by rw [dsp_e, dsp_pack_norm]; simp
public theorem dsp_a_norm (n : ℕ) : ‖dsp_a n‖ = 1 := by
  rw [dsp_a, dsp_pack_norm, dsp_unit_norm, dsp_wunit_norm, abs_of_nonneg (by linarith [dsp_wle n])]
  simp

public theorem dsp_a_dist (n : ℕ) : ‖dsp_a n-dsp_e‖ = 1 := by
  rw [dsp_norm]
  change max ‖dsp_unit n - 0‖ (|(1-dsp_weight n)-1|+‖dsp_weight*(dsp_unit n-0)‖) = 1
  rw [sub_zero, dsp_unit_norm, dsp_wunit_norm]
  simp only [sub_sub_cancel_left, abs_neg, abs_of_pos (dsp_wpos n)]
  exact max_eq_left (by linarith [dsp_wle n])


public theorem dsp_e_extreme : dsp_e ∈ ({x : X | ‖x‖ ≤ 1} : Set X).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨dsp_e_norm.le, ?_⟩
  intro x hx y hy he
  change ‖x‖ ≤ 1 at hx
  change ‖y‖ ≤ 1 at hy
  rw [dsp_norm, max_le_iff] at hx hy
  obtain ⟨a,b,ha,hb,hab,he⟩ := he
  have ht := congrArg (fun z : X => z.val.2.fst) he
  change a*x.val.2.fst + b*y.val.2.fst = 1 at ht
  have hx' : x.val.2.fst ≤ 1 :=
    (le_abs_self _).trans (by linarith [hx.2, norm_nonneg (dsp_weight*x.val.1)])
  have hy' : y.val.2.fst ≤ 1 :=
    (le_abs_self _).trans (by linarith [hy.2, norm_nonneg (dsp_weight*y.val.1)])
  have hx1 : x.val.2.fst = 1 := by
    by_contra h
    have hlt := lt_of_le_of_ne hx' h
    nlinarith [mul_pos ha (sub_pos.mpr hlt), mul_nonneg hb.le (sub_nonneg.mpr hy')]
  have hD : ‖dsp_weight*x.val.1‖ = 0 := by
    rw [hx1, abs_one] at hx
    exact le_antisymm (by linarith [hx.2]) (norm_nonneg _)
  calc
    x = dsp_pack x.val.2.fst x.val.1 := (dsp_eq x).symm
    _ = dsp_e := by rw [hx1, dsp_weight_inj (norm_eq_zero.mp hD)]; rfl

/-- 任一 e 的精确反极点 v 到 a_n 的距离至少为 2−2d_n。 -/
public theorem dsp_antipode (n : ℕ) (v : X) (hv : ‖v‖ ≤ 1) (he : ‖dsp_e-v‖ = 2) :
    2-2*dsp_weight n ≤ ‖dsp_a n-v‖ := by
  rw [dsp_norm, max_le_iff] at hv
  rw [dsp_norm] at he
  change max ‖(0:c0)-v.val.1‖ (|1-v.val.2.fst|+‖dsp_weight*(0-v.val.1)‖) = 2 at he
  rw [zero_sub, norm_neg (v.val.1), mul_neg (dsp_weight) (v.val.1), norm_neg] at he
  have hs : v.val.2.fst ≤ 1 :=
    (le_abs_self _).trans (by linarith [hv.2, norm_nonneg (dsp_weight*v.val.1)])
  have hs' : v.val.2.fst = ‖dsp_weight*v.val.1‖-1 := by
    rcases max_choice ‖v.val.1‖ (|1-v.val.2.fst|+‖dsp_weight*v.val.1‖) with h|h
    · rw [h] at he; linarith [hv.1]
    · rw [h, abs_of_nonneg (sub_nonneg.mpr hs)] at he; linarith
  have hD : ‖dsp_weight*v.val.1‖-dsp_weight n ≤ ‖dsp_weight*(dsp_unit n-v.val.1)‖ := by
    rw [mul_sub, norm_sub_rev, ← dsp_wunit_norm]
    exact norm_sub_norm_le _ _
  rw [dsp_norm]
  change 2-2*dsp_weight n ≤ max ‖dsp_unit n-v.val.1‖
    (|(1-dsp_weight n)-v.val.2.fst|+‖dsp_weight*(dsp_unit n-v.val.1)‖)
  apply le_trans _ (le_max_right _ _)
  linarith [le_abs_self ((1-dsp_weight n)-v.val.2.fst)]

/-- 首个精确反极点球面的距离统一改善，原文 UDSP 定义。 -/
@[expose] public def dsp_udsp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ),
    ∀ e ∈ ({x : X | ‖x‖ ≤ 1} : Set X).extremePoints ℝ, ∀ a ∈ ({x : X | ‖x‖ ≤ 1} : Set X),
      ε ≤ ‖a-e‖ → infDist a {v | ‖v‖ = 1 ∧ ‖e-v‖ = 2} ≤ 2-δ

private theorem dsp_dist (a b : X) : dist a b = ‖a-b‖ := by
  change dist a.val b.val = ‖a.val-b.val‖
  exact dist_eq_norm _ _

public theorem dsp_not_udsp : ¬ dsp_udsp X := by
  intro h
  obtain ⟨δ,hδ,h⟩ := h 1 zero_lt_one
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (by linarith : 0 < δ/2)
  have hwn : dsp_weight n < δ/2 := by
    apply lt_of_le_of_lt _ hn
    change 1/((n:ℝ)+2) ≤ 1/((n:ℝ)+1)
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have he : (-dsp_e) ∈ {v | ‖v‖ = 1 ∧ ‖dsp_e-v‖ = 2} := by
    change ‖-dsp_e‖ = 1 ∧ ‖dsp_e - -dsp_e‖ = 2
    refine ⟨(norm_neg dsp_e).trans dsp_e_norm, ?_⟩
    rw [dsp_norm]
    change max ‖(0:c0)-(-0)‖ (|(1:ℝ)-(-1)|+‖dsp_weight*(0-(-0))‖) = 2
    norm_num
  have hl := (le_infDist (x := dsp_a n) (r := 2-2*dsp_weight n) (Set.nonempty_of_mem he)).mpr
    (fun v (hv : ‖v‖=1 ∧ ‖dsp_e-v‖=2) => by
      exact (dsp_antipode n v hv.1.le hv.2).trans_eq (dsp_dist _ _).symm)
  have hu := h dsp_e dsp_e_extreme (dsp_a n)
    (dsp_a_norm n).le (dsp_a_dist n).ge
  linarith


-- 有限维 c₀ 子空间的单位球面紧，有限网给出统一尾界，
-- 再将任意非零向量归一化，得到准确的有限坐标范数测试。
public theorem dsp_finite_coords (Y : Submodule ℝ c0) [FiniteDimensional ℝ Y] :
    ∃ N > 0, ∀ (y : Y) (r : ℝ), 0 ≤ r → (‖y‖ ≤ r ↔ ∀ n < N, |y.val n| ≤ r) := by
  classical
  let : ProperSpace Y := FiniteDimensional.proper ℝ Y
  obtain ⟨s, hs, hsfin, hcover⟩ := (isCompact_sphere (0:Y) 1).finite_cover_balls
    (by norm_num : (0:ℝ)<1/4)
  have hsmall (y : Y) : ∃ N, ∀ n ≥ N, |y.val n| < 1/4 := by
    have h := (Metric.tendsto_nhds.mp (dsp_tail y.val)) (1/4) (by norm_num)
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩
  choose M hM using hsmall
  let N := (∑ y ∈ hsfin.toFinset, M y)+1
  have htail (y : Y) (hy : ‖y‖=1) (n : ℕ) (hn : N ≤ n) : |y.val n| ≤ 1/2 := by
    have hm : y ∈ sphere (0:Y) 1 := by
      rw [mem_sphere]
      change dist y.val (0:c0) = 1
      rw [dist_zero_right]; exact hy
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hcover hm)
    obtain ⟨hz,hball⟩ := mem_iUnion.mp hz
    have hNz : M z ≤ n := (Finset.single_le_sum (fun i _ => Nat.zero_le (M i))
      (hsfin.mem_toFinset.mpr hz)).trans (by dsimp [N] at hn; omega)
    have hh := mem_ball.mp hball
    change dist y.val z.val < 1/4 at hh
    rw [dist_eq_norm] at hh
    have hcoord := dsp_coord (y.val-z.val) n
    change |y.val n-z.val n| ≤ ‖y.val-z.val‖ at hcoord
    have h₁ := hM z n hNz
    have h₂ : |y.val n| ≤ |y.val n-z.val n|+|z.val n| := by
      simpa only [sub_add_cancel] using abs_add_le (y.val n-z.val n) (z.val n)
    linarith
  refine ⟨N,by dsimp [N]; omega, fun y r hr => ?_⟩
  refine ⟨fun h n _ => (dsp_coord y.val n).trans h, fun h => ?_⟩
  by_contra h'
  have hy : r < ‖y‖ := lt_of_not_ge h'
  have hp : 0 < ‖y‖ := hr.trans_lt hy
  let z : Y := ‖y‖⁻¹ • y
  have hz : ‖z‖ = 1 := by
    dsimp [z]
    have hp' : 0 < ‖y.val‖ := hp
    change ‖‖y.val‖⁻¹ • y.val‖=1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp'), inv_mul_cancel₀ hp'.ne']
  let b := max (r/‖y‖) (1/2)
  have hb : 0 ≤ b := (by norm_num : (0:ℝ) ≤ 1/2).trans (le_max_right _ _)
  have hb' : b < 1 := max_lt_iff.mpr ⟨(div_lt_one hp).mpr hy, by norm_num⟩
  have hh : ‖z‖ ≤ b := (dsp_norm_le z.val hb).mpr fun n => by
    by_cases hn : n<N
    · change |‖y‖⁻¹ * y.val n| ≤ b
      rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
      calc
        _ ≤ ‖y‖⁻¹*r := mul_le_mul_of_nonneg_left (h n hn) (inv_nonneg.mpr hp.le)
        _ = r/‖y‖ := by rw [div_eq_mul_inv, mul_comm]
        _ ≤ b := le_max_left _ _
    · exact (htail z hz n (le_of_not_gt hn)).trans (le_max_right _ _)
  rw [hz] at hh
  exact hb'.not_ge hh


private noncomputable def dsp_tailL : X →ₗ[ℝ] c0 :=
  ⟨⟨fun z => z.val.1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private noncomputable def dsp_weightL : X →ₗ[ℝ] c0 :=
  ⟨⟨fun z => z.val.2.snd, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private noncomputable def dsp_scalarL : X →ₗ[ℝ] ℝ :=
  ⟨⟨fun z => z.val.2.fst, fun _ _ => rfl⟩, fun _ _ => rfl⟩
private def dsp_evalL (n : ℕ) : c0 →ₗ[ℝ] ℝ :=
  ⟨⟨fun x => x n, fun _ _ => rfl⟩, fun _ _ => rfl⟩

/-- 有限维截面为有界有限半空间交，即原文实多面体条件。 -/
@[expose] public def dsp_polyhedral (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ (L : Submodule ℝ V) [FiniteDimensional ℝ L],
    ∃ (I : Type) (_ : Fintype I) (f : I → L →ₗ[ℝ] ℝ),
      ∀ z : L, ‖z‖ ≤ 1 ↔ ∀ i, f i z ≤ 1

private theorem dsp_poly : dsp_polyhedral X := by
  classical
  intro L _
  let f := dsp_tailL.comp L.subtype
  let g := dsp_weightL.comp L.subtype
  let t := dsp_scalarL.comp L.subtype
  obtain ⟨N,hN₀,hN⟩ := dsp_finite_coords f.range
  obtain ⟨M,hM₀,hM⟩ := dsp_finite_coords g.range
  have hn (z : L) : ‖z‖ = max ‖f z‖ (|t z|+‖g z‖) := by
    change ‖z.val‖ = _
    rw [dsp_norm]
    change max ‖z.val.val.1‖ (|z.val.val.2.fst|+‖dsp_weight*z.val.val.1‖) =
      max ‖z.val.val.1‖ (|z.val.val.2.fst|+‖z.val.val.2.snd‖)
    rw [z.val.property]
  let s (i : Fin 2) : ℝ := if i=0 then 1 else -1
  let σ (x : ℝ) : Fin 2 := if 0 ≤ x then 0 else 1
  have hs (i : Fin 2) (x : ℝ) : s i*x ≤ |x| := by
    by_cases h : i=0
    · simp [s,h,le_abs_self]
    · simp [s,h,neg_le_abs]
  have hσ (x : ℝ) : s (σ x)*x = |x| := by
    by_cases h : 0 ≤ x
    · simp [s,σ,h,abs_of_nonneg h]
    · simp [s,σ,h,abs_of_neg (lt_of_not_ge h)]
  let I := (Fin N × Fin 2) ⊕ (Fin M × Fin 2 × Fin 2)
  let F : I → L →ₗ[ℝ] ℝ := Sum.elim
    (fun i => s i.2 • (dsp_evalL i.1).comp f)
    (fun i => s i.2.1 • t + s i.2.2 • (dsp_evalL i.1).comp g)
  refine ⟨I, inferInstance, F, fun z => ?_⟩
  constructor
  · intro hz i
    rw [hn, max_le_iff] at hz
    cases i with
    | inl i =>
      change s i.2 * f z i.1 ≤ 1
      exact (hs _ _).trans ((dsp_coord (f z) i.1).trans hz.1)
    | inr i =>
      change s i.2.1 * t z + s i.2.2 * g z i.1 ≤ 1
      exact (add_le_add (hs _ _) ((hs _ _).trans (dsp_coord (g z) i.1))).trans hz.2
  · intro hz
    have h₁ (n : ℕ) (hn : n<N) : |f z n| ≤ 1 := by
      have hh := hz (Sum.inl (⟨n,hn⟩,σ (f z n)))
      change s (σ (f z n))*f z n ≤ 1 at hh
      rwa [hσ] at hh
    have h₂ (n : ℕ) (hn : n<M) : |t z|+|g z n| ≤ 1 := by
      have hh := hz (Sum.inr (⟨n,hn⟩,σ (t z), σ (g z n)))
      change s (σ (t z))*t z+s (σ (g z n))*g z n ≤ 1 at hh
      rwa [hσ,hσ] at hh
    have ht : 0 ≤ 1-|t z| := by linarith [h₂ 0 hM₀, abs_nonneg (g z 0)]
    have hnf : ‖f z‖ ≤ 1 := (hN (f.rangeRestrict z) 1 zero_le_one).mpr h₁
    have hng : ‖g z‖ ≤ 1-|t z| := (hM (g.rangeRestrict z) _ ht).mpr (fun n hn => by change |g z n| ≤ 1-|t z|; linarith [h₂ n hn])
    rw [hn, max_le_iff]
    exact ⟨hnf, by linarith⟩

private theorem dsp_infinite : ¬ FiniteDimensional ℝ X := by
  intro h
  obtain ⟨N,_,hN⟩ := dsp_finite_coords dsp_tailL.range
  let z : dsp_tailL.range := dsp_tailL.rangeRestrict (dsp_pack 0 (dsp_unit N))
  have hz : ‖z‖ ≤ 0 := (hN z 0 le_rfl).mpr fun n hn => by
    change |if n=N then (1:ℝ) else 0| ≤ 0
    simp [show n≠N by omega]
  change ‖dsp_unit N‖ ≤ 0 at hz
  rw [dsp_unit_norm] at hz
  norm_num at hz

/-- Q10.10 最终反例：真正的无限维实多面体 Banach 空间，且不具有 UDSP。
其等价范数由现成积空间的闭线性图子空间继承，不引入新范数实例。 -/
public theorem dsp_polyhedral_counterexample :
    CompleteSpace X ∧ ¬FiniteDimensional ℝ X ∧ dsp_polyhedral X ∧ ¬dsp_udsp X :=
  ⟨dsp_complete,dsp_infinite,dsp_poly,dsp_not_udsp⟩

end Dsp
