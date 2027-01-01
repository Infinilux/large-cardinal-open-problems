/- AlmostPCompactSpaces.md，局部紧 σ 紧空间 C₀(L) 的完整分类。 -/
module
public import AlmostPCompact
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped ZeroAtInfty Topology
open Set Filter Function
open ZeroAtInftyContinuousMap

namespace Vm
universe u v
variable {L : Type v} [TopologicalSpace L]
local notation "E" => C₀(L, ℝ)

/-- C₀ 的序取真实连续函数的点态序，不构造任何额外范数或补全。 -/
public instance c0_order : PartialOrder E :=
  PartialOrder.lift (fun f : E => f.toContinuousMap) (fun f g h => by ext t; exact DFunLike.congr_fun h t)

-- σ 紧给出可数紧覆盖，逐个取非负紧支 bump，并以几何权重求和。
private theorem c0_positive [LocallyCompactSpace L] [SigmaCompactSpace L] [T2Space L] :
    ∃ a : E, ∀ t, 0 < a t ∧ a t ≤ 1/2 := by
  classical
  choose f hf1 hf0 hfs hf using fun n : ℕ =>
    exists_continuous_one_zero_of_isCompact (isCompact_compactCovering L n)
      isClosed_empty (disjoint_empty (compactCovering L n))
  let b (n : ℕ) : E := ⟨f n, (hfs n).is_zero_at_infty⟩
  let r : ℕ → ℝ := fun n => (1/2:ℝ)/2/2^n
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let c (n : ℕ) := r n • b n
  have hc (n : ℕ) : ‖c n‖ ≤ r n := by
    rw [show c n = r n • b n from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (hr n)]
    apply mul_le_of_le_one_right (hr n).le
    change ‖(b n).toBCF‖ ≤ 1
    exact (BoundedContinuousFunction.norm_le (by norm_num)).2
      (fun t => by change ‖f n t‖ ≤ 1; simpa [Real.norm_eq_abs, abs_of_nonneg (hf n t).1] using (hf n t).2)
  have hs : Summable c := (summable_geometric_two' (1/2:ℝ)).of_norm_bounded hc
  let a := ∑' n, c n
  have ha (t : L) : HasSum (fun n => r n * f n t) (a t) := by
    let ev : E →+ ℝ := ⟨⟨fun x => x t, rfl⟩, fun _ _ => rfl⟩
    have hcont : Continuous ev := (continuous_eval_const t).comp isometry_toBCF.continuous
    change HasSum (fun n => ev (c n)) (ev a)
    exact hs.hasSum.map ev hcont
  refine ⟨a, fun t => ?_⟩
  obtain ⟨n, hn⟩ := exists_mem_compactCovering t
  have ht (i : ℕ) : 0 ≤ r i * f i t := mul_nonneg (hr i).le (hf i t).1
  have hsum := (ha t).tsum_eq
  constructor
  · calc
      0 < r n := hr n
      _ = r n * f n t := by rw [hf1 n hn]; simp
      _ ≤ a t := hsum ▸ (ha t).summable.le_tsum n (fun i _ => ht i)
  · rw [← hsum, ← tsum_geometric_two' (1/2:ℝ)]
    exact (ha t).summable.tsum_le_tsum (fun i => mul_le_of_le_one_right (hr i).le (hf i t).2)
      (summable_geometric_two' (1/2:ℝ))

/-- 乘子 1-a 在 C₀ 中的算子写作 w-aw；无需给非紧空间添加常数单位元。 -/
@[expose] public def c0_A (a w : E) : E := w - a*w

private theorem c0_iter (a w : E) (n : ℕ) (t : L) :
    (c0_A a)^[n] w t = (1-a t)^n * w t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ']
    change ((c0_A a)^[n] w) t - a t * ((c0_A a)^[n] w) t = _
    rw [ih]; ring

private theorem c0_control (a : E) (ha : ∀ t, 0 < a t ∧ a t ≤ 1/2) :
    MonotoneOn (c0_A a) (Ici 0) ∧ ∀ w ≥ 0, vm_null (fun n => (c0_A a)^[n] w) := by
  have h₀ (t : L) : 0 ≤ 1-a t := by linarith [(ha t).2]
  have h₁ (t : L) : 1-a t < 1 := by linarith [(ha t).1]
  refine ⟨fun x _ y _ h t => ?_, fun w hw => ?_⟩
  · change x t - a t*x t ≤ y t - a t*y t
    calc
      _ = (1-a t)*x t := by ring
      _ ≤ (1-a t)*y t := mul_le_mul_of_nonneg_left (h t) (h₀ t)
      _ = _ := by ring
  · refine ⟨antitone_nat_of_succ_le fun n t => ?_, ?_, ?_⟩
    · change (c0_A a)^[n+1] w t ≤ (c0_A a)^[n] w t
      rw [c0_iter, c0_iter, pow_succ']
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (pow_nonneg (h₀ t) _) (h₁ t).le) (hw t)
    · rintro _ ⟨n, rfl⟩ t
      change 0 ≤ (c0_A a)^[n] w t
      rw [c0_iter]
      exact mul_nonneg (pow_nonneg (h₀ t) _) (hw t)
    · intro b hb t
      change b t ≤ 0
      have hlim : Tendsto (fun n : ℕ => (1-a t)^n * w t) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (h₀ t) (h₁ t)).mul_const (w t)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Eventually.of_forall fun n => by
          have h := hb (mem_range_self n) t
          change b t ≤ (c0_A a)^[n] w t at h
          simpa only [c0_iter] using h)


private def c0_abs (w : E) : E :=
  ⟨⟨fun t => |w t|, w.continuous.abs⟩, by simpa using w.zero_at_infty'.abs⟩

/-- u_n=1-(1-a)^n 属 C₀；以无常数项递推显式构造。 -/
@[expose] public def c0_orbit (a : E) : ℕ → E
  | 0 => 0
  | n+1 => a + c0_A a (c0_orbit a n)

private theorem c0_eval (a : E) (n : ℕ) (t : L) :
    c0_orbit a n t = 1-(1-a t)^n := by
  induction n with
  | zero => simp [c0_orbit]
  | succ n ih =>
    change a t + (c0_orbit a n t - a t * c0_orbit a n t) = _
    rw [ih, pow_succ']; ring

/-- 非紧情形的反例：轨道在环境 C₀ 中的点态极限为 1，不属于 C₀；
但轨道自身对序 Cauchy 完备，且移位无不动点。 -/
private theorem c0_counter [NoncompactSpace L] [Nonempty L] (a : E) (ha : ∀ t, 0 < a t ∧ a t ≤ 1/2) :
    ∃ (d : vm_metric E (ULift.{u} ℕ)) (T : ULift.{u} ℕ → ULift.{u} ℕ),
      vm_complete d ∧ (∀ x y, d.d (T x) (T y) ≤ c0_A a (d.d x y)) ∧ ∀ x, T x ≠ x := by
  let q := c0_orbit a
  let g : L → ℝ := fun t => 1-a t
  have h₀ (t : L) : 0 < g t := by dsimp [g]; linarith [(ha t).2]
  have h₁ (t : L) : g t < 1 := by dsimp [g]; linarith [(ha t).1]
  have hlim (t : L) : Tendsto (fun n : ℕ => g t ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (h₀ t).le (h₁ t)
  have hq (n : ℕ) (t : L) : q (n+1) t-q n t = g t ^ n * a t := by
    dsimp [q, g]; rw [c0_eval, c0_eval, pow_succ']; ring
  have hm (t : L) : StrictMono (fun n => q n t) := strictMono_nat_of_lt_succ fun n => by
    have hh : 0 < g t ^ n * a t := mul_pos (pow_pos (h₀ t) _) (ha t).1
    rw [← hq n t] at hh
    exact sub_pos.mp hh
  let d : vm_metric E (ULift.{u} ℕ) := {
    d := fun n m => c0_abs (q n.down-q m.down)
    nonneg := fun n m t => abs_nonneg _
    eq_zero := fun n m => by
      constructor
      · intro h
        obtain ⟨t⟩ := (inferInstance : Nonempty L)
        have hh := DFunLike.congr_fun h t
        change |q n.down t-q m.down t| = 0 at hh
        exact ULift.ext ((hm t).injective (sub_eq_zero.mp (abs_eq_zero.mp hh)))
      · rintro rfl; ext t; change |q n.down t-q n.down t| = 0; simp
    symm := fun n m => by ext t; exact abs_sub_comm _ _
    triangle := fun n m k t => by
      change |q n.down t-q k.down t| ≤ |q n.down t-q m.down t|+|q m.down t-q k.down t|
      rw [← sub_add_sub_cancel (q n.down t) (q m.down t) (q k.down t)]
      exact abs_add_le _ _ }
  have heval (i j : ULift.{u} ℕ) (t : L) :
      d.d i j t = |g t ^ j.down - g t ^ i.down| := by
    change |c0_orbit a i.down t-c0_orbit a j.down t| = _
    rw [c0_eval,c0_eval]
    congr 1
    dsimp [g]; ring
  let T : ULift.{u} ℕ → ULift.{u} ℕ := fun n => ⟨n.down+1⟩
  have hsep (N : ℕ) (i j : ULift.{u} ℕ) (hi : i.down ≤ N) (hj : j.down ≤ N) (h : i ≠ j) :
      (c0_A a)^[N] a ≤ d.d i j := by
    suffices aux : ∀ i j : ULift.{u} ℕ, i.down < j.down → i.down ≤ N →
        (c0_A a)^[N] a ≤ d.d i j by
      rcases lt_or_gt_of_ne (show i.down ≠ j.down from fun e => h (ULift.ext e)) with hlt | hlt
      · exact aux i j hlt hi
      · rw [d.symm]; exact aux j i hlt hj
    intro i j hij hi t
    change (c0_A a)^[N] a t ≤ |q i.down t-q j.down t|
    rw [c0_iter, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((hm t).monotone hij.le))]
    change g t ^ N * a t ≤ q j.down t - q i.down t
    calc
      _ ≤ g t ^ i.down * a t := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (h₀ t).le (h₁ t).le hi) (ha t).1.le
      _ = q (i.down+1) t - q i.down t := (hq _ _).symm
      _ ≤ _ := sub_le_sub_right ((hm t).monotone (by omega)) _
  refine ⟨d, T, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨b, hb, hz⟩ := hz
    have hbound : ∃ N, ∀ n, (z n).down ≤ N := by
      by_contra h
      push Not at h
      choose j hj using h
      have htop : Tendsto (fun n => (z (j n)).down) atTop atTop :=
        tendsto_atTop_mono (fun n => (hj n).le) tendsto_id
      have hb' (t : L) : g t ^ (z 0).down ≤ b 0 t := by
        have h' : Tendsto (fun n => |g t ^ (z (j n)).down - g t ^ (z 0).down|) atTop
            (𝓝 (g t ^ (z 0).down)) := by
          have hc : Tendsto (fun _ : ℕ => g t ^ (z 0).down) atTop (𝓝 (g t ^ (z 0).down)) :=
            tendsto_const_nhds
          simpa [abs_of_nonneg (pow_nonneg (h₀ t).le _)] using (((hlim t).comp htop).sub hc).abs
        exact le_of_tendsto_of_tendsto h' tendsto_const_nhds (Eventually.of_forall fun n => by
          have hh := hz 0 (0:ℕ) (j n) le_rfl (Nat.zero_le _) t
          change d.d (z 0) (z (j n)) t ≤ b 0 t at hh
          rwa [heval] at hh)
      have hinfty : Tendsto (fun t => g t ^ (z 0).down) (cocompact L) (𝓝 (1:ℝ)) := by
        have hc : Tendsto (fun _ : L => (1:ℝ)) (cocompact L) (𝓝 1) := tendsto_const_nhds
        simpa [g] using (hc.sub a.zero_at_infty').pow (z 0).down
      have hh := le_of_tendsto_of_tendsto hinfty (b 0).zero_at_infty' (Eventually.of_forall hb')
      norm_num at hh
    obtain ⟨N,hN⟩ := hbound
    have hex : ∃ n, ∀ m ≥ n, z m = z n := by
      by_contra h
      push Not at h
      have h' : (c0_A a)^[N] a ≤ 0 := hb.2.2 (by
        rintro _ ⟨n,rfl⟩
        obtain ⟨m,hm,hne⟩ := h n
        exact (hsep N (z m) (z n) (hN m) (hN n) hne).trans (hz n m n hm le_rfl))
      obtain ⟨t⟩ := (inferInstance : Nonempty L)
      have hh := h' t
      change (c0_A a)^[N] a t ≤ 0 at hh
      rw [c0_iter] at hh
      exact not_le_of_gt (mul_pos (pow_pos (h₀ t) _) (ha t).1) hh
    obtain ⟨n, hn⟩ := hex
    refine ⟨z n, b, hb, fun k => ?_⟩
    by_cases hk : k ≤ n
    · exact hz k k n le_rfl hk
    · rw [hn k (by omega), (d.eq_zero _ _).mpr rfl]
      exact hb.2.1 (mem_range_self k)
  · intro i j t
    change d.d (T i) (T j) t ≤ d.d i j t - a t * d.d i j t
    rw [heval, heval]
    change |g t ^ (j.down+1) - g t ^ (i.down+1)| ≤ _ - a t * _
    rw [pow_succ', pow_succ', ← mul_sub, abs_mul, abs_of_nonneg (h₀ t).le]
    dsimp [g]; linarith
  · intro x hx
    have h := congrArg ULift.down hx
    dsimp [T] at h; omega


section Transport
variable {A : Type v} {B : Type*} [AddCommGroup A] [PartialOrder A]
  [AddCommGroup B] [PartialOrder B]

/-- 普遍 Matkowski 性质，任意非空序完整向量度量空间。 -/
@[expose] public def vm_matkowski (A : Type v) [AddCommGroup A] [PartialOrder A] : Prop :=
  ∀ (X : Type u) (d : vm_metric A X), vm_complete d →
    ∀ (T : X → X) (φ : A → A),
      (MonotoneOn φ (Ici 0) ∧ ∀ w ≥ 0, vm_null (fun n => φ^[n] w)) →
      (∀ x y, d.d (T x) (T y) ≤ φ (d.d x y)) → ∀ _x₀ : X, ∃ x, T x = x

private theorem c0_map_null (e : A ≃+o B) {b : ℕ → A} (hb : vm_null b) :
    vm_null (e ∘ b) := by
  refine ⟨fun i j hij => e.toOrderIso.monotone (hb.1 hij), ?_, ?_⟩
  · rintro _ ⟨n,rfl⟩
    change 0 ≤ e (b n)
    rw [← map_zero e]
    exact e.toOrderIso.monotone (hb.2.1 (mem_range_self n))
  · intro z hz
    have h : e.symm z ≤ 0 := hb.2.2 (by
      rintro _ ⟨n,rfl⟩
      have hh : e.symm z ≤ e.symm (e (b n)) := e.symm.toOrderIso.monotone (hz (mem_range_self n))
      rwa [e.symm_apply_apply] at hh)
    have hh : e (e.symm z) ≤ e 0 := e.toOrderIso.monotone h
    rwa [e.apply_symm_apply, map_zero] at hh

-- 序加法同构运输实际度量、完整性及迭代控制。
private theorem c0_transport (e : A ≃+o B) (h : vm_matkowski.{u} A) : vm_matkowski.{u} B := by
  intro X d hd T φ hc hT x₀
  let d' : vm_metric A X := {
    d := fun x y => e.symm (d.d x y)
    nonneg := fun x y => by rw [← map_zero e.symm]; exact e.symm.toOrderIso.monotone (d.nonneg x y)
    eq_zero := fun x y => by
      rw [← map_zero e.symm]
      exact ⟨fun h => (d.eq_zero ..).mp (e.symm.toAddEquiv.injective h),
        fun h => congrArg e.symm ((d.eq_zero ..).mpr h)⟩
    symm := fun x y => congrArg e.symm (d.symm x y)
    triangle := fun x y z => by rw [← map_add]; exact e.symm.toOrderIso.monotone (d.triangle x y z) }
  have hd' : vm_complete d' := by
    intro z hz
    obtain ⟨b, hb, hz⟩ := hz
    have hz' : vm_cauchy d z := ⟨e ∘ b, c0_map_null e hb, fun n i j hi hj => by
      have hh : e (e.symm (d.d (z i) (z j))) ≤ e (b n) := e.toOrderIso.monotone (hz n i j hi hj)
      rwa [e.apply_symm_apply] at hh⟩
    obtain ⟨x,c,hc',hx⟩ := hd z hz'
    exact ⟨x, e.symm ∘ c, c0_map_null e.symm hc', fun n => e.symm.toOrderIso.monotone (hx n)⟩
  let φ' : A → A := e.symm ∘ φ ∘ e
  have hi (w : A) (n : ℕ) : φ'^[n] w = e.symm (φ^[n] (e w)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; simp [φ']
  have hc' : MonotoneOn φ' (Ici 0) ∧ ∀ w ≥ 0, vm_null (fun n => φ'^[n] w) := by
    refine ⟨fun x hx y hy hxy => e.symm.toOrderIso.monotone (hc.1 ?_ ?_ (e.toOrderIso.monotone hxy)), fun w hw => ?_⟩
    · apply mem_Ici.mpr; rw [← map_zero e]; exact e.toOrderIso.monotone (show 0 ≤ x from hx)
    · apply mem_Ici.mpr; rw [← map_zero e]; exact e.toOrderIso.monotone (show 0 ≤ y from hy)
    · have hw' : 0 ≤ e w := by rw [← map_zero e]; exact e.toOrderIso.monotone hw
      have h' := c0_map_null e.symm (hc.2 (e w) hw')
      change vm_null (fun n => e.symm (φ^[n] (e w))) at h'
      simpa only [hi] using h'
  have hT' (x y : X) : d'.d (T x) (T y) ≤ φ' (d'.d x y) := by
    change e.symm (d.d (T x) (T y)) ≤ e.symm (φ (e (e.symm (d.d x y))))
    rw [e.apply_symm_apply]
    exact e.symm.toOrderIso.monotone (hT x y)
  exact h X d' hd' T φ' hc' hT' x₀

public theorem vm_matkowski_equiv (e : A ≃+o B) :
    vm_matkowski.{u} A ↔ vm_matkowski.{u} B :=
  ⟨c0_transport e, c0_transport e.symm⟩

end Transport

/-- 紧空间时数学库 C₀ 与 C 的实际序加法同构。 -/
@[expose] public def c0_compact_equiv [CompactSpace L] : C(L,ℝ) ≃+o E where
  toFun f := ⟨f, by simp⟩
  invFun f := f.toContinuousMap
  left_inv _ := rfl
  right_inv f := by ext t; rfl
  map_add' _ _ := rfl
  map_le_map_iff' := Iff.rfl

/-- 局部紧 σ 紧非空 Hausdorff 空间的 C₀ 普遍向量 Matkowski
不动点性质，恰等价于空间紧且 almost-P。 -/
public theorem c0_classification [LocallyCompactSpace L] [SigmaCompactSpace L]
    [T2Space L] [Nonempty L] :
    vm_matkowski.{u} E ↔ CompactSpace L ∧ ap_space L := by
  constructor
  · intro h
    have hK : CompactSpace L := by
      by_contra hnc
      let : NoncompactSpace L := not_compactSpace_iff.mp hnc
      obtain ⟨a,ha⟩ := c0_positive (L := L)
      obtain ⟨d,T,hd,hT,hn⟩ := c0_counter a ha
      obtain ⟨x,hx⟩ := h _ d hd T (c0_A a) (c0_control a ha) hT ⟨0⟩
      exact hn x hx
    let : CompactSpace L := hK
    exact ⟨hK, ap_classification.mpr ((vm_matkowski_equiv (c0_compact_equiv (L := L))).mpr h)⟩
  · rintro ⟨hK,h⟩
    let : CompactSpace L := hK
    exact (vm_matkowski_equiv (c0_compact_equiv (L := L))).mp (ap_classification.mp h)


/-- 正锥上的原文控制：不要求负向量上的任何值或延拓规律。 -/
@[expose] public def vm_matkowski_cone (A : Type v) [AddCommGroup A] [PartialOrder A] : Prop :=
  ∀ (X : Type u) (d : vm_metric A X), vm_complete d →
    ∀ (T : X → X) (ψ : Ici (0:A) → Ici (0:A)), Monotone ψ →
      (∀ w : Ici (0:A), vm_null (fun n => (ψ^[n] w).val)) →
      (∀ x y, d.d (T x) (T y) ≤ (ψ ⟨d.d x y, d.nonneg x y⟩).val) →
      ∀ _x₀ : X, ∃ x, T x = x

/-- 全域控制仅在非负元上受约束，故与正锥控制完全等价。 -/
public theorem vm_matkowski_iff_cone (A : Type v) [AddCommGroup A] [PartialOrder A] :
    vm_matkowski.{u} A ↔ vm_matkowski_cone.{u} A := by
  classical
  constructor
  · intro h X d hd T ψ hm hn hT x₀
    let φ (w : A) := if hw : 0 ≤ w then (ψ ⟨w,hw⟩).val else 0
    have hi (w : Ici (0:A)) (n : ℕ) : φ^[n] w.val = (ψ^[n] w).val := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ih]
        have hw : 0 ≤ (ψ^[n] w).val := (ψ^[n] w).2
        dsimp only [φ]
        rw [dite_eq_left hw]
    apply h X d hd T φ _ _ x₀
    · refine ⟨fun x hx y hy hxy => ?_, fun w hw => ?_⟩
      · have hx' : 0 ≤ x := hx
        have hy' : 0 ≤ y := hy
        dsimp only [φ]
        rw [dite_eq_left hx', dite_eq_left hy']
        exact hm (show (⟨x,hx⟩ : Ici (0:A)) ≤ ⟨y,hy⟩ from hxy)
      · simpa only [hi (⟨w,hw⟩ : Ici (0:A))] using hn ⟨w,hw⟩
    · intro x y; simpa only [φ, dite_eq_left (d.nonneg x y)] using hT x y
  · intro h X d hd T φ hc hT x₀
    let ψ (w : Ici (0:A)) : Ici (0:A) :=
      ⟨φ w, (hc.2 w w.2).2.1 (mem_range_self 1)⟩
    have hi (w : Ici (0:A)) (n : ℕ) : (ψ^[n] w).val = φ^[n] w.val := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact congrArg φ ih
    exact h X d hd T ψ (fun x y h => hc.1 x.2 y.2 h)
      (fun w => by simpa only [hi] using hc.2 w.val w.2) hT x₀

/-- 原文正锥版本的最终分类。 -/
public theorem c0_cone_classification [LocallyCompactSpace L] [SigmaCompactSpace L]
    [T2Space L] [Nonempty L] :
    vm_matkowski_cone.{u} E ↔ CompactSpace L ∧ ap_space L :=
  (vm_matkowski_iff_cone E).symm.trans c0_classification

end Vm
