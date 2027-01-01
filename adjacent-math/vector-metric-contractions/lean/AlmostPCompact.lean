/- Çevik, Vector metrics II, Problem 7.1；对应 AlmostPCompactSpaces.md。 -/
module
public import MemoryContraction
public import Mathlib.Topology.ContinuousMap.Lattice
public import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Function Set Finset Filter Topology
open ContinuousMap

namespace Vm
universe u v
variable {K : Type v} [TopologicalSpace K] [CompactSpace K] [T2Space K]
local notation "E" => C(K, ℝ)
local notation "㏄" => ContinuousMap.const K

/-- 非空 Gδ 集均有内点。 -/
@[expose] public def ap_space (K : Type*) [TopologicalSpace K] : Prop :=
  ∀ s : Set K, IsGδ s → s.Nonempty → (interior s).Nonempty

/-- Matkowski 的单调控制在每个非负输入上迭代递减至序零。 -/
@[expose] public def ap_control (φ : E → E) : Prop :=
  MonotoneOn φ (Ici 0) ∧ ∀ w ≥ 0, vm_null (fun n => φ^[n] w)

omit [CompactSpace K] [T2Space K] in
private theorem ap_nonneg {b : ℕ → E} (h : vm_null b) (n : ℕ) : 0 ≤ b n :=
  h.2.1 (mem_range_self n)

omit [CompactSpace K] [T2Space K] in
private theorem ap_lower {b : ℕ → E} (h : vm_null b) {c : E}
    (hc : ∀ n, c ≤ b n) : c ≤ 0 := h.2.2 (by rintro _ ⟨n, rfl⟩; exact hc n)

-- Almost-P 条件使任意序零序列最终小于常数 ε。
private theorem ap_uniform (hK : ap_space K) {b : ℕ → E} (hb : vm_null b)
    {ε : ℝ} (hε : 0 < ε) : ∃ n, b n ≤ ㏄ ε := by
  classical
  by_contra h
  push Not at h
  let F : ℕ → Set K := fun n => {t | ε ≤ b n t}
  have hc (n : ℕ) : IsClosed (F n) := isClosed_le continuous_const (b n).continuous
  have hn (n : ℕ) : (F n).Nonempty := by
    obtain ⟨t, ht⟩ := not_forall.mp (h n)
    exact ⟨t, le_of_lt (lt_of_not_ge ht)⟩
  have hm : Antitone F := fun n m hnm t ht => ht.trans (hb.1 hnm t)
  have hF : (⋂ n, F n).Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F (fun n => hm (Nat.le_succ n)) hn (hc 0).isCompact hc
  have hg : IsGδ (⋂ n, F n) :=
    IsGδ.iInter (fun n => isClosed_Ici.isGδ.preimage (b n).continuous)
  obtain ⟨t, ht⟩ := hK _ hg hF
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl (isClosed_singleton (x := t))
    (by simpa [Set.disjoint_singleton_right] using ht)
  let c : E := (㏄ ε) * f
  have hc' (n : ℕ) : c ≤ b n := by
    intro x
    change ε * f x ≤ b n x
    by_cases hx : x ∈ interior (⋂ n, F n)
    · exact (mul_le_of_le_one_right hε.le (hf x).2).trans (mem_iInter.mp (interior_subset hx) n)
    · have he : f x = 0 := hf0 hx
      rw [he, mul_zero]; exact ap_nonneg hb n x
  have hbad := ap_lower hb hc' t
  change ε * f t ≤ 0 at hbad
  have he : f t = 1 := hf1 (mem_singleton t)
  rw [he, mul_one] at hbad
  exact hε.not_ge hbad

variable {X : Type u}

-- 控制迭代的距离估计。
omit [CompactSpace K] [T2Space K] in
private theorem ap_iter (d : vm_metric E X) (T : X → X) (φ : E → E)
    (hc : ap_control φ) (hT : ∀ x y, d.d (T x) (T y) ≤ φ (d.d x y))
    {x y : X} {w : E} (hw : 0 ≤ w) (hxy : d.d x y ≤ w) (n : ℕ) :
    d.d (T^[n] x) (T^[n] y) ≤ φ^[n] w := by
  induction n with
  | zero => exact hxy
  | succ n ih =>
    simp only [iterate_succ_apply']
    exact (hT _ _).trans (hc.1 (d.nonneg _ _) (ap_nonneg (hc.2 w hw) n) ih)

/-- 原文分块论证：对每个 ε>0，轨道尾距离统一以常数 ε 控制。 -/
private theorem ap_orbit_cauchy (hK : ap_space K) (d : vm_metric E X)
    (T : X → X) (φ : E → E) (hc : ap_control φ)
    (hT : ∀ x y, d.d (T x) (T y) ≤ φ (d.d x y)) (x : X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, ∀ n m, M ≤ n → M ≤ m → d.d (T^[n] x) (T^[m] x) ≤ ㏄ δ := by
  let z : ℕ → X := fun n => T^[n] x
  let ε := δ / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨N, hN⟩ := ap_uniform hK (hc.2 (㏄ (2*ε)) (fun t => by change 0 ≤ 2*ε; positivity)) hε
  let p := N+1
  have hp : 0 < p := by dsimp [p]; omega
  have hpφ : φ^[p] (㏄ (2*ε)) ≤ ㏄ ε :=
    ((hc.2 _ (fun t => by change 0 ≤ 2*ε; positivity)).1 (Nat.le_succ N)).trans hN
  let w := d.d x (T x)
  let r := ε/(p:ℝ)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨M, hM⟩ := ap_uniform hK (hc.2 w (d.nonneg _ _)) hr
  have hstep (n : ℕ) (hn : M ≤ n) : d.d (z n) (z (n+1)) ≤ ㏄ r := by
    have h := ap_iter d T φ hc hT (d.nonneg x (T x)) le_rfl n
    rw [← iterate_succ_apply] at h
    exact h.trans (((hc.2 w (d.nonneg _ _)).1 hn).trans hM)
  have hs (n j : ℕ) (hn : M ≤ n) :
      d.d (z n) (z (n+j)) ≤ ㏄ ((j:ℝ)*r) := by
    induction j with
    | zero => simp [(d.eq_zero _ _).mpr rfl]
    | succ j ih =>
      intro t
      have h := d.triangle (z n) (z (n+j)) (z (n+(j+1))) t
      change _ ≤ d.d (z n) (z (n+j)) t + d.d (z (n+j)) (z (n+(j+1))) t at h
      have he := hstep (n+j) (by omega) t
      rw [Nat.add_assoc] at he
      have hi := ih t
      change _ ≤ (j:ℝ)*r at hi
      change _ ≤ r at he
      change _ ≤ ((j+1:ℕ):ℝ)*r
      push_cast
      rw [add_mul, one_mul]
      exact h.trans (add_le_add hi he)
  have hshort (n j : ℕ) (hn : M ≤ n) (hj : j ≤ p) :
      d.d (z n) (z (n+j)) ≤ ㏄ ε := by
    intro t
    have h := hs n j hn t
    change _ ≤ (j:ℝ)*r at h
    have hm : (j:ℝ) ≤ p := by exact_mod_cast hj
    have hpr : (p:ℝ)*r = ε := by dsimp [r]; field_simp
    exact h.trans (hpr ▸ mul_le_mul_of_nonneg_right hm hr.le)
  have hl (n k : ℕ) (hn : M ≤ n) : d.d (z n) (z (n+k*p)) ≤ ㏄ (2*ε) := by
    induction k with
    | zero => simpa [(d.eq_zero _ _).mpr rfl] using (show 0 ≤ ㏄ (2*ε) from fun t => by change 0 ≤ 2*ε; positivity)
    | succ k ih =>
      have h := ap_iter d T φ hc hT (show 0 ≤ ㏄ (2*ε) from fun t => by change 0 ≤ 2*ε; positivity) ih p
      have he : d.d (z (n+p)) (z (n+(k+1)*p)) ≤ ㏄ ε := by
        have h' := h.trans hpφ
        simpa [z, ← iterate_add_apply, Nat.succ_mul, Nat.add_assoc, Nat.add_comm p] using h'
      intro t
      have H := d.triangle (z n) (z (n+p)) (z (n+(k+1)*p)) t
      have h₁ := hshort n p hn le_rfl t
      have h₂ := he t
      change _ ≤ d.d (z n) (z (n+p)) t + d.d (z (n+p)) (z (n+(k+1)*p)) t at H
      change _ ≤ ε at h₁ h₂
      change _ ≤ 2*ε
      rw [two_mul]
      exact H.trans (add_le_add h₁ h₂)
  have hmain (n m : ℕ) (hn : M ≤ n) (hnm : n ≤ m) : d.d (z n) (z m) ≤ ㏄ δ := by
    let k := (m-n)/p
    let j := (m-n)%p
    have hkj : n+k*p+j = m := by
      dsimp [k,j]
      rw [Nat.add_assoc, Nat.mul_comm ((m-n)/p) p, Nat.div_add_mod, Nat.add_sub_of_le hnm]
    have hj : j ≤ p := Nat.le_of_lt (Nat.mod_lt _ hp)
    intro t
    have H := d.triangle (z n) (z (n+k*p)) (z m) t
    have h₁ := hl n k hn t
    have h₂ := hshort (n+k*p) j (by omega) hj t
    rw [hkj] at h₂
    change _ ≤ d.d (z n) (z (n+k*p)) t + d.d (z (n+k*p)) (z m) t at H
    change _ ≤ 2*ε at h₁
    change _ ≤ ε at h₂
    change _ ≤ δ
    exact H.trans ((add_le_add h₁ h₂).trans (by dsimp [ε]; linarith))
  refine ⟨M, fun n m hn hm => ?_⟩
  rcases le_total n m with h | h
  · exact hmain n m hn h
  · rw [d.symm]; exact hmain m n hm h


omit [CompactSpace K] [T2Space K] in
private theorem ap_const_null : vm_null (fun n : ℕ => ㏄ (1/((n:ℝ)+1))) := by
  refine ⟨fun i j hij t => ?_, ?_, ?_⟩
  · change 1/((j:ℝ)+1) ≤ 1/((i:ℝ)+1)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  · rintro _ ⟨n, rfl⟩ t
    change 0 ≤ 1/((n:ℝ)+1)
    positivity
  · intro f hf t
    change f t ≤ 0
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_not_ge h)
    exact (not_le_of_gt hn) (hf (mem_range_self n) t)

/-- Almost-P 空间上的任意序完整 C(K)-值度量满足 Matkowski 不动点性质。 -/
public theorem ap_fixed (hK : ap_space K) (d : vm_metric E X) (hd : vm_complete d)
    (T : X → X) (φ : E → E) (hc : ap_control φ)
    (hT : ∀ x y, d.d (T x) (T y) ≤ φ (d.d x y)) (x₀ : X) : ∃ x, T x = x := by
  classical
  let z : ℕ → X := fun n => T^[n] x₀
  let e : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  choose M hM using fun n => ap_orbit_cauchy hK d T φ hc hT x₀ (he n)
  let f : ℕ → ℕ := fun n => ∑ i ∈ range (n+1), M i
  have hf (n j : ℕ) (h : n ≤ j) : M n ≤ f j :=
    single_le_sum (fun i _ => Nat.zero_le (M i)) (mem_range.mpr (by omega))
  obtain ⟨x, b, hb, hx⟩ := hd (z ∘ f)
    ⟨fun n => ㏄ (e n), ap_const_null, fun n i j hi hj => hM n _ _ (hf n i hi) (hf n j hj)⟩
  have hφle (w : E) (hw : 0 ≤ w) : φ w ≤ w := (hc.2 w hw).1 (Nat.zero_le 1)
  refine ⟨x, (d.eq_zero _ _).mp (le_antisymm ?_ (d.nonneg _ _))⟩
  intro t
  change d.d (T x) x t ≤ 0
  by_contra h
  let ε := d.d (T x) x t / 4
  have hε : 0 < ε := by dsimp [ε]; exact div_pos (lt_of_not_ge h) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨l, hl⟩ := ap_uniform hK hb hε
  let n := max k l
  have h₁ : d.d (z (f n)) x ≤ ㏄ ε := (hx n).trans ((hb.1 (le_max_right _ _)).trans hl)
  have h₂ : d.d (z (f n)) (T (z (f n))) ≤ ㏄ ε := by
    have hh := hM k (f n) (f n+1) (hf k n (le_max_left _ _)) (by have := hf k n (le_max_left _ _); omega)
    have h' : d.d (z (f n)) (z (f n+1)) ≤ ㏄ (e k) := hh
    have heq : z (f n+1) = T (z (f n)) := iterate_succ_apply' T _ _
    rw [heq] at h'
    exact h'.trans (fun _ => hk.le)
  have h₃ : d.d (T x) (T (z (f n))) ≤ ㏄ ε := by
    rw [d.symm]
    exact (hT _ _).trans ((hφle _ (d.nonneg _ _)).trans h₁)
  have H : d.d (T x) x ≤ (㏄ ε) + (㏄ ε) + (㏄ ε) := calc
    _ ≤ d.d (T x) (T (z (f n))) + d.d (T (z (f n))) x := d.triangle _ _ _
    _ ≤ ㏄ ε + (㏄ ε + ㏄ ε) := add_le_add h₃
      ((d.triangle _ (z (f n)) _).trans (add_le_add (by rw [d.symm]; exact h₂) h₁))
    _ = _ := (add_assoc _ _ _).symm
  have H' := H t
  change d.d (T x) x t ≤ ε+ε+ε at H'
  dsimp [ε] at H'
  linarith


-- 非 almost-P 时，从无内点 Gδ 中截出非空闭 Gδ，并用 Urysohn 得到
-- 在此集上等于 1、其余点严格小于 1 的连续函数。
private theorem ap_bad_fun (hK : ¬ ap_space K) :
    ∃ (g : E) (t₀ : K), g t₀ = 1 ∧ (∀ t, 0 ≤ g t ∧ g t ≤ 1) ∧ Dense {t | g t < 1} := by
  classical
  unfold ap_space at hK
  push Not at hK
  obtain ⟨s, hs, ⟨t₀, ht₀⟩, hi⟩ := hK
  obtain ⟨U, ho, hU⟩ := hs.eq_iInter_nat
  have hu (n : ℕ) : t₀ ∈ U n := mem_iInter.mp (hU ▸ ht₀) n
  choose f hf0 hf1 hf using fun n => exists_continuous_zero_one_of_isClosed
    (ho n).isClosed_compl (isClosed_singleton (x := t₀))
    (by simpa [Set.disjoint_singleton_right] using hu n)
  let F : Set K := ⋂ n, (f n) ⁻¹' {1}
  have hF0 : t₀ ∈ F := by
    apply mem_iInter.mpr
    intro n
    exact hf1 n (mem_singleton t₀)
  have hF : F ⊆ s := by
    intro t ht
    rw [hU]
    apply mem_iInter.mpr
    intro n
    by_contra h
    have h₁ : f n t = 1 := mem_iInter.mp ht n
    have h₀ : f n t = 0 := hf0 n h
    linarith
  obtain ⟨g, hg, _, _, hgr⟩ := exists_continuous_one_zero_of_isCompact_of_isGδ
    (isClosed_iInter fun n => isClosed_singleton.preimage (f n).continuous).isCompact
    (IsGδ.iInter fun n => isClosed_singleton.isGδ.preimage (f n).continuous)
    isClosed_empty (disjoint_empty F)
  change F = g ⁻¹' {1} at hg
  have ht₁ : g t₀ = 1 := show t₀ ∈ g ⁻¹' {1} from hg ▸ hF0
  refine ⟨g, t₀, ht₁, hgr, ?_⟩
  have he : {t | g t < 1} = Fᶜ := by
    ext t
    rw [hg]
    change g t < 1 ↔ g t ≠ 1
    exact lt_iff_le_and_ne.trans (and_iff_right (hgr t).2)
  rw [he, ← interior_eq_empty_iff_dense_compl]
  apply subset_antisymm
  · rw [← hi]; exact interior_mono hF
  · exact empty_subset _

-- 乘法控制 φ(w)=gw 在稠密的 {g<1} 上逐点趋零；
-- 连续的共同下界在稠密集上 ≤0，故处处 ≤0。
omit [CompactSpace K] [T2Space K] in
private theorem ap_mul_control (g : E) (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1)
    (hD : Dense {t | g t < 1}) : ap_control (fun w => g*w) := by
  have hpow (w : E) (n : ℕ) : (fun w => g*w)^[n] w = g^n*w := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', ih, pow_succ', mul_assoc]
  refine ⟨fun x _ y _ h t => mul_le_mul_of_nonneg_left (h t) (hg t).1, fun w hw => ?_⟩
  refine ⟨antitone_nat_of_succ_le fun n t => ?_, ?_, ?_⟩
  · rw [hpow, hpow]
    change g t ^ (n+1) * w t ≤ g t ^ n * w t
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (pow_nonneg (hg t).1 _) (hg t).2) (hw t)
  · rintro _ ⟨n, rfl⟩ t
    change 0 ≤ ((fun w => g*w)^[n] w) t
    rw [hpow]
    exact mul_nonneg (pow_nonneg (hg t).1 _) (hw t)
  · intro b hb
    have he : {t | b t ≤ 0} = Set.univ := by
      apply eq_univ_of_univ_subset
      rw [← hD.closure_eq]
      apply closure_minimal _ (isClosed_le b.continuous continuous_const)
      intro t ht
      have hlim : Tendsto (fun n : ℕ => g t ^ n * w t) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hg t).1 ht).mul_const (w t)
      exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Eventually.of_forall fun n => by
          have h := hb (mem_range_self n) t
          change b t ≤ ((fun w => g*w)^[n] w) t at h
          simpa only [hpow, ContinuousMap.mul_apply, ContinuousMap.pow_apply] using h)
    intro t
    have H : t ∈ {t | b t ≤ 0} := he.symm ▸ mem_univ t
    exact H

-- 同纸稿的自然数路径度量：边长 v_n=g^n，在 F 上均为 1。
-- 此处直接取线性乘法控制，因 v_(n+1)=g v_n，移位恰满足收缩等式，
-- 无需额外的截断/取整控制；原文的所有规定均保持。
omit [CompactSpace K] [T2Space K] in
private theorem ap_path_counter (g : E) (t₀ : K) (h₀ : g t₀ = 1)
    (hg : ∀ t, 0 ≤ g t ∧ g t ≤ 1) (hD : Dense {t | g t < 1}) :
    ∃ (d : vm_metric E (ULift.{u} ℕ)) (T : ULift.{u} ℕ → ULift.{u} ℕ) (φ : E → E),
      vm_complete d ∧ ap_control φ ∧ (∀ x y, d.d (T x) (T y) ≤ φ (d.d x y)) ∧ ∀ x, T x ≠ x := by
  let q : ℕ → E := fun n => ∑ i ∈ range n, g^i
  have hq (n : ℕ) : q n t₀ = n := by simp [q, h₀]
  have hq' (n : ℕ) : q (n+1) = q n + g^n := sum_range_succ _ _
  have hqm : Monotone q := monotone_nat_of_le_succ fun n => by
    rw [hq']; exact le_add_of_nonneg_right (fun t => pow_nonneg (hg t).1 _)
  have hqg (n : ℕ) : q (n+1) = 1 + g*q n := by
    dsimp [q]
    rw [sum_range_succ', mul_sum]
    simp [pow_succ', add_comm]
  let d : vm_metric E (ULift.{u} ℕ) := {
    d := fun n m => |q n.down-q m.down|
    nonneg := fun _ _ => abs_nonneg _
    eq_zero := fun n m => by
      constructor
      · intro h
        have hh := DFunLike.congr_fun h t₀
        change |q n.down t₀ - q m.down t₀| = 0 at hh
        rw [hq, hq, abs_eq_zero, sub_eq_zero] at hh
        exact ULift.ext (by exact_mod_cast hh)
      · rintro rfl; simp
    symm := fun _ _ => abs_sub_comm _ _
    triangle := fun n m k => by
      rw [← sub_add_sub_cancel (q n.down) (q m.down) (q k.down)]
      exact abs_add_le _ _ }
  have hd₀ (n m : ULift.{u} ℕ) : d.d n m t₀ = |(n.down:ℝ)-(m.down:ℝ)| := by simp [d, hq]
  have hsep (N : ℕ) (i j : ULift.{u} ℕ) (hi : i.down ≤ N) (hj : j.down ≤ N) (h : i ≠ j) :
      g^N ≤ d.d i j := by
    suffices aux : ∀ a b : ULift.{u} ℕ, a.down < b.down → a.down ≤ N → g^N ≤ d.d a b by
      rcases lt_or_gt_of_ne (show i.down ≠ j.down from fun e => h (ULift.ext e)) with hlt | hlt
      · exact aux i j hlt hi
      · rw [d.symm]; exact aux j i hlt hj
    intro a b hab ha
    have h₁ : q (a.down+1) ≤ q b.down := hqm (by omega)
    have h₂ : q a.down ≤ q b.down := hqm hab.le
    change g^N ≤ |q a.down - q b.down|
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h₂)]
    intro t
    have hh := h₁ t
    rw [hq'] at hh
    change q a.down t + g t ^ a.down ≤ q b.down t at hh
    change g t ^ N ≤ q b.down t - q a.down t
    exact (pow_le_pow_of_le_one (hg t).1 (hg t).2 ha).trans (by linarith)
  let T : ULift.{u} ℕ → ULift.{u} ℕ := fun n => ⟨n.down+1⟩
  refine ⟨d, T, fun w => g*w, ?_, ap_mul_control g hg hD, ?_, ?_⟩
  · intro z hz
    obtain ⟨b, hb, hz⟩ := hz
    have hbound (n : ℕ) : (z n).down ≤ (z 0).down + b 0 t₀ := by
      have hh := hz 0 n 0 (Nat.zero_le _) le_rfl t₀
      change d.d (z n) (z 0) t₀ ≤ b 0 t₀ at hh
      rw [hd₀] at hh
      linarith [le_abs_self ((z n).down - ((z 0).down:ℝ))]
    obtain ⟨N, hN⟩ := exists_nat_gt ((z 0).down + b 0 t₀)
    have hN' (n : ℕ) : (z n).down ≤ N := by exact_mod_cast (hbound n).trans hN.le
    have hex : ∃ n, ∀ m ≥ n, z m = z n := by
      by_contra h
      push Not at h
      have hb' (n : ℕ) : g^N ≤ b n := by
        obtain ⟨m, hm, hne⟩ := h n
        exact (hsep N (z m) (z n) (hN' m) (hN' n) hne).trans (hz n m n hm le_rfl)
      have hh := ap_lower hb hb' t₀
      change g t₀ ^ N ≤ 0 at hh
      rw [h₀, one_pow] at hh
      norm_num at hh
    obtain ⟨n, hn⟩ := hex
    refine ⟨z n, fun k => b k, hb, fun k => ?_⟩
    by_cases hk : k ≤ n
    · exact hz k k n le_rfl hk
    · rw [hn k (by omega), (d.eq_zero _ _).mpr rfl]
      exact ap_nonneg hb k
  · intro n m t
    change |q (n.down+1) t-q (m.down+1) t| ≤ g t*|q n.down t-q m.down t|
    rw [hqg, hqg]
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.mul_apply]
    rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (hg t).1]
  · intro n e
    have h := congrArg ULift.down e
    dsimp [T] at h
    omega

/-- Q7.1：紧 Hausdorff 空间的连续函数格具有普遍向量 Matkowski
不动点性质，当且仅当每个非空 Gδ 集有内点。 -/
public theorem ap_classification :
    ap_space K ↔ ∀ (X : Type u) (d : vm_metric E X), vm_complete d →
      ∀ (T : X → X) (φ : E → E), ap_control φ →
      (∀ x y, d.d (T x) (T y) ≤ φ (d.d x y)) → ∀ _x₀ : X, ∃ x, T x = x := by
  refine ⟨fun h _ d hd T φ hc hT x₀ => ap_fixed h d hd T φ hc hT x₀, ?_⟩
  intro h
  by_contra hK
  obtain ⟨g, t₀, h₀, hg, hD⟩ := ap_bad_fun hK
  obtain ⟨d, T, φ, hd, hc, hT, hn⟩ := ap_path_counter g t₀ h₀ hg hD
  obtain ⟨x, hx⟩ := h _ d hd T φ hc hT ⟨0⟩
  exact hn x hx


/-- 原文正锥表述的完全等价版本，不要求控制在负元上有定义。 -/
public theorem ap_cone_classification :
    ap_space K ↔ ∀ (X : Type u) (d : vm_metric E X), vm_complete d →
      ∀ (T : X → X) (ψ : Ici (0:E) → Ici (0:E)), Monotone ψ →
      (∀ w : Ici (0:E), vm_null (fun n => (ψ^[n] w).val)) →
      (∀ x y, d.d (T x) (T y) ≤ (ψ ⟨d.d x y, d.nonneg x y⟩).val) →
      ∀ _x₀ : X, ∃ x, T x = x := by
  constructor
  · intro h X d hd T ψ hm hn hT x₀
    let φ (w : E) := (ψ ⟨w ⊔ 0, show (0:E) ≤ w ⊔ 0 from le_sup_right⟩).val
    have hi (w : Ici (0:E)) (n : ℕ) : φ^[n] w.val = (ψ^[n] w).val := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; simp [φ, sup_eq_left.mpr (show (0:E) ≤ (ψ^[n] w).val from (ψ^[n] w).2)]
    apply ap_fixed h d hd T φ _ _ x₀
    · refine ⟨fun x hx y hy hxy => hm (show (⟨x ⊔ 0, show (0:E) ≤ x ⊔ 0 from le_sup_right⟩ : Ici (0:E)) ≤
          ⟨y ⊔ 0, show (0:E) ≤ y ⊔ 0 from le_sup_right⟩ from sup_le_sup_right hxy _), fun w hw => ?_⟩
      simpa only [hi (⟨w, hw⟩ : Ici (0:E))] using hn ⟨w,hw⟩
    · intro x y; simpa [φ, sup_eq_left.mpr (d.nonneg x y)] using hT x y
  · intro h
    apply ap_classification.mpr
    intro X d hd T φ hc hT x₀
    let ψ (w : Ici (0:E)) : Ici (0:E) :=
      ⟨φ w.val, ap_nonneg (hc.2 w.val w.2) 1⟩
    have hi (w : Ici (0:E)) (n : ℕ) : (ψ^[n] w).val = φ^[n] w.val := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact congrArg φ ih
    exact h X d hd T ψ (fun x y h => hc.1 x.2 y.2 h)
      (fun w => by simpa only [hi] using hc.2 w.val w.2) hT x₀

end Vm
