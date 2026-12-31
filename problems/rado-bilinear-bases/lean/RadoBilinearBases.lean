import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic

/-!
# rado-bilinear-bases 整题完整形式化

原文 `RadoBilinearBases.md` 全部结论：相容基分类定理（§2–§6）
与 §7 自同构推论。设定与原文一致：顶点集 `V`（原文 `ω`，此处取
任意带 `DecidableEq` 的类型以便使用 `Finsupp.single`，证明只用
Rado 扩张性质）、邻接指示 `e : V → V → ZMod 2` 对称、对角为零，
且满足扩张性质 `rb_ext`（任意有限集上任意邻接模式可由集外顶点
实现）；`W = V →₀ ZMod 2`，`b(x_a, x_b) = e a b • (x_a + x_b)`
双线性延拓。相容基 `Y`：线性无关、张成全空间、且
`b y z ∈ span {y, z}`（`y, z ∈ Y`）。

主定理 `rb_classification`：相容基恰为标准基或某个 star 基
`Y_c = {x_c} ∪ {x_c + x_v | v ≠ c}`。推论 `rb_aut_iff`：
保 `b` 的线性自同构恰来自图自同构。证明完全按原文路线：
§2 商上幂等恒等式给出支撑 ≤ 2；§3 支撑森林、每分量恰一根、
`χ` 约束；§4 森林连通；§5 无三边路、star、根为中心；
§6 充分性；§7 推论。`rb_b`、`rb_φ`、`rb_star` 的
`noncomputable` 仅因 Mathlib 的 `linearCombination` 本身不可计算，
非构造实例。
-/

namespace Rb

variable {V : Type*} [DecidableEq V] {e : V → V → ZMod 2}

/-- 标准基向量 `x_v`。 -/
noncomputable abbrev rb_x (v : V) : V →₀ ZMod 2 := Finsupp.single v 1

/-- 双线性映射 `b`，由 `b(x_a, x_b) = e a b • (x_a + x_b)` 延拓。 -/
noncomputable def rb_b : (V →₀ ZMod 2) →ₗ[ZMod 2] (V →₀ ZMod 2) →ₗ[ZMod 2]
    (V →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun a =>
    Finsupp.linearCombination (ZMod 2) fun b =>
      e a b • (rb_x a + rb_x b)

theorem rb_b_xx (a b : V) : rb_b (e := e) (rb_x a) (rb_x b)
    = e a b • (rb_x a + rb_x b) := by
  simp [rb_b, Finsupp.linearCombination_single]

/-- 邻接泛函 `φ_w(k) = Σ_a e a k · w_a`，对 `w` 线性。 -/
noncomputable def rb_φ : (V →₀ ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun a k => e a k

theorem rb_φ_x (a k : V) : rb_φ (e := e) (rb_x a) k = e a k := by
  simp [rb_φ, Finsupp.linearCombination_single]

theorem rb_add_self (w : V →₀ ZMod 2) : w + w = 0 := by
  have h : w + w = (1 + 1 : ZMod 2) • w := by rw [add_smul, one_smul]
  rw [h, show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul]

theorem rb_t_add_self (t : ZMod 2) : t + t = 0 := by
  have h : ∀ t : ZMod 2, t + t = 0 := by decide
  exact h t

theorem rb_t_mul_self (t : ZMod 2) : t * t = t := by
  have h : ∀ t : ZMod 2, t * t = t := by decide
  exact h t

/-- 坐标公式：`(b w z) k = w_k φ_z(k) + z_k φ_w(k)`。 -/
theorem rb_b_apply (he : ∀ a b, e a b = e b a) (hd : ∀ a, e a a = 0)
    (w z : V →₀ ZMod 2) (k : V) :
    rb_b (e := e) w z k = w k * rb_φ (e := e) z k + z k * rb_φ (e := e) w k := by
  have key : ∀ (a : V) (t : ZMod 2) (z : V →₀ ZMod 2),
      rb_b (e := e) (Finsupp.single a t) z k
        = Finsupp.single a t k * rb_φ (e := e) z k + z k * rb_φ (e := e) (Finsupp.single a t) k := by
    intro a t z
    induction z using Finsupp.induction with
    | zero => simp
    | single_add b u z hb hu ihz =>
      simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, Pi.add_apply]
      rw [ihz]
      have hs : Finsupp.single a t = t • rb_x a := by
        simp [Finsupp.smul_single]
      have ht' : Finsupp.single b u = u • rb_x b := by
        simp [Finsupp.smul_single]
      have h1 : rb_b (e := e) (Finsupp.single a t) (Finsupp.single b u) k
          = Finsupp.single a t k * rb_φ (e := e) (Finsupp.single b u) k
            + Finsupp.single b u k * rb_φ (e := e) (Finsupp.single a t) k := by
        rw [hs, ht']
        simp only [map_smul, LinearMap.smul_apply, rb_b_xx, Finsupp.smul_apply,
          Finsupp.add_apply, Pi.smul_apply, smul_eq_mul, rb_φ_x]
        by_cases hka : k = a
        · subst hka
          by_cases hkb : k = b
          · subst hkb; simp [hd, rb_φ_x]
          · simp [Finsupp.single_apply, hkb, Ne.symm hkb, he b k]; ring
        · by_cases hkb : k = b
          · subst hkb
            simp [Finsupp.single_apply, hka, Ne.symm hka, he a k]
          · simp [Finsupp.single_apply, hka, hkb, Ne.symm hka, Ne.symm hkb]
      rw [h1]; ring
  induction w using Finsupp.induction generalizing z with
  | zero => simp
  | single_add a t w ha ht ih =>
    simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, Pi.add_apply]
    rw [key a t z, ih z]
    ring

/-- `b` 交替。 -/
theorem rb_b_self (he : ∀ a b, e a b = e b a) (hd : ∀ a, e a a = 0)
    (w : V →₀ ZMod 2) : rb_b (e := e) w w = 0 := by
  ext k
  rw [rb_b_apply he hd, Finsupp.zero_apply, ← two_mul,
    show (2 : ZMod 2) = 0 from by decide, zero_mul]

/-- 相容：任意两成员的 `b` 值落在二者张成内（原文 (1)）。 -/
def rb_compat (Y : Set (V →₀ ZMod 2)) : Prop :=
  ∀ y ∈ Y, ∀ z ∈ Y, rb_b (e := e) y z ∈ Submodule.span (ZMod 2) {y, z}

/-- Rado 扩张性质：有限集上任意邻接模式由集外顶点实现。 -/
def rb_ext (e : V → V → ZMod 2) : Prop :=
  ∀ (F : Finset V) (p : V → ZMod 2), ∃ j ∉ F, ∀ v ∈ F, e j v = p v

/-- star 族：中心 `c` 处 `x_c`，其余 `v` 处 `x_c + x_v`。 -/
noncomputable def rb_star (c : V) : V → (V →₀ ZMod 2) :=
  fun v => if v = c then rb_x c else rb_x c + rb_x v

theorem rb_star_self (c : V) : rb_star c c = rb_x c := by simp [rb_star]

theorem rb_star_of_ne {c v : V} (h : v ≠ c) :
    rb_star c v = rb_x c + rb_x v := by simp [rb_star, h]


theorem rb_φ_apply (w : V →₀ ZMod 2) (k : V) :
    rb_φ (e := e) w k = ∑ a ∈ w.support, w a * e a k := by
  rw [rb_φ, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun a _ => by simp [smul_eq_mul]

theorem rb_ne_zero_eq_one {t : ZMod 2} (h : t ≠ 0) : t = 1 := by
  have : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  exact this t h

theorem rb_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  have : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  exact this t

section Classification

variable {Y : Set (V →₀ ZMod 2)} (he : ∀ a b, e a b = e b a)
  (hd : ∀ a, e a a = 0) (hext : rb_ext e)
  (hYind : LinearIndependent (ZMod 2) ((↑) : Y → V →₀ ZMod 2))
  (hYspan : Submodule.span (ZMod 2) Y = ⊤) (hYc : rb_compat (e := e) Y)

/-- 支撑森林的边：`x_a + x_b ∈ Y`。 -/
def rb_adj (Y : Set (V →₀ ZMod 2)) (a b : V) : Prop :=
  a ≠ b ∧ rb_x a + rb_x b ∈ Y

/-- 根：`x_r ∈ Y`。 -/
def rb_root (Y : Set (V →₀ ZMod 2)) (r : V) : Prop := rb_x r ∈ Y

/-- 支撑森林中的连通（可达）。 -/
def rb_reach (Y : Set (V →₀ ZMod 2)) : V → V → Prop :=
  Relation.ReflTransGen (rb_adj Y)

/-- 原文 §3 的 `χ_e(v) = e_G(a,v) + e_G(b,v)`。 -/
def rb_χ (a b v : V) : ZMod 2 := e a v + e b v

theorem rb_adj_symm {a b : V} (h : rb_adj Y a b) : rb_adj Y b a :=
  ⟨Ne.symm h.1, add_comm (rb_x a) (rb_x b) ▸ h.2⟩

theorem rb_reach_symm {a b : V} (h : rb_reach Y a b) : rb_reach Y b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (rb_adj_symm hbc) ih

theorem rb_reach_trans {a b c : V} (h₁ : rb_reach Y a b)
    (h₂ : rb_reach Y b c) : rb_reach Y a c :=
  Relation.ReflTransGen.trans h₁ h₂

include hYspan in
theorem rb_combo (w : V →₀ ZMod 2) :
    ∃ l : Y →₀ ZMod 2,
      Finsupp.linearCombination (ZMod 2) ((↑) : Y → V →₀ ZMod 2) l = w := by
  have hw : w ∈ Submodule.span (ZMod 2) Y := hYspan.symm ▸ Submodule.mem_top
  exact (Finsupp.mem_span_iff_linearCombination (ZMod 2) Y w).mp hw

include hYind in
theorem rb_combo_eq_zero {l : Y →₀ ZMod 2}
    (h : Finsupp.linearCombination (ZMod 2) ((↑) : Y → V →₀ ZMod 2) l
      = 0) : l = 0 :=
  linearIndependent_iff.mp hYind l h

include he hd hYspan hYc in
/-- §2 恒等式 (3)：`b(u,b(u,w)) + b(u,w) ∈ ⟨u⟩`。 -/
theorem rb_idem {u : V →₀ ZMod 2} (hu : u ∈ Y) (w : V →₀ ZMod 2) :
    rb_b (e := e) u (rb_b (e := e) u w) + rb_b (e := e) u w
      ∈ Submodule.span (ZMod 2) {u} := by
  have hw : w ∈ Submodule.span (ZMod 2) Y := hYspan.symm ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp (hYc u hu y hy)
    have h1 : rb_b (e := e) u (rb_b (e := e) u y) = β • rb_b (e := e) u y := by
      rw [← h]
      simp only [map_add, map_smul, rb_b_self he hd, smul_zero, zero_add,
        smul_smul, smul_add, rb_t_mul_self]
      rw [← h]
      simp only [smul_add, smul_smul, rb_t_mul_self, mul_comm β α]
    have h2 : rb_b (e := e) u (rb_b (e := e) u y) + rb_b (e := e) u y
        = (α * β + α) • u := by
      rw [h1, ← h]
      have hyy : β • y + β • y = 0 := by
        rw [← add_smul, rb_t_add_self, zero_smul]
      calc β • (α • u + β • y) + (α • u + β • y)
          = ((α * β) • u + α • u) + (β • y + β • y) := by
            simp only [smul_add, smul_smul, rb_t_mul_self, mul_comm β α]
            abel
        _ = (α * β + α) • u := by rw [hyy, add_zero, add_smul]
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | zero => simp
  | add x y _ _ ihx ihy =>
    simp only [map_add, LinearMap.add_apply]
    rw [add_add_add_comm]
    exact Submodule.add_mem _ ihx ihy
  | smul a x _ ih =>
    simp only [map_smul, LinearMap.smul_apply, ← smul_add]
    exact Submodule.smul_mem _ _ ih

theorem rb_mem_span_singleton {u w : V →₀ ZMod 2}
    (h : w ∈ Submodule.span (ZMod 2) {u}) : w = 0 ∨ w = u := by
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h
  rcases rb_eq_zero_or_one a with rfl | rfl
  · exact Or.inl (by simpa using ha.symm)
  · exact Or.inr (by simpa using ha.symm)

include he hd hext hYspan hYc in
/-- §2：每个相容基向量支撑至多两点。 -/
theorem rb_support_card_le {u : V →₀ ZMod 2} (hu : u ∈ Y) :
    u.support.card ≤ 2 := by
  by_contra hcard
  push_neg at hcard
  set U := u.support with hU
  have hu1 : ∀ i ∈ U, u i = 1 := fun i hi =>
    rb_ne_zero_eq_one (Finsupp.mem_support_iff.mp hi)
  -- 原文 (4)：对每个 S ⊆ U，
  -- b(u,s) + (p+1)s ∈ ⟨u⟩，其中 s = Σ_{i∈S} x_i，p = |S| mod 2
  have eq4 : ∀ S : Finset V, S ⊆ U →
      rb_b (e := e) u (∑ i ∈ S, rb_x i)
        + ((S.card : ZMod 2) + 1) • (∑ i ∈ S, rb_x i)
        ∈ Submodule.span (ZMod 2) {u} := by
    intro S hS
    obtain ⟨j, hjU, hj⟩ := hext U (fun v => if v ∈ S then 1 else 0)
    have hjS : j ∉ S := fun h => hjU (hS h)
    have hφ : rb_φ (e := e) u j = (S.card : ZMod 2) := by
      rw [rb_φ_apply]
      have hzero : ∀ a ∈ U, a ∉ S → u a * e a j = 0 := by
        intro a haU haS
        have h1 : e a j = 0 := by
          rw [he a j, hj a haU]
          simp [haS]
        rw [h1, mul_zero]
      have hsum : ∑ a ∈ U, u a * e a j = ∑ a ∈ S, u a * e a j :=
        (Finset.sum_subset hS hzero).symm
      rw [hsum]
      have : ∑ a ∈ S, u a * e a j = ∑ a ∈ S, (1 : ZMod 2) := by
        refine Finset.sum_congr rfl fun a haS => ?_
        have h1 : e a j = 1 := by
          rw [he a j, hj a (hS haS)]
          simp [haS]
        rw [hu1 a (hS haS), h1, mul_one]
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hs_apply : ∀ k, (∑ i ∈ S, rb_x i) k = if k ∈ S then 1 else 0 := by
      intro k
      simp [Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ]
    have hb : rb_b (e := e) u (rb_x j)
        = (∑ i ∈ S, rb_x i) + (S.card : ZMod 2) • rb_x j := by
      ext k
      by_cases hkj : k = j
      · subst hkj
        rw [rb_b_apply he hd, rb_φ_x, hφ, Finsupp.add_apply, hs_apply,
          Finsupp.smul_apply, smul_eq_mul]
        have huk : u k = 0 := Finsupp.notMem_support_iff.mp hjU
        simp [huk, hjS]
      · rw [rb_b_apply he hd, rb_φ_x, Finsupp.add_apply, hs_apply,
          Finsupp.smul_apply, smul_eq_mul]
        have hxj : rb_x j k = 0 := Finsupp.single_eq_of_ne hkj
        rw [hxj, mul_zero, add_zero, zero_mul, add_zero]
        by_cases hkU : k ∈ U
        · rw [hu1 k hkU, hj k hkU, one_mul]
        · have huk : u k = 0 := Finsupp.notMem_support_iff.mp hkU
          have hkS : k ∉ S := fun h => hkU (hS h)
          simp [huk, hkS]
    have hid := rb_idem he hd hYspan hYc hu (rb_x j)
    rw [hb] at hid
    have heq : rb_b (e := e) u ((∑ i ∈ S, rb_x i) + (S.card : ZMod 2) • rb_x j)
        + ((∑ i ∈ S, rb_x i) + (S.card : ZMod 2) • rb_x j)
        = rb_b (e := e) u (∑ i ∈ S, rb_x i)
          + ((S.card : ZMod 2) + 1) • (∑ i ∈ S, rb_x i) := by
      have hxx : (S.card : ZMod 2) • rb_x j + (S.card : ZMod 2) • rb_x j = 0 :=
        rb_add_self _
      calc rb_b (e := e) u ((∑ i ∈ S, rb_x i) + (S.card : ZMod 2) • rb_x j)
            + ((∑ i ∈ S, rb_x i) + (S.card : ZMod 2) • rb_x j)
          = (rb_b (e := e) u (∑ i ∈ S, rb_x i)
              + ((S.card : ZMod 2) • (∑ i ∈ S, rb_x i) + (∑ i ∈ S, rb_x i)))
            + ((S.card : ZMod 2) • rb_x j + (S.card : ZMod 2) • rb_x j) := by
            simp only [map_add, map_smul, LinearMap.add_apply,
              LinearMap.smul_apply, hb, smul_add, smul_smul, rb_t_mul_self]
            abel
        _ = rb_b (e := e) u (∑ i ∈ S, rb_x i)
            + ((S.card : ZMod 2) + 1) • (∑ i ∈ S, rb_x i) := by
            rw [hxx, add_zero, add_smul, one_smul]
    rwa [heq] at hid
  -- S = {i}：b(u,x_i) ∈ {0,u}，从而 i 在 G[U] 中孤立或全邻
  have hbi : ∀ i ∈ U, rb_b (e := e) u (rb_x i) = 0
      ∨ rb_b (e := e) u (rb_x i) = u := by
    intro i hi
    have h := eq4 {i} (Finset.singleton_subset_iff.mpr hi)
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one,
      show (1 + 1 : ZMod 2) = 0 from by decide, zero_smul, add_zero] at h
    exact rb_mem_span_singleton h
  have hcoord : ∀ i ∈ U, ∀ k ∈ U, k ≠ i →
      rb_b (e := e) u (rb_x i) k = e i k := by
    intro i hi k hk hki
    rw [rb_b_apply he hd, rb_φ_x, hu1 k hk, one_mul,
      Finsupp.single_eq_of_ne hki, zero_mul, add_zero]
  have hPQ : ∀ i ∈ U,
      (∀ k ∈ U, k ≠ i → e i k = 1) ∨ (∀ k ∈ U, k ≠ i → e i k = 0) := by
    intro i hi
    rcases hbi i hi with h | h
    · exact Or.inr fun k hk hki => by
        have := hcoord i hi k hk hki
        rw [h] at this
        simpa using this.symm
    · exact Or.inl fun k hk hki => by
        have := hcoord i hi k hk hki
        rw [h, hu1 k hk] at this
        exact this.symm
  -- G[U] 无边或完全
  have hcases : (∀ i ∈ U, ∀ k ∈ U, k ≠ i → e i k = 0)
      ∨ (∀ i ∈ U, ∀ k ∈ U, k ≠ i → e i k = 1) := by
    by_cases hedge : ∃ i ∈ U, ∃ k ∈ U, k ≠ i ∧ e i k = 1
    · obtain ⟨i₀, hi₀, k₀, hk₀, hne, h1⟩ := hedge
      refine Or.inr fun i hi => ?_
      rcases hPQ i hi with hP | hQ
      · exact hP
      · exfalso
        by_cases hii : i = i₀
        · subst hii
          rw [hQ k₀ hk₀ hne] at h1
          exact zero_ne_one h1
        · have h2 : e i i₀ = 1 := by
            rw [he i i₀]
            rcases hPQ i₀ hi₀ with hP | hQ₀
            · exact hP i hi hii
            · rw [hQ₀ k₀ hk₀ hne] at h1
              exact absurd h1 zero_ne_one
          rw [hQ i₀ hi₀ (fun h => hii h.symm)] at h2
          exact zero_ne_one h2
    · refine Or.inl fun i hi k hk hki => ?_
      rcases rb_eq_zero_or_one (e i k) with h | h
      · exact h
      · exact absurd ⟨i, hi, k, hk, hki, h⟩ hedge
  -- 取 |S| = 2，原文 (4) 给出 s ∈ {0,u}，矛盾
  obtain ⟨S, hS, hScard⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ U.card)
  have h := eq4 S hS
  rw [hScard] at h
  have hcast : (((2 : ℕ) : ZMod 2) + 1) = 1 := by decide
  rw [hcast, one_smul] at h
  have hbs : rb_b (e := e) u (∑ i ∈ S, rb_x i) = 0 := by
    rw [map_sum]
    rcases hcases with hedgeless | hcomplete
    · refine Finset.sum_eq_zero fun i hiS => ?_
      rcases hbi i (hS hiS) with h0 | hu'
      · exact h0
      · exfalso
        obtain ⟨k, hkU, hki⟩ : ∃ k ∈ U, k ≠ i := by
          by_contra hc
          push_neg at hc
          have : U ⊆ {i} := fun x hx => Finset.mem_singleton.mpr (hc x hx)
          have := Finset.card_le_card this
          simp at this
          omega
        have h1 := hcoord i (hS hiS) k hkU hki
        rw [hu', hu1 k hkU, hedgeless i (hS hiS) k hkU hki] at h1
        exact zero_ne_one h1.symm
    · have hbi' : ∀ i ∈ S, rb_b (e := e) u (rb_x i) = u := by
        intro i hiS
        rcases hbi i (hS hiS) with h0 | hu'
        · exfalso
          obtain ⟨k, hkU, hki⟩ : ∃ k ∈ U, k ≠ i := by
            by_contra hc
            push_neg at hc
            have : U ⊆ {i} := fun x hx => Finset.mem_singleton.mpr (hc x hx)
            have := Finset.card_le_card this
            simp at this
            omega
          have h1 := hcoord i (hS hiS) k hkU hki
          rw [h0, hcomplete i (hS hiS) k hkU hki] at h1
          simp at h1
        · exact hu'
      rw [Finset.sum_congr rfl hbi', Finset.sum_const, hScard, two_nsmul,
        rb_add_self]
  rw [hbs, zero_add] at h
  rcases rb_mem_span_singleton h with h0 | hu'
  · obtain ⟨i, hiS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hcoordS : (∑ i ∈ S, rb_x i) i = 1 := by
      simp [Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, hiS]
    rw [h0] at hcoordS
    simp at hcoordS
  · obtain ⟨k, hkU, hkS⟩ : ∃ k ∈ U, k ∉ S := by
      by_contra hc
      push_neg at hc
      have := Finset.card_le_card hc
      omega
    have hcoordS : (∑ i ∈ S, rb_x i) k = 0 := by
      simp [Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
        Finset.mem_univ, hkS]
    rw [hu', hu1 k hkU] at hcoordS
    exact zero_ne_one hcoordS.symm

include he hd hext hYind hYspan hYc in
/-- §2 结论：`Y` 的元素是单点或两点支撑。 -/
theorem rb_mem_classify {y : V →₀ ZMod 2} (hy : y ∈ Y) :
    (∃ v, y = rb_x v) ∨ (∃ a b, a ≠ b ∧ y = rb_x a + rb_x b) := by
  have hy0 : y ≠ 0 := by
    have h := hYind.ne_zero ⟨y, hy⟩
    simpa using h
  have hcard := rb_support_card_le he hd hext hYspan hYc hy
  have hpos : 0 < y.support.card := by
    rw [Finset.card_pos, Finsupp.support_nonempty_iff]
    exact hy0
  interval_cases hc : y.support.card
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
    refine Or.inl ⟨v, ?_⟩
    ext k
    by_cases hkv : k = v
    · subst hkv
      have : y k ≠ 0 := Finsupp.mem_support_iff.mp (hv.symm ▸ Finset.mem_singleton_self k)
      simp [rb_ne_zero_eq_one this]
    · have : k ∉ y.support := by rw [hv]; simp [hkv]
      simp [Finsupp.notMem_support_iff.mp this, Finsupp.single_eq_of_ne hkv]
  · obtain ⟨a, b, hab, hv⟩ := Finset.card_eq_two.mp hc
    refine Or.inr ⟨a, b, hab, ?_⟩
    ext k
    by_cases hka : k = a
    · subst hka
      have h1 : y k = 1 := rb_ne_zero_eq_one (Finsupp.mem_support_iff.mp
        (hv.symm ▸ Finset.mem_insert_self k {b}))
      simp [h1, Finsupp.single_eq_of_ne hab]
    · by_cases hkb : k = b
      · subst hkb
        have h1 : y k = 1 := rb_ne_zero_eq_one (Finsupp.mem_support_iff.mp
          (hv.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)))
        simp [h1, Finsupp.single_eq_of_ne (Ne.symm hab)]
      · have : k ∉ y.support := by rw [hv]; simp [hka, hkb]
        simp [Finsupp.notMem_support_iff.mp this, Finsupp.single_eq_of_ne hka,
          Finsupp.single_eq_of_ne hkb]


/-- 边向量坐标：`p ∈ {a,b}` 时为 1，否则 0。 -/
theorem rb_edge_apply {a b p : V} (hab : a ≠ b) :
    (rb_x a + rb_x b) p = if p = a ∨ p = b then 1 else 0 := by
  by_cases hp : p = a ∨ p = b
  · rw [if_pos hp]
    rcases hp with rfl | rfl
    · simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hab]
    · simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hab)]
  · rw [if_neg hp]
    push_neg at hp
    simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hp.1,
      Finsupp.single_eq_of_ne hp.2]

theorem rb_edge_ne_root {a c s : V} (hac : a ≠ c) :
    rb_x a + rb_x c ≠ rb_x s := by
  intro h
  have h1 := congrFun (congrArg DFunLike.coe h) a
  have h2 := congrFun (congrArg DFunLike.coe h) c
  rw [rb_edge_apply hac] at h1 h2
  simp only [or_true, true_or, if_true] at h1 h2
  by_cases hsa : s = a
  · subst hsa
    rw [Finsupp.single_eq_of_ne (Ne.symm hac)] at h2
    exact zero_ne_one h2.symm
  · rw [Finsupp.single_eq_of_ne (Ne.symm hsa)] at h1
    exact zero_ne_one h1.symm

include he hd hYc in
/-- §3 第一约束：根在边外时 `χ_e(r) = 0`。 -/
theorem rb_χ_root {a b r : V} (hab : rb_adj Y a b) (hr : rb_root Y r)
    (hra : r ≠ a) (hrb : r ≠ b) : rb_χ (e := e) a b r = 0 := by
  obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp (hYc _ hab.2 _ hr)
  have hcoord : ∀ p : V, p = a ∨ p = b → α = e p r := by
    intro p hp
    have hc := congrFun (congrArg DFunLike.coe h) p
    rw [rb_b_apply he hd, rb_φ_x] at hc
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      rb_edge_apply hab.1, if_pos hp, mul_one] at hc
    have hxp : rb_x r p = 0 := by
      apply Finsupp.single_eq_of_ne
      rcases hp with rfl | rfl
      · exact Ne.symm hra
      · exact Ne.symm hrb
    rw [hxp, mul_zero, add_zero, zero_mul, add_zero, he r p, one_mul] at hc
    exact hc
  have hαa := hcoord a (Or.inl rfl)
  have hαb := hcoord b (Or.inr rfl)
  unfold rb_χ
  rw [← hαa, ← hαb, rb_t_add_self]

include he hd hYc in
/-- §3 第二约束：不交边上 `χ_e` 两端相等。 -/
theorem rb_χ_edge {a b v w : V} (hab : rb_adj Y a b) (hvw : rb_adj Y v w)
    (hva : v ≠ a) (hvb : v ≠ b) (hwa : w ≠ a) (hwb : w ≠ b) :
    rb_χ (e := e) a b v = rb_χ (e := e) a b w := by
  obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.mp (hYc _ hab.2 _ hvw.2)
  have hcoord : ∀ p : V, p = v ∨ p = w → β = rb_χ (e := e) a b p := by
    intro p hp
    have hc := congrFun (congrArg DFunLike.coe h) p
    rw [rb_b_apply he hd] at hc
    have h1 : (rb_x a + rb_x b) p = 0 := by
      rw [rb_edge_apply hab.1, if_neg]
      push_neg
      rcases hp with rfl | rfl
      · exact ⟨hva, hvb⟩
      · exact ⟨hwa, hwb⟩
    have h2 : (rb_x v + rb_x w) p = 1 := by
      rw [rb_edge_apply hvw.1, if_pos hp]
    have hφ : rb_φ (e := e) (rb_x a + rb_x b) p = rb_χ (e := e) a b p := by
      simp [map_add, Pi.add_apply, rb_φ_x, rb_χ]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hc
    rw [show (rb_x a) p + (rb_x b) p = 0 from by
          rw [← Finsupp.add_apply]; exact h1,
      show (rb_x v) p + (rb_x w) p = 1 from by
          rw [← Finsupp.add_apply]; exact h2, hφ] at hc
    simp only [mul_zero, zero_mul, mul_one, one_mul, zero_add, add_zero] at hc
    exact hc
  rw [← hcoord v (Or.inl rfl), ← hcoord w (Or.inr rfl)]

include he hd hext hYind hYspan hYc in
/-- §3：每个分量至少有一个根（分量坐标宇称泛函）。 -/
theorem rb_exists_root (v : V) :
    ∃ r, rb_root Y r ∧ rb_reach Y r v := by
  classical
  by_contra hcon
  push_neg at hcon
  set φ : (V →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2)
      (fun k => if rb_reach Y k v then 1 else 0) with hφdef
  have hφx : ∀ s, φ (rb_x s) = if rb_reach Y s v then 1 else 0 := by
    intro s
    simp [hφdef, Finsupp.linearCombination_single]
  have hφY : ∀ y ∈ Y, φ y = 0 := by
    intro y hy
    rcases rb_mem_classify he hd hext hYind hYspan hYc hy with
      ⟨s, rfl⟩ | ⟨a, b, hab, rfl⟩
    · rw [hφx, if_neg (hcon s hy)]
    · rw [map_add, hφx, hφx]
      have hiff : rb_reach Y a v ↔ rb_reach Y b v := by
        constructor
        · intro h
          exact rb_reach_trans (rb_reach_symm
            (Relation.ReflTransGen.single ⟨hab, hy⟩)) h
        · intro h
          exact rb_reach_trans
            (Relation.ReflTransGen.single ⟨hab, hy⟩) h
      by_cases ha : rb_reach Y a v
      · rw [if_pos ha, if_pos (hiff.mp ha), rb_t_add_self]
      · rw [if_neg ha, if_neg (fun hb => ha (hiff.mpr hb)), add_zero]
  obtain ⟨l, hl⟩ := rb_combo hYspan (rb_x v)
  have h1 : φ (rb_x v) = 1 := by
    rw [hφx]
    show (if Relation.ReflTransGen (rb_adj Y) v v then (1 : ZMod 2) else 0) = 1
    rw [if_pos Relation.ReflTransGen.refl]
  have hkey : ∀ l : Y →₀ ZMod 2,
      φ (Finsupp.linearCombination (ZMod 2) ((↑) : Y → V →₀ ZMod 2) l) = 0 := by
    intro l
    induction l using Finsupp.induction with
    | zero => simp
    | single_add y t l _ _ ih =>
      rw [map_add, map_add, Finsupp.linearCombination_single, map_smul,
        hφY y.val y.property, smul_zero, zero_add, ih]
  have h0 : φ (rb_x v) = 0 := hl ▸ hkey l
  rw [h1] at h0
  exact zero_ne_one h0.symm

/-- 沿可达路的边向量组合：`x_a + x_b` 是边向量的组合，
根向量系数为零。 -/
theorem rb_reach_combo {a b : V} (h : rb_reach Y a b) :
    ∃ l : Y →₀ ZMod 2,
      Finsupp.linearCombination (ZMod 2) ((↑) : Y → V →₀ ZMod 2) l
        = rb_x a + rb_x b
      ∧ ∀ s (hs : rb_root Y s), l ⟨rb_x s, hs⟩ = 0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, by simp [rb_add_self], fun s _ => rfl⟩
  | head hadj _ ih =>
    obtain ⟨l, hl, hlroot⟩ := ih
    refine ⟨l + Finsupp.single ⟨rb_x _ + rb_x _, hadj.2⟩ 1, ?_, ?_⟩
    · rw [map_add, Finsupp.linearCombination_single, hl]
      simp only [one_smul]
      have hrear : ∀ p q r : V →₀ ZMod 2, (p + q) + (r + p) = (r + q) + (p + p) :=
        fun p q r => by abel
      rw [hrear, rb_add_self, add_zero]
    · intro s hs
      rw [Finsupp.add_apply, hlroot s hs, Finsupp.single_apply,
        if_neg, add_zero]
      intro hEq
      have hvec : rb_x _ + rb_x _ = rb_x s :=
        congrArg Subtype.val hEq
      exact rb_edge_ne_root hadj.1 hvec

include hYind in
/-- §3：每分量至多一个根。 -/
theorem rb_root_unique {r r' : V} (hr : rb_root Y r) (hr' : rb_root Y r')
    (h : rb_reach Y r r') : r = r' := by
  by_contra hne
  obtain ⟨l, hl, hlroot⟩ := rb_reach_combo h
  set l' := l + Finsupp.single ⟨rb_x r, hr⟩ 1
    + Finsupp.single ⟨rb_x r', hr'⟩ 1 with hl'def
  have htotal : Finsupp.linearCombination (ZMod 2) ((↑) : Y → V →₀ ZMod 2) l'
      = 0 := by
    rw [hl'def, map_add, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, hl]
    simp only [one_smul]
    calc rb_x r + rb_x r' + rb_x r + rb_x r'
        = (rb_x r + rb_x r) + (rb_x r' + rb_x r') := by abel
      _ = 0 := by rw [rb_add_self, rb_add_self, add_zero]
  have hl'0 := rb_combo_eq_zero hYind htotal
  have hcoeff : l' ⟨rb_x r, hr⟩ = 1 := by
    rw [hl'def, Finsupp.add_apply, Finsupp.add_apply, hlroot r hr,
      Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg]
    · simp
    · intro hEq
      have hvec : rb_x r' = rb_x r := congrArg Subtype.val hEq
      have hc := congrFun (congrArg DFunLike.coe hvec) r
      rw [Finsupp.single_eq_of_ne hne] at hc
      simp at hc
  rw [hl'0] at hcoeff
  simp at hcoeff

include hYind in
/-- 支撑森林无三角形（三边向量和为零，与无关矛盾）。 -/
theorem rb_no_triangle {a b c : V} (hab : rb_adj Y a b)
    (hbc : rb_adj Y b c) (hac : rb_adj Y a c) : False := by
  set l : Y →₀ ZMod 2 := Finsupp.single ⟨rb_x a + rb_x b, hab.2⟩ 1
    + Finsupp.single ⟨rb_x b + rb_x c, hbc.2⟩ 1
    + Finsupp.single ⟨rb_x a + rb_x c, hac.2⟩ 1 with hldef
  have htotal : Finsupp.linearCombination (ZMod 2) ((↑) : Y → V →₀ ZMod 2) l
      = 0 := by
    rw [hldef, map_add, map_add, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    simp only [one_smul]
    calc rb_x a + rb_x b + (rb_x b + rb_x c) + (rb_x a + rb_x c)
        = (rb_x a + rb_x a) + (rb_x b + rb_x b) + (rb_x c + rb_x c) := by abel
      _ = 0 := by simp [rb_add_self]
  have hl0 := rb_combo_eq_zero hYind htotal
  have hcoeff : l ⟨rb_x a + rb_x b, hab.2⟩ = 1 := by
    rw [hldef, Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply,
      Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg, if_neg]
    · simp
    · intro hEq
      have hvec : rb_x a + rb_x c = rb_x a + rb_x b :=
        congrArg Subtype.val hEq
      have hc := congrFun (congrArg DFunLike.coe hvec) c
      rw [rb_edge_apply hac.1, rb_edge_apply hab.1] at hc
      simp [hac.1, hbc.1, Ne.symm hac.1, Ne.symm hbc.1] at hc
    · intro hEq
      have hvec : rb_x b + rb_x c = rb_x a + rb_x b :=
        congrArg Subtype.val hEq
      have hc := congrFun (congrArg DFunLike.coe hvec) a
      rw [rb_edge_apply hbc.1, rb_edge_apply hab.1] at hc
      simp [hab.1, hac.1, Ne.symm hab.1, Ne.symm hac.1] at hc
  rw [hl0] at hcoeff
  simp at hcoeff

include he hd hYc in
/-- §3 结论：`χ_e` 在不含 `e` 的分量上恒为零。 -/
theorem rb_χ_zero_of_reach {a b r v : V} (hab : rb_adj Y a b)
    (hr : rb_root Y r) (hra : r ≠ a) (hrb : r ≠ b)
    (hna : ¬ rb_reach Y a r) (hnb : ¬ rb_reach Y b r)
    (h : rb_reach Y v r) : rb_χ (e := e) a b v = 0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact rb_χ_root he hd hYc hab hr hra hrb
  | head hadj hreach ih =>
    have hva : _ ≠ a := fun hEq => hna (hEq ▸ Relation.ReflTransGen.head hadj hreach)
    have hvb : _ ≠ b := fun hEq => hnb (hEq ▸ Relation.ReflTransGen.head hadj hreach)
    have hza : _ ≠ a := fun hEq => hna (hEq ▸ hreach)
    have hzb : _ ≠ b := fun hEq => hnb (hEq ▸ hreach)
    rw [rb_χ_edge he hd hYc hab hadj hva hvb hza hzb, ih]

include he hd hYc in
/-- §4 用：分量外根 `r` 到分量内各点邻接恒定。 -/
theorem rb_adj_const_of_reach {r a₀ v : V} (hr : rb_root Y r)
    (hnr : ¬ rb_reach Y r a₀) (h : rb_reach Y v a₀) :
    e v r = e a₀ r := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hadj hreach ih =>
    have hrv : r ≠ _ := fun hEq =>
      hnr (hEq.symm ▸ Relation.ReflTransGen.head hadj hreach)
    have hrz : r ≠ _ := fun hEq => hnr (hEq.symm ▸ hreach)
    have hχ := rb_χ_root he hd hYc hadj hr hrv hrz
    unfold rb_χ at hχ
    rw [CharTwo.add_eq_zero.mp hχ, ih]

include he hd hYc in
/-- §5 用：沿到路径四点的路，`χ_f` 或 `χ_e` 保持端值。 -/
theorem rb_χ_or_of_reach {v₀ v₁ v₂ v₃ v : V}
    (he₁ : rb_adj Y v₀ v₁) (hf₁ : rb_adj Y v₂ v₃)
    (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    {η θ : ZMod 2}
    (hη2 : rb_χ (e := e) v₀ v₁ v₂ = η) (hη3 : rb_χ (e := e) v₀ v₁ v₃ = η)
    (hθ0 : rb_χ (e := e) v₂ v₃ v₀ = θ) (hθ1 : rb_χ (e := e) v₂ v₃ v₁ = θ)
    (h : rb_reach Y v v₀) :
    v = v₀ ∨ v = v₁ ∨ v = v₂ ∨ v = v₃
      ∨ rb_χ (e := e) v₂ v₃ v = θ ∨ rb_χ (e := e) v₀ v₁ v = η := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | head hadj _ ih =>
    rename_i w x z
    by_cases hv : w = v₀ ∨ w = v₁ ∨ w = v₂ ∨ w = v₃
    · rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · push_neg at hv
      obtain ⟨hv0, hv1, hv2, hv3⟩ := hv
      by_cases hz : x = v₀ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃
      · rcases hz with rfl | rfl | rfl | rfl
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
          rw [rb_χ_edge he hd hYc hf₁ hadj hv2 hv3 h02 h03, hθ0]
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
          rw [rb_χ_edge he hd hYc hf₁ hadj hv2 hv3 h12 h13, hθ1]
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
          rw [rb_χ_edge he hd hYc he₁ hadj hv0 hv1 (Ne.symm h02) (Ne.symm h12), hη2]
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
          rw [rb_χ_edge he hd hYc he₁ hadj hv0 hv1 (Ne.symm h03) (Ne.symm h13), hη3]
      · push_neg at hz
        obtain ⟨hz0, hz1, hz2, hz3⟩ := hz
        rcases ih with h | h | h | h | hχ | hχ
        · exact absurd h hz0
        · exact absurd h hz1
        · exact absurd h hz2
        · exact absurd h hz3
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
          rw [rb_χ_edge he hd hYc hf₁ hadj hv2 hv3 hz2 hz3, hχ]
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
          rw [rb_χ_edge he hd hYc he₁ hadj hv0 hv1 hz0 hz1, hχ]

include he hd hext hYind hYspan hYc in
/-- `χ_e(v) ≠ 0` 蕴含 `v` 在 `e` 的分量中（§3 结论的逆否）。 -/
theorem rb_reach_of_χ_ne_zero {a b v : V} (hab : rb_adj Y a b)
    (hχ : rb_χ (e := e) a b v ≠ 0) : rb_reach Y v a := by
  by_contra hna
  obtain ⟨r, hr, hrv⟩ := rb_exists_root he hd hext hYind hYspan hYc v
  have hnar : ¬ rb_reach Y a r := fun h =>
    hna (rb_reach_symm (rb_reach_trans h hrv))
  have hnbr : ¬ rb_reach Y b r := fun h =>
    hnar (rb_reach_trans (Relation.ReflTransGen.single hab) h)
  have hra : r ≠ a := fun h => hnar (h.symm ▸ .refl)
  have hrb : r ≠ b := fun h => hnbr (h.symm ▸ .refl)
  exact hχ (rb_χ_zero_of_reach he hd hYc hab hr hra hrb hnar hnbr
    (rb_reach_symm hrv))

include he hd hext hYind hYspan hYc in
/-- §4：支撑森林连通，或无边（标准基）。 -/
theorem rb_connected_or_std :
    (∀ v w, rb_reach Y v w) ∨ Y = Set.range rb_x := by
  by_cases hedge : ∃ a b, rb_adj Y a b
  · obtain ⟨a₀, b₀, hab₀⟩ := hedge
    refine Or.inl fun v w => ?_
    -- 所有边在同一分量
    have hedge_comp : ∀ c d, rb_adj Y c d → rb_reach Y a₀ c := by
      intro c d hcd
      by_contra hna
      have h1 : a₀ ≠ c := fun h => hna (h.symm ▸ .refl)
      have h2 : a₀ ≠ d := fun h => hna (rb_reach_symm
        (h.symm ▸ Relation.ReflTransGen.single hcd))
      have h3 : b₀ ≠ c := fun h => hna (h.symm ▸
        Relation.ReflTransGen.single hab₀)
      have h4 : b₀ ≠ d := fun h => hna (rb_reach_trans
        (Relation.ReflTransGen.single hab₀)
        (h.symm ▸ Relation.ReflTransGen.single (rb_adj_symm hcd)))
      obtain ⟨v, hvF, hv⟩ := hext {a₀, b₀, c, d}
        (fun x => if x = a₀ ∨ x = c then 1 else 0)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvF
      obtain ⟨hva, hvb, hvc, hvd⟩ := hvF
      have hev : ∀ x ∈ ({a₀, b₀, c, d} : Finset V),
          e v x = if x = a₀ ∨ x = c then 1 else 0 := hv
      have hχ1 : rb_χ (e := e) a₀ b₀ v = 1 := by
        unfold rb_χ
        rw [he a₀ v, he b₀ v, hev a₀ (by simp), hev b₀ (by simp)]
        simp [Ne.symm hab₀.1, h3]
      have hχ2 : rb_χ (e := e) c d v = 1 := by
        unfold rb_χ
        rw [he c v, he d v, hev c (by simp), hev d (by simp)]
        simp [Ne.symm h2, Ne.symm hcd.1]
      have hr1 := rb_reach_of_χ_ne_zero he hd hext hYind hYspan hYc hab₀
        (by rw [hχ1]; exact one_ne_zero)
      have hr2 := rb_reach_of_χ_ne_zero he hd hext hYind hYspan hYc hcd
        (by rw [hχ2]; exact one_ne_zero)
      exact hna (rb_reach_trans (rb_reach_symm hr1) hr2)
    -- 无分量外顶点
    have hall : ∀ v, rb_reach Y v a₀ := by
      intro v
      by_contra hna
      obtain ⟨r, hr, hrv⟩ := rb_exists_root he hd hext hYind hYspan hYc v
      have hnr : ¬ rb_reach Y r a₀ := fun h =>
        hna (rb_reach_trans (rb_reach_symm hrv) h)
      have hra : r ≠ a₀ := fun h => hnr (h.symm ▸ .refl)
      have hrb : r ≠ b₀ := fun h => hnr (h.symm ▸
        Relation.ReflTransGen.single (rb_adj_symm hab₀))
      obtain ⟨w, hwF, hw⟩ := hext {a₀, b₀, r}
        (fun x => if x = a₀ then 1 else if x = r then 1 + e a₀ r else 0)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwF
      obtain ⟨hwa, hwb, hwr⟩ := hwF
      have hχ : rb_χ (e := e) a₀ b₀ w = 1 := by
        unfold rb_χ
        rw [he a₀ w, he b₀ w, hw a₀ (by simp), hw b₀ (by simp)]
        simp [Ne.symm hab₀.1, Ne.symm hrb]
      have hrw := rb_reach_of_χ_ne_zero he hd hext hYind hYspan hYc hab₀
        (by rw [hχ]; exact one_ne_zero)
      have hconst := rb_adj_const_of_reach he hd hYc hr hnr hrw
      have hwr' : e w r = 1 + e a₀ r := by
        rw [hw r (by simp)]
        simp [hra]
      rw [hwr'] at hconst
      have h10 : (1 : ZMod 2) = 0 := by
        have h := congrArg (· + e a₀ r) hconst
        simp only [add_assoc, rb_t_add_self, add_zero] at h
        exact h
      exact one_ne_zero h10
    exact rb_reach_trans (hall v) (rb_reach_symm (hall w))
  · refine Or.inr ?_
    ext y
    constructor
    · intro hy
      rcases rb_mem_classify he hd hext hYind hYspan hYc hy with
        ⟨v, rfl⟩ | ⟨a, b, hab, rfl⟩
      · exact ⟨v, rfl⟩
      · exact absurd ⟨a, b, hab, hy⟩ hedge
    · rintro ⟨v, rfl⟩
      obtain ⟨r, hr, hrv⟩ := rb_exists_root he hd hext hYind hYspan hYc v
      rcases Relation.ReflTransGen.cases_head hrv with rfl | ⟨z, hadj, _⟩
      · exact hr
      · exact absurd ⟨r, z, hadj⟩ hedge

include he hd hext hYind hYspan hYc in
/-- §5：连通支撑森林无三边路。 -/
theorem rb_no_path3 (hconn : ∀ v w, rb_reach Y v w)
    {v₀ v₁ v₂ v₃ : V} (h01 : rb_adj Y v₀ v₁) (h12 : rb_adj Y v₁ v₂)
    (h23 : rb_adj Y v₂ v₃) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h13 : v₁ ≠ v₃) : False := by
  set η := rb_χ (e := e) v₀ v₁ v₂ with hηdef
  set θ := rb_χ (e := e) v₂ v₃ v₀ with hθdef
  have hη3 : rb_χ (e := e) v₀ v₁ v₃ = η := by
    rw [hηdef, rb_χ_edge he hd hYc h01 h23 (Ne.symm h02) (Ne.symm h12.1)
      (Ne.symm h03) (Ne.symm h13)]
  have hθ1 : rb_χ (e := e) v₂ v₃ v₁ = θ := by
    rw [hθdef, rb_χ_edge he hd hYc h23 h01 h02 h03 h12.1 h13]
  obtain ⟨v, hvF, hv⟩ := hext {v₀, v₁, v₂, v₃}
    (fun x => if x = v₀ then 1 + η else if x = v₂ then 1 + θ else 0)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvF
  obtain ⟨hv0, hv1, hv2, hv3⟩ := hvF
  have hχe : rb_χ (e := e) v₀ v₁ v ≠ η := by
    unfold rb_χ
    rw [he v₀ v, he v₁ v, hv v₀ (by simp), hv v₁ (by simp)]
    simp [Ne.symm h01.1, h12.1]
  have hχf : rb_χ (e := e) v₂ v₃ v ≠ θ := by
    unfold rb_χ
    rw [he v₂ v, he v₃ v, hv v₂ (by simp), hv v₃ (by simp)]
    simp [Ne.symm h02, Ne.symm h23.1, Ne.symm h03, Ne.symm h13]
  rcases rb_χ_or_of_reach he hd hYc h01 h23 h02 h03 h12.1 h13
      rfl hη3 rfl hθ1 (hconn v v₀) with
    h | h | h | h | h | h
  · exact hv0 h
  · exact hv1 h
  · exact hv2 h
  · exact hv3 h
  · exact hχf h
  · exact hχe h

include hYind in
/-- 可达的距离三分：相等、相邻、两步、或含三边路。 -/
theorem rb_reach_cases {x y : V} (h : rb_reach Y x y) :
    x = y ∨ rb_adj Y x y
      ∨ (∃ z, rb_adj Y x z ∧ rb_adj Y z y ∧ z ≠ x ∧ z ≠ y)
      ∨ (∃ v₀ v₁ v₂ v₃, rb_adj Y v₀ v₁ ∧ rb_adj Y v₁ v₂
          ∧ rb_adj Y v₂ v₃ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₃) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | head hadj _ ih =>
    rename_i w x z
    rcases ih with rfl | hadj2 | ⟨t, hzt, hty, htz, hty'⟩ |
      ⟨v₀, v₁, v₂, v₃, h01, h12, h23, h02, h03, h13⟩
    · exact Or.inr (Or.inl hadj)
    · by_cases hwy : w = y
      · exact Or.inl hwy
      · by_cases hxy : x = y
        · subst hxy
          exact Or.inr (Or.inl hadj)
        · exact Or.inr (Or.inr (Or.inl ⟨x, hadj, hadj2, Ne.symm hadj.1, hxy⟩))
    · by_cases hwy : w = y
      · subst hwy
        exact (rb_no_triangle hYind hadj hzt (rb_adj_symm hty)).elim
      · by_cases htw : t = w
        · subst htw
          exact Or.inr (Or.inl hty)
        · by_cases hxy : x = y
          · subst hxy
            exact Or.inr (Or.inl hadj)
          · exact Or.inr (Or.inr (Or.inr
              ⟨w, x, t, y, hadj, hzt, hty, Ne.symm htw, hwy, hxy⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨v₀, v₁, v₂, v₃, h01, h12, h23, h02, h03, h13⟩))

include he hd hext hYind hYspan hYc in
/-- §5：连通支撑森林有中心（直径 ≤ 2 的星）。 -/
theorem rb_exists_center (hconn : ∀ v w, rb_reach Y v w) :
    ∃ c, ∀ v, v = c ∨ rb_adj Y c v := by
  obtain ⟨a, -, -⟩ := hext ∅ (fun _ => 0)
  by_cases ha : ∀ v, v = a ∨ rb_adj Y a v
  · exact ⟨a, ha⟩
  · push_neg at ha
    obtain ⟨v, hva, hna⟩ := ha
    rcases rb_reach_cases hYind (hconn a v) with
      h | h | ⟨z, haz, hzv, hza, hzv'⟩ |
      ⟨v₀, v₁, v₂, v₃, h01, h12, h23, h02, h03, h13⟩
    · exact absurd h.symm hva
    · exact absurd h hna
    · refine ⟨z, fun w => ?_⟩
      by_contra hw
      push_neg at hw
      obtain ⟨hwz, hnw⟩ := hw
      rcases rb_reach_cases hYind (hconn z w) with
        h | h | ⟨t, hzt, htw, htz, htw'⟩ |
        ⟨v₀, v₁, v₂, v₃, h01, h12, h23, h02, h03, h13⟩
      · exact hwz h.symm
      · exact hnw h
      · by_cases hta : t = a
        · subst hta
          exact rb_no_path3 he hd hext hYind hYspan hYc hconn
            (rb_adj_symm htw) haz hzv
            hwz (by intro h; subst h; exact hnw hzv)
            (Ne.symm hva)
        · by_cases htv : t = v
          · subst htv
            exact rb_no_path3 he hd hext hYind hYspan hYc hconn
              (rb_adj_symm htw) (rb_adj_symm hzv) (rb_adj_symm haz)
              hwz (by intro h; subst h; exact hnw (rb_adj_symm haz)) hva
          · exact rb_no_path3 he hd hext hYind hYspan hYc hconn
              (rb_adj_symm htw) (rb_adj_symm hzt) (rb_adj_symm haz)
              hwz (by intro h; subst h; exact hnw (rb_adj_symm haz)) hta
      · exact rb_no_path3 he hd hext hYind hYspan hYc hconn
          h01 h12 h23 h02 h03 h13
    · exact (rb_no_path3 he hd hext hYind hYspan hYc hconn
        h01 h12 h23 h02 h03 h13).elim

include he hd hext hYind hYspan hYc in
/-- 必要性：相容基是标准基或 star 基（§2–§5）。 -/
theorem rb_necessity :
    Y = Set.range rb_x ∨ ∃ c, Y = Set.range (rb_star c) := by
  rcases rb_connected_or_std he hd hext hYind hYspan hYc with hconn | hstd
  · obtain ⟨c, hcenter⟩ :=
      rb_exists_center he hd hext hYind hYspan hYc hconn
    obtain ⟨r, hr, hrc⟩ := rb_exists_root he hd hext hYind hYspan hYc c
    have hrc_eq : r = c := by
      by_contra hne
      have hconst : ∀ v, v ≠ c → v ≠ r → e c r = e v r := by
        intro v hvc hvr
        have hadj : rb_adj Y c v := (hcenter v).resolve_left hvc
        have hχ := rb_χ_root he hd hYc hadj hr hne (Ne.symm hvr)
        unfold rb_χ at hχ
        exact CharTwo.add_eq_zero.mp hχ
      obtain ⟨v, hvF, hv⟩ := hext {c, r} (fun x => if x = r then 1 else 0)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvF
      have h1 : e c r = 1 := by
        rw [hconst v hvF.1 hvF.2, hv r (by simp)]
        simp
      obtain ⟨v', hv'F, hv'⟩ := hext {c, r} (fun _ => 0)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'F
      have h0 : e c r = 0 := by
        rw [hconst v' hv'F.1 hv'F.2, hv' r (by simp)]
      rw [h1] at h0
      exact one_ne_zero h0
    have hroot_c : rb_root Y c := hrc_eq ▸ hr
    refine Or.inr ⟨c, ?_⟩
    ext y
    constructor
    · intro hy
      rcases rb_mem_classify he hd hext hYind hYspan hYc hy with
        ⟨s, rfl⟩ | ⟨a, b, hab, rfl⟩
      · have hs : s = c := rb_root_unique hYind hy hroot_c (hconn s c)
        exact ⟨c, by rw [hs, rb_star_self]⟩
      · by_cases hac : a = c
        · subst hac
          exact ⟨b, rb_star_of_ne (Ne.symm hab)⟩
        · by_cases hbc : b = c
          · subst hbc
            exact ⟨a, by rw [rb_star_of_ne hac, add_comm]⟩
          · exact (rb_no_triangle hYind ⟨hab, hy⟩
              (rb_adj_symm ((hcenter b).resolve_left hbc))
              (rb_adj_symm ((hcenter a).resolve_left hac))).elim
    · rintro ⟨v, rfl⟩
      by_cases hvc : v = c
      · subst hvc
        rw [rb_star_self]
        exact hroot_c
      · rw [rb_star_of_ne hvc]
        exact ((hcenter v).resolve_left hvc).2
  · exact Or.inl hstd

end Classification

theorem rb_x_injective : Function.Injective (rb_x (V := V)) := by
  intro a b h
  by_contra hne
  have hc := congrFun (congrArg DFunLike.coe h) a
  rw [Finsupp.single_eq_of_ne hne] at hc
  simp at hc

theorem rb_star_apply_c (c v : V) : rb_star c v c = 1 := by
  by_cases h : v = c
  · subst h; simp [rb_star_self]
  · simp [rb_star_of_ne h, Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm h)]

theorem rb_star_apply_ne {c v w : V} (hv : v ≠ c) (hw : w ≠ c) :
    rb_star c v w = if w = v then 1 else 0 := by
  simp [rb_star_of_ne hv, Finsupp.add_apply, Finsupp.single_apply, hw,
    Ne.symm hw, eq_comm]

theorem rb_star_injective (c : V) : Function.Injective (rb_star c) := by
  intro a b h
  by_cases ha : a = c
  · subst ha
    by_contra hb
    have hc := congrFun (congrArg DFunLike.coe h) b
    rw [rb_star_self, Finsupp.single_eq_of_ne (Ne.symm hb),
      rb_star_apply_ne (Ne.symm hb) (Ne.symm hb)] at hc
    simp at hc
  · by_cases hb : b = c
    · subst hb
      have hc := congrFun (congrArg DFunLike.coe h) a
      rw [rb_star_self, Finsupp.single_eq_of_ne ha,
        rb_star_apply_ne ha ha] at hc
      simp at hc
    · have hc := congrFun (congrArg DFunLike.coe h) a
      rw [rb_star_apply_ne ha ha, rb_star_apply_ne hb ha] at hc
      simp only [if_pos rfl] at hc
      by_cases hab : a = b
      · exact hab
      · rw [if_neg hab] at hc
        exact absurd hc.symm zero_ne_one

/-- §6：star 族线性无关。 -/
theorem rb_star_indep (c : V) : LinearIndependent (ZMod 2) (rb_star c) := by
  rw [linearIndependent_iff]
  intro l hl
  rw [Finsupp.linearCombination_apply] at hl
  have hne : ∀ v : V, v ≠ c → l v = 0 := by
    intro v hv
    have hcoord := congrArg (fun f : V →₀ ZMod 2 => f v) hl
    simp only [Finsupp.sum_apply, Finsupp.zero_apply] at hcoord
    rw [Finsupp.sum] at hcoord
    have hterm : ∀ i ∈ l.support, i ≠ v → (l i • rb_star c i) v = 0 := by
      intro i _ hi
      by_cases hic : i = c
      · subst hic
        simp [rb_star_self, Finsupp.smul_apply, Ne.symm hv]
      · simp [Finsupp.smul_apply, rb_star_apply_ne hic hv, Ne.symm hi]
    rw [Finset.sum_eq_single v hterm (fun hvs => by
      simp [Finsupp.notMem_support_iff.mp hvs])] at hcoord
    simp [Finsupp.smul_apply, rb_star_apply_ne hv hv] at hcoord
    exact hcoord
  have hc : l c = 0 := by
    have hcoord := congrArg (fun f : V →₀ ZMod 2 => f c) hl
    simp only [Finsupp.sum_apply, Finsupp.zero_apply] at hcoord
    rw [Finsupp.sum] at hcoord
    have hterm : ∀ i ∈ l.support, i ≠ c → (l i • rb_star c i) c = 0 := by
      intro i _ hi
      simp [Finsupp.smul_apply, hne i hi]
    rw [Finset.sum_eq_single c hterm (fun hcs => by
      simp [Finsupp.notMem_support_iff.mp hcs])] at hcoord
    simp [Finsupp.smul_apply, rb_star_apply_c] at hcoord
    exact hcoord
  ext v
  simp only [Finsupp.zero_apply]
  by_cases hv : v = c
  · subst hv; exact hc
  · exact hne v hv

/-- §6：star 族张成全空间。 -/
theorem rb_star_span (c : V) :
    Submodule.span (ZMod 2) (Set.range (rb_star c)) = ⊤ := by
  have hsingle : ∀ v : V, rb_x v
      ∈ Submodule.span (ZMod 2) (Set.range (rb_star c)) := by
    intro v
    by_cases hv : v = c
    · subst hv
      rw [← rb_star_self v]
      exact Submodule.subset_span ⟨v, rfl⟩
    · have hsum : rb_x v = rb_star c v + rb_star c c := by
        rw [rb_star_of_ne hv, rb_star_self]
        rw [add_assoc, add_comm (rb_x v) (rb_x c), ← add_assoc, rb_add_self,
          zero_add]
      rw [hsum]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨v, rfl⟩)
        (Submodule.subset_span ⟨c, rfl⟩)
  apply eq_top_iff.mpr
  intro w _
  have hw : w = w.sum (fun v t => Finsupp.single v t) :=
    (Finsupp.sum_single w).symm
  rw [hw, Finsupp.sum]
  refine Submodule.sum_mem _ fun v _ => ?_
  have hs : Finsupp.single v (w v) = w v • rb_x v := by
    simp [Finsupp.smul_single]
  rw [hs]
  exact Submodule.smul_mem _ _ (hsingle v)

theorem rb_indep_range {f : V → V →₀ ZMod 2} (hf : Function.Injective f)
    (h : LinearIndependent (ZMod 2) f) :
    LinearIndependent (ZMod 2) ((↑) : Set.range f → V →₀ ZMod 2) := by
  have hcomp := h.comp (Equiv.ofInjective f hf).symm (Equiv.injective _)
  have heq : f ∘ (Equiv.ofInjective f hf).symm
      = ((↑) : Set.range f → V →₀ ZMod 2) := by
    funext ⟨y, x, hx⟩
    subst hx
    simp only [Function.comp_apply, Equiv.ofInjective_symm_apply]
  rwa [heq] at hcomp

/-- §6：标准基相容。 -/
theorem rb_std_compat :
    rb_compat (e := e) (Set.range rb_x) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [rb_b_xx]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.subset_span (Set.mem_insert _ _))
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- §6：star 基相容（偶宇称/显式系数）。 -/
theorem rb_star_compat (he : ∀ a b, e a b = e b a) (hd : ∀ a, e a a = 0)
    (c : V) : rb_compat (e := e) (Set.range (rb_star c)) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  by_cases hij : i = j
  · subst hij
    rw [rb_b_self he hd]
    exact Submodule.zero_mem _
  by_cases hic : i = c
  · subst hic
    have hj : j ≠ i := fun h => hij h.symm
    rw [rb_star_self, rb_star_of_ne hj, map_add, rb_b_xx, rb_b_xx, hd i]
    simp only [zero_smul, zero_add]
    rw [← rb_star_of_ne hj]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem (rb_x i)
        (Set.mem_singleton (rb_star i j))))
  by_cases hjc : j = c
  · subst hjc
    rw [rb_star_of_ne hic, rb_star_self, map_add, LinearMap.add_apply,
      rb_b_xx, rb_b_xx, hd j]
    simp only [zero_smul, zero_add]
    rw [add_comm (rb_x i) (rb_x j), ← rb_star_of_ne hic]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert (rb_star j i) {rb_x j}))
  · have hexp : rb_b (e := e) (rb_star c i) (rb_star c j)
        = (e i c + e i j) • rb_star c i + (e c j + e i j) • rb_star c j := by
      rw [rb_star_of_ne hic, rb_star_of_ne hjc]
      simp only [map_add, LinearMap.add_apply, rb_b_xx, hd c, zero_smul,
        zero_add]
      ext k
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      by_cases hkc : k = c
      · subst hkc
        simp [Finsupp.single_eq_of_ne hic, Finsupp.single_eq_of_ne hjc,
          rb_star_apply_c]
        generalize e i k = p
        generalize e k j = q
        generalize e i j = r
        generalize (rb_x i) k = s
        generalize (rb_x j) k = t
        revert p q r s t
        decide
      · by_cases hki : k = i
        · subst hki
          simp [Finsupp.single_eq_of_ne hic, Finsupp.single_eq_of_ne hij,
            rb_star_apply_ne hic hic, rb_star_apply_ne hjc hic, hij]
          try ring_nf
        · by_cases hkj : k = j
          · subst hkj
            simp [Finsupp.single_eq_of_ne hjc,
              Finsupp.single_eq_of_ne (Ne.symm hij),
              rb_star_apply_ne hic hjc, rb_star_apply_ne hjc hjc,
              Ne.symm hij]
            try ring_nf
          · simp [Finsupp.single_eq_of_ne hkc, Finsupp.single_eq_of_ne hki,
              Finsupp.single_eq_of_ne hkj, rb_star_apply_ne hic hkc,
              rb_star_apply_ne hjc hkc, hki, hkj]
    rw [hexp]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- 分类定理（原文 Theorem）：相容基恰为标准基与各 star 基。 -/
theorem rb_classification (he : ∀ a b, e a b = e b a) (hd : ∀ a, e a a = 0)
    (hext : rb_ext e) (Y : Set (V →₀ ZMod 2)) :
    (LinearIndependent (ZMod 2) ((↑) : Y → V →₀ ZMod 2)
      ∧ Submodule.span (ZMod 2) Y = ⊤ ∧ rb_compat (e := e) Y)
    ↔ Y = Set.range rb_x ∨ ∃ c, Y = Set.range (rb_star c) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact rb_necessity he hd hext h1 h2 h3
  · rintro (rfl | ⟨c, rfl⟩)
    · refine ⟨rb_indep_range rb_x_injective ?_, ?_, rb_std_compat⟩
      · have h := (Finsupp.basisSingleOne : Module.Basis V (ZMod 2) (V →₀ ZMod 2)).linearIndependent
        rwa [Finsupp.coe_basisSingleOne] at h
      · have h := (Finsupp.basisSingleOne : Module.Basis V (ZMod 2) (V →₀ ZMod 2)).span_eq
        rwa [Finsupp.coe_basisSingleOne] at h
    · exact ⟨rb_indep_range (rb_star_injective c) (rb_star_indep c),
        rb_star_span c, rb_star_compat he hd c⟩

/-- §7 推论（正向）：保 `b` 的线性自同构来自图自同构。 -/
theorem rb_aut_of_b_preserving (he : ∀ a b, e a b = e b a)
    (hd : ∀ a, e a a = 0) (hext : rb_ext e)
    (T : (V →₀ ZMod 2) ≃ₗ[ZMod 2] (V →₀ ZMod 2))
    (hT : ∀ x y, T (rb_b (e := e) x y) = rb_b (e := e) (T x) (T y)) :
    ∃ σ : V ≃ V, (∀ a b, e (σ a) (σ b) = e a b)
      ∧ ∀ v, T (rb_x v) = rb_x (σ v) := by
  set Y := Set.range (fun v => T (rb_x v)) with hYdef
  have hbasis : LinearIndependent (ZMod 2) ((↑) : Y → V →₀ ZMod 2)
      ∧ Submodule.span (ZMod 2) Y = ⊤ ∧ rb_compat (e := e) Y := by
    set hB := (Finsupp.basisSingleOne : Module.Basis V (ZMod 2) (V →₀ ZMod 2)).map T with hBdef
    have hcoe : ⇑hB = fun v => T (rb_x v) := by
      funext v
      rw [hBdef, Module.Basis.map_apply]
      simp [Finsupp.coe_basisSingleOne]
    refine ⟨?_, ?_, ?_⟩
    · refine rb_indep_range (fun a b h => rb_x_injective
        (T.injective h)) ?_
      have h := hB.linearIndependent
      rwa [hcoe] at h
    · have h := hB.span_eq
      rwa [hcoe] at h
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      rw [← hT, rb_b_xx, map_smul, map_add]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span (Set.mem_insert _ _))
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  rcases (rb_classification he hd hext Y).mp hbasis with hstd | ⟨c, hstar⟩
  · have hσ : ∀ v, ∃ w, T (rb_x v) = rb_x w := by
      intro v
      have : T (rb_x v) ∈ Set.range rb_x := by
        rw [← hstd]
        exact ⟨v, rfl⟩
      obtain ⟨w, hw⟩ := this
      exact ⟨w, hw.symm⟩
    choose σ hσ using hσ
    have hσinj : Function.Injective σ := by
      intro a b hab
      apply rb_x_injective
      apply T.injective
      rw [hσ a, hσ b, hab]
    have hσsurj : Function.Surjective σ := by
      intro v
      have hv : rb_x v ∈ Y := by rw [hstd]; exact ⟨v, rfl⟩
      obtain ⟨a, ha⟩ := hv
      change T (rb_x a) = rb_x v at ha
      refine ⟨a, ?_⟩
      apply rb_x_injective
      rw [← hσ a, ha]
    refine ⟨Equiv.ofBijective σ ⟨hσinj, hσsurj⟩, ?_, fun v => hσ v⟩
    intro a b
    by_cases hab : a = b
    · subst hab; rw [hd, hd]
    · have hEq : rb_b (e := e) (T (rb_x a)) (T (rb_x b))
          = T (rb_b (rb_x a) (rb_x b)) := (hT _ _).symm
      rw [hσ a, hσ b, rb_b_xx, rb_b_xx, map_smul, map_add, hσ a, hσ b] at hEq
      have hc := congrFun (congrArg DFunLike.coe hEq) (σ a)
      simp only [Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at hc
      have hne : σ a ≠ σ b := fun h => hab (hσinj h)
      rw [Finsupp.single_eq_of_ne hne] at hc
      simp at hc
      exact hc
  · exfalso
    obtain ⟨v, hvF, hv⟩ := hext {c} (fun x => if x = c then 1 else 0)
    simp only [Finset.mem_singleton] at hvF
    have hvc : v ≠ c := hvF
    have hecv : e c v = 1 := by
      rw [he c v, hv c (by simp)]
      simp
    have hmem_c : rb_x c ∈ Y := by
      rw [hstar]
      exact ⟨c, rb_star_self c⟩
    have hmem_v : rb_x c + rb_x v ∈ Y := by
      rw [hstar]
      exact ⟨v, rb_star_of_ne hvc⟩
    obtain ⟨a, ha⟩ := hmem_c
    obtain ⟨b, hb⟩ := hmem_v
    change T (rb_x a) = rb_x c at ha
    change T (rb_x b) = rb_x c + rb_x v at hb
    have hEq : rb_b (e := e) (T (rb_x a)) (T (rb_x b))
        = T (rb_b (e := e) (rb_x a) (rb_x b)) := (hT _ _).symm
    rw [ha, hb] at hEq
    have hexp : rb_b (e := e) (rb_x c) (rb_x c + rb_x v) = rb_x c + rb_x v := by
      rw [map_add, rb_b_xx, rb_b_xx, hd c, hecv]
      simp
    rw [hexp, rb_b_xx, map_smul, map_add, ha, hb] at hEq
    have hc := congrFun (congrArg DFunLike.coe hEq) c
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hc
    simp [Finsupp.single_eq_of_ne (Ne.symm hvc), rb_t_add_self] at hc

/-- §7 推论（反向）：图自同构给出保 `b` 的线性自同构。 -/
theorem rb_b_preserving_of_aut (σ : V ≃ V)
    (hσ : ∀ a b, e (σ a) (σ b) = e a b) :
    ∃ T : (V →₀ ZMod 2) ≃ₗ[ZMod 2] (V →₀ ZMod 2),
      (∀ x y, T (rb_b (e := e) x y) = rb_b (e := e) (T x) (T y))
      ∧ ∀ v, T (rb_x v) = rb_x (σ v) := by
  refine ⟨Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) σ, ?_, fun v => ?_⟩
  · have hsingle : ∀ v, Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) σ (rb_x v) = rb_x (σ v) := by
      intro v
      simp [Finsupp.domLCongr_apply, Finsupp.domCongr, Finsupp.mapDomain_single]
    have key : ∀ (a : V) (y : V →₀ ZMod 2),
        Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) σ
            (rb_b (e := e) (rb_x a) y)
          = rb_b (e := e) (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) σ
              (rb_x a))
            (Finsupp.domLCongr (R := ZMod 2) (M := ZMod 2) σ y) := by
      intro a y
      induction y using Finsupp.induction with
      | zero => simp
      | single_add b u y _ _ ihy =>
        have ht : Finsupp.single b u = u • rb_x b := by
          simp [Finsupp.smul_single]
        simp only [ht, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, ihy]
        congr 1
        simp only [map_smul, map_add, hsingle, rb_b_xx, hσ]
    intro x
    induction x using Finsupp.induction with
    | zero => intro y; simp
    | single_add a t x _ _ ih =>
      intro y
      have hs : Finsupp.single a t = t • rb_x a := by
        simp [Finsupp.smul_single]
      simp only [hs, map_add, LinearMap.add_apply, map_smul,
        LinearMap.smul_apply, ih y, key a y]
  · simp [Finsupp.domLCongr_apply, Finsupp.domCongr, Finsupp.mapDomain_single]

end Rb
