module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Data.Set.Countable
import Mathlib.Tactic

@[expose] public section
open Set Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators InnerProductSpace Topology
namespace MonotoneObstruction
universe u v
variable {𝕜 : Type u} [RCLike 𝕜] {ι : Type v} [DecidableEq ι]

abbrev mn_H (𝕜 : Type u) [RCLike 𝕜] (ι : Type v) := lp (fun _ : ι => 𝕜) 2

local notation "H" => mn_H 𝕜 ι
def mn_e (i : ι) : H := lp.single 2 i 1

/-- 坐标子模和真实的坐标截断。 -/
def mn_coord (S : Set ι) : Submodule 𝕜 H where
  carrier := {x | ∀ i ∉ S, x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi,hy i hi]
  smul_mem' := by intro c x hx i hi; simp [lp.coeFn_smul,hx i hi]

theorem mn_single_mem (S : Set ι) (i : ι) (hi : i ∈ S) (a : 𝕜) :
    lp.single (E:=fun _ : ι => 𝕜) 2 i a ∈ mn_coord S := by
  intro j hj; exact lp.single_apply_ne (E:=fun _ : ι => 𝕜) 2 i a (fun h => hj (h.symm ▸ hi))

omit [DecidableEq ι] in
theorem mn_coord_closed (S : Set ι) : IsClosed (mn_coord (𝕜:=𝕜) S : Set H) := by
  have e : (mn_coord (𝕜:=𝕜) S : Set H) = ⋂ i, ⋂ (_ : i ∉ S), {x : H | x i = 0} := by
    ext x; simp [mn_coord]
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq (lp.lipschitzWith_one_eval (E:=fun _ : ι => 𝕜) 2 i).continuous continuous_const

theorem mn_span_closure (S : Set ι) :
    closure (Submodule.span 𝕜 (mn_e (𝕜:=𝕜) '' S) : Set H) = (mn_coord (𝕜:=𝕜) S : Set H) := by
  apply Subset.antisymm
  · apply closure_minimal _ (mn_coord_closed S)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩; exact mn_single_mem S i hi 1
  · intro x hx
    apply mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x)
    filter_upwards with s
    apply (Submodule.span 𝕜 (mn_e (𝕜:=𝕜) '' S)).sum_mem
    intro i hi
    by_cases hs : i ∈ S
    · have he : mn_e (𝕜:=𝕜) i ∈ Submodule.span 𝕜 (mn_e '' S) :=
        Submodule.subset_span ⟨i,hs,rfl⟩
      have h := Submodule.smul_mem (Submodule.span 𝕜 (mn_e '' S)) (x i) he
      simpa [mn_e,← lp.single_smul] using h
    · rw [show x i = 0 from hx i hs,lp.single_zero]; exact Submodule.zero_mem _

theorem mn_separable (S : Set ι) (hS : S.Countable) : IsSeparable (mn_coord (𝕜:=𝕜) S : Set H) := by
  rw [← mn_span_closure]
  exact ((hS.image mn_e).isSeparable.span (R:=𝕜)).closure

def mn_cut (S : Set ι) [DecidablePred (· ∈ S)] (x : H) : H :=
  ⟨fun i => if i ∈ S then x i else 0,
    (lp.memℓp x).norm.mono (by intro i; split <;> simp)⟩

omit [DecidableEq ι] in
theorem mn_cut_apply (S : Set ι) [DecidablePred (· ∈ S)] (x : H) (i : ι) :
    mn_cut S x i = if i ∈ S then x i else 0 := rfl

omit [DecidableEq ι] in
theorem mn_cut_mem (S : Set ι) [DecidablePred (· ∈ S)] (x : H) : mn_cut S x ∈ mn_coord S :=
  fun _i hi => ite_eq_right hi

omit [DecidableEq ι] in
theorem mn_cut_norm (S : Set ι) [DecidablePred (· ∈ S)] (x : H) : ‖mn_cut S x‖ ≤ ‖x‖ :=
  lp.norm_mono (by norm_num) (fun i => by rw [mn_cut_apply]; split <;> simp)

omit [DecidableEq ι] in
theorem mn_projection (S : Set ι) [DecidablePred (· ∈ S)] :
    ∃ P : H →L[𝕜] H, ∀ x, P x = mn_cut S x := by
  refine ⟨LinearMap.mkContinuous
    { toFun := mn_cut S
      map_add' := fun x y => by ext i; simp only [mn_cut_apply,lp.coeFn_add,Pi.add_apply]; split <;> simp
      map_smul' := fun c x => by ext i; simp only [mn_cut_apply,lp.coeFn_smul,Pi.smul_apply]; split <;> simp }
    1 (fun x => by simpa using mn_cut_norm S x),fun _ => rfl⟩

omit [DecidableEq ι] in
theorem mn_cut_fixed {S : Set ι} [DecidablePred (· ∈ S)] {x : H} (hx : x ∈ mn_coord S) :
    mn_cut S x = x := by
  ext i; rw [mn_cut_apply]; split
  · rfl
  · exact (hx _ ‹i ∉ S›).symm

/-- 对给定连续半范数 直接使用 Hahn–Banach，不重新安装范数实例。 -/
theorem mn_norming {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (N : Seminorm 𝕜 E) (hN : Continuous N) (x : E) :
    ∃ f : StrongDual 𝕜 E, f x = (N x : 𝕜) ∧ ∀ y, ‖f y‖ ≤ N y := by
  by_cases hx : x = 0
  · subst x; exact ⟨0,by simp,fun y => by simp⟩
  let C := LinearEquiv.coord 𝕜 E x hx
  let f : Module.Dual 𝕜 (𝕜 ∙ x) := (N x : 𝕜) • C.toLinearMap
  have h (y : 𝕜 ∙ x) : ‖f y‖ ≤ N y := by
    have hy : C y • x = (y : E) := LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul 𝕜 E x hx y
    have He : N y = ‖C y‖ * N x := by rw [← hy,map_smul_eq_mul]
    rw [He]
    simp [f,norm_smul,Real.norm_eq_abs,abs_of_nonneg (apply_nonneg N x),mul_comm]
  obtain ⟨g,hg,hle⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm _ f hN h
  refine ⟨g,?_,hle⟩
  have he := hg (⟨x,Submodule.mem_span_singleton_self x⟩ : 𝕜 ∙ x)
  calc
    g x = f ⟨x,Submodule.mem_span_singleton_self x⟩ := he
    _ = (N x : 𝕜) * 1 := by change (N x : 𝕜) * C _ = _; rw [LinearEquiv.coord_self]
    _ = (N x : 𝕜) := mul_one _

omit [DecidableEq ι] in
/-- ℓ₂ 向量的非零坐标可数；Riesz 表示把连续泛函还原成这类向量。 -/
theorem mn_countable_support (x : H) : (Function.support fun i => x i).Countable := by
  have hs : Summable (fun i => ‖x i‖ ^ (2:ℕ)) := by
    simpa [Real.rpow_natCast] using (lp.memℓp x).summable (by norm_num : 0 < (2:ℝ≥0∞).toReal)
  simpa [Function.support] using hs.countable_support

omit [DecidableEq ι] in
theorem mn_annihilate (f : StrongDual 𝕜 H) (z : H)
    (hz : ∀ i ∈ Function.support (fun i => ((InnerProductSpace.toDual 𝕜 H).symm f) i), z i = 0) :
    f z = 0 := by
  rw [← InnerProductSpace.toDual_symm_apply,lp.inner_eq_tsum]
  trans ∑' _ : ι, (0:𝕜)
  · apply tsum_congr
    intro i
    by_cases hi : ((InnerProductSpace.toDual 𝕜 H).symm f) i = 0
    · simp [hi]
    · rw [hz i hi]; simp
  · simp

omit [DecidableEq ι] in
/-- 在可分子集上取稠密点的范数支撑泛函；一切避开其可数支撑的方向均不减范数。 -/
theorem mn_control (N : Seminorm 𝕜 H) (hN : Continuous N) (C : Set H) (hC : IsSeparable C) :
    ∃ T : Set ι, T.Countable ∧ ∀ y ∈ C, ∀ z : H, (∀ i ∈ T, z i = 0) → N y ≤ N (y+z) := by
  obtain ⟨D,hD,hCD⟩ := hC
  choose f hf using fun x : H => mn_norming N hN x
  let _ : Countable D := hD
  let T := ⋃ d : D, Function.support (fun i => ((InnerProductSpace.toDual 𝕜 H).symm (f d)) i)
  refine ⟨T,countable_iUnion fun _ => mn_countable_support _,?_⟩
  intro y hy z hz
  apply (closure_minimal (s:=D) (t:={x | N x ≤ N (x+z)}) ?_
    (isClosed_le hN (hN.comp (continuous_id.add continuous_const)))) (hCD hy)
  intro d hd
  have hfd : f d z = 0 := mn_annihilate _ _ (fun i hi =>
    hz i (mem_iUnion.mpr ⟨⟨d,hd⟩,hi⟩))
  calc
    N d = ‖f d d‖ := by rw [(hf d).1]; simp
    _ = ‖f d (d+z)‖ := by rw [map_add,hfd,add_zero]
    _ ≤ N (d+z) := (hf d).2 _


omit [DecidableEq ι] in
theorem mn_coord_mono {S T : Set ι} (h : S ⊆ T) : (mn_coord (𝕜:=𝕜) S) ≤ mn_coord T :=
  fun _ hx i hi => hx i (fun hS => hi (h hS))

theorem mn_control_coord (N : Seminorm 𝕜 H) (hN : Continuous N) (S : Set ι) (hS : S.Countable) :
    ∃ T : Set ι, T.Countable ∧
      ∀ y ∈ mn_coord (𝕜:=𝕜) S, ∀ z : H, (∀ i ∈ T, z i = 0) → N y ≤ N (y+z) :=
  mn_control N hN _ (mn_separable S hS)

/-- 迭代支撑闭包：任意给定可数坐标族可扩大为可数的、对 N 收缩的投影值域。 -/
theorem mn_hull (N : Seminorm 𝕜 H) (hN : Continuous N) (X : Set ι) (hX : X.Countable) :
    ∃ S : Set ι, X ⊆ S ∧ S.Countable ∧
      ∀ y ∈ mn_coord (𝕜:=𝕜) S, ∀ z : H, (∀ i ∈ S, z i = 0) → N y ≤ N (y+z) := by
  classical
  let I := {S : Set ι // S.Countable}
  choose g hg using fun s : I => mn_control_coord N hN s.1 s.2
  let F : ℕ → I := Nat.rec ⟨X,hX⟩ fun _ s => ⟨s.1 ∪ g s,s.2.union (hg s).1⟩
  let A (n : ℕ) := (F n).1
  have hA : Monotone A := monotone_nat_of_le_succ (fun n => subset_union_left)
  let S := ⋃ n,A n
  refine ⟨S,subset_iUnion A 0,countable_iUnion fun n => (F n).2,?_⟩
  intro y hy z hz
  have hS : (Submodule.span 𝕜 (mn_e (𝕜:=𝕜) '' S)) ≤ ⨆ n,mn_coord (𝕜:=𝕜) (A n) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hi
    exact le_iSup (fun n => mn_coord (𝕜:=𝕜) (A n)) n (mn_single_mem _ _ hn 1)
  have hm : Monotone (fun n => mn_coord (𝕜:=𝕜) (A n)) := fun _ _ h => mn_coord_mono (hA h)
  have hdir := hm.directed_le
  have hclosed : IsClosed {x : H | N x ≤ N (x+z)} :=
    isClosed_le hN (hN.comp (continuous_id.add continuous_const))
  have Hs : (Submodule.span 𝕜 (mn_e (𝕜:=𝕜) '' S) : Set H) ⊆ {x | N x ≤ N (x+z)} := by
    intro w hw
    obtain ⟨n,hn⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp (hS hw)
    exact (hg (F n)).2 w hn z (fun i hi => hz i (mem_iUnion.mpr ⟨n+1,Or.inr hi⟩))
  exact closure_minimal Hs hclosed (by rwa [mn_span_closure])

/-- 单位坐标族的任意无重复子族均线性无关。 -/
theorem mn_independent {J : Type*} (e : J ↪ ι) : LinearIndependent 𝕜 (fun j => mn_e (𝕜:=𝕜) (e j)) := by
  classical
  apply Orthonormal.linearIndependent
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j; simp [mn_e]
  · simp [mn_e,lp.inner_single_left,h]

/-- 范数一真投影证书：精确坐标值域、幂等、收缩且在非零向量上达到等号。 -/
def mn_projection_spec (N : Seminorm 𝕜 H) (i j : ι) : Prop :=
  ∃ S : Set ι, S.Countable ∧ S ≠ univ ∧ i ∈ S ∧ j ∈ S ∧
    ∃ P : H →L[𝕜] H, (∀ x k, (k ∈ S → P x k = x k) ∧ (k ∉ S → P x k = 0)) ∧
      LinearMap.range P.toLinearMap = mn_coord S ∧ LinearMap.range P.toLinearMap ≠ ⊤ ∧
      (∀ x, P (P x) = P x) ∧ (∀ x, N (P x) ≤ N x) ∧
      P (mn_e (𝕜:=𝕜) i) = mn_e i ∧ P (mn_e (𝕜:=𝕜) j) = mn_e j ∧
      LinearIndependent 𝕜 (fun b : Bool => if b then mn_e (𝕜:=𝕜) i else mn_e j) ∧
      ∃ x, 0 < N x ∧ N (P x) = N x

/-- 不可数 ℓ₂ 上任一连续正定半范数 均有上述真投影，且固定指定的两个独立坐标。 -/
theorem mn_proper_projection [Uncountable ι] (N : Seminorm 𝕜 H) (hN : Continuous N)
    (hpos : ∀ x : H, x ≠ 0 → 0 < N x) {i j : ι} (hij : i ≠ j) : mn_projection_spec N i j := by
  classical
  obtain ⟨S,hS,hSc,hctrl⟩ := mn_hull N hN ({i,j} : Set ι) ((countable_singleton j).insert i)
  have hi : i ∈ S := hS (by simp)
  have hj : j ∈ S := hS (by simp)
  have hproper : S ≠ univ := fun e => not_countable_univ (e ▸ hSc)
  obtain ⟨P,hP⟩ := mn_projection (𝕜:=𝕜) S
  have fix (x : H) (hx : x ∈ mn_coord S) : P x = x := by rw [hP,mn_cut_fixed hx]
  have hp (x : H) : P x ∈ mn_coord S := by rw [hP]; exact mn_cut_mem S x
  have hcoord (x : H) (k : ι) : P x k = if k ∈ S then x k else 0 := by rw [hP,mn_cut_apply]
  have hcon (x : H) : N (P x) ≤ N x := by
    have h := hctrl (P x) (hp x) (x-P x) (fun k hk => by
      simp [hcoord x k,hk])
    rwa [show P x+(x-P x)=x by abel] at h
  have hrange : LinearMap.range P.toLinearMap = mn_coord S := by
    ext x; exact ⟨fun ⟨y,hy⟩ => hy ▸ hp y,fun hx => ⟨x,fix x hx⟩⟩
  have hrangeproper : LinearMap.range P.toLinearMap ≠ ⊤ := by
    intro h
    obtain ⟨k,hk⟩ : ∃ k, k ∉ S := by by_contra! h'; exact hproper (eq_univ_of_forall h')
    have hmem : mn_e (𝕜:=𝕜) k ∈ mn_coord S := by rw [← hrange,h]; trivial
    have hh := hmem k hk
    simp [mn_e] at hh
  have hfi := fix (mn_e i) (mn_single_mem S i hi 1)
  let e : Bool ↪ ι := ⟨fun b => if b then i else j,by intro a b h; cases a <;> cases b <;> simp_all⟩
  refine ⟨S,hSc,hproper,hi,hj,P,fun x k => ⟨fun hk => by simp [hcoord,hk],fun hk => by simp [hcoord,hk]⟩,
    hrange,hrangeproper,fun x => fix (P x) (hp x),hcon,hfi,fix _ (mn_single_mem S j hj 1),?_,
    mn_e i,hpos _ (by intro h; have := congrArg (fun x : H => x i) h; simp [mn_e] at this),by rw [hfi]⟩
  convert mn_independent (𝕜:=𝕜) e using 1
  ext b; cases b <;> rfl


/-- 截取序列的前 n 个坐标：沿用 Mathlib 的 ℓ₂ 有限和。 -/
noncomputable abbrev mn_partial (e : ℕ ↪ ι) (x : H) (n : ℕ) : H :=
  ∑ m ∈ Finset.range n, lp.single 2 (e m) (x (e m))

theorem mn_partial_apply (e : ℕ ↪ ι) (x : H) (n : ℕ) (i : ι) [Decidable (i ∈ e '' Iio n)] :
    mn_partial e x n i = if i ∈ e '' Iio n then x i else 0 := by
  classical
  simp only [mn_partial,lp.coeFn_sum,Finset.sum_apply]
  by_cases h : i ∈ e '' Iio n
  · rw [ite_eq_left h]
    obtain ⟨m,hm,rfl⟩ := h
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hne
      exact lp.single_apply_ne 2 (e j) _ (fun he => hne (e.injective he).symm)
    · intro hn; exact False.elim (hn (Finset.mem_range.mpr hm))
  · rw [ite_eq_right h]; apply Finset.sum_eq_zero
    intro j hj; exact lp.single_apply_ne 2 (e j) _ (fun e' => h ⟨j,Finset.mem_range.mp hj,e'.symm⟩)

/-- 逐步避开所有旧支撑，构造每个初段都收缩的无限坐标列。 -/
theorem mn_select [Uncountable ι] (N : Seminorm 𝕜 H) (hN : Continuous N) :
    ∃ e : ℕ ↪ ι, ∀ x ∈ mn_coord (𝕜:=𝕜) (range e), ∀ n, N (mn_partial e x n) ≤ N x := by
  classical
  let I := {s : Set ι × Set ι // s.1.Countable ∧ s.2.Countable ∧ s.1 ⊆ s.2}
  have step (s : I) : ∃ (T : Set ι) (i : ι), T.Countable ∧ i ∉ s.1.2 ∪ T ∧
      ∀ y ∈ mn_coord (𝕜:=𝕜) s.1.1, ∀ z : H, (∀ j ∈ T, z j = 0) → N y ≤ N (y+z) := by
    obtain ⟨T,hT,hctrl⟩ := mn_control_coord N hN s.1.1 s.2.1
    have h : (s.1.2 ∪ T) ≠ univ := fun e => not_countable_univ (e ▸ s.2.2.1.union hT)
    obtain ⟨i,hi⟩ : ∃ i, i ∉ s.1.2 ∪ T := by
      by_contra! hall; exact h (eq_univ_of_forall hall)
    exact ⟨T,i,hT,hi,hctrl⟩
  choose T i he using step
  let F : ℕ → I := Nat.rec ⟨(∅,∅),countable_empty,countable_empty,Subset.rfl⟩
    fun _ s => ⟨(insert (i s) s.1.1,insert (i s) (s.1.2 ∪ T s)),
      s.2.1.insert _,(s.2.2.1.union (he s).1).insert _,
      insert_subset_insert (s.2.2.2.trans subset_union_left)⟩
  let A (n : ℕ) := (F n).1.1
  let B (n : ℕ) := (F n).1.2
  let g (n : ℕ) := i (F n)
  have hm : Monotone B := monotone_nat_of_le_succ fun n => by
    change B n ⊆ insert (g n) (B n ∪ T (F n)); exact subset_union_left.trans (subset_insert _ _)
  have hB (n : ℕ) : g n ∉ B n := fun h => (he (F n)).2.1 (Or.inl h)
  have hBt (m n : ℕ) (hnm : n ≤ m) : g m ∉ T (F n) := by
    intro h
    rcases eq_or_lt_of_le hnm with rfl | hn
    · exact (he (F n)).2.1 (Or.inr h)
    · exact hB m (hm (Nat.succ_le_of_lt hn) (show g m ∈ insert (g n) (B n ∪ T (F n)) from Or.inr (Or.inr h)))
  have hinj : Function.Injective g := by
    intro n m h
    have hne (n m : ℕ) (hnm : n < m) : g n ≠ g m := by
      intro e; exact hB m (e ▸ hm (Nat.succ_le_of_lt hnm) (show g n ∈ B (n+1) from mem_insert _ _))
    rcases lt_trichotomy n m with hnm | hnm | hmn
    · exact False.elim (hne n m hnm h)
    · exact hnm
    · exact False.elim (hne m n hmn h.symm)
  let e : ℕ ↪ ι := ⟨g,hinj⟩
  have hA (n : ℕ) : A n = e '' Iio n := by
    induction n with
    | zero => ext k; simp [A,F]
    | succ n ih =>
      change insert (e n) (A n) = e '' Iio (n+1)
      rw [ih]; ext k
      simp only [mem_insert_iff,mem_image,mem_Iio]
      constructor
      · rintro (rfl | ⟨m,hm,rfl⟩)
        · exact ⟨n,Nat.lt_succ_self n,rfl⟩
        · exact ⟨m,hm.trans (Nat.lt_succ_self n),rfl⟩
      · rintro ⟨m,hm,rfl⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨m,hlt,rfl⟩
  refine ⟨e,fun x hx n => ?_⟩
  let y := mn_partial e x n
  let z := x-y
  have hy : y ∈ mn_coord (A n) := by
    intro k hk
    change mn_partial e x n k = 0
    rw [mn_partial_apply,← hA n,ite_eq_right hk]
  have hz : ∀ k ∈ T (F n), z k = 0 := by
    intro k hk
    change x k - mn_partial e x n k = 0
    rw [mn_partial_apply,← hA n]
    split
    · simp
    · rename_i hnot
      have hn : k ∉ range e := by
        rintro ⟨m,rfl⟩
        have hnm : n ≤ m := le_of_not_gt (fun h => hnot ((hA n).symm ▸ mem_image_of_mem _ h))
        exact hBt m n hnm hk
      rw [hx k hn,sub_zero]
  have h := (he (F n)).2.2 y hy z hz
  rwa [show y+z=x by dsimp [z]; abel] at h

/-- 极限的每个坐标确定相应的展开系数。 -/
theorem mn_coeff_unique (e : ℕ ↪ ι) (x : H) (c : ℕ → 𝕜)
    (hc : Tendsto (fun n => ∑ m ∈ Finset.range n, c m • mn_e (e m)) atTop (𝓝 x)) (j : ℕ) :
    c j = x (e j) := by
  classical
  have hE : ∀ᶠ n in atTop, (∑ m ∈ Finset.range n, c m • mn_e (e m)) (e j) = c j := by
    filter_upwards [eventually_gt_atTop j] with n hn
    simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_smul,Pi.smul_apply,mn_e]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      rw [lp.single_apply_ne _ _ _ (fun he => hk (e.injective he).symm),smul_zero]
    · intro h; exact False.elim (h (Finset.mem_range.mpr hn))
  have ht := ((lp.lipschitzWith_one_eval (E:=fun _ : ι => 𝕜) 2 (e j)).continuous.tendsto x).comp hc
  exact tendsto_nhds_unique ((tendsto_congr' hE).mpr tendsto_const_nhds) ht

/-- 单调 Schauder 基序列：线性无关、闭线性包内的部分和收缩且收敛、系数唯一。 -/
def mn_basic_spec (N : Seminorm 𝕜 H) : Prop :=
  ∃ e : ℕ ↪ ι, LinearIndependent 𝕜 (fun n => mn_e (𝕜:=𝕜) (e n)) ∧
    (∀ x ∈ closure (Submodule.span 𝕜 (range (fun n => mn_e (𝕜:=𝕜) (e n))) : Set H),
      ∀ n, N (mn_partial e x n) ≤ N x) ∧
    (∀ x ∈ closure (Submodule.span 𝕜 (range (fun n => mn_e (𝕜:=𝕜) (e n))) : Set H),
      Tendsto (mn_partial e x) atTop (𝓝 x)) ∧
    ∀ (x : H) (c : ℕ → 𝕜), Tendsto (fun n => ∑ m ∈ Finset.range n, c m • mn_e (e m)) atTop (𝓝 x) →
      ∀ j, c j = x (e j)

/-- 不可数 ℓ₂ 上任意连续半范数 的单调无限坐标基序列。 -/
theorem mn_basic_sequence [Uncountable ι] (N : Seminorm 𝕜 H) (hN : Continuous N) : mn_basic_spec N := by
  obtain ⟨e,he⟩ := mn_select N hN
  have hE : range (fun n => mn_e (𝕜:=𝕜) (e n)) = mn_e '' range e := by
    change range (mn_e (𝕜:=𝕜) ∘ e) = _
    rw [range_comp]
  refine ⟨e,mn_independent e,?_,?_,mn_coeff_unique e⟩
  · rwa [hE,mn_span_closure]
  · rw [hE,mn_span_closure]
    intro x hx
    have hs := lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) x
    have hse := (e.injective.hasSum_iff (fun i hi => by rw [hx i hi,lp.single_zero])).mpr hs
    exact hse.tendsto_sum_nat


omit [DecidableEq ι] in
/-- 等价范数的上界蕴含连续性：三角不等式给出原范数下的 Lipschitz 界。 -/
theorem mn_continuous_of_bound (N : Seminorm 𝕜 H) (C : ℝ≥0)
    (hC : ∀ x, N x ≤ C * ‖x‖) : Continuous N := by
  have hLip : LipschitzWith C N := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq,dist_eq_norm]
    have h₁ := map_add_le_add N (x-y) y
    rw [sub_add_cancel] at h₁
    have h₂ := map_add_le_add N (y-x) x
    rw [sub_add_cancel,show y-x= -(x-y) by abel,map_neg_eq_map] at h₂
    have h : |N x-N y| ≤ N (x-y) := abs_le.mpr ⟨by linarith,by linarith⟩
    exact h.trans (hC (x-y))
  exact hLip.continuous

/-- 原纸稿 §4 的两个反向终点：对每个等价范数，同时有单调无限基本序列及范数一真投影。 -/
theorem mn_equivalent_obstruction [Uncountable ι] (N : Seminorm 𝕜 H) (c : ℝ) (C : ℝ≥0)
    (hc : 0 < c) (hEq : ∀ x, c*‖x‖ ≤ N x ∧ N x ≤ C*‖x‖) :
    mn_basic_spec N ∧ ∀ i j, i ≠ j → mn_projection_spec N i j := by
  have hN := mn_continuous_of_bound N C (fun x => (hEq x).2)
  have hpos (x : H) (hx : x ≠ 0) : 0 < N x :=
    (mul_pos hc (norm_pos_iff.mpr hx)).trans_le (hEq x).1
  exact ⟨mn_basic_sequence N hN,fun _ _ h => mn_proper_projection N hN hpos h⟩

end MonotoneObstruction
