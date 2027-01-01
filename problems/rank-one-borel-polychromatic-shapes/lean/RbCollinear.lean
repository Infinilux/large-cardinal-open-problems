/-
§3 末段：共线形状 F = f0 + T v（v ≠ 0）的 ℤ^d 版。
固定作用判据与普适阈值与一维相同：化到子作用 S = 作用(v)，
普适正向用 (ℤ^d → Bool) 移位自由部分作见证、沿 v 方向 Baire 二分
（仿 RbBaire，不改其文件）。
-/
import RbMain
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

namespace Rb

open RankOnePolychromatic Set Topology Filter

attribute [local instance] Classical.propDecidable

variable {d : ℕ}

/-- 自由 Borel ℤ^d-作用（ℤ^d = Fin d → ℤ）：群同态式作用
`act (a+b) = act a ∘ act b`、每步可测、非零元无不动点，
另备单射可测实值函数（同 Rb.Action，供子作用用）。 -/
structure ZdAction (d : ℕ) (X : Type*) [MeasurableSpace X] where
  act : (Fin d → ℤ) → Equiv.Perm X
  act_zero : act 0 = 1
  act_add : ∀ a b, act (a + b) = act a * act b
  measurable_act : ∀ w, Measurable (act w : X → X)
  free : ∀ w : Fin d → ℤ, w ≠ 0 → ∀ x, act w x ≠ x
  f : X → ℝ
  measurable_f : Measurable f
  injective_f : Function.Injective f

namespace ZdAction

variable {X : Type*} [MeasurableSpace X] (A : ZdAction d X)

/-- 作用复合公式。 -/
theorem act_apply_add (a b : Fin d → ℤ) (x : X) :
    A.act (a + b) x = A.act a (A.act b x) := by
  rw [A.act_add]; rfl

/-- n • v ≠ 0（n ≠ 0、v ≠ 0）：取 v 的非零坐标。 -/
theorem smul_ne_zero {n : ℤ} (hn : n ≠ 0) {v : Fin d → ℤ} (hv : v ≠ 0) :
    n • v ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext fun i => by simpa using not_exists.mp h i)
  intro h
  have := congrFun h i
  simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
  exact mul_ne_zero hn hi this

/-- 子作用迭代公式：(act v)^n = act (n • v)。 -/
theorem act_zpow (v : Fin d → ℤ) (n : ℤ) :
    (A.act v) ^ n = A.act (n • v) := by
  have hnat : ∀ m : ℕ, (A.act v) ^ (m : ℤ) = A.act ((m : ℤ) • v) := by
    intro m
    induction m with
    | zero => simp [A.act_zero]
    | succ m ih =>
      have e : ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) := by push_cast; ring
      rw [e, zpow_add, zpow_one, ih, ← A.act_add]
      congr 1
      rw [add_smul, one_smul]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact hnat m
  · have hneg : A.act (-((m : ℤ) • v)) = (A.act ((m : ℤ) • v))⁻¹ := by
      have h := A.act_add (-((m : ℤ) • v)) ((m : ℤ) • v)
      rw [neg_add_cancel, A.act_zero] at h
      exact eq_inv_of_mul_eq_one_left h.symm
    rw [zpow_neg, hnat m, neg_smul, hneg]

/-- 子作用 S = act v（v ≠ 0）：自由性由 n • v ≠ 0 与 ℤ^d 作用自由推出。 -/
def subAction {v : Fin d → ℤ} (hv : v ≠ 0) : Action X where
  S := A.act v
  measurable_S := A.measurable_act v
  measurable_Sinv := by
    have h : (A.act v).symm = A.act (-v) := by
      ext x
      apply (A.act v).injective
      rw [Equiv.apply_symm_apply, ← A.act_apply_add]
      simp [A.act_zero]
    rw [h]; exact A.measurable_act _
  free := by
    intro n hn x hcon
    rw [A.act_zpow] at hcon
    exact A.free (n • v) (smul_ne_zero hn hv) x hcon
  f := A.f
  measurable_f := A.measurable_f
  injective_f := A.injective_f

@[simp] theorem subAction_S {v : Fin d → ℤ} (hv : v ≠ 0) :
    (A.subAction hv).S = A.act v := rfl

/-- 子作用迭代的坐标公式。 -/
theorem subAction_iter {v : Fin d → ℤ} (hv : v ≠ 0) (n : ℤ) (x : X) :
    ((A.subAction hv).S ^ n) x = A.act (n • v) x := by
  rw [subAction_S, A.act_zpow]

end ZdAction

variable {X : Type*} [MeasurableSpace X] {T : Finset ℤ} {L k : ℕ}

/-- 共线形状 f0 + T v 的多色染色：每点每色在某个 f0 + t v 平移处出现。 -/
def rb_collinearColoring (A : ZdAction d X) (f0 v : Fin d → ℤ)
    (T : Finset ℤ) (k : ℕ) (c : X → Fin k) : Prop :=
  (∀ col, MeasurableSet (c ⁻¹' {col})) ∧
    ∀ x, ∀ col : Fin k, ∃ t ∈ T, c (A.act (f0 + t • v) x) = col

/-- 染色等价：平移 f0 吸收进染色，共线染色 ⟺ 子作用 T 形状染色。 -/
theorem rb_collinear_iff_poly (A : ZdAction d X) {f0 v : Fin d → ℤ} (hv : v ≠ 0) :
    (∃ c, rb_collinearColoring A f0 v T k c) ↔
      ∃ c, PolyColoring (A.subAction hv) T k c := by
  constructor
  · rintro ⟨c, hcmeas, hccol⟩
    refine ⟨fun x => c (A.act f0 x), fun col => ?_, fun x col => ?_⟩
    · have heq : (fun x => c (A.act f0 x)) ⁻¹' {col}
          = A.act f0 ⁻¹' (c ⁻¹' {col}) := rfl
      rw [heq]; exact A.measurable_act f0 (hcmeas col)
    · obtain ⟨t, htT, ht⟩ := hccol x col
      refine ⟨t, htT, ?_⟩
      rw [A.subAction_iter hv]
      show c (A.act f0 (A.act (t • v) x)) = col
      rw [← A.act_apply_add]
      exact ht
  · rintro ⟨c, hcmeas, hccol⟩
    refine ⟨fun x => c (A.act (-f0) x), fun col => ?_, fun x col => ?_⟩
    · have heq : (fun x => c (A.act (-f0) x)) ⁻¹' {col}
          = A.act (-f0) ⁻¹' (c ⁻¹' {col}) := rfl
      rw [heq]; exact A.measurable_act (-f0) (hcmeas col)
    · obtain ⟨t, htT, ht⟩ := hccol x col
      refine ⟨t, htT, ?_⟩
      rw [A.subAction_iter hv] at ht
      show c (A.act (-f0) (A.act (f0 + t • v) x)) = col
      rw [← A.act_apply_add]
      have e : -f0 + (f0 + t • v) = t • v := by abel
      rw [e]; exact ht

/-- 固定作用判据（共线版）：染色存在 ⟺ 子作用按周期分划。 -/
theorem rb_collinear_fixed_criterion [Nonempty X] (A : ZdAction d X)
    {f0 v : Fin d → ℤ} (hv : v ≠ 0) (hT : ShapeHyp T L) :
    (∃ c, rb_collinearColoring A f0 v T k c) ↔
      PeriodPartition (A.subAction hv) (Edge T L k) :=
  (rb_collinear_iff_poly A hv).trans (rb_fixed_criterion _ hT)


/-- 全空间 (ℤ^d → Bool) 上的移位同胚：(rb_zdShift w x) i = x (i + w)。 -/
def rb_zdShift (w : Fin d → ℤ) : ((Fin d → ℤ) → Bool) ≃ₜ ((Fin d → ℤ) → Bool) where
  toFun x i := x (i + w)
  invFun x i := x (i - w)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

@[simp] theorem rb_zdShift_apply (w : Fin d → ℤ) (x : (Fin d → ℤ) → Bool)
    (i : Fin d → ℤ) : rb_zdShift w x i = x (i + w) := rfl

theorem rb_zdShift_add (a b : Fin d → ℤ) (x : (Fin d → ℤ) → Bool) :
    rb_zdShift (a + b) x = rb_zdShift a (rb_zdShift b x) := by
  funext i; simp [add_assoc]

@[simp] theorem rb_zdShift_zero (x : (Fin d → ℤ) → Bool) :
    rb_zdShift 0 x = x := by
  funext i; simp

/-- 自由部分：无非零周期点的序列。 -/
def rb_zdFreeSet (d : ℕ) : Set ((Fin d → ℤ) → Bool) :=
  {x | ∀ w : Fin d → ℤ, w ≠ 0 → rb_zdShift w x ≠ x}

/-- 移位保持自由部分。 -/
theorem rb_zdShift_mem_freeSet (w : Fin d → ℤ) {x : (Fin d → ℤ) → Bool}
    (hx : x ∈ rb_zdFreeSet d) : rb_zdShift w x ∈ rb_zdFreeSet d := by
  intro u hu hcon
  apply hx u hu
  funext i
  have hi := congrFun hcon (i - w)
  simp only [rb_zdShift_apply] at hi
  rw [show i - w + u + w = i + u by abel, show i - w + w = i by abel] at hi
  exact hi

theorem rb_zdShift_mem_freeSet_iff (w : Fin d → ℤ) {x : (Fin d → ℤ) → Bool} :
    rb_zdShift w x ∈ rb_zdFreeSet d ↔ x ∈ rb_zdFreeSet d :=
  ⟨fun h => by
    have h2 := rb_zdShift_mem_freeSet (-w) h
    rwa [← rb_zdShift_add, neg_add_cancel, rb_zdShift_zero] at h2,
   rb_zdShift_mem_freeSet w⟩

/-- 自由部分可测：周期点集是可数个闭集之并。 -/
theorem rb_zdFreeSet_measurable : MeasurableSet (rb_zdFreeSet d) := by
  have h : rb_zdFreeSet d
      = ⋂ w : {w : Fin d → ℤ // w ≠ 0}, {x | rb_zdShift w x ≠ x} := by
    ext x; simp [rb_zdFreeSet]
  rw [h]
  refine MeasurableSet.iInter fun w => ?_
  exact (isClosed_eq (rb_zdShift (w : Fin d → ℤ)).continuous continuous_id).measurableSet.compl

instance : StandardBorelSpace (rb_zdFreeSet d) :=
  rb_zdFreeSet_measurable.standardBorel

/-- 见证作用的移位置换（每个方向一个）。 -/
def rb_zdWitnessPerm (w : Fin d → ℤ) : Equiv.Perm (rb_zdFreeSet d) :=
  Equiv.subtypeEquiv (rb_zdShift w).toEquiv fun x =>
    (rb_zdShift_mem_freeSet_iff w).symm

@[simp] theorem rb_zdWitnessPerm_coe (w : Fin d → ℤ) (x : rb_zdFreeSet d) :
    (rb_zdWitnessPerm w x : (Fin d → ℤ) → Bool) = rb_zdShift w x := rfl

/-- §3 见证 ℤ^d-作用：自由部分上的移位。 -/
noncomputable def rb_zdWitnessAction (d : ℕ) : ZdAction d (rb_zdFreeSet d) where
  act := rb_zdWitnessPerm
  act_zero := by
    refine Equiv.ext fun x => Subtype.ext ?_
    show rb_zdShift 0 (x : (Fin d → ℤ) → Bool) = x
    simp
  act_add a b := by
    refine Equiv.ext fun x => Subtype.ext ?_
    show rb_zdShift (a + b) (x : (Fin d → ℤ) → Bool) = rb_zdShift a (rb_zdShift b x)
    exact rb_zdShift_add a b x
  measurable_act w := by
    apply Continuous.measurable
    refine Continuous.congr
      (Continuous.subtype_mk ((rb_zdShift w).continuous.comp continuous_subtype_val)
        fun x => rb_zdShift_mem_freeSet w x.2) fun x => Subtype.ext rfl
  free := by
    intro w hw x hcon
    exact x.2 w hw (by
      have h := congrArg Subtype.val hcon
      simpa using h)
  f := MeasureTheory.embeddingReal _
  measurable_f := MeasureTheory.measurable_embeddingReal _
  injective_f := (MeasureTheory.measurableEmbedding_embeddingReal _).injective

/-- 见证空间非空：单点支撑序列无周期。 -/
instance rb_zdWitness_nonempty : Nonempty (rb_zdFreeSet d) :=
  ⟨⟨fun i => decide (i = 0), fun w hw hcon => by
    have h0 := congrFun hcon 0
    simp [hw] at h0⟩⟩

/-- Pi 拓扑的柱集基：非空开集含一个有限坐标柱集。 -/
theorem rb_zd_exists_cylinder_subset {U : Set ((Fin d → ℤ) → Bool)}
    (hU : IsOpen U) {x : (Fin d → ℤ) → Bool} (hx : x ∈ U) :
    ∃ F : Finset (Fin d → ℤ), {y | ∀ i ∈ F, y i = x i} ⊆ U := by
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨F, fun y hy => hsub ?_⟩
  simp only [Set.mem_pi, Finset.mem_coe]
  exact fun i hi => hy i hi ▸ (hu i hi).2

/-- w ≠ 0 时 ℤ^d 无限（n ↦ n • w 单射）。 -/
theorem rb_zd_infinite {w : Fin d → ℤ} (hw : w ≠ 0) :
    Infinite (Fin d → ℤ) := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h
    exact hw (funext fun i => by simpa using not_exists.mp h i)
  refine Infinite.of_injective (fun n : ℤ => n • w) ?_
  intro a b hab
  have h := congrFun hab i
  simp only [Pi.smul_apply, smul_eq_mul] at h
  exact mul_right_cancel₀ hi h

/-- 周期点集无处稠密：柱集里总能改远处两坐标破坏周期性。 -/
theorem rb_zd_isNowhereDense_fixed {w : Fin d → ℤ} (hw : w ≠ 0) :
    IsNowhereDense {x : (Fin d → ℤ) → Bool | rb_zdShift w x = x} := by
  haveI := rb_zd_infinite hw
  have hclosed : IsClosed {x : (Fin d → ℤ) → Bool | rb_zdShift w x = x} :=
    isClosed_eq (rb_zdShift w).continuous continuous_id
  rw [IsNowhereDense, hclosed.closure_eq]
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨F, hF⟩ := rb_zd_exists_cylinder_subset isOpen_interior hy
  obtain ⟨i, -, hiF, hinF⟩ :
      ∃ i, i ∈ (Set.univ : Set (Fin d → ℤ)) ∧ i ∉ F ∧ i + w ∉ F := by
    obtain ⟨i, hi⟩ := (F ∪ F.image (· - w)).exists_notMem (α := Fin d → ℤ)
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hi
    exact ⟨i, mem_univ i, hi.1, fun h => hi.2 (i + w) h (by abel)⟩
  set z := Function.update (Function.update y i true) (i + w) false with hz
  have hzF : z ∈ {u | ∀ j ∈ F, u j = y j} := by
    intro j hj
    rw [hz, Function.update_of_ne (show j ≠ i + w from fun h => hinF (h ▸ hj)),
      Function.update_of_ne (show j ≠ i from fun h => hiF (h ▸ hj))]
  have hzfix := hF hzF
  have hzi : z (i + w) = z i := congrFun (interior_subset hzfix) i
  rw [hz, Function.update_self,
    Function.update_of_ne (show i ≠ i + w from fun h => hw (by
      have := congrArg (· - i) h; simpa using this.symm)),
    Function.update_self] at hzi
  exact Bool.false_ne_true hzi

/-- 自由部分余贫。 -/
theorem rb_zdFreeSet_compl_meagre : IsMeagre (rb_zdFreeSet d)ᶜ := by
  have h : (rb_zdFreeSet d)ᶜ
      = ⋃ w : {w : Fin d → ℤ // w ≠ 0}, {x | rb_zdShift w x = x} := by
    ext x
    simp [rb_zdFreeSet, not_forall]
  rw [h]
  exact isMeagre_iUnion fun w =>
    (rb_zd_isNowhereDense_fixed w.2).isMeagre

theorem rb_zdFreeSet_not_meagre :
    ¬ IsMeagre (rb_zdFreeSet d) := by
  intro h
  have huniv : IsMeagre (Set.univ : Set ((Fin d → ℤ) → Bool)) := by
    have h2 := h.union rb_zdFreeSet_compl_meagre
    rwa [Set.union_compl_self] at h2
  exact not_isMeagre_of_isOpen isOpen_univ ⟨fun _ => false, mem_univ _⟩ huniv


/-- 二分引理（ℤ^d 版）：被 shift^(p•v)（p ≥ 1、v ≠ 0）不变的可测集
或贫或余贫。仿 rb_dichotomy：柱集沿 m p v 方向远移，
v 的非零坐标保证有限坐标集可移开。 -/
theorem rb_zd_dichotomy {A : Set ((Fin d → ℤ) → Bool)} (hA : MeasurableSet A)
    {v : Fin d → ℤ} (hv : v ≠ 0) {p : ℕ} (hp : 0 < p)
    (hinv : ∀ x, x ∈ A ↔ rb_zdShift ((p : ℤ) • v) x ∈ A) :
    IsMeagre A ∨ IsMeagre Aᶜ := by
  by_cases hmeagre : IsMeagre A
  · exact Or.inl hmeagre
  right
  obtain ⟨U, hUopen, hAU⟩ := hA.residualEq_isOpen
  obtain ⟨x₀, hx₀⟩ : U.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply hmeagre
    rw [IsMeagre]
    filter_upwards [hAU] with x hx
    simp [hne] at hx
    exact hx
  obtain ⟨F, hF⟩ := rb_zd_exists_cylinder_subset hUopen hx₀
  -- 不变性迭代到 shift^((m p) • v)
  have hinv_pow : ∀ (m : ℕ) (x : (Fin d → ℤ) → Bool),
      x ∈ A ↔ rb_zdShift (((m : ℤ) * (p : ℤ)) • v) x ∈ A := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have e : (((m + 1 : ℕ) : ℤ) * (p : ℤ)) • v
          = (p : ℤ) • v + ((m : ℤ) * (p : ℤ)) • v := by
        rw [← add_smul]; congr 1; push_cast; ring
      rw [e, rb_zdShift_add]
      exact (ih x).trans (hinv _)
  set V := ⋃ m : ℕ, rb_zdShift (((m : ℤ) * (p : ℤ)) • v) '' U with hV
  have hVopen : IsOpen V :=
    isOpen_iUnion fun m => (rb_zdShift _).isOpenMap U hUopen
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra h
    exact hv (funext fun i => by simpa using not_exists.mp h i)
  -- V 稠密：任一柱集可与某个远移的 U 柱集相容
  have hVdense : Dense V := by
    rw [dense_iff_inter_open]
    intro W hWopen ⟨y₀, hy₀⟩
    obtain ⟨G, hG⟩ := rb_zd_exists_cylinder_subset hWopen hy₀
    set m := (∑ q ∈ F ×ˢ G, ((q.1 - q.2) i₀).natAbs) + 1 with hm
    set s : Fin d → ℤ := ((m : ℤ) * (p : ℤ)) • v with hs
    have hfar : ∀ i ∈ F, ∀ j ∈ G, i - s ≠ j := by
      intro i hi j hj hcon
      have hdiff : i - j = s := by rw [← hcon]; abel
      have hcoord := congrFun hdiff i₀
      simp only [Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul] at hcoord
      have hle : ((i - j) i₀).natAbs
          ≤ ∑ q ∈ F ×ˢ G, ((q.1 - q.2) i₀).natAbs :=
        Finset.single_le_sum (s := F ×ˢ G) (a := (i, j))
          (f := fun q : (Fin d → ℤ) × (Fin d → ℤ) => ((q.1 - q.2) i₀).natAbs)
          (fun q _ => Nat.zero_le _) (Finset.mem_product.mpr ⟨hi, hj⟩)
      have hnat : ((i - j) i₀).natAbs = m * p * (v i₀).natAbs := by
        show (i i₀ - j i₀).natAbs = _
        rw [hcoord]
        simp [Int.natAbs_mul]
      have hvabs : 1 ≤ (v i₀).natAbs := Int.natAbs_pos.mpr hi₀
      have hge : m ≤ m * p * (v i₀).natAbs := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_right m (Nat.mul_pos hp (by omega))
      omega
    set z : (Fin d → ℤ) → Bool := fun i =>
      if ∃ i₁ ∈ F, i = i₁ - s then x₀ (i + s)
      else if i ∈ G then y₀ i else false with hz
    have hzW : z ∈ W := by
      apply hG
      intro j hj
      rw [hz]
      show (if ∃ i₁ ∈ F, j = i₁ - s then x₀ (j + s)
        else if j ∈ G then y₀ j else false) = y₀ j
      have hnot : ¬ ∃ i₁ ∈ F, j = i₁ - s := by
        rintro ⟨i₁, hi₁, hji⟩
        exact hfar i₁ hi₁ j hj hji.symm
      rw [if_neg hnot, if_pos hj]
    have hzV : z ∈ V := by
      rw [hV]
      refine mem_iUnion.mpr ⟨m, rb_zdShift (-s) z, ?_, ?_⟩
      · apply hF
        intro i hi
        show rb_zdShift (-s) z i = x₀ i
        rw [rb_zdShift_apply, hz]
        show (if ∃ i₁ ∈ F, i + -s = i₁ - s then x₀ (i + -s + s)
            else if i + -s ∈ G then y₀ (i + -s) else false) = x₀ i
        have hcond : ∃ i₁ ∈ F, i + -s = i₁ - s := ⟨i, hi, by abel⟩
        rw [if_pos hcond]
        congr 1; abel
      · rw [← rb_zdShift_add]
        simp [hs]
    exact ⟨z, hzW, hzV⟩
  -- V \ A 贫
  have hpieces : ∀ m : ℕ,
      IsMeagre (rb_zdShift (((m : ℤ) * (p : ℤ)) • v) '' U \ A) := by
    intro m
    have hcompl : IsMeagre
        (rb_zdShift (((m : ℤ) * (p : ℤ)) • v) '' {x | x ∈ A ↔ x ∈ U})ᶜ := by
      have heq : (rb_zdShift (((m : ℤ) * (p : ℤ)) • v)
            '' {x | x ∈ A ↔ x ∈ U})ᶜ
          = rb_zdShift (-(((m : ℤ) * (p : ℤ)) • v))
            ⁻¹' {x | x ∈ A ↔ x ∈ U}ᶜ := by
        ext y
        simp only [mem_compl_iff, mem_image, mem_preimage]
        constructor
        · intro hy hyE
          apply hy
          exact ⟨rb_zdShift (-(((m : ℤ) * (p : ℤ)) • v)) y, hyE, by
            rw [← rb_zdShift_add]; simp⟩
        · rintro hy ⟨u, huE, rfl⟩
          apply hy
          rw [← rb_zdShift_add]
          simpa using huE
      rw [heq]
      refine IsMeagre.preimage_of_isOpenMap (rb_zdShift _).continuous
        (rb_zdShift _).isOpenMap ?_
      rw [IsMeagre, compl_compl]
      exact hAU
    refine IsMeagre.mono ?_ hcompl
    rintro y ⟨⟨u, huU, rfl⟩, hyA⟩ hyE
    obtain ⟨u', hu'E, hu'eq⟩ := hyE
    have huu : u' = u := (rb_zdShift _).injective hu'eq
    subst huu
    exact hyA ((hinv_pow m u').mp (hu'E.mpr huU))
  have hVA : IsMeagre (V \ A) := by
    refine IsMeagre.mono ?_ (isMeagre_iUnion hpieces)
    intro y hy
    obtain ⟨hyV, hyA⟩ := hy
    rw [hV] at hyV
    obtain ⟨m, hym⟩ := mem_iUnion.mp hyV
    exact mem_iUnion.mpr ⟨m, hym, hyA⟩
  apply IsMeagre.mono _ ((show IsMeagre Vᶜ from by
    rw [IsMeagre, compl_compl]
    exact residual_of_dense_open hVopen hVdense).union hVA)
  intro y hy
  by_cases hyV : y ∈ V
  · exact Or.inr ⟨hyV, hy⟩
  · exact Or.inl hyV


/-- 主结论（ℤ^d 版）：见证作用的子作用有按周期分划，则 1 ∈ periods E。
仿 rb_witness_period_one，相位平移沿 v、二分沿 p • v。 -/
theorem rb_zd_witness_period_one {v : Fin d → ℤ} (hv : v ≠ 0)
    {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) :
    PeriodPartition ((rb_zdWitnessAction d).subAction hv) E →
      1 ∈ periods E := by
  intro hpart
  by_contra h1
  obtain ⟨Y, hYpc, -, hcover⟩ := hpart
  -- 子作用迭代的坐标公式
  have hSpowcoe : ∀ (n : ℤ) (y : rb_zdFreeSet d),
      ((((rb_zdWitnessAction d).subAction hv).S ^ n) y
        : (Fin d → ℤ) → Bool) = rb_zdShift (n • v) y := by
    intro n y
    rw [(rb_zdWitnessAction d).subAction_iter hv n y]
    rfl
  have hScoe : ∀ y : rb_zdFreeSet d,
      (((rb_zdWitnessAction d).subAction hv).S y
        : (Fin d → ℤ) → Bool) = rb_zdShift v y := fun y => rfl
  have hSsymmcoe : ∀ y : rb_zdFreeSet d,
      (((rb_zdWitnessAction d).subAction hv).S.symm y
        : (Fin d → ℤ) → Bool) = rb_zdShift (-v) y := by
    intro y
    apply (rb_zdShift v).injective
    calc rb_zdShift v
          (((rb_zdWitnessAction d).subAction hv).S.symm y
            : (Fin d → ℤ) → Bool)
        = ((((rb_zdWitnessAction d).subAction hv).S
            (((rb_zdWitnessAction d).subAction hv).S.symm y))
            : (Fin d → ℤ) → Bool) := rfl
      _ = (y : (Fin d → ℤ) → Bool) := by
          rw [Equiv.apply_symm_apply]
      _ = rb_zdShift v (rb_zdShift (-v) y) := by
          rw [← rb_zdShift_add]; simp
  have hunion : (⋃ p ∈ periods E, Subtype.val '' Y p) = rb_zdFreeSet d := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, -, y, -, rfl⟩ := mem_iUnion₂.mp hx
      exact y.2
    · intro hx
      obtain ⟨p, hp, hy⟩ := hcover ⟨x, hx⟩
      exact mem_biUnion hp ⟨⟨x, hx⟩, hy, rfl⟩
  have hnonmeagre : ¬ IsMeagre (⋃ p ∈ periods E, Subtype.val '' Y p) := by
    rw [hunion]; exact rb_zdFreeSet_not_meagre
  obtain ⟨p, hp, hpnon⟩ := exists_of_not_isMeagre_biUnion
    (periods E).finite_toSet.countable hnonmeagre
  have hppos : 0 < p := by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.le_findGreatest
      (Fintype.card_pos_iff.mpr ⟨u⟩) (fun n _ => one_dvd n)
  have hp1 : p ≠ 1 := fun h => h1 (h ▸ hp)
  obtain ⟨hYinv, hYmeas, a, hameas, ha⟩ := hYpc p hp
  set B : ZMod p → Set ((Fin d → ℤ) → Bool) :=
    fun r => Subtype.val '' (Y p ∩ a ⁻¹' {r}) with hB
  have hBunion : Subtype.val '' Y p
      = ⋃ r ∈ (Set.univ : Set (ZMod p)), B r := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_biUnion (mem_univ (a y)) ⟨y, ⟨hy, rfl⟩, rfl⟩
    · intro hx
      obtain ⟨r, -, y, ⟨hy, -⟩, rfl⟩ := mem_iUnion₂.mp hx
      exact ⟨y, hy, rfl⟩
  haveI : NeZero p := ⟨hppos.ne'⟩
  obtain ⟨r, -, hrnon⟩ := exists_of_not_isMeagre_biUnion Set.countable_univ
    (hBunion ▸ hpnon)
  have ha_pow : ∀ (m : ℕ) (y : rb_zdFreeSet d), y ∈ Y p →
      a ((((rb_zdWitnessAction d).subAction hv).S ^ (m : ℤ)) y)
        = a y + (m : ZMod p) := by
    intro m
    induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      have e : ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) := by push_cast; ring
      have hstep : (((rb_zdWitnessAction d).subAction hv).S
            ^ ((m + 1 : ℕ) : ℤ)) y
          = ((rb_zdWitnessAction d).subAction hv).S
            ((((rb_zdWitnessAction d).subAction hv).S ^ (m : ℤ)) y) := by
        rw [e, zpow_add, zpow_one]; rfl
      rw [hstep, ha _
        ((((rb_zdWitnessAction d).subAction hv).invariant_iter
          hYinv (m : ℤ) y).mp hy), ih y hy]
      push_cast; ring
  have ha_p : ∀ y : rb_zdFreeSet d, y ∈ Y p →
      a ((((rb_zdWitnessAction d).subAction hv).S ^ (p : ℤ)) y) = a y := by
    intro y hy
    rw [ha_pow p y hy]
    simp
  have hBmeas : ∀ r, MeasurableSet (B r) := fun r =>
    (MeasurableEmbedding.subtype_coe
      rb_zdFreeSet_measurable).measurableSet_image.mpr
      (hYmeas.inter (hameas r))
  -- B r 被 shift^(p•v) 不变
  have hBinv : ∀ x, x ∈ B r ↔ rb_zdShift ((p : ℤ) • v) x ∈ B r := by
    intro x
    constructor
    · rintro ⟨y, ⟨hy, hay⟩, rfl⟩
      refine ⟨(((rb_zdWitnessAction d).subAction hv).S ^ (p : ℤ)) y,
        ⟨(((rb_zdWitnessAction d).subAction hv).invariant_iter
          hYinv (p : ℤ) y).mp hy, ?_⟩, hSpowcoe (p : ℤ) y⟩
      rw [mem_preimage, mem_singleton_iff, ha_p y hy]
      exact hay
    · rintro ⟨y, ⟨hy, hay⟩, hyx⟩
      set z := (((rb_zdWitnessAction d).subAction hv).S ^ (-(p : ℤ))) y
        with hz
      have hzY : z ∈ Y p :=
        (((rb_zdWitnessAction d).subAction hv).invariant_iter
          hYinv (-(p : ℤ)) y).mp hy
      have hSpz : (((rb_zdWitnessAction d).subAction hv).S ^ (p : ℤ)) z
          = y := by
        rw [hz]
        show ((((rb_zdWitnessAction d).subAction hv).S ^ (p : ℤ)
          * ((rb_zdWitnessAction d).subAction hv).S ^ (-(p : ℤ))) y) = y
        rw [← zpow_add]; simp
      refine ⟨z, ⟨hzY, ?_⟩, ?_⟩
      · rw [mem_preimage, mem_singleton_iff] at hay ⊢
        have h2 := ha_p z hzY
        rw [hSpz] at h2
        rw [← h2]; exact hay
      · show ((z : rb_zdFreeSet d) : (Fin d → ℤ) → Bool) = x
        rw [hz, hSpowcoe, hyx, ← rb_zdShift_add]
        simp [neg_smul]
  have hBcompl : IsMeagre (B r)ᶜ := by
    rcases rb_zd_dichotomy (hBmeas r) hv hppos hBinv with h | h
    · exact absurd h hrnon
    · exact h
  -- shift^v 把 B r 送到 B (r+1)
  have hphase1 : ∀ x, x ∈ B r ↔ rb_zdShift v x ∈ B (r + 1) := by
    intro x
    constructor
    · rintro ⟨y, ⟨hy, hay⟩, rfl⟩
      refine ⟨((rb_zdWitnessAction d).subAction hv).S y,
        ⟨(hYinv y).mp hy, ?_⟩, hScoe y⟩
      rw [mem_preimage, mem_singleton_iff, ha y hy]
      rw [mem_preimage, mem_singleton_iff] at hay
      rw [hay]
    · rintro ⟨y, ⟨hy, hay⟩, hyx⟩
      have hsymmY : ((rb_zdWitnessAction d).subAction hv).S.symm y
          ∈ Y p := by
        have h := (((rb_zdWitnessAction d).subAction hv).invariant_iter
          hYinv (-1) y).mp hy
        rwa [zpow_neg_one] at h
      refine ⟨((rb_zdWitnessAction d).subAction hv).S.symm y,
        ⟨hsymmY, ?_⟩, ?_⟩
      · rw [mem_preimage, mem_singleton_iff] at hay ⊢
        have hstep := ha
          (((rb_zdWitnessAction d).subAction hv).S.symm y) hsymmY
        simp only [Equiv.Perm.coe_mul, Equiv.apply_symm_apply] at hstep
        rw [hay] at hstep
        exact add_right_cancel hstep.symm
      · show ((((rb_zdWitnessAction d).subAction hv).S.symm y
            : rb_zdFreeSet d) : (Fin d → ℤ) → Bool) = x
        rw [hSsymmcoe, hyx, ← rb_zdShift_add]
        simp
  have hB1compl : IsMeagre (B (r + 1))ᶜ := by
    have heq : (B (r + 1))ᶜ = rb_zdShift (-v) ⁻¹' (B r)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_preimage]
      refine (not_congr ?_).symm
      rw [hphase1 (rb_zdShift (-v) x), ← rb_zdShift_add]
      simp
    rw [heq]
    exact IsMeagre.preimage_of_isOpenMap (rb_zdShift _).continuous
      (rb_zdShift _).isOpenMap hBcompl
  have hr1 : r + 1 ≠ r := by
    intro h
    have h10 : (1 : ZMod p) = 0 := by
      have h' := congrArg (· - r) h
      simpa using h'
    have hdvd : p ∣ 1 := by
      have h'' : ((1 : ℕ) : ZMod p) = 0 := by exact_mod_cast h10
      exact (ZMod.natCast_eq_zero_iff 1 p).mp h''
    exact hp1 (Nat.dvd_one.mp hdvd)
  have huniv : IsMeagre (Set.univ : Set ((Fin d → ℤ) → Bool)) := by
    apply IsMeagre.mono _ (hBcompl.union hB1compl)
    intro x _
    by_cases hx : x ∈ B r
    · right
      obtain ⟨y, ⟨-, hay⟩, rfl⟩ := hx
      rintro ⟨y', ⟨-, hay'⟩, hy'⟩
      rw [mem_preimage, mem_singleton_iff] at hay hay'
      have hyy : y' = y := Subtype.ext hy'
      subst hyy
      rw [hay] at hay'
      exact hr1 hay'.symm
    · left; exact hx
  exact not_isMeagre_of_isOpen isOpen_univ ⟨fun _ => false, mem_univ _⟩ huniv

/-- 共线形状被一切（非空）自由 Borel ℤ^d-作用容许。 -/
def rb_collinearAdmissible (d : ℕ) (f0 v : Fin d → ℤ)
    (T : Finset ℤ) (k : ℕ) : Prop :=
  ∀ {X : Type*} [MeasurableSpace X] [Nonempty X] (A : ZdAction d X),
    ∃ c, rb_collinearColoring A f0 v T k c

/-- 普适判据（共线版）：容许 ⟺ 1 ∈ P(T,k)，与一维相同。
正向用 ℤ^d 见证作用子作用的 Baire 二分；
反向由一维普适判据给子作用染色。 -/
theorem rb_collinear_universal_criterion {f0 v : Fin d → ℤ} (hv : v ≠ 0)
    (hT : ShapeHyp T L) :
    rb_collinearAdmissible.{0} d f0 v T k ↔ 1 ∈ periods (Edge T L k) := by
  constructor
  · intro hadm
    obtain ⟨c, hc⟩ := hadm (X := rb_zdFreeSet d) (rb_zdWitnessAction d)
    obtain ⟨c', hc'⟩ := (rb_collinear_iff_poly _ hv).mp ⟨c, hc⟩
    obtain ⟨h, hh⟩ := (rb_coloring_iff_hom _ hT).mp ⟨c', hc'⟩
    exact rb_zd_witness_period_one hv _
      (rb_necessity _ _ h hh)
  · intro h1 X _ _ A
    obtain ⟨c, hc⟩ := (rb_universal_criterion hT).mpr h1 (A.subAction hv)
    exact (rb_collinear_iff_poly A hv).mpr ⟨c, hc⟩

/-- 普适阈值同 bThreshold T L：它是共线容许的最大 k。 -/
theorem rb_collinear_bThreshold_isGreatest {f0 v : Fin d → ℤ} (hv : v ≠ 0)
    (hT : ShapeHyp T L) :
    IsGreatest {k | rb_collinearAdmissible.{0} d f0 v T k}
      (bThreshold T L) := by
  have hset : {k | rb_collinearAdmissible.{0} d f0 v T k}
      = {k | rb_admissible.{0} T k} := by
    ext k
    exact (rb_collinear_universal_criterion hv hT).trans
      (rb_universal_criterion hT).symm
  rw [hset]
  exact rb_bThreshold_isGreatest hT

end Rb
