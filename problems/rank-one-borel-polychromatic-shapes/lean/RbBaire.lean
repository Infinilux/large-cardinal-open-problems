/-
§3 普适阈值的见证作用（Baire 纲版）。
原文用 Bernoulli 移位的全遍历性；Mathlib 无无穷乘积测度，
改用纲：移位在自由部分上拓扑混合，不变 Borel 集或贫或余贫。
论证在全空间 ℤ → Bool 上做，再经子类型像搬回自由部分，
免去子类型上的柱集与 Baire 空间论证。
-/
import RbStatement
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

namespace Rb

open Set Topology Filter

attribute [local instance] Classical.propDecidable

/-- 全空间上的移位同胚：(rb_shift n x) i = x (i + n)。 -/
def rb_shift (n : ℤ) : (ℤ → Bool) ≃ₜ (ℤ → Bool) where
  toFun x i := x (i + n)
  invFun x i := x (i - n)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  continuous_toFun := continuous_pi fun i => continuous_apply _
  continuous_invFun := continuous_pi fun i => continuous_apply _

@[simp] theorem rb_shift_apply (n : ℤ) (x : ℤ → Bool) (i : ℤ) :
    rb_shift n x i = x (i + n) := rfl

theorem rb_shift_add (m n : ℤ) (x : ℤ → Bool) :
    rb_shift (m + n) x = rb_shift m (rb_shift n x) := by
  funext i; simp [add_assoc]

@[simp] theorem rb_shift_zero (x : ℤ → Bool) : rb_shift 0 x = x := by
  funext i; simp

/-- 自由部分：无非零周期点的序列（即 ∀ n ≠ 0, (fun i => x (i+n)) ≠ x）。 -/
def rb_freeSet : Set (ℤ → Bool) :=
  {x | ∀ n : ℤ, n ≠ 0 → rb_shift n x ≠ x}

theorem rb_mem_freeSet {x : ℤ → Bool} :
    x ∈ rb_freeSet ↔ ∀ n : ℤ, n ≠ 0 → rb_shift n x ≠ x := Iff.rfl

/-- 移位保持自由部分。 -/
theorem rb_shift_mem_freeSet (n : ℤ) {x : ℤ → Bool} (hx : x ∈ rb_freeSet) :
    rb_shift n x ∈ rb_freeSet := by
  intro m hm hcon
  apply hx m hm
  funext i
  have hi := congrFun hcon (i - n)
  simp only [rb_shift_apply] at hi
  rw [show i - n + m + n = i + m by ring, show i - n + n = i by ring] at hi
  exact hi

theorem rb_shift_mem_freeSet_iff (n : ℤ) {x : ℤ → Bool} :
    rb_shift n x ∈ rb_freeSet ↔ x ∈ rb_freeSet :=
  ⟨fun h => by
    have h2 := rb_shift_mem_freeSet (-n) h
    rwa [← rb_shift_add, neg_add_cancel, rb_shift_zero] at h2,
   rb_shift_mem_freeSet n⟩

/-- 自由部分可测：周期点集是可数个闭集之并。 -/
theorem rb_freeSet_measurable : MeasurableSet rb_freeSet := by
  have h : rb_freeSet = ⋂ n : {n : ℤ // n ≠ 0}, {x | rb_shift n x ≠ x} := by
    ext x; simp [rb_freeSet]
  rw [h]
  refine MeasurableSet.iInter fun n => ?_
  exact (isClosed_eq (rb_shift n).continuous continuous_id).measurableSet.compl

instance : StandardBorelSpace rb_freeSet := rb_freeSet_measurable.standardBorel

/-- 见证作用的底层移位置换。 -/
def rb_witnessPerm : Equiv.Perm rb_freeSet :=
  Equiv.subtypeEquiv (rb_shift 1).toEquiv fun x =>
    (rb_shift_mem_freeSet_iff 1).symm

@[simp] theorem rb_witnessPerm_coe (x : rb_freeSet) :
    (rb_witnessPerm x : ℤ → Bool) = rb_shift 1 x := rfl

@[simp] theorem rb_witnessPerm_symm_coe (x : rb_freeSet) :
    (rb_witnessPerm.symm x : ℤ → Bool) = rb_shift (-1) x := by
  apply (rb_shift 1).injective
  rw [← rb_witnessPerm_coe, Equiv.apply_symm_apply, ← rb_shift_add]
  simp

/-- 迭代的坐标公式。 -/
theorem rb_witnessPerm_zpow_coe (n : ℤ) (x : rb_freeSet) :
    ((rb_witnessPerm ^ n) x : ℤ → Bool) = rb_shift n x := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · induction m with
    | zero => funext i; simp
    | succ m ih =>
      have e : ((rb_witnessPerm ^ ((m + 1 : ℕ) : ℤ)) x : ℤ → Bool)
          = rb_shift 1 (((rb_witnessPerm ^ (m : ℤ)) x : rb_freeSet) : ℤ → Bool) := by
        have h1 : ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) := by push_cast; ring
        rw [h1, zpow_add, zpow_one]
        exact rb_witnessPerm_coe _
      rw [e, ih, ← rb_shift_add]
      congr 1
      push_cast; ring
  · induction m with
    | zero => funext i; simp
    | succ m ih =>
      have e : ((rb_witnessPerm ^ (-((m + 1 : ℕ) : ℤ))) x : ℤ → Bool)
          = rb_shift (-1) (((rb_witnessPerm ^ (-(m : ℤ))) x : rb_freeSet) : ℤ → Bool) := by
        have h1 : (-((m + 1 : ℕ) : ℤ)) = (-1) + (-(m : ℤ)) := by push_cast; ring
        rw [h1, zpow_add]
        show ((rb_witnessPerm ^ (-1 : ℤ)) ((rb_witnessPerm ^ (-(m : ℤ))) x) : ℤ → Bool) = _
        rw [zpow_neg_one]
        exact rb_witnessPerm_symm_coe _
      rw [e, ih, ← rb_shift_add]
      congr 1
      push_cast; ring

/-- §3 见证作用：自由部分上的移位。 -/
noncomputable def rb_witnessAction : Action rb_freeSet where
  S := rb_witnessPerm
  measurable_S := by
    apply Continuous.measurable
    refine Continuous.congr
      (Continuous.subtype_mk ((rb_shift 1).continuous.comp continuous_subtype_val)
        fun x => rb_shift_mem_freeSet 1 x.2) fun x => Subtype.ext rfl
  measurable_Sinv := by
    apply Continuous.measurable
    refine Continuous.congr
      (Continuous.subtype_mk ((rb_shift (-1)).continuous.comp continuous_subtype_val)
        fun x => rb_shift_mem_freeSet (-1) x.2) fun x =>
      Subtype.ext (rb_witnessPerm_symm_coe x).symm
  free := by
    intro n hn x hcon
    exact x.2 n hn (by
      have h := congrArg Subtype.val hcon
      rw [rb_witnessPerm_zpow_coe] at h
      exact h)
  f := MeasureTheory.embeddingReal rb_freeSet
  measurable_f := MeasureTheory.measurable_embeddingReal _
  injective_f := (MeasureTheory.measurableEmbedding_embeddingReal _).injective

/-- Pi 拓扑的柱集基：非空开集含一个有限坐标柱集。 -/
theorem rb_exists_cylinder_subset {U : Set (ℤ → Bool)} (hU : IsOpen U)
    {x : ℤ → Bool} (hx : x ∈ U) :
    ∃ F : Finset ℤ, {y | ∀ i ∈ F, y i = x i} ⊆ U := by
  obtain ⟨F, u, hu, hsub⟩ := isOpen_pi_iff.mp hU x hx
  refine ⟨F, fun y hy => hsub ?_⟩
  simp only [Set.mem_pi, Finset.mem_coe]
  exact fun i hi => hy i hi ▸ (hu i hi).2

/-- 周期点集无处稠密：柱集里总能改远处两坐标破坏周期性。 -/
theorem rb_isNowhereDense_fixed {n : ℤ} (hn : n ≠ 0) :
    IsNowhereDense {x : ℤ → Bool | rb_shift n x = x} := by
  have hclosed : IsClosed {x : ℤ → Bool | rb_shift n x = x} :=
    isClosed_eq (rb_shift n).continuous continuous_id
  rw [IsNowhereDense, hclosed.closure_eq]
  refine eq_empty_of_forall_notMem fun y hy => ?_
  obtain ⟨F, hF⟩ := rb_exists_cylinder_subset isOpen_interior hy
  obtain ⟨i, -, hiF, hinF⟩ :
      ∃ i, i ∈ (Set.univ : Set ℤ) ∧ i ∉ F ∧ i + n ∉ F := by
    -- F ∪ (F - n) 有限而 ℤ 无限，取外面的点
    obtain ⟨i, hi⟩ := (F ∪ F.image (· - n)).exists_notMem (α := ℤ)
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hi
    exact ⟨i, mem_univ i, hi.1, fun h => hi.2 (i + n) h (by ring)⟩
  set z := Function.update (Function.update y i true) (i + n) false with hz
  have hzF : z ∈ {w | ∀ j ∈ F, w j = y j} := by
    intro j hj
    rw [hz, Function.update_of_ne (show j ≠ i + n from fun h => hinF (h ▸ hj)),
      Function.update_of_ne (show j ≠ i from fun h => hiF (h ▸ hj))]
  have hzfix := hF hzF
  have hzi : z (i + n) = z i := congrFun (interior_subset hzfix) i
  rw [hz, Function.update_self,
    Function.update_of_ne (show i ≠ i + n from fun h => hn (by omega : n = 0)),
    Function.update_self] at hzi
  exact Bool.false_ne_true hzi

/-- 自由部分余贫。 -/
theorem rb_freeSet_compl_meagre : IsMeagre rb_freeSetᶜ := by
  have h : rb_freeSetᶜ = ⋃ n : {n : ℤ // n ≠ 0}, {x | rb_shift n x = x} := by
    ext x
    simp [rb_freeSet, not_forall]
  rw [h]
  exact isMeagre_iUnion fun n =>
    (rb_isNowhereDense_fixed n.2).isMeagre

theorem rb_freeSet_not_meagre : ¬ IsMeagre rb_freeSet := by
  intro h
  have huniv : IsMeagre (Set.univ : Set (ℤ → Bool)) := by
    have := h.union rb_freeSet_compl_meagre
    rwa [Set.union_compl_self] at this
  exact not_isMeagre_of_isOpen isOpen_univ ⟨fun _ => false, mem_univ _⟩ huniv

/-- 二分引理（全空间版）：被 shift^p（p ≥ 1）不变的可测集或贫或余贫。
非贫则与某非空开集 U 残差等；U 的 shift^p 幂像之并稠密开，
且与 A 残差等，故 A 余贫。 -/
theorem rb_dichotomy {A : Set (ℤ → Bool)} (hA : MeasurableSet A)
    {p : ℕ} (hp : 0 < p)
    (hinv : ∀ x, x ∈ A ↔ rb_shift (p : ℤ) x ∈ A) :
    IsMeagre A ∨ IsMeagre Aᶜ := by
  by_cases hmeagre : IsMeagre A
  · exact Or.inl hmeagre
  right
  obtain ⟨U, hUopen, hAU⟩ := hA.residualEq_isOpen
  -- U 非空，否则 A 本身贫
  obtain ⟨x₀, hx₀⟩ : U.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply hmeagre
    rw [IsMeagre]
    filter_upwards [hAU] with x hx
    simp [hne] at hx
    exact hx
  obtain ⟨F, hF⟩ := rb_exists_cylinder_subset hUopen hx₀
  -- 不变性迭代到 shift^(mp)
  have hinv_pow : ∀ (m : ℕ) (x : ℤ → Bool),
      x ∈ A ↔ rb_shift ((m : ℤ) * p) x ∈ A := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have e : ((m + 1 : ℕ) : ℤ) * p = (p : ℤ) + (m : ℤ) * p := by push_cast; ring
      rw [e, rb_shift_add]
      exact (ih x).trans (hinv _)
  set V := ⋃ m : ℕ, rb_shift ((m : ℤ) * p) '' U with hV
  have hVopen : IsOpen V :=
    isOpen_iUnion fun m => (rb_shift _).isOpenMap U hUopen
  -- V 稠密：任一柱集可与某个远移的 U 柱集相容
  have hVdense : Dense V := by
    rw [dense_iff_inter_open]
    intro W hWopen ⟨y₀, hy₀⟩
    obtain ⟨G, hG⟩ := rb_exists_cylinder_subset hWopen hy₀
    set m := (∑ q ∈ F ×ˢ G, (q.1 - q.2).natAbs) + 1 with hm
    have hfar : ∀ i ∈ F, ∀ j ∈ G, i - (m : ℤ) * p ≠ j := by
      intro i hi j hj hcon
      have hle : (i - j).natAbs ≤ ∑ q ∈ F ×ˢ G, (q.1 - q.2).natAbs :=
        Finset.single_le_sum (s := F ×ˢ G) (a := (i, j))
          (f := fun q : ℤ × ℤ => (q.1 - q.2).natAbs)
          (fun q _ => Nat.zero_le _) (Finset.mem_product.mpr ⟨hi, hj⟩)
      have hmp : (m : ℤ) ≤ (m : ℤ) * p := by
        have h1p : (1 : ℤ) ≤ p := by exact_mod_cast hp
        exact le_mul_of_one_le_right (Nat.cast_nonneg m) h1p
      have h1 : i - j = (m : ℤ) * p := by omega
      have h2 : ((i - j).natAbs : ℤ) < m := by
        rw [hm]; push_cast; omega
      have h3 : (i - j) ≤ ((i - j).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]; exact le_abs_self _
      omega
    set z : ℤ → Bool := fun i =>
      if ∃ i₀ ∈ F, i = i₀ - (m : ℤ) * p then x₀ (i + (m : ℤ) * p)
      else if i ∈ G then y₀ i else false with hz
    have hzW : z ∈ W := by
      apply hG
      intro j hj
      rw [hz]
      show (if ∃ i₀ ∈ F, j = i₀ - (m : ℤ) * p then x₀ (j + (m : ℤ) * p)
        else if j ∈ G then y₀ j else false) = y₀ j
      have hnot : ¬ ∃ i₀ ∈ F, j = i₀ - (m : ℤ) * p := by
        rintro ⟨i₀, hi₀, rfl⟩; exact hfar i₀ hi₀ _ hj rfl
      rw [if_neg hnot, if_pos hj]
    have hzV : z ∈ V := by
      rw [hV]
      refine mem_iUnion.mpr ⟨m, rb_shift (-((m : ℤ) * p)) z, ?_, ?_⟩
      · apply hF
        intro i hi
        show rb_shift (-((m : ℤ) * p)) z i = x₀ i
        rw [rb_shift_apply, hz]
        show (if ∃ i₀ ∈ F, i + -((m : ℤ) * p) = i₀ - (m : ℤ) * p
            then x₀ (i + -((m : ℤ) * p) + (m : ℤ) * p)
            else if i + -((m : ℤ) * p) ∈ G then y₀ (i + -((m : ℤ) * p)) else false)
          = x₀ i
        have hcond : ∃ i₀ ∈ F, i + -((m : ℤ) * p) = i₀ - (m : ℤ) * p :=
          ⟨i, hi, by ring⟩
        rw [if_pos hcond]
        congr 1; ring
      · rw [← rb_shift_add]
        simp
    exact ⟨z, hzW, hzV⟩
  -- V \ A 贫：每片 shift^(mp) '' U \ A 含于残差集像的补
  have hpieces : ∀ m : ℕ, IsMeagre (rb_shift ((m : ℤ) * p) '' U \ A) := by
    intro m
    have hcompl : IsMeagre (rb_shift ((m : ℤ) * p) '' {x | x ∈ A ↔ x ∈ U})ᶜ := by
      have heq : (rb_shift ((m : ℤ) * p) '' {x | x ∈ A ↔ x ∈ U})ᶜ
          = rb_shift (-((m : ℤ) * p)) ⁻¹' {x | x ∈ A ↔ x ∈ U}ᶜ := by
        ext y
        simp only [mem_compl_iff, mem_image, mem_preimage]
        constructor
        · intro hy hyE
          apply hy
          exact ⟨rb_shift (-((m : ℤ) * p)) y, hyE, by
            rw [← rb_shift_add]; simp⟩
        · rintro hy ⟨u, huE, rfl⟩
          apply hy
          rw [← rb_shift_add]
          simpa using huE
      rw [heq]
      refine IsMeagre.preimage_of_isOpenMap (rb_shift _).continuous
        (rb_shift _).isOpenMap ?_
      rw [IsMeagre, compl_compl]
      exact hAU
    refine IsMeagre.mono ?_ hcompl
    rintro y ⟨⟨u, huU, rfl⟩, hyA⟩ hyE
    obtain ⟨u', hu'E, hu'eq⟩ := hyE
    have huu : u' = u := (rb_shift _).injective hu'eq
    subst huu
    exact hyA ((hinv_pow m u').mp (hu'E.mpr huU))
  have hVA : IsMeagre (V \ A) := by
    refine IsMeagre.mono ?_ (isMeagre_iUnion hpieces)
    intro y hy
    obtain ⟨hyV, hyA⟩ := hy
    rw [hV] at hyV
    obtain ⟨m, hym⟩ := mem_iUnion.mp hyV
    exact mem_iUnion.mpr ⟨m, hym, hyA⟩
  -- Aᶜ ⊆ Vᶜ ∪ (V \ A)，两片皆贫
  apply IsMeagre.mono _ ((show IsMeagre Vᶜ from by
    rw [IsMeagre, compl_compl]
    exact residual_of_dense_open hVopen hVdense).union hVA)
  intro y hy
  by_cases hyV : y ∈ V
  · exact Or.inr ⟨hyV, hy⟩
  · exact Or.inl hyV

/-- 主结论：见证作用有按周期分划，则 1 ∈ periods E。
否则某片的某相位类非贫，由二分引理余贫，
其 shift 平移是另一相位类、也余贫且与之不交，矛盾。 -/
theorem rb_witness_period_one {V : Type*} [Fintype V] [DecidableEq V]
    (E : V → V → Prop) :
    PeriodPartition rb_witnessAction E → 1 ∈ periods E := by
  intro hpart
  by_contra h1
  obtain ⟨Y, hYpc, -, hcover⟩ := hpart
  -- 各片在全空间中的像并起来是自由部分（余贫，故非贫）
  have hunion : (⋃ p ∈ periods E, Subtype.val '' Y p) = rb_freeSet := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, -, y, -, rfl⟩ := mem_iUnion₂.mp hx
      exact y.2
    · intro hx
      obtain ⟨p, hp, hy⟩ := hcover ⟨x, hx⟩
      exact mem_biUnion hp ⟨⟨x, hx⟩, hy, rfl⟩
  have hnonmeagre : ¬ IsMeagre (⋃ p ∈ periods E, Subtype.val '' Y p) := by
    rw [hunion]; exact rb_freeSet_not_meagre
  obtain ⟨p, hp, hpnon⟩ := exists_of_not_isMeagre_biUnion
    (periods E).finite_toSet.countable hnonmeagre
  -- p ≥ 1 且 p ≠ 1
  have hppos : 0 < p := by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    exact Nat.le_findGreatest
      (Fintype.card_pos_iff.mpr ⟨v⟩) (fun n _ => one_dvd n)
  have hp1 : p ≠ 1 := fun h => h1 (h ▸ hp)
  obtain ⟨hYinv, hYmeas, a, hameas, ha⟩ := hYpc p hp
  -- 相位类在全空间中的像
  set B : ZMod p → Set (ℤ → Bool) :=
    fun r => Subtype.val '' (Y p ∩ a ⁻¹' {r}) with hB
  have hBunion : Subtype.val '' Y p = ⋃ r ∈ (Set.univ : Set (ZMod p)), B r := by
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
  -- 相位迭代公式
  have ha_pow : ∀ (m : ℕ) (y : rb_freeSet), y ∈ Y p →
      a ((rb_witnessAction.S ^ (m : ℤ)) y) = a y + (m : ZMod p) := by
    intro m
    induction m with
    | zero => intro y _; simp
    | succ m ih =>
      intro y hy
      have e : ((m + 1 : ℕ) : ℤ) = 1 + (m : ℤ) := by push_cast; ring
      have hstep : (rb_witnessAction.S ^ ((m + 1 : ℕ) : ℤ)) y
          = rb_witnessAction.S ((rb_witnessAction.S ^ (m : ℤ)) y) := by
        rw [e, zpow_add, zpow_one]; rfl
      rw [hstep, ha _ ((rb_witnessAction.invariant_iter hYinv (m : ℤ) y).mp hy),
        ih y hy]
      push_cast; ring
  have ha_p : ∀ y : rb_freeSet, y ∈ Y p →
      a ((rb_witnessAction.S ^ (p : ℤ)) y) = a y := by
    intro y hy
    rw [ha_pow p y hy]
    simp
  have hBmeas : ∀ r, MeasurableSet (B r) := fun r =>
    (MeasurableEmbedding.subtype_coe rb_freeSet_measurable).measurableSet_image.mpr
      (hYmeas.inter (hameas r))
  -- B r 被 shift^p 不变
  have hBinv : ∀ x, x ∈ B r ↔ rb_shift (p : ℤ) x ∈ B r := by
    intro x
    constructor
    · rintro ⟨y, ⟨hy, hay⟩, rfl⟩
      refine ⟨(rb_witnessAction.S ^ (p : ℤ)) y,
        ⟨(rb_witnessAction.invariant_iter hYinv (p : ℤ) y).mp hy, ?_⟩, ?_⟩
      · rw [mem_preimage, mem_singleton_iff, ha_p y hy]
        exact hay
      · exact rb_witnessPerm_zpow_coe (p : ℤ) y
    · rintro ⟨y, ⟨hy, hay⟩, hyx⟩
      set z := (rb_witnessAction.S ^ (-(p : ℤ))) y with hz
      have hzY : z ∈ Y p :=
        (rb_witnessAction.invariant_iter hYinv (-(p : ℤ)) y).mp hy
      have hSpz : (rb_witnessAction.S ^ (p : ℤ)) z = y := by
        rw [hz]
        show ((rb_witnessAction.S ^ (p : ℤ) * rb_witnessAction.S ^ (-(p : ℤ))) y) = y
        rw [← zpow_add]; simp
      refine ⟨z, ⟨hzY, ?_⟩, ?_⟩
      · rw [mem_preimage, mem_singleton_iff] at hay ⊢
        have := ha_p z hzY
        rw [hSpz] at this
        rw [← this]; exact hay
      · have hcoe := rb_witnessPerm_zpow_coe (-(p : ℤ)) y
        show ((rb_witnessPerm ^ (-(p : ℤ))) y : ℤ → Bool) = x
        rw [hcoe, hyx, ← rb_shift_add]
        simp
  -- 二分：B r 余贫
  have hBcompl : IsMeagre (B r)ᶜ := by
    rcases rb_dichotomy (hBmeas r) hppos hBinv with h | h
    · exact absurd h hrnon
    · exact h
  -- shift 平移把 B r 送到 B (r+1)
  have hphase1 : ∀ x, x ∈ B r ↔ rb_shift 1 x ∈ B (r + 1) := by
    intro x
    constructor
    · rintro ⟨y, ⟨hy, hay⟩, rfl⟩
      refine ⟨rb_witnessAction.S y,
        ⟨(hYinv y).mp hy, ?_⟩, rb_witnessPerm_coe y⟩
      rw [mem_preimage, mem_singleton_iff, ha y hy]
      rw [mem_preimage, mem_singleton_iff] at hay
      rw [hay]
    · rintro ⟨y, ⟨hy, hay⟩, hyx⟩
      have hsymmY : rb_witnessAction.S.symm y ∈ Y p := by
        have h := (rb_witnessAction.invariant_iter hYinv (-1) y).mp hy
        rwa [zpow_neg_one] at h
      refine ⟨rb_witnessAction.S.symm y, ⟨hsymmY, ?_⟩, ?_⟩
      · rw [mem_preimage, mem_singleton_iff] at hay ⊢
        have hstep := ha (rb_witnessAction.S.symm y) hsymmY
        simp only [Equiv.Perm.coe_mul, Equiv.apply_symm_apply] at hstep
        rw [hay] at hstep
        exact add_right_cancel hstep.symm
      · have hcoe := rb_witnessPerm_symm_coe y
        show ((rb_witnessPerm.symm y) : ℤ → Bool) = x
        rw [hcoe, hyx, ← rb_shift_add]
        simp
  have hB1compl : IsMeagre (B (r + 1))ᶜ := by
    have heq : (B (r + 1))ᶜ = rb_shift (-1) ⁻¹' (B r)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_preimage]
      refine (not_congr ?_).symm
      rw [hphase1 (rb_shift (-1) x), ← rb_shift_add]
      simp
    rw [heq]
    exact IsMeagre.preimage_of_isOpenMap (rb_shift _).continuous
      (rb_shift _).isOpenMap hBcompl
  -- r + 1 ≠ r（p > 1），两相位类不交，补之并为全空间
  have hr1 : r + 1 ≠ r := by
    intro h
    have h10 : (1 : ZMod p) = 0 := by
      have h' := congrArg (· - r) h
      simpa using h'
    have hdvd : p ∣ 1 := by
      have h'' : ((1 : ℕ) : ZMod p) = 0 := by exact_mod_cast h10
      exact (ZMod.natCast_eq_zero_iff 1 p).mp h''
    exact hp1 (Nat.dvd_one.mp hdvd)
  have huniv : IsMeagre (Set.univ : Set (ℤ → Bool)) := by
    apply IsMeagre.mono _ (hBcompl.union hB1compl)
    intro x _
    by_cases hx : x ∈ B r
    · right
      obtain ⟨y, ⟨-, hay⟩, rfl⟩ := hx
      rintro ⟨y', ⟨-, hay'⟩, hy'⟩
      rw [mem_preimage, mem_singleton_iff] at hay hay'
      have : y' = y := Subtype.ext hy'
      subst this
      rw [hay] at hay'
      exact hr1 hay'.symm
    · left; exact hx
  exact not_isMeagre_of_isOpen isOpen_univ ⟨fun _ => false, mem_univ _⟩ huniv

end Rb
