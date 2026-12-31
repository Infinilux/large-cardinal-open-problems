/-
整题形式化：原文《A CH counterexample to countable generation of the
invariant σ-algebra implying periodicity》全部结论。

覆盖范围：
§1 选择引理 (P) 与对偶断言 (H)；
§2 子空间 `X` 上的 Borel 概率测度 `μX`（代表元乘积测度）、限制
   同胚 `T` 保测、无周期点；
§3 精确不变 σ-代数恰为底空间 Borel 集经投影 `π` 的拉回，
   且由可数族生成。

环境数据按原文取最弱抽象形式作为假设：`Y Z` 第二可数 Borel 空间，
`ν μ` 概率测度，`e : Z ≃ₜ Z` 保测且遍历，周期点集 `μ` 零测，
`ν` 单点零测；CH 以其在原文中实际用到的枚举形式进入：指标 `ι`
线性序、每初始段可数，`Y` 由 `ι` 双射枚举，截面零测的可测集
由 `ι` 枚举。原文具体模型 `Y = 2^ℕ`、`Z = 2^ℤ`、双边移位及其
遍历性、CH 的基数算术不另行实例化；其余论证全部证明，不留
核心结论作假设。测度构造经选择公理取代表元，故 `μX` 的定义
不可计算（测度本身在 Mathlib 中亦然），无伪造实例。
-/
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.Topology.Constructions
import Mathlib.Tactic

open MeasureTheory Set
open scoped symmDiff

namespace Isp

variable {Y Z ι : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
  [MeasurableSpace Y] [MeasurableSpace Z] [BorelSpace Y] [BorelSpace Z]
  [SecondCountableTopology Y] [SecondCountableTopology Z]
  [MeasurableSingletonClass Y] [LinearOrder ι]
  {ν : Measure Y} {μ : Measure Z} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {e : Z ≃ₜ Z}

/-- 截面 `N_y = {z | (y, z) ∈ N}`。 -/
def isp_sec (N : Set (Y × Z)) (y : Y) : Set Z := Prod.mk y ⁻¹' N

/-- 周期点：某非零次迭代回到自身。 -/
def isp_per (e : Z ≃ᵐ Z) (z : Z) : Prop := ∃ n : ℤ, n ≠ 0 ∧ (e.toEquiv ^ n) z = z

/-- 双边轨道 `{eⁿz | n ∈ ℤ}`。 -/
def isp_orb (e : Z ≃ᵐ Z) (z : Z) : Set Z := Set.range fun n : ℤ => (e.toEquiv ^ n) z

/-- 保测同胚的整数次迭代仍保测。 -/
theorem isp_pres_zpow {em : Z ≃ᵐ Z} (he : MeasurePreserving em μ μ) (n : ℤ) :
    MeasurePreserving ⇑(em.toEquiv ^ n) μ μ := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa [Equiv.Perm.coe_pow] using he.iterate k
  · have h : MeasurePreserving ⇑em.symm μ μ := MeasurePreserving.symm em he
    simpa [zpow_neg, zpow_natCast, ← inv_pow, Equiv.Perm.coe_pow] using h.iterate k

/-- 非周期点的整条轨道无周期点。 -/
theorem isp_orb_nonper {em : Z ≃ᵐ Z} {a w : Z} (ha : ¬ isp_per em a)
    (hw : w ∈ isp_orb em a) : ¬ isp_per em w := by
  obtain ⟨n, rfl⟩ := hw
  rintro ⟨m, hm, h⟩
  apply ha
  refine ⟨m, hm, (em.toEquiv ^ n).injective ?_⟩
  have hcomm : (em.toEquiv ^ n) ((em.toEquiv ^ m) a)
      = (em.toEquiv ^ m) ((em.toEquiv ^ n) a) := by
    simp [← Equiv.Perm.mul_apply, ← zpow_add, add_comm m n]
  rw [hcomm, h]

/-- §1 选择引理 (P)：CH 枚举假设下选 `z α` 并组装 `X`。 -/
theorem isp_exists_selection {em : Z ≃ᵐ Z} {y : ι → Y} {N : ι → Set (Y × Z)}
    (he : MeasurePreserving em μ μ)
    (hper : μ {z | isp_per em z} = 0)
    (hι : ∀ α : ι, {β : ι | β ≤ α}.Countable) (hy : Function.Bijective y)
    (hN : ∀ β y', μ (isp_sec (N β) y') = 0)
    (hNsurj : ∀ M : Set (Y × Z), MeasurableSet M →
      (∀ y', MeasurableSet (isp_sec M y') ∧ μ (isp_sec M y') = 0) → ∃ β, N β = M) :
    ∃ z : ι → Z, ∃ X : Set (Y × Z),
      (∀ α, ¬ isp_per em (z α)) ∧
      (∀ α, isp_sec X (y α) = isp_orb em (z α)) ∧
      (∀ y', ∃ a, isp_sec X y' = isp_orb em a ∧ ¬ isp_per em a) ∧
      ∀ M : Set (Y × Z), MeasurableSet M →
        (∀ y', MeasurableSet (isp_sec M y') ∧ μ (isp_sec M y') = 0) →
        {y' | (isp_sec X y' ∩ isp_sec M y').Nonempty}.Countable := by
  have key : ∀ α, ∃ a : Z, ¬ isp_per em a ∧
      ∀ β, β ≤ α → ∀ n : ℤ, (em.toEquiv ^ n) a ∉ isp_sec (N β) (y α) := by
    intro α
    set B := {z | isp_per em z} ∪
      ⋃ β ∈ {β | β ≤ α}, ⋃ n : ℤ, ⇑(em.toEquiv ^ n) ⁻¹' isp_sec (N β) (y α)
    have hB0 : μ B = 0 := by
      apply measure_union_null hper
      rw [measure_biUnion_null_iff (hι α)]
      intro β _
      rw [measure_iUnion_null_iff]
      intro n
      exact (isp_pres_zpow he n).preimage_null (hN β (y α))
    obtain ⟨a, ha⟩ : ∃ a, a ∉ B := by
      by_contra h
      push Not at h
      have : μ (univ : Set Z) ≤ μ B := measure_mono fun z _ => h z
      rw [hB0, measure_univ] at this
      exact one_ne_zero (le_antisymm this bot_le)
    refine ⟨a, fun hp => ha (Or.inl hp), fun β hβ n hn => ha (Or.inr ?_)⟩
    exact mem_biUnion hβ (mem_iUnion_of_mem n hn)
  choose z hz_per hz_av using key
  have hsec : ∀ α, isp_sec {p | ∃ α, ∃ n : ℤ, p = (y α, (em.toEquiv ^ n) (z α))} (y α)
      = isp_orb em (z α) := by
    intro α
    ext w
    constructor
    · rintro ⟨β, n, h⟩
      have hβα : β = α := hy.injective (Prod.ext_iff.1 h).1.symm
      exact ⟨n, by rw [← hβα]; exact (Prod.ext_iff.1 h).2.symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨α, n, rfl⟩
  refine ⟨z, {p | ∃ α, ∃ n : ℤ, p = (y α, (em.toEquiv ^ n) (z α))}, hz_per, hsec, ?_, ?_⟩
  · intro y'
    obtain ⟨α, rfl⟩ := hy.surjective y'
    exact ⟨z α, hsec α, hz_per α⟩
  · intro M hM hsecM
    obtain ⟨β, rfl⟩ := hNsurj M hM hsecM
    apply Countable.mono _ (((hι β).mono (s₁ := {α : ι | α < β})
      (fun α h => le_of_lt h)).image y)
    rintro y' ⟨w, hwX, hwN⟩
    obtain ⟨α, rfl⟩ := hy.surjective y'
    refine ⟨α, ?_, rfl⟩
    by_contra hαβ
    rw [hsec α] at hwX
    obtain ⟨n, rfl⟩ := hwX
    exact hz_av α β (le_of_not_gt hαβ) n hwN

/-- §1 对偶断言 (H)：截面正测而被 `X` 错过的纤维至多可数。 -/
theorem isp_H {em : Z ≃ᵐ Z} {X : Set (Y × Z)}
    (he : MeasurePreserving em μ μ) (herg : Ergodic em μ)
    (hX : ∀ y', ∃ a, isp_sec X y' = isp_orb em a)
    (hP : ∀ M : Set (Y × Z), MeasurableSet M →
      (∀ y', MeasurableSet (isp_sec M y') ∧ μ (isp_sec M y') = 0) →
      {y' | (isp_sec X y' ∩ isp_sec M y').Nonempty}.Countable)
    {C : Set (Y × Z)} (hC : MeasurableSet C) :
    {y' | 0 < μ (isp_sec C y') ∧ isp_sec X y' ∩ isp_sec C y' = ∅}.Countable := by
  set D := {y' | 0 < μ (isp_sec C y')}
  have hD : MeasurableSet D :=
    measurable_measure_prodMk_left hC (measurableSet_Ioi)
  -- 原文的 `N = (D × Z) ∖ ⋃ₙ (id × S)⁻ⁿ C`。
  set N := (D ×ˢ univ) \ ⋃ n : ℤ, (fun p : Y × Z => (p.1, (em.toEquiv ^ n) p.2)) ⁻¹' C
  have hNmeas : MeasurableSet N :=
    (hD.prod MeasurableSet.univ).diff (MeasurableSet.iUnion fun n =>
      hC.preimage (measurable_fst.prodMk
        ((isp_pres_zpow he n).measurable.comp measurable_snd)))
  have hsecN : ∀ y', MeasurableSet (isp_sec N y') ∧ μ (isp_sec N y') = 0 := by
    intro y'
    refine ⟨hNmeas.preimage measurable_prodMk_left, ?_⟩
    by_cases hy : y' ∈ D
    · -- 截面为不变集 `G = ⋃ₙ S⁻ⁿ(C_y)` 的补；`μ G > 0` 且遍历给出 `μ G = 1`。
      set F := isp_sec C y'
      set G := ⋃ n : ℤ, ⇑(em.toEquiv ^ n) ⁻¹' F
      have hF : MeasurableSet F := hC.preimage measurable_prodMk_left
      have hG : MeasurableSet G := MeasurableSet.iUnion fun n =>
        hF.preimage (isp_pres_zpow he n).measurable
      have hsec_eq : isp_sec N y' = Gᶜ := by
        ext w
        simp only [isp_sec, N, mem_preimage, mem_sdiff, mem_prod, mem_univ, and_true,
          mem_iUnion, not_exists, mem_compl_iff, G, F]
        constructor
        · rintro ⟨-, h⟩ n hn
          exact h n hn
        · intro h
          exact ⟨hy, fun n hn => h n hn⟩
      have hinv : ⇑em ⁻¹' G = G := by
        have h1 : ⇑em ⁻¹' G = ⋃ n : ℤ, ⇑(em.toEquiv ^ (n + 1)) ⁻¹' F := by
          rw [preimage_iUnion]
          apply iUnion_congr
          intro n
          ext w
          simp only [mem_preimage, G]
          rw [zpow_add_one, Equiv.Perm.mul_apply]
          rfl
        rw [h1]
        exact (Equiv.addRight (1 : ℤ)).surjective.iUnion_comp
          (fun k => ⇑(em.toEquiv ^ k) ⁻¹' F)
      have hμG : μ G = 0 ∨ μ G = 1 :=
        herg.toPreErgodic.prob_eq_zero_or_one hG.nullMeasurableSet
          (measure_symmDiff_eq_zero_iff.mp (by rw [hinv]; simp))
      have hFG : F ⊆ G := by
        intro w hw
        exact mem_iUnion_of_mem 0 (by simpa using hw)
      have hpos : 0 < μ G := lt_of_lt_of_le hy (measure_mono hFG)
      have hG1 : μ G = 1 := hμG.resolve_left (ne_of_gt hpos)
      rw [hsec_eq, measure_compl hG (measure_ne_top μ G), hG1, measure_univ]
      simp
    · have : isp_sec N y' = ∅ := by
        ext w
        simp [isp_sec, N, hy]
      rw [this, measure_empty]
  apply Countable.mono _ (hP N hNmeas hsecN)
  rintro y' ⟨hypos, hdisj⟩
  obtain ⟨a, ha⟩ := hX y'
  refine ⟨a, ?_, ?_⟩
  · rw [ha]; exact ⟨0, by simp⟩
  · -- 轨道错过 `C_y` 则错过一切平移，故整条轨道含于 `N_y`。
    constructor
    · exact ⟨hypos, trivial⟩
    · simp only [mem_iUnion, mem_preimage, not_exists]
      intro n hn
      have hmem : (em.toEquiv ^ n) a ∈ isp_sec X y' := by
        rw [ha]; exact ⟨n, rfl⟩
      have : (em.toEquiv ^ n) a ∈ isp_sec X y' ∩ isp_sec C y' := ⟨hmem, hn⟩
      rw [hdisj] at this
      exact this

/-- 与 `X` 不交的可测集乘积测度为零（§2 的关键）。 -/
theorem isp_prod_eq_zero_of_disjoint {X : Set (Y × Z)}
    (hν : ∀ y', ν {y'} = 0)
    (hH : ∀ C : Set (Y × Z), MeasurableSet C →
      {y' | 0 < μ (isp_sec C y') ∧ isp_sec X y' ∩ isp_sec C y' = ∅}.Countable)
    {C : Set (Y × Z)} (hC : MeasurableSet C)
    (hdisj : ∀ y', isp_sec X y' ∩ isp_sec C y' = ∅) :
    (ν.prod μ) C = 0 := by
  haveI : NullSingletonClass ν := ⟨hν⟩
  have hDν : ν {y' | 0 < μ (isp_sec C y') ∧ isp_sec X y' ∩ isp_sec C y' = ∅} = 0 :=
    (hH C hC).measure_zero ν
  rw [Measure.prod_apply hC]
  rw [lintegral_eq_zero_iff (measurable_measure_prodMk_left hC)]
  have hae : ∀ᵐ y' ∂ν, μ (isp_sec C y') = 0 := by
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null _ hDν
    intro y' hy'
    simp only [mem_ofPred_eq, not_not] at hy' ⊢
    exact ⟨pos_iff_ne_zero.mpr hy', hdisj y'⟩
  exact hae

/-- 主定理：CH 枚举假设下，存在第二可数 Hausdorff 子空间 `X`、其上
Borel 概率测度与保测同胚 `T`，无周期点，精确不变 σ-代数恰为底
空间 Borel 集的拉回且可数生成。 -/
theorem isp_counterexample
    (hι : ∀ α : ι, {β : ι | β ≤ α}.Countable) (y : ι → Y) (hy : Function.Bijective y)
    (N : ι → Set (Y × Z)) (hN : ∀ β y', μ (isp_sec (N β) y') = 0)
    (hNsurj : ∀ M : Set (Y × Z), MeasurableSet M →
      (∀ y', MeasurableSet (isp_sec M y') ∧ μ (isp_sec M y') = 0) → ∃ β, N β = M)
    (he : MeasurePreserving e μ μ) (herg : Ergodic e μ)
    (hper : μ {z | isp_per e.toMeasurableEquiv z} = 0) (hν : ∀ y', ν {y'} = 0) :
    ∃ X : Set (Y × Z), ∃ μX : Measure X, ∃ T : X ≃ₜ X,
      IsProbabilityMeasure μX ∧ MeasurePreserving T μX μX ∧
      (∀ x : X, ¬ ∃ n : ℤ, n ≠ 0 ∧ (T.toEquiv ^ n) x = x) ∧
      (∀ A : Set X, MeasurableSet A ∧ T ⁻¹' A = A ↔
        ∃ B : Set Y, MeasurableSet B ∧ A = (fun x : X => x.1.1) ⁻¹' B) ∧
      ∃ 𝒢 : Set (Set X), 𝒢.Countable ∧
        (∀ A ∈ 𝒢, MeasurableSet A ∧ T ⁻¹' A = A) ∧
        ∀ A : Set X, MeasurableSet A → T ⁻¹' A = A →
          @MeasurableSet X (MeasurableSpace.generateFrom 𝒢) A := by
  set em := e.toMeasurableEquiv
  have he' : MeasurePreserving em μ μ := he
  have herg' : Ergodic em μ := herg
  obtain ⟨z, X, hz_per, hsec, hXorb, hP⟩ :=
    isp_exists_selection (em := em) he' hper hι hy hN hNsurj
  have hH : ∀ C : Set (Y × Z), MeasurableSet C →
      {y' | 0 < μ (isp_sec C y') ∧ isp_sec X y' ∩ isp_sec C y' = ∅}.Countable :=
    fun C hC => isp_H he' herg' (fun y' => let ⟨a, ha, _⟩ := hXorb y'; ⟨a, ha⟩) hP hC
  -- `X` 在 `U = id × e` 下双向不变，限制得同胚 `T`。
  have hXU : ∀ p ∈ X, (p.1, e p.2) ∈ X ∧ (p.1, e.symm p.2) ∈ X := by
    rintro ⟨y', w⟩ hp
    obtain ⟨α, rfl⟩ := hy.surjective y'
    have hw : w ∈ isp_orb em (z α) := hsec α ▸ hp
    obtain ⟨n, rfl⟩ := hw
    constructor <;> show _ ∈ isp_sec X (y α) <;> rw [hsec α]
    · exact ⟨n + 1, by show (em.toEquiv ^ (n + 1)) (z α) = e ((em.toEquiv ^ n) (z α)); rw [add_comm n 1, zpow_one_add, Equiv.Perm.mul_apply]; rfl⟩
    · exact ⟨n - 1, by show (em.toEquiv ^ (n - 1)) (z α) = e.symm ((em.toEquiv ^ n) (z α)); rw [show n - 1 = -1 + n by ring, zpow_add, Equiv.Perm.mul_apply]; rfl⟩
  set T : X ≃ₜ X :=
    { toFun := fun x => ⟨(x.1.1, e x.1.2), (hXU x.1 x.2).1⟩
      invFun := fun x => ⟨(x.1.1, e.symm x.1.2), (hXU x.1 x.2).2⟩
      left_inv := fun x => by ext <;> simp
      right_inv := fun x => by ext <;> simp
      continuous_toFun := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (e.continuous.comp (continuous_snd.comp continuous_subtype_val))) _
      continuous_invFun := Continuous.subtype_mk
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (e.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))) _ }
  have hTpow : ∀ (k : ℤ) (x : X),
      ((T.toEquiv ^ k) x).1 = (x.1.1, (em.toEquiv ^ k) x.1.2) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
      simp [zpow_add_one, Equiv.Perm.mul_apply, em, T]
    | pred k ih =>
      intro x
      rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
      simp [zpow_sub_one, Equiv.Perm.mul_apply, em, T]
  -- §2：代表元测度。迹相同则乘积测度相同。
  have hrep : ∀ A : Set X, MeasurableSet A →
      ∃ C : Set (Y × Z), MeasurableSet C ∧ (Subtype.val : X → Y × Z) ⁻¹' C = A :=
    fun A hA => MeasurableSpace.measurableSet_comap.mp hA
  choose rep hrep_meas hrep_eq using hrep
  have hwd : ∀ C₁ C₂ : Set (Y × Z), MeasurableSet C₁ → MeasurableSet C₂ →
      (Subtype.val : X → Y × Z) ⁻¹' C₁ = (Subtype.val : X → Y × Z) ⁻¹' C₂ → (ν.prod μ) C₁ = (ν.prod μ) C₂ := by
    intro C₁ C₂ hC₁ hC₂ htr
    apply measure_congr
    rw [← measure_symmDiff_eq_zero_iff]
    apply isp_prod_eq_zero_of_disjoint hν hH (hC₁.symmDiff hC₂)
    intro y'
    ext w
    simp only [isp_sec, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
    rintro ⟨hwX, hwΔ⟩
    have hmem : (⟨(y', w), hwX⟩ : X) ∈ (Subtype.val : X → Y × Z) ⁻¹' C₁ ↔
        (⟨(y', w), hwX⟩ : X) ∈ (Subtype.val : X → Y × Z) ⁻¹' C₂ := by rw [htr]
    simp only [mem_preimage] at hmem
    rw [mem_symmDiff] at hwΔ
    tauto
  set μX : Measure X := Measure.ofMeasurable (fun A hA => (ν.prod μ) (rep A hA))
    (by
      have h := hwd (rep ∅ MeasurableSet.empty) ∅ (hrep_meas _ _) MeasurableSet.empty
        (by rw [hrep_eq]; simp)
      simpa using h)
    (by
      intro A hA hd
      -- 不交化代表元：`D i = C i ∖ ⋃ j < i, C j`，迹不变、两两不交。
      set D := fun i => rep (A i) (hA i) \ ⋃ j ∈ {j | j < i}, rep (A j) (hA j)
      have hDmeas : ∀ i, MeasurableSet (D i) := fun i =>
        (hrep_meas _ _).diff (MeasurableSet.biUnion (Set.finite_Iio i).countable
          (fun j _ => hrep_meas _ _))
      have hDtrace : ∀ i, (Subtype.val : X → Y × Z) ⁻¹' D i = A i := by
        intro i
        ext x
        simp only [D, mem_preimage, mem_sdiff, mem_iUnion, mem_ofPred_eq, not_exists,
          not_and]
        constructor
        · rintro ⟨h1, -⟩
          have : x ∈ (Subtype.val : X → Y × Z) ⁻¹' rep (A i) (hA i) := h1
          rwa [hrep_eq] at this
        · intro hx
          refine ⟨?_, fun j hj hxj => ?_⟩
          · have : x ∈ (Subtype.val : X → Y × Z) ⁻¹' rep (A i) (hA i) := by rw [hrep_eq]; exact hx
            exact this
          · have hxj' : x ∈ A j := by
              have : x ∈ (Subtype.val : X → Y × Z) ⁻¹' rep (A j) (hA j) := hxj
              rwa [hrep_eq] at this
            exact Set.disjoint_left.mp (hd (ne_of_lt hj)) hxj' hx
      have hDdisj : Pairwise fun i k => Disjoint (D i) (D k) := by
        intro i k hik
        rcases lt_or_gt_of_ne hik with h | h
        · apply Set.disjoint_left.mpr
          rintro p ⟨hp1, -⟩ ⟨-, hp2⟩
          exact hp2 (mem_biUnion h hp1)
        · apply Set.disjoint_left.mpr
          rintro p ⟨-, hp2⟩ ⟨hp1, -⟩
          exact hp2 (mem_biUnion h hp1)
      have h1 : (ν.prod μ) (rep (⋃ i, A i) (MeasurableSet.iUnion hA))
          = (ν.prod μ) (⋃ i, D i) :=
        hwd _ _ (hrep_meas _ _) (MeasurableSet.iUnion hDmeas) (by
          rw [hrep_eq, preimage_iUnion]
          exact iUnion_congr fun i => (hDtrace i).symm)
      rw [h1, measure_iUnion hDdisj hDmeas]
      apply tsum_congr
      intro i
      exact hwd _ _ (hDmeas i) (hrep_meas _ _) (by rw [hDtrace, hrep_eq]))
  have hμX : ∀ C : Set (Y × Z), MeasurableSet C →
      μX ((Subtype.val : X → Y × Z) ⁻¹' C) = (ν.prod μ) C := by
    intro C hC
    rw [Measure.ofMeasurable_apply _ (hC.preimage measurable_subtype_coe)]
    exact hwd _ _ (hrep_meas _ _) hC (hrep_eq _ _)
  have hprob : IsProbabilityMeasure μX :=
    ⟨by
      have h := hμX univ MeasurableSet.univ
      simpa using h⟩
  -- `T` 保测。
  have hU : MeasurePreserving (Prod.map id e) (ν.prod μ) (ν.prod μ) :=
    ⟨measurable_id.prodMap e.measurable, by
      rw [← Measure.map_prod_map ν μ measurable_id e.measurable, Measure.map_id,
        he.map_eq]⟩
  have hTpres : MeasurePreserving T μX μX := by
    refine ⟨T.continuous.measurable, ?_⟩
    apply Measure.ext
    intro A hA
    obtain ⟨C, hC, hAC⟩ : ∃ C, MeasurableSet C ∧ (Subtype.val : X → Y × Z) ⁻¹' C = A :=
      ⟨rep A hA, hrep_meas A hA, hrep_eq A hA⟩
    rw [Measure.map_apply T.continuous.measurable hA, ← hAC]
    have hpre : T ⁻¹' ((Subtype.val : X → Y × Z) ⁻¹' C)
        = (Subtype.val : X → Y × Z) ⁻¹' (Prod.map id e ⁻¹' C) := rfl
    rw [hpre, hμX _ (hC.preimage (measurable_id.prodMap e.measurable)), hμX C hC,
      hU.measure_preimage hC.nullMeasurableSet]
  -- 无周期点。
  have hnoper : ∀ x : X, ¬ ∃ n : ℤ, n ≠ 0 ∧ (T.toEquiv ^ n) x = x := by
    rintro ⟨⟨y', w⟩, hx⟩ ⟨n, hn, h⟩
    obtain ⟨α, rfl⟩ := hy.surjective y'
    have hw : w ∈ isp_orb em (z α) := hsec α ▸ hx
    obtain ⟨m, rfl⟩ := hw
    apply isp_orb_nonper (hz_per α) (a := z α) ⟨m, rfl⟩
    refine ⟨n, hn, ?_⟩
    have hval := congrArg Subtype.val h
    rw [hTpow] at hval
    have hsnd := congrArg Prod.snd hval
    exact hsnd
  -- §3：不变集恰为拉回。
  have hchar : ∀ A : Set X, MeasurableSet A ∧ T ⁻¹' A = A ↔
      ∃ B : Set Y, MeasurableSet B ∧ A = (fun x : X => x.1.1) ⁻¹' B := by
    intro A
    constructor
    · rintro ⟨hA, hTA⟩
      obtain ⟨C, hC, hAC⟩ : ∃ C, MeasurableSet C ∧ (Subtype.val : X → Y × Z) ⁻¹' C = A :=
      ⟨rep A hA, hrep_meas A hA, hrep_eq A hA⟩
      -- `C ∆ U⁻¹C` 与 `X` 不交。
      have hC'disj : ∀ y', isp_sec X y' ∩
          isp_sec (C ∆ (Prod.map id e ⁻¹' C)) y' = ∅ := by
        intro y'
        ext w
        simp only [isp_sec, mem_inter_iff, mem_preimage, mem_empty_iff_false,
          iff_false]
        rintro ⟨hwX, hwΔ⟩
        set x : X := ⟨(y', w), hwX⟩
        have hxA : x ∈ A ↔ (y', w) ∈ C := by rw [← hAC]; rfl
        have hTxA : T x ∈ A ↔ (y', e w) ∈ C := by rw [← hAC]; rfl
        have hiff : T x ∈ A ↔ x ∈ A := by
          have := congrArg (fun s => x ∈ s) hTA
          simpa using this
        rw [mem_symmDiff] at hwΔ
        simp only [mem_preimage, Prod.map] at hwΔ
        tauto
      set E := {y' | 0 < μ (isp_sec (C ∆ (Prod.map id e ⁻¹' C)) y')}
      have hC'meas : MeasurableSet (C ∆ (Prod.map id e ⁻¹' C)) :=
        hC.symmDiff (hC.preimage (measurable_id.prodMap e.measurable))
      have hEcount : E.Countable := by
        apply Countable.mono _ (hH _ hC'meas)
        intro y' hy'
        exact ⟨hy', hC'disj y'⟩
      have hEmeas : MeasurableSet E :=
        measurable_measure_prodMk_left hC'meas measurableSet_Ioi
      set B₀ := {y' | μ (isp_sec C y') = 1}
      have hB₀meas : MeasurableSet B₀ :=
        measurable_measure_prodMk_left hC (measurableSet_singleton 1)
      -- `E` 外截面测度零一律。
      have h01 : ∀ y' ∉ E, μ (isp_sec C y') = 0 ∨ μ (isp_sec C y') = 1 := by
        intro y' hy'
        have hμ0 : μ (isp_sec C y' ∆ (⇑e ⁻¹' isp_sec C y')) = 0 := by
          have hsec_eq : isp_sec (C ∆ (Prod.map id e ⁻¹' C)) y'
              = isp_sec C y' ∆ (⇑e ⁻¹' isp_sec C y') := by
            ext w
            simp [isp_sec, symmDiff_def, Prod.map]
          rw [← hsec_eq]
          exact le_antisymm (not_lt.mp hy') bot_le
        have hae : ⇑e ⁻¹' isp_sec C y' =ᵐ[μ] isp_sec C y' :=
          measure_symmDiff_eq_zero_iff.mp (by rwa [symmDiff_comm])
        exact herg.toPreErgodic.prob_eq_zero_or_one
          (hC.preimage measurable_prodMk_left).nullMeasurableSet hae
      -- 原文的 `N = (C ∆ (B₀ × Z)) ∩ ((Y∖E) × Z)`，截面零测。
      set Nn := (C ∆ (B₀ ×ˢ univ)) ∩ (Eᶜ ×ˢ univ)
      have hNnmeas : MeasurableSet Nn :=
        (hC.symmDiff (hB₀meas.prod MeasurableSet.univ)).inter
          (hEmeas.compl.prod MeasurableSet.univ)
      have hsecNn : ∀ y', isp_sec Nn y' =
          if y' ∈ E then ∅ else if y' ∈ B₀ then (isp_sec C y')ᶜ else isp_sec C y' := by
        intro y'
        ext w
        by_cases hyE : y' ∈ E <;> by_cases hyB : y' ∈ B₀ <;>
          simp [isp_sec, Nn, symmDiff_def, hyE, hyB] <;> tauto
      have hNnsec : ∀ y', MeasurableSet (isp_sec Nn y') ∧ μ (isp_sec Nn y') = 0 := by
        intro y'
        refine ⟨hNnmeas.preimage measurable_prodMk_left, ?_⟩
        rw [hsecNn y']
        by_cases hyE : y' ∈ E
        · simp [hyE]
        · by_cases hyB : y' ∈ B₀
          · simp only [hyE, hyB, ite_false, ite_true]
            show μ ((Prod.mk y' ⁻¹' C)ᶜ) = 0
            rw [measure_compl (hC.preimage measurable_prodMk_left)
              (measure_ne_top μ _), show μ (Prod.mk y' ⁻¹' C) = 1 from hyB,
              measure_univ]
            simp
          · simp only [hyE, hyB, ite_false]
            exact (h01 y' hyE).resolve_right hyB
      set E' := {y' | (isp_sec X y' ∩ isp_sec Nn y').Nonempty}
      have hE'count : E'.Countable := hP Nn hNnmeas hNnsec
      set B := {y' | isp_sec X y' ⊆ isp_sec C y'}
      have hBB₀ : ∀ y' ∉ E ∪ E', (y' ∈ B ↔ y' ∈ B₀) := by
        intro y' hy'
        simp only [mem_union, not_or] at hy'
        obtain ⟨hyE, hyE'⟩ := hy'
        constructor
        · intro hyB
          by_contra hyB₀
          apply hyE'
          obtain ⟨a, ha, -⟩ := hXorb y'
          refine ⟨a, ?_, ?_⟩
          · rw [ha]; exact ⟨0, by simp⟩
          · rw [hsecNn y']
            simp only [hyE, hyB₀, ite_false]
            exact hyB (by rw [ha]; exact ⟨0, by simp⟩)
        · intro hyB₀ w hw
          by_contra hwC
          apply hyE'
          exact ⟨w, hw, by rw [hsecNn y']; simp [hyE, hyB₀, hwC]⟩
      have hBmeas : MeasurableSet B := by
        have hBeq : B = (B₀ \ (E ∪ E')) ∪ (B ∩ (E ∪ E')) := by
          ext y'
          by_cases hy' : y' ∈ E ∪ E'
          · simp [hy']
          · simp [hy', hBB₀ y' hy']
        rw [hBeq]
        exact (hB₀meas.diff (hEmeas.union hE'count.measurableSet)).union
          ((Countable.mono inter_subset_right (hEcount.union hE'count)).measurableSet)
      refine ⟨B, hBmeas, ?_⟩
      -- `A = π⁻¹ B`：截面是单条轨道，不变集或全含或全错过。
      have hpow : ∀ (k : ℤ) (x : X), (T.toEquiv ^ k) x ∈ A ↔ x ∈ A := by
        intro k
        induction k using Int.induction_on with
        | zero => intro x; simp
        | succ k ih =>
          intro x
          rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
          have := congrArg (fun s => x ∈ s) hTA
          simpa using this
        | pred k ih =>
          intro x
          rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
          have h1 : (T.toEquiv⁻¹) x ∈ A ↔ x ∈ A := by
            constructor
            · intro h
              have := congrArg (fun s => (T.toEquiv⁻¹) x ∈ s) hTA
              simp only [mem_preimage] at this
              rw [← this] at h
              simpa using h
            · intro h
              have := congrArg (fun s => (T.toEquiv⁻¹) x ∈ s) hTA
              simp only [mem_preimage] at this
              rw [← this]
              simpa using h
          exact h1
      ext ⟨⟨y', w⟩, hx⟩
      obtain ⟨α, rfl⟩ := hy.surjective y'
      have hw : w ∈ isp_orb em (z α) := hsec α ▸ hx
      obtain ⟨m, rfl⟩ := hw
      have hxA : (⟨(y α, (em.toEquiv ^ m) (z α)), hx⟩ : X) ∈ A ↔
          (y α, (em.toEquiv ^ m) (z α)) ∈ C := by rw [← hAC]; rfl
      simp only [mem_preimage]
      rw [hxA]
      constructor
      · intro hmem
        by_contra hyB
        obtain ⟨w', hw'X, hw'C⟩ := not_subset.mp hyB
        have hw' : w' ∈ isp_orb em (z α) := hsec α ▸ hw'X
        obtain ⟨n, rfl⟩ := hw'
        set x' : X := ⟨(y α, (em.toEquiv ^ n) (z α)), by
              show (em.toEquiv ^ n) (z α) ∈ isp_sec X (y α)
              rw [hsec α]; exact ⟨n, rfl⟩⟩
        have hx'eq : x' = (T.toEquiv ^ (n - m))
            ⟨(y α, (em.toEquiv ^ m) (z α)), hx⟩ := by
          apply Subtype.ext
          rw [hTpow]
          simp only []
          congr 1
          rw [← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel]
        have hx'A : x' ∈ A := by
          rw [hx'eq, hpow]
          exact (hxA).mpr hmem
        have : (y α, (em.toEquiv ^ n) (z α)) ∈ C := by
          have h2 : x' ∈ A ↔ (y α, (em.toEquiv ^ n) (z α)) ∈ C := by
            rw [← hAC]; rfl
          exact h2.mp hx'A
        exact hw'C this
      · intro hyB
        exact hyB (hsec α ▸ ⟨m, rfl⟩)
    · rintro ⟨B, hB, rfl⟩
      refine ⟨hB.preimage ((continuous_fst.comp continuous_subtype_val).measurable), ?_⟩
      ext x
      simp [T]
  refine ⟨X, μX, T, hprob, hTpres, hnoper, hchar, ?_⟩
  -- 可数生成：底空间可数生成集的拉回。
  set π : X → Y := fun x => x.1.1
  refine ⟨(fun B => π ⁻¹' B) '' MeasurableSpace.countableGeneratingSet Y,
    MeasurableSpace.countable_countableGeneratingSet.image _, ?_, ?_⟩
  · rintro A ⟨B, hB, rfl⟩
    have hBmeas : MeasurableSet B :=
      MeasurableSpace.measurableSet_countableGeneratingSet hB
    refine ⟨hBmeas.preimage ((continuous_fst.comp continuous_subtype_val).measurable),
      ?_⟩
    ext x
    simp [π, T]
  · intro A hA hTA
    -- 由上一部分 `A = π⁻¹ B`，再用生成集刻画。
    obtain ⟨B, hB, hAB⟩ : ∃ B : Set Y, MeasurableSet B ∧ A = π ⁻¹' B :=
      (hchar A).mp ⟨hA, hTA⟩
    rw [hAB]
    have hB' : @MeasurableSet Y
        (MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet Y)) B := by
      rwa [MeasurableSpace.generateFrom_countableGeneratingSet]
    have hcomap : @MeasurableSet X
        (MeasurableSpace.comap π
          (MeasurableSpace.generateFrom (MeasurableSpace.countableGeneratingSet Y)))
        (π ⁻¹' B) :=
      MeasurableSpace.measurableSet_comap.mpr ⟨B, hB', rfl⟩
    rwa [MeasurableSpace.comap_generateFrom] at hcomap

end Isp
