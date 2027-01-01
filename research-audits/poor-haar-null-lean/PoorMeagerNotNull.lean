module

public import PoorHaarNull
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.MeasurableSpace.Card
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Int
import Mathlib.Tactic.Positivity

@[expose] public section

open Set Filter Topology MeasureTheory TopologicalSpace Cardinal Order Function
open scoped Cardinal ENNReal
namespace Poor

abbrev poor_Z := ℕ → ℤ
abbrev poor_Idx := (𝔠 : Cardinal.{0}).ord.ToType


/-- 无界数的原定义：关于最终逐点支配的无界族的最小基数。 -/
noncomputable def poor_b : Cardinal :=
  sInf {c | ∃ A : Set (ℕ → ℕ), #A = c ∧
    ¬ ∃ f : ℕ → ℕ, ∀ g ∈ A, ∀ᶠ n in atTop, g n ≤ f n}

private theorem poor_b_bound (hbc : poor_b = 𝔠) {A : Set (ℕ → ℕ)} (hA : #A < 𝔠) :
    ∃ f : ℕ → ℕ, ∀ g ∈ A, ∀ᶠ n in atTop, g n ≤ f n := by
  by_contra h
  have hle : poor_b ≤ #A := csInf_le' ⟨A,rfl,h⟩
  exact hA.not_ge (hbc ▸ hle)

/-- 全部自然数序列本身无界，所以此基数是实际达到的最小值，且至多为连续统。 -/
theorem poor_b_spec : (∃ A : Set (ℕ → ℕ), #A = poor_b ∧
    ¬ ∃ f : ℕ → ℕ, ∀ g ∈ A, ∀ᶠ n in atTop, g n ≤ f n) ∧ poor_b ≤ 𝔠 := by
  have hU : ¬ ∃ f : ℕ → ℕ, ∀ g ∈ (Set.univ : Set (ℕ → ℕ)), ∀ᶠ n in atTop, g n ≤ f n := by
    rintro ⟨f,hf⟩
    obtain ⟨n,hn⟩ := (hf (fun n => f n + 1) (mem_univ _)).exists
    omega
  have hc : #(Set.univ : Set (ℕ → ℕ)) = 𝔠 := by rw [mk_univ,mk_arrow]; simp
  have hmem : 𝔠 ∈ {c : Cardinal | ∃ A : Set (ℕ → ℕ), #A = c ∧
      ¬ ∃ f : ℕ → ℕ, ∀ g ∈ A, ∀ᶠ n in atTop, g n ≤ f n} := ⟨_,hc,hU⟩
  exact ⟨csInf_mem ⟨_,hmem⟩,csInf_le' hmem⟩

/-- 可数族沿对角增长取最大值，得到一个最终支配所有成员的序列。 -/
private theorem poor_countable_bound {A : Set (ℕ → ℕ)} (hA : A.Countable) :
    ∃ f : ℕ → ℕ, ∀ g ∈ A, ∀ᶠ n in atTop, g n ≤ f n := by
  classical
  obtain ⟨v,hv⟩ := Set.countable_iff_exists_subset_range.mp hA
  refine ⟨fun n => (Finset.range (n+1)).sup (fun j => v j n),?_⟩
  intro g hg
  obtain ⟨j,rfl⟩ := hv hg
  filter_upwards [eventually_ge_atTop j] with n hn
  exact Finset.le_sup (f := fun i => v i n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))

theorem poor_b_ge_aleph1 : ℵ₁ ≤ poor_b := by
  obtain ⟨A,hA,hn⟩ := poor_b_spec.1
  have hnot : ¬ #A ≤ ℵ₀ := fun hl => hn (poor_countable_bound (mk_le_aleph0_iff.mp hl))
  rw [← succ_aleph0, ← hA]
  exact succ_le_iff.mpr (lt_of_not_ge hnot)

/-- 有限支撑整数序列构成的稠密子群。 -/
def poor_D : AddSubgroup poor_Z where
  carrier := {x | ∀ᶠ n in atTop, x n = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    filter_upwards [hx,hy] with n hx hy using by simp [hx,hy]
  neg_mem' := by
    intro x hx
    filter_upwards [hx] with n hx using by simp [hx]

private theorem poor_D_countable : (poor_D : Set poor_Z).Countable := by
  classical
  have hf (x : poor_D) : (Function.support x.val).Finite := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp x.property
    exact (finite_lt_nat N).subset fun n hn => lt_of_not_ge (fun h => hn (hN n h))
  let f (x : poor_D) : ℕ →₀ ℤ := Finsupp.ofSupportFinite x.val (hf x)
  exact Set.countable_coe_iff.mp (Function.Injective.countable (f := f) fun x y h =>
    Subtype.ext (congrArg (fun q : ℕ →₀ ℤ => (q : ℕ → ℤ)) h))

private theorem poor_D_dense : Dense (poor_D : Set poor_Z) := by
  intro x
  let t (m : ℕ) : poor_Z := fun n => if n < m then x n else 0
  have ht (m : ℕ) : t m ∈ poor_D := (eventually_ge_atTop m).mono fun n hn => by simp [t,not_lt.mpr hn]
  have ht' : Tendsto t atTop (𝓝 x) := tendsto_pi_nhds.mpr fun n =>
    tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun m hm => by simp [t,hm])
  exact mem_closure_of_tendsto ht' (Eventually.of_forall ht)

/-- 含有限支撑序列的生成子群的基数由其生成元数控制。 -/
private theorem poor_span_card {S : Set poor_Z} (hS : S.Nonempty) :
    #(↑(Submodule.span ℤ S) : Set poor_Z) ≤ max #S ℵ₀ := by
  have _ : Nonempty S := hS.to_subtype
  have hr : (↑(Submodule.span ℤ S) : Set poor_Z) =
      range (Finsupp.linearCombination ℤ (Subtype.val : S → poor_Z)) := by
    have hlin : (Finsupp.linearCombination ℤ (Subtype.val : S → poor_Z)).range =
        Submodule.span ℤ S := by rw [Finsupp.range_linearCombination,Subtype.range_val]
    rw [← hlin]
    exact LinearMap.coe_range (Finsupp.linearCombination ℤ (Subtype.val : S → poor_Z))
  rw [hr]
  exact mk_range_le.trans_eq (by rw [mk_finsupp_of_infinite',mk_int])

/-- 每个概率测度都有正测紧集，平移整个紧集可进入给定支配锥，故锥非 Haar-null。 -/
private theorem poor_cone_not_null (f : ℕ → ℕ) :
    ¬ poor_haarNull (G := Multiplicative poor_Z) {x | ∀ n, (f n : ℤ) < x n} := by
  rintro ⟨μ,hμ,B,hPB,hBm,hzero⟩
  have _ : IsProbabilityMeasure μ := hμ
  have _ : PolishSpace (Multiplicative poor_Z) := (inferInstance : PolishSpace poor_Z)
  obtain ⟨K,_,hK,hKμ⟩ := MeasurableSet.univ.exists_lt_isCompact_of_ne_top
    (μ := μ) (by simp) (show 0 < μ Set.univ by simp)
  have hb (n : ℕ) : BddBelow ((fun x : Multiplicative poor_Z => x n) '' K) :=
    hK.bddBelow_image (continuous_apply n).continuousOn
  choose l hl using hb
  let t : Multiplicative poor_Z := fun n => (f n : ℤ)+1-l n
  have hh : K ⊆ (fun x => t*x*1) ⁻¹' B := by
    intro x hx
    apply hPB
    intro n
    have h := hl n (mem_image_of_mem (fun x : Multiplicative poor_Z => x n) hx)
    change (f n : ℤ) < (t n + x n) + 0
    dsimp [t]
    omega
  exact hKμ.ne' (measure_mono_null hh (hzero t 1))

/-- 所有最终落在一个真闭子集的序列组成瘠密集。 -/
private theorem poor_eventually_meagre {C : Set ℤ} (hC : IsClosed C) {z : ℤ} (hz : z ∉ C) :
    IsMeagre {x : poor_Z | ∀ᶠ n in atTop, x n ∈ C} := by
  let T (m : ℕ) : Set poor_Z := ⋂ n ≥ m, (fun x => x n) ⁻¹' C
  have hT : {x : poor_Z | ∀ᶠ n in atTop, x n ∈ C} = ⋃ m,T m := by
    ext x; simp [T,eventually_atTop]
  rw [hT]
  apply isMeagre_iUnion
  intro m
  apply IsNowhereDense.isMeagre
  have hclosed : IsClosed (T m) := isClosed_iInter fun n => isClosed_iInter fun _ =>
    hC.preimage (continuous_apply n)
  rw [hclosed.isNowhereDense_iff]
  by_contra h
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr h
  let u (k : ℕ) : poor_Z := Function.update x (m+k) z
  have ht : Tendsto u atTop (𝓝 x) := tendsto_pi_nhds.mpr fun n =>
    tendsto_const_nhds.congr' ((eventually_gt_atTop n).mono fun k hk => by
      simp [u,Function.update_of_ne (by omega : n ≠ m+k)])
  obtain ⟨k,hk⟩ := (ht.eventually (isOpen_interior.mem_nhds hx)).exists
  have hh := mem_iInter.mp (interior_subset hk) (m+k)
  exact hz (by simpa [u] using mem_iInter.mp hh (Nat.le_add_right _ _))

/-- 𝔠 个序数指标足以枚举所有 Borel Haar-null 集。 -/
private theorem poor_enum :
    ∃ B : poor_Idx → Set poor_Z, (∀ a, MeasurableSet (B a) ∧
      poor_haarNull (G := Multiplicative poor_Z) (B a)) ∧
      ∀ C, MeasurableSet C → poor_haarNull (G := Multiplicative poor_Z) C → ∃ a, B a = C := by
  classical
  let I := {B : Set poor_Z | MeasurableSet B ∧ poor_haarNull (G := Multiplicative poor_Z) B}
  have hI : #I ≤ 𝔠 := by
    refine (mk_le_mk_of_subset (show I ⊆ {B | MeasurableSet B} from fun _ h => h.1)).trans ?_
    obtain ⟨C,hC,hEq⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := poor_Z)
    rw [hEq]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum ((mk_le_aleph0_iff.mpr hC).trans aleph0_le_continuum)
  have hne : Nonempty I := ⟨⟨∅,MeasurableSet.empty,
    ⟨Measure.dirac (1 : Multiplicative poor_Z),inferInstance,∅,Subset.rfl,MeasurableSet.empty,by simp⟩⟩⟩
  obtain ⟨e⟩ := Cardinal.le_def I poor_Idx |>.mp (by simpa using hI)
  let f : poor_Idx → I := Function.invFun e
  have hf : Surjective f := (Function.leftInverse_invFun e.injective).surjective
  exact ⟨fun a => (f a).val,fun a => (f a).property,fun C hC hN => by
    obtain ⟨a,ha⟩ := hf ⟨C,hC,hN⟩
    exact ⟨a,congrArg Subtype.val ha⟩⟩

/-- 每个阶段避开相应 Borel Haar-null 集，并严格最终支配先前生成子群中的绝对值。 -/
private theorem poor_pick (hbc : poor_b = 𝔠) (a : poor_Idx)
    (v : Iio a → poor_Z) {B : Set poor_Z} (hB : poor_haarNull (G := Multiplicative poor_Z) B) :
    ∃ x ∉ B, ∀ h ∈ Submodule.span ℤ ((poor_D : Set poor_Z) ∪ range v),
      ∀ᶠ n in atTop, (Int.natAbs (h n) : ℤ) < x n := by
  let S := (poor_D : Set poor_Z) ∪ range v
  have ha : #(Iio a) < 𝔠 := by
    have hh : Cardinal.ord #poor_Idx = Ordinal.type (α := poor_Idx) (· < ·) := by
      simp [poor_Idx,Ordinal.type_toType]
    simpa [poor_Idx] using Cardinal.mk_Iio_lt a hh
  have hS : #S < 𝔠 := (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum
    ((mk_le_aleph0_iff.mpr poor_D_countable).trans_lt aleph0_lt_continuum) (mk_range_le.trans_lt ha))
  have hH : #(↑(Submodule.span ℤ S) : Set poor_Z) < 𝔠 :=
    (poor_span_card (⟨0,Or.inl poor_D.zero_mem⟩ : S.Nonempty)).trans_lt (max_lt hS aleph0_lt_continuum)
  let A := (fun h : poor_Z => fun n => Int.natAbs (h n)+1) '' (↑(Submodule.span ℤ S) : Set poor_Z)
  obtain ⟨f,hf⟩ := poor_b_bound hbc (mk_image_le.trans_lt hH : #A < 𝔠)
  let P : Set poor_Z := {x | ∀ n, (f n : ℤ) < x n}
  have hP : ¬ poor_haarNull (G := Multiplicative poor_Z) P := poor_cone_not_null f
  have hPB : ¬ P ⊆ B := fun hs => by
    obtain ⟨μ,hμ,C,hBC,hCm,hzero⟩ := hB
    exact hP ⟨μ,hμ,C,hs.trans hBC,hCm,hzero⟩
  obtain ⟨x,hx,hxB⟩ := not_subset.mp hPB
  refine ⟨x,hxB,fun h hh => ?_⟩
  have hbound := hf _ ⟨h,hh,rfl⟩
  filter_upwards [hbound] with n hn
  have hp := hx n
  omega

/-- 在加法群中，生成元的最后一个非零系数决定最终符号。 -/
private theorem poor_span_sign {ι : Type*} [LinearOrder ι] (v : ι → poor_Z)
    (hv : ∀ a h, h ∈ Submodule.span ℤ ((poor_D : Set poor_Z) ∪
      range (fun b : Iio a => v b.val)) → ∀ᶠ n in atTop, (Int.natAbs (h n) : ℤ) < v a n) :
    ∀ x ∈ Submodule.span ℤ ((poor_D : Set poor_Z) ∪ range v),
      (∀ᶠ n in atTop, 0 ≤ x n) ∨ (∀ᶠ n in atTop, x n ≤ 0) := by
  classical
  intro x hx
  rw [Submodule.span_union, ← AddSubgroup.toIntSubmodule_closure, AddSubgroup.closure_eq] at hx
  obtain ⟨d,hd,h,hh,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨l,hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh
  by_cases hn : l = 0
  · simp [hn] at hl
    subst h
    exact Or.inl ((show ∀ᶠ n in atTop, d n = 0 from hd).mono fun n hn => by simp [hn])
  let a := l.support.max' (Finsupp.support_nonempty_iff.mpr hn)
  have ha := Finset.max'_mem l.support (Finsupp.support_nonempty_iff.mpr hn)
  let k := l a
  have hk : k ≠ 0 := Finsupp.mem_support_iff.mp ha
  let u := Finsupp.linearCombination ℤ v (l.erase a)
  have hsplit : h = k • v a + u := by
    rw [← Finsupp.linearCombination_apply] at hl
    rw [← hl, ← Finsupp.single_add_erase a l, map_add, Finsupp.linearCombination_single]
  have hu : u ∈ Submodule.span ℤ (range (fun b : Iio a => v b.val)) := by
    dsimp [u]
    rw [Finsupp.linearCombination_apply]
    apply Submodule.sum_mem
    intro b hb
    have hb' : b ≠ a ∧ b ∈ l.support := Finset.mem_erase.mp (by simpa [Finsupp.support_erase] using hb)
    have hba : b < a := lt_of_le_of_ne (Finset.le_max' l.support b hb'.2) hb'.1
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b,hba⟩,rfl⟩)
  have hdu : d+u ∈ Submodule.span ℤ ((poor_D : Set poor_Z) ∪ range (fun b : Iio a => v b.val)) :=
    Submodule.add_mem _ (Submodule.subset_span (Or.inl hd)) (Submodule.span_mono subset_union_right hu)
  have hdom := hv a _ hdu
  rcases lt_or_gt_of_ne hk with hk | hk
  · right
    filter_upwards [hdom] with n hn
    rw [hsplit]
    change d n + (k * v a n + u n) ≤ 0
    change (Int.natAbs (d n + u n) : ℤ) < v a n at hn
    have hvp : 0 < v a n := lt_of_le_of_lt (Int.natCast_nonneg _) hn
    have hmul := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) hvp.le
    omega
  · left
    filter_upwards [hdom] with n hn
    rw [hsplit]
    change 0 ≤ d n + (k * v a n + u n)
    change (Int.natAbs (d n + u n) : ℤ) < v a n at hn
    have hvp : 0 < v a n := lt_of_le_of_lt (Int.natCast_nonneg _) hn
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) hvp.le
    omega

/-- Poór 第二方向的条件答案：𝔟=𝔠 时 ℤ^ω 有稠密瘠密且非 Haar-null 的子群。 -/
theorem poor_q17_second (hbc : poor_b = 𝔠) :
    ∃ H : AddSubgroup poor_Z, Dense (H : Set poor_Z) ∧ IsMeagre (H : Set poor_Z) ∧
      ¬ poor_haarNull (G := Multiplicative poor_Z) (H : Set poor_Z) := by
  classical
  obtain ⟨B,hB,hEnum⟩ := poor_enum
  let step (a : poor_Idx) (prev : ∀ b, b < a → poor_Z) :=
    Classical.choose (poor_pick hbc a (fun b => prev b.val b.property) (hB a).2)
  let v : poor_Idx → poor_Z := wellFounded_lt.fix step
  have hv (a : poor_Idx) : v a ∉ B a ∧
      ∀ h ∈ Submodule.span ℤ ((poor_D : Set poor_Z) ∪ range (fun b : Iio a => v b.val)),
        ∀ᶠ n in atTop, (Int.natAbs (h n) : ℤ) < v a n := by
    have he : v a = step a (fun b _ => v b) := WellFounded.fix_eq _ _ a
    rw [he]
    exact Classical.choose_spec (poor_pick hbc a (fun b => v b.val) (hB a).2)
  let H : AddSubgroup poor_Z := (Submodule.span ℤ ((poor_D : Set poor_Z) ∪ range v)).toAddSubgroup
  have hDH : (poor_D : Set poor_Z) ⊆ H := fun x hx => Submodule.subset_span (Or.inl hx)
  have hm : IsMeagre ({x : poor_Z | ∀ᶠ n in atTop, 0 ≤ x n} ∪
      {x : poor_Z | ∀ᶠ n in atTop, x n ≤ 0}) :=
    (poor_eventually_meagre isClosed_Ici (z := -1) (by norm_num)).union
    (poor_eventually_meagre isClosed_Iic (z := 1) (by norm_num))
  refine ⟨H,poor_D_dense.mono hDH,hm.mono (fun x hx => poor_span_sign v (fun a => (hv a).2) x hx),?_⟩
  rintro ⟨μ,hμ,C,hHC,hCm,hzero⟩
  have hC : poor_haarNull (G := Multiplicative poor_Z) C := ⟨μ,hμ,C,Subset.rfl,hCm,hzero⟩
  obtain ⟨a,ha⟩ := hEnum C hCm hC
  have hx : v a ∈ (H : Set poor_Z) := Submodule.subset_span (Or.inr (mem_range_self a))
  exact (hv a).1 (ha.symm ▸ hHC hx)

/-- CH 即为文稿中给出的一个充分条件。 -/
theorem poor_q17_second_CH (hCH : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ∃ H : AddSubgroup poor_Z, Dense (H : Set poor_Z) ∧ IsMeagre (H : Set poor_Z) ∧
      ¬ poor_haarNull (G := Multiplicative poor_Z) (H : Set poor_Z) :=
  poor_q17_second (poor_b_spec.2.antisymm (hCH.symm ▸ poor_b_ge_aleph1))

end Poor
