module

public import BorelPropositional
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace Hanson

/-- 正测集合存在密度点；足够小的正半径区间内实值测度比例超过四分之三。 -/
private theorem bp_density (A : Set ℝ) (hA : volume A ≠ 0) :
    ∃ x : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      (3/4 : ℝ) * (2*r) < (volume (A ∩ Metric.closedBall x r)).toReal := by
  let _ : NeBot (ae (volume.restrict A)) := ae_restrict_neBot.mpr hA
  obtain ⟨x,hx⟩ := (Besicovitch.ae_tendsto_measure_inter_div volume A).exists
  have hq : ENNReal.ofReal (3/4) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (3/4) < volume (A ∩ Metric.closedBall x r) /
      volume (Metric.closedBall x r) := hx.eventually (Ioi_mem_nhds hq)
  refine ⟨x,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with r hr hrpos
  have hpos : 0 < r := hrpos
  have hfin : volume (A ∩ Metric.closedBall x r) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top) (measure_mono inter_subset_right)
  have hdiv : volume (A ∩ Metric.closedBall x r) / volume (Metric.closedBall x r) ≠ ∞ :=
    ENNReal.div_ne_top hfin (by rw [Real.volume_closedBall]; simp [hpos])
  have ht := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hdiv).mpr hr
  rw [ENNReal.toReal_div,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)] at ht
  have ht' : (3/4 : ℝ) < (volume (A ∩ Metric.closedBall x r)).toReal / (2*r) := by
    simpa [ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3/4 : ℝ)), ENNReal.toReal_ofReal hpos.le] using ht
  exact (lt_div_iff₀ (by positivity : 0 < 2*r)).mp ht'

/-- Lebesgue 密度定理与稠密平移不变性给出零一律。 -/
theorem bp_measure_zero_one (A : Set ℝ) (hA : NullMeasurableSet A volume)
    (h : ∀ k ∈ bp_K, (fun x : ℝ => x+k) ⁻¹' A = A) :
    volume A = 0 ∨ volume Aᶜ = 0 := by
  by_contra! hn
  obtain ⟨x,hx⟩ := bp_density A hn.1
  obtain ⟨y,hy⟩ := bp_density Aᶜ hn.2
  have htw : Tendsto (fun r : ℝ => 2*r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · exact (show Continuous (fun r : ℝ => 2*r) by fun_prop).continuousAt.continuousWithinAt.tendsto |>.trans (by simp)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      change 0 < r at hr
      change 0 < 2*r
      positivity
  obtain ⟨r,hx,hy,hr⟩ := (hx.and ((htw.eventually hy).and self_mem_nhdsWithin)).exists
  have hr' : 0 < r := hr
  obtain ⟨k,hk,hky⟩ := bp_K_dense.exists_mem_open
    (show IsOpen ((fun k : ℝ => x+k) ⁻¹' Metric.ball y r) from
      Metric.isOpen_ball.preimage (continuous_const.add continuous_id))
      ⟨y-x,by simpa [add_sub_cancel] using Metric.mem_ball_self (x := y) hr'⟩
  have hdist : dist (x+k) y < r := hky
  have hsub : Metric.closedBall (x+k) r ⊆ Metric.closedBall y (2*r) := by
    intro z hz
    have ht := dist_triangle z (x+k) y
    have hz' := Metric.mem_closedBall.mp hz
    exact Metric.mem_closedBall.mpr (by linarith)
  have hpre : (fun z : ℝ => z+k) ⁻¹' (A ∩ Metric.closedBall (x+k) r) =
      A ∩ Metric.closedBall x r := by
    rw [preimage_inter,h k hk]
    congr 1
    ext z
    simp [Metric.mem_closedBall]
  have he : volume (A ∩ Metric.closedBall (x+k) r) = volume (A ∩ Metric.closedBall x r) := by
    rw [← hpre,measure_preimage_add_right]
  let C := A ∩ Metric.closedBall (x+k) r
  let D := Aᶜ ∩ Metric.closedBall y (2*r)
  have hU : C ∪ D ⊆ Metric.closedBall y (2*r) :=
    union_subset (inter_subset_right.trans hsub) inter_subset_right
  have hD : NullMeasurableSet D volume := hA.compl.inter Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hdis : Disjoint C D := disjoint_left.mpr fun _ hc hd => hd.1 hc.1
  have hf : volume (Metric.closedBall y (2*r)) ≠ ∞ := by rw [Real.volume_closedBall]; exact ENNReal.ofReal_ne_top
  have hCf : volume C ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono (subset_union_left.trans hU))
  have hDf : volume D ≠ ∞ := ne_top_of_le_ne_top hf (measure_mono (subset_union_right.trans hU))
  have hsum : volume C + volume D ≤ volume (Metric.closedBall y (2*r)) := by
    rw [← measure_union₀ hD hdis.aedisjoint]
    exact measure_mono hU
  have hle := ENNReal.toReal_mono hf hsum
  rw [ENNReal.toReal_add hCf hDf,Real.volume_closedBall,ENNReal.toReal_ofReal (by positivity)] at hle
  change (volume (A ∩ Metric.closedBall (x+k) r)).toReal + (volume D).toReal ≤ 2*(2*r) at hle
  rw [he] at hle
  change (3/4 : ℝ)*(2*(2*r)) < (volume D).toReal at hy
  linarith

/-- 奇平移交换两色；在正测不变参数域上不可 Lebesgue 可测着色。 -/
theorem bp_no_lebesgue {S : Set ℝ} (hS : MeasurableSet S) (hn : volume S ≠ 0)
    (hinv : ∀ g ∈ bp_G, (fun x : ℝ => x+g) ⁻¹' S = S) :
    ¬ ∃ f, bp_Models f (bp_Theory S) ∧ NullMeasurableSet (bp_Truth f) volume := by
  rintro ⟨f,hf,hreg⟩
  let A := S ∩ bp_Truth f
  let B := S \ bp_Truth f
  obtain ⟨ha,he⟩ := bp_color_invariance hinv hf
  have hdis : Disjoint A B := disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  rcases bp_measure_zero_one A (hS.nullMeasurableSet.inter hreg) ha with h | h
  · have hb : volume B = 0 := by
      change volume (S \ bp_Truth f) = 0
      rw [← he,measure_preimage_add_right,h]
    exact hn (measure_mono_null (by
      intro x hx
      by_cases ht : x ∈ bp_Truth f
      · exact Or.inl ⟨hx,ht⟩
      · exact Or.inr ⟨hx,ht⟩) (measure_union_null h hb))
  · have hb : volume Bᶜ = 0 := by
      change volume (S \ bp_Truth f)ᶜ = 0
      rw [← he,← preimage_compl,measure_preimage_add_right,h]
    have hU : volume (univ : Set ℝ) = 0 := measure_mono_null (by
      intro x _; by_cases hx : x ∈ A
      · exact Or.inr (fun hb => disjoint_left.mp hdis hx hb)
      · exact Or.inl hx) (measure_union_null h hb)
    simp at hU

/-- 纸稿定理4(2)：Baire 可测而无 Lebesgue 可测赋值。 -/
theorem bp_baire_not_lebesgue :
    ∃ S : Set ℝ, MeasurableSet (bp_Code S) ∧
      (∃ f, bp_Models f (bp_Theory S) ∧ BaireMeasurableSet (bp_Truth f)) ∧
      ¬ ∃ f, bp_Models f (bp_Theory S) ∧ NullMeasurableSet (bp_Truth f) volume := by
  classical
  obtain ⟨C,hC,hnull,hres,hinv⟩ := bp_null_comeager
  let S := Cᶜ
  have hS : MeasurableSet S := hC.compl
  have hmeager : IsMeagre S := by simpa [S,IsMeagre] using hres
  have hpos : volume S ≠ 0 := by
    intro h
    have hU := measure_union_null hnull h
    simp [S] at hU
  have hinvS : ∀ g ∈ bp_G, (fun x : ℝ => x+g) ⁻¹' S = S := by
    intro g hg
    change (fun x : ℝ => x+g) ⁻¹' Cᶜ = Cᶜ
    rw [preimage_compl,hinv g hg]
  obtain ⟨f,hf⟩ := bp_global_color
  let g (x : ℝ) := if x ∈ S then f x else false
  have hg : bp_Models g (bp_Theory S) := by
    apply (bp_models_ineq_iff S g).mpr
    intro x hx y hy hk
    simpa only [g,ite_eq_left hx,ite_eq_left hy] using hf x y hk
  have hsub : bp_Truth g ⊆ S := by
    intro x hx; by_contra hn
    have he : g x = false := ite_eq_right hn
    exact Bool.false_ne_true (he.symm.trans hx)
  exact ⟨S,bp_code_borel hS,⟨g,hg,(hmeager.mono hsub).baireMeasurableSet⟩,bp_no_lebesgue hS hpos hinvS⟩

/-- 纸稿定理4(3)：一致的 Borel 理论，可测性和 Baire 性仍皆不可能。 -/
theorem bp_neither :
    MeasurableSet (bp_Code (univ : Set ℝ)) ∧ (∃ f, bp_Models f (bp_Theory univ)) ∧
      (¬ ∃ f, bp_Models f (bp_Theory univ) ∧ BaireMeasurableSet (bp_Truth f)) ∧
      ¬ ∃ f, bp_Models f (bp_Theory univ) ∧ NullMeasurableSet (bp_Truth f) volume := by
  refine ⟨bp_code_borel MeasurableSet.univ,bp_consistent univ,?_,?_⟩
  · exact bp_no_baire MeasurableSet.univ (not_isMeagre_of_isOpen isOpen_univ ⟨0,mem_univ _⟩) (by simp)
  · exact bp_no_lebesgue MeasurableSet.univ (by simp) (by simp)


/-- 标准三分 Cantor 集的自相似方程直接给出 Lebesgue 零测性。 -/
theorem bp_cantor_null : volume cantorSet = 0 := by
  have hf : volume cantorSet ≠ ∞ := ne_top_of_le_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono cantorSet_subset_unitInterval)
  have h₁ : (fun x : ℝ => x/3) '' cantorSet = (fun x : ℝ => 3*x) ⁻¹' cantorSet := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change 3*(y/3) ∈ cantorSet
      convert hy using 1; ring
    · intro h
      exact ⟨3*x,h,by ring⟩
  have h₂ : (fun x : ℝ => (2+x)/3) '' cantorSet =
      (fun x : ℝ => 3*x) ⁻¹' ((fun x : ℝ => x+(-2)) ⁻¹' cantorSet) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change 3*((2+y)/3)+(-2) ∈ cantorSet
      convert hy using 1; ring
    · intro h
      exact ⟨3*x+(-2),h,by ring⟩
  have hvol : volume cantorSet ≤ ENNReal.ofReal (1/3) * volume cantorSet +
      ENNReal.ofReal (1/3) * volume cantorSet := by
    calc
      volume cantorSet = volume ((fun x : ℝ => x/3) '' cantorSet ∪ (fun x : ℝ => (2+x)/3) '' cantorSet) :=
        congrArg volume cantorSet_eq_union_halves
      _ ≤ volume ((fun x : ℝ => x/3) '' cantorSet) + volume ((fun x : ℝ => (2+x)/3) '' cantorSet) := measure_union_le _ _
      _ = _ := by
        rw [h₁,h₂,Real.volume_preimage_mul_left (by norm_num),Real.volume_preimage_mul_left (by norm_num),
          measure_preimage_add_right]
        norm_num [abs_of_nonneg]
  have hfin : ENNReal.ofReal (1/3) * volume cantorSet ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,hfin⟩) hvol
  rw [ENNReal.toReal_add hfin hfin,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num)] at hle
  have hz : (volume cantorSet).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := volume cantorSet)]
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz).resolve_right hf

theorem bp_cantor_meager : IsMeagre cantorSet := by
  apply IsNowhereDense.isMeagre
  rw [isClosed_cantorSet.isNowhereDense_iff]
  by_contra h
  exact isOpen_interior.measure_ne_zero volume (nonempty_iff_ne_empty.mpr h)
    (measure_mono_null interior_subset bp_cantor_null)

/-- 纸稿推论5：Borel 重标记到零测稀疏 Cantor 集，赋值具有双重正则性但不可能 Borel。 -/
theorem bp_both_not_borel :
    ∃ R : Set (ℝ × ℝ), MeasurableSet (bp_relCode R) ∧
      (∃ f, bp_Models f (bp_relTheory R) ∧ BaireMeasurableSet (bp_Truth f) ∧
        NullMeasurableSet (bp_Truth f) volume) ∧
      ¬ ∃ f, bp_Models f (bp_relTheory R) ∧ MeasurableSet (bp_Truth f) := by
  classical
  let e : ℝ ≃ᵐ cantorSet :=
    (PolishSpace.measurableEquivNatBoolOfNotCountable (not_countable (α := ℝ))).trans
      cantorSetHomeomorphNatToBool.symm.toMeasurableEquiv
  let j (x : ℝ) : ℝ := (e x).val
  have hj : MeasurableEmbedding j :=
    (MeasurableEmbedding.subtype_coe isClosed_cantorSet.measurableSet).comp e.measurableEmbedding
  let R := Prod.map j j '' bp_Edge univ
  have hR : MeasurableSet R :=
    (hj.prodMap hj).measurableSet_image.mpr (bp_edge_borel MeasurableSet.univ)
  obtain ⟨f,hf⟩ := bp_global_color
  let g (x : ℝ) := if hx : x ∈ cantorSet then f (e.symm ⟨x,hx⟩) else false
  have hg (x : ℝ) : g (j x) = f x := by
    simp only [g,j]
    rw [dite_eq_left (e x).property]
    simp
  have hsub : bp_Truth g ⊆ cantorSet := by
    intro x hx
    by_contra hn
    have he : g x = false := dite_eq_right hn
    exact Bool.false_ne_true (he.symm.trans hx)
  refine ⟨R,bp_relCode_borel hR,⟨g,?_,(bp_cantor_meager.mono hsub).baireMeasurableSet,
    NullMeasurableSet.of_null (measure_mono_null hsub bp_cantor_null)⟩,?_⟩
  · rintro _ ⟨⟨a,b⟩,⟨⟨x,y⟩,h,he⟩,rfl⟩
    change (j x,j y) = (a,b) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (bp_eval_neq g (j x) (j y)).mpr (by rw [hg,hg]; exact hf x y h.2.2)
  · rintro ⟨q,hq,hreg⟩
    let p := q ∘ j
    have hp : bp_Models p (bp_Theory univ) := by
      apply (bp_models_ineq_iff univ p).mpr
      intro x hx y hy h
      exact (bp_eval_neq q (j x) (j y)).mp
        (hq _ ⟨(j x,j y),⟨(x,y),⟨hx,hy,h⟩,rfl⟩,rfl⟩)
    have hm : MeasurableSet (bp_Truth p) := hreg.preimage hj.measurable
    exact bp_neither.2.2.1 ⟨p,hp,hm.baireMeasurableSet⟩

end Hanson
