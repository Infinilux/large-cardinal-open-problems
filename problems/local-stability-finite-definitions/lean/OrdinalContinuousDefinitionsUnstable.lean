import UniversalContinuousDefinitions
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Negative answer to Iovino--Tall §10 (1)

Reference: arXiv:2612.14132v2, §10 problem (1).
The transposed local formula has single-instance continuous definitions over
every countable model of its fragment-theory, yet its generic double-limit
condition fails. All limits below are actual real ultrafilter limits, and
the two pointwise limiting types are realized in elementary extensions.
-/
namespace LocalStability
open Set Function Filter
open scoped Topology
noncomputable section

def enumPoints : ℕ→Points false := (exists_surjective_nat (Points false)).choose
lemma enumPoints_surjective : Surjective enumPoints := (exists_surjective_nat (Points false)).choose_spec

lemma ordinary_ne_top (a : Points false) : a.val ≠ topPoint := by
  intro he
  rcases a.property with hf|hf
  · cases hf
  · exact hf (congrArg ordinary he)

lemma top_not_mem_cone {a : K} (ha : a≠topPoint) : topPoint∉cone a := by
  intro h
  have hr := rk_lt_of_mem_cone h (Ne.symm ha)
  rw [rk_top] at hr
  exact not_lt_of_ge le_top hr

def tailColumns (n : ℕ) : Column := ⟨
  (⋃ i ∈ Finset.range n, cone (enumPoints i).val)ᶜ,
  col_compl (col_iUnion_finset _ _ (fun _ _ => col_cone _))⟩

lemma top_mem_tail (n : ℕ) : topPoint ∈ (tailColumns n).val := by
  simp only [tailColumns,mem_compl_iff,mem_iUnion,not_exists]
  exact fun i _ => top_not_mem_cone (ordinary_ne_top (enumPoints i))

lemma ordinary_eventually_not_mem_tail (a : Points false) :
    ∀ᶠ n : ℕ in atTop, a.val ∉ (tailColumns n).val := by
  obtain ⟨i,hi⟩ := enumPoints_surjective a
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  simp only [tailColumns,mem_compl_iff,not_not,mem_iUnion]
  exact ⟨i,Finset.mem_range.2 (by omega),hi.symm ▸ self_mem_cone a.val⟩

lemma nthPoint_inj : Injective nthPoint := child_injective topPoint 0 _

lemma nthPoint_cone_iff (c : K) (n : ℕ) : nthPoint n ∈ cone c ↔ topPoint ∈ cone c ∨ c=nthPoint n :=
  child_cone_iff

lemma nthPoint_eventually_cone (c : K) :
    ∀ᶠ n : ℕ in atTop, nthPoint n ∈ cone c ↔ topPoint ∈ cone c := by
  classical
  by_cases htop : topPoint∈cone c
  · exact Filter.Eventually.of_forall fun n => by rw [nthPoint_cone_iff]; simp [htop]
  · by_cases h : c∈range nthPoint
    · obtain ⟨k,rfl⟩ := h
      filter_upwards [eventually_ge_atTop (k+1)] with n hn
      have hne : nthPoint k≠nthPoint n := fun hh => by have := nthPoint_inj hh; omega
      rw [nthPoint_cone_iff]; simp [htop,hne]
    · exact Filter.Eventually.of_forall fun n => by
        have hn : c≠nthPoint n := fun hh => h ⟨n,hh.symm⟩
        rw [nthPoint_cone_iff]; simp [htop,hn]

lemma nthPoint_eventually_column (c : Column) :
    ∀ᶠ n : ℕ in atTop, nthPoint n ∈ c.val ↔ topPoint∈c.val := by
  obtain ⟨F,hF⟩ := c.property
  have he := (eventually_all_finset F).2 (fun x _ => nthPoint_eventually_cone x)
  exact he.mono fun n hn => hF _ _ hn

def pointSequence (n : ℕ) : Points false :=
  ⟨nthPoint n,Or.inr (fun h => nthPoint_ne n (Sum.inl.inj h))⟩

def topInExtension : Points true := ⟨topPoint,Or.inl rfl⟩

def emptyRow : Base.X→ℝ := fun _ => -1
def topColumn : Base.Y→ℝ := fun c => sign (bit (ordinary topPoint) c)

lemma emptyRow_realized : emptyRow ∈ RealizedRows Base := by
  refine ⟨Base,identityEmbedding Base,identityElementary Base,⟨∅,col_empty⟩,?_⟩
  intro a
  change -1=sign (bit (ordinary a.val) ⟨∅,col_empty⟩)
  simp [bit,ordinary,sign]

lemma topColumn_realized : topColumn ∈ RealizedColumns Base :=
  ⟨Extension,pureEmbedding,pureElementary,topInExtension,fun _ => rfl⟩

lemma tail_limit (a : Base.X) :
    Tendsto (fun n => Base.P a (tailColumns n)) atTop (𝓝 (emptyRow a)) := by
  classical
  apply tendsto_const_nhds.congr'
  filter_upwards [ordinary_eventually_not_mem_tail a] with n hn
  change -1=sign (bit (ordinary a.val) (tailColumns n))
  simp [bit,ordinary,sign,hn]

lemma point_limit (c : Base.Y) :
    Tendsto (fun n => Base.P (pointSequence n) c) atTop (𝓝 (topColumn c)) := by
  classical
  apply tendsto_const_nhds.congr'
  filter_upwards [nthPoint_eventually_column c] with n hn
  change sign (bit (ordinary topPoint) c)=sign (bit (ordinary (nthPoint n)) c)
  simp only [bit,ordinary]
  rw [decide_eq_decide.mpr hn]

lemma top_tail (n : ℕ) : topColumn (tailColumns n)=1 := by
  classical
  simp [topColumn,sign,bit,ordinary,top_mem_tail]

/-- The generic double-limit condition for the transposed local formula
φ(y,x)=P(x,y), with both pointwise limits genuinely realized. -/
def TransposeGenericDoubleLimit (S : RVModel) : Prop :=
  ∀ (as : ℕ→S.Y) (bs : ℕ→S.X) (U V : Ultrafilter ℕ)
    (p : S.X→ℝ) (q : S.Y→ℝ),
    p∈RealizedRows S → q∈RealizedColumns S →
    (∀ a, Tendsto (fun m => S.P a (as m)) U (𝓝 (p a))) →
    (∀ b, Tendsto (fun n => S.P (bs n) b) V (𝓝 (q b))) →
    ∃ t : ℝ, Tendsto (fun m => q (as m)) U (𝓝 t) ∧
      Tendsto (fun n => p (bs n)) V (𝓝 t)

theorem not_transpose_generic_double_limit : ¬TransposeGenericDoubleLimit Base := by
  intro h
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (↑U : Filter ℕ)≤atTop := Ultrafilter.of_le _
  obtain ⟨t,h1,h2⟩ := h tailColumns pointSequence U U emptyRow topColumn
    emptyRow_realized topColumn_realized
    (fun a => (tail_limit a).mono_left hU) (fun b => (point_limit b).mono_left hU)
  have hplus : Tendsto (fun n => topColumn (tailColumns n)) U (𝓝 1) :=
    tendsto_const_nhds.congr (fun n => (top_tail n).symm)
  have hminus : Tendsto (fun n => emptyRow (pointSequence n)) U (𝓝 (-1)) :=
    tendsto_const_nhds
  have ht1 := tendsto_nhds_unique h1 hplus
  have ht2 := tendsto_nhds_unique h2 hminus
  linarith

/-- Full negative answer to problem (1). The premise holds (even without
requiring countability of the other base models); the universal conclusion
fails over the original countable model of its own fragment-theory. -/
theorem problem1 :
    Countable Base.X ∧ Countable Base.Y ∧ Countable Form ∧
    (∀ S : RVModel, SameTheory Base S → ∀ p∈RealizedRows S,
      ∃ b : S.Y, (∀ a, p a=S.P a b) ∧
        Continuous (fun q : RealizedColumns S => q.val b) ∧
          (∀ a, (columnType S a).val b=p a)) ∧
    ¬ (∀ S : RVModel, Countable S.X → Countable S.Y → SameTheory Base S →
      TransposeGenericDoubleLimit S) := by
  refine ⟨inferInstance,inferInstance,inferInstance,fun _ h => every_row_single_instance h,?_⟩
  intro h
  exact not_transpose_generic_double_limit (h Base inferInstance inferInstance (SameTheory.refl Base))

#print axioms emptyRow_realized
#print axioms topColumn_realized
#print axioms not_transpose_generic_double_limit
#print axioms problem1
end
end LocalStability
