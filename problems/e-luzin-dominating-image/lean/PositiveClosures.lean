import ExitTimeCones
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas

/-! Every relatively open piece of each dominating cone has ambient
closure of positive product measure. Therefore no countable family of
closed null sets can cover a cone. -/
namespace ELuzin
open Set Finset Function Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators
noncomputable section

lemma ν_eval (n : ℕ) (O : Set Cantor) (ho : MeasurableSet O) :
    ν ((fun x : Grid => x n) ⁻¹' O)=μ O := by
  have h := congrArg (fun m : Measure Cantor => m O)
    (Measure.infinitePi_map_eval (fun _ : ℕ => μ) n)
  rw [Measure.map_apply (show Measurable (fun x : Grid => x n) from measurable_pi_apply n) ho] at h
  exact h

lemma ν_singleton_null (x : Grid) : ν {x}=0 := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ ν ((fun y : Grid => y 0) ⁻¹' {x 0}) := measure_mono (singleton_subset_iff.2 rfl)
    _ = 0 := by rw [ν_eval _ _ (measurableSet_singleton _),μ_singleton_null]

def fatOutside (J : Finset ℕ) : Set Grid := (↑J : Set ℕ)ᶜ.pi fat

lemma fatOutside_measurable (J : Finset ℕ) : MeasurableSet (fatOutside J) := by
  unfold fatOutside
  exact MeasurableSet.pi (Set.to_countable _) (fun i _ => (fat_closed i).measurableSet)

lemma fatOutside_positive (J : Finset ℕ) : ν (fatOutside J)≠0 := by
  have hs : (fatOutside J)ᶜ ⊆ ⋃ n : ℕ,(fun x : Grid => x n) ⁻¹' tiny n := by
    intro x hx
    by_contra h
    apply hx
    intro n hn ht
    exact h (mem_iUnion.2 ⟨n,ht⟩)
  have hb : ν (fatOutside J)ᶜ≤1/2 := by
    calc
      _ ≤ ν (⋃ n : ℕ,(fun x : Grid => x n) ⁻¹' tiny n) := measure_mono hs
      _ ≤ ∑' n:ℕ,ν ((fun x : Grid => x n) ⁻¹' tiny n) := measure_iUnion_le _
      _ = ∑' n:ℕ,μ (tiny n) := tsum_congr (fun n => ν_eval n _ (tiny_open n).measurableSet)
      _ ≤ _ := tiny_budget
  intro hz
  have hh := measure_compl (μ:=ν) (fatOutside_measurable J) (measure_ne_top _ _)
  rw [hz,tsub_zero,measure_univ] at hh
  rw [hh] at hb
  norm_num at hb

lemma finite_rectangle_positive (J : Finset ℕ) (O : ℕ→Set Cantor)
    (ho : ∀ n∈J, IsOpen (O n) ∧ (O n).Nonempty) :
    ν ((↑J : Set ℕ).pi O)≠0 := by
  rw [ν,Measure.infinitePi_pi _ (fun n hn => (ho n hn).1.measurableSet)]
  exact Finset.prod_ne_zero_iff.2 (fun n hn => μ_open_pos (ho n hn).1 (ho n hn).2)

lemma rectangles_independent (J : Finset ℕ) (O : ℕ→Set Cantor)
    (ho : ∀ n∈J, MeasurableSet (O n)) :
    ν ((↑J : Set ℕ).pi O ∩ fatOutside J) =
      ν ((↑J : Set ℕ).pi O)*ν (fatOutside J) := by
  classical
  let A := (↑J : Set ℕ)
  let B := Aᶜ
  let E : Set ((i : A)→Cantor) := Set.univ.pi (fun i => O i.val)
  let K : Set ((i : B)→Cantor) := Set.univ.pi (fun i => fat i.val)
  have hE : MeasurableSet E := MeasurableSet.univ_pi fun i => ho i.val i.property
  have hK : MeasurableSet K := MeasurableSet.univ_pi fun i => (fat_closed _).measurableSet
  have hInd : iIndepFun (fun i : ℕ => fun x : Grid => x i) ν :=
    iIndepFun_infinitePi (X:=fun _ => id) (fun _ => measurable_id)
  have h := hInd.indepFun_set A B disjoint_compl_right (fun _ => measurable_pi_apply _)
  have hi := (indepFun_iff_indepSet_preimage (by fun_prop) (by fun_prop)).1 h E K hE hK
  have hA : (fun x : Grid => fun i : A => x i.val) ⁻¹' E = A.pi O := by
    ext x; simp [E,Set.mem_pi,Subtype.forall]
  have hB : (fun x : Grid => fun i : B => x i.val) ⁻¹' K = fatOutside J := by
    ext x; simp [K,fatOutside,B,A,Set.mem_pi,Subtype.forall]
  rw [hA,hB] at hi
  exact (indepSet_iff_measure_inter_eq_mul
    (MeasurableSet.pi (Set.to_countable _) ho) (fatOutside_measurable J) _).1 hi

lemma rectangle_and_fat_positive (J : Finset ℕ) (O : ℕ→Set Cantor)
    (ho : ∀ n∈J, IsOpen (O n) ∧ (O n).Nonempty) :
    ν ((↑J : Set ℕ).pi O ∩ fatOutside J)≠0 := by
  rw [rectangles_independent _ _ (fun n hn => (ho n hn).1.measurableSet)]
  exact mul_ne_zero (finite_rectangle_positive J O ho) (fatOutside_positive J)

/-- The key closure statement for a nonempty basic relative open piece. -/
lemma relative_rectangle_positive (g : ℕ→ℕ) (J : Finset ℕ) (O : ℕ→Set Cantor)
    {x : Grid} (hx : x∈cone g) (ho : ∀ n∈J, IsOpen (O n) ∧ x n∈O n) :
    ν (closure (cone g ∩ (↑J : Set ℕ).pi O))≠0 := by
  classical
  let R := fun n => O n ∩ V n (g n)
  let T := fun n => if n∈J then R n else V n (g n)
  have hr : ∀ n∈J, IsOpen (R n) ∧ (R n).Nonempty :=
    fun n hn => ⟨(ho n hn).1.inter (V_open _ _),⟨x n,(ho n hn).2,hx n (mem_univ n)⟩⟩
  have he : cone g ∩ (↑J : Set ℕ).pi O = Set.univ.pi T := by
    ext y
    constructor
    · intro hy n _
      by_cases hn : n∈J
      · simp only [T,ite_eq_left hn,R,mem_inter_iff]
        exact ⟨hy.2 n hn,hy.1 n (mem_univ n)⟩
      · simpa [T,hn] using hy.1 n (mem_univ n)
    · intro hy
      constructor
      · intro n _
        have ht := hy n (mem_univ n)
        by_cases hn : n∈J
        · exact (show y n∈R n by simpa [T,hn] using ht).2
        · simpa [T,hn] using ht
      · intro n hn
        have hj : n∈J := hn
        exact (show y n∈R n by simpa [T,hj] using hy n (mem_univ n)).1
  have hsub : ((↑J : Set ℕ).pi R ∩ fatOutside J)⊆closure (Set.univ.pi T) := by
    rw [closure_pi_set]
    intro y hy n _
    by_cases hn : n∈J
    · simp only [T,ite_eq_left hn]
      exact subset_closure (hy.1 n hn)
    · simp only [T,ite_eq_right hn]
      exact fat_subset_closure_V n (g n) (hy.2 n hn)
  rw [he]
  intro hz
  exact rectangle_and_fat_positive J R hr (measure_mono_null hsub hz)

/-- A closed ambient null set has nowhere dense trace on every cone. -/
lemma trace_compl_dense (g : ℕ→ℕ) {K : Set Grid} (hK : IsClosed K) (hnull : ν K=0) :
    Dense ((Subtype.val : cone g→Grid) ⁻¹' K)ᶜ := by
  rw [dense_iff_inter_open]
  intro W hW hWne
  obtain ⟨x,hx⟩ := hWne
  obtain ⟨U,hU,he⟩ := isOpen_induced_iff.1 hW
  have hxU : x.val∈U := by rw [← he] at hx; exact hx
  obtain ⟨J,O,ho,hsub⟩ := isOpen_pi_iff.1 hU x.val hxU
  have hp := relative_rectangle_positive g J O x.property ho
  by_contra hn
  have hKsub : cone g ∩ (↑J : Set ℕ).pi O ⊆ K := by
    intro y hy
    by_contra hyK
    apply hn
    let ys : cone g := ⟨y,hy.1⟩
    refine ⟨ys,?_,hyK⟩
    rw [← he]
    exact hsub hy.2
  exact hp (measure_mono_null (closure_minimal hKsub hK) hnull)

/-- No countable collection of closed null sets covers any dominating cone. -/
theorem cone_avoids_closed_null (g : ℕ→ℕ) (K : ℕ→Set Grid)
    (hK : ∀ i,IsClosed (K i) ∧ ν (K i)=0) :
    ∃ x∈cone g,∀ i,x∉K i := by
  have : Nonempty (cone g) := (cone_nonempty g).to_subtype
  have : BaireSpace (cone g) := (cone_gdelta g).baireSpace_of_t2Space_locallyCompactSpace
  have hh := dense_iInter_of_isOpen_nat
    (fun i => ((hK i).1.preimage continuous_subtype_val).isOpen_compl :
      ∀ i : ℕ, IsOpen ((Subtype.val : cone g→Grid) ⁻¹' K i)ᶜ)
    (fun i => trace_compl_dense g (hK i).1 (hK i).2)
  obtain ⟨x,hx⟩ := hh.nonempty
  exact ⟨x.val,x.property,fun i => Set.mem_iInter.1 hx i⟩

#print axioms relative_rectangle_positive
#print axioms cone_avoids_closed_null
end
end ELuzin
