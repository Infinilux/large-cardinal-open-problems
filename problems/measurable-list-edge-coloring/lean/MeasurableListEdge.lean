import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Dynamics.SymbolicDynamics.Basic

/-! Kechris–Marks, Descriptive Graph Combinatorics (2020), Problem 8.6.
No ergodicity hypothesis: the Bernoulli shift obstruction is proved using finite
coordinate independence and approximation. -/

open Set Filter MeasureTheory ProbabilityTheory Topology MeasurableSpace TopologicalSpace
open scoped ENNReal NNReal symmDiff
namespace MeasurableListEdge
noncomputable section

abbrev Ω := ℤ → Bool

def half : unitInterval := ⟨(1/2 : ℝ),by norm_num,by norm_num⟩
def fairCoin : Measure Bool := bernoulliMeasure true false half
instance : IsProbabilityMeasure fairCoin := inferInstanceAs (IsProbabilityMeasure (bernoulliMeasure true false half))
def μ : Measure Ω := Measure.infinitePi (fun _ : ℤ => fairCoin)
instance : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℤ => fairCoin)))

lemma fairCoin_singleton (b : Bool) : fairCoin {b}=1/2 := by
  have hp : unitInterval.toNNReal half = (2:ℝ≥0)⁻¹ := by
    apply Subtype.ext
    change (1/2:ℝ) = (2:ℝ)⁻¹
    norm_num
  have hq : unitInterval.toNNReal (unitInterval.symm half) = (2:ℝ≥0)⁻¹ := by
    apply Subtype.ext
    change 1 - (1/2:ℝ) = (2:ℝ)⁻¹
    norm_num
  cases b
  · rw [fairCoin,bernoulliMeasure_apply_of_notMem_of_mem half (measurableSet_singleton _) (by simp) (by simp),hq,ENNReal.coe_inv_two]
    norm_num
  · rw [fairCoin,bernoulliMeasure_apply_of_mem_of_notMem half (measurableSet_singleton _) (by simp) (by simp),hp,ENNReal.coe_inv_two]
    norm_num

def reflect (n : ℤ) (x : Ω) : Ω := fun i => x (n-i)
def shift (n : ℤ) (x : Ω) : Ω := fun i => x (n+i)
def a : Ω → Ω := reflect 0
def b : Ω → Ω := reflect 1

lemma reflect_invol (n : ℤ) : Function.Involutive (reflect n) := by
  intro x
  funext i
  simp [reflect]
lemma a_invol : Function.Involutive a := reflect_invol 0
lemma b_invol : Function.Involutive b := reflect_invol 1
lemma ab_shift (x : Ω) : a (b x)=shift 1 x := by
  funext i
  simp [a,b,reflect,shift,sub_neg_eq_add]

lemma shift_add (n m : ℤ) (x : Ω) : shift n (shift m x)=shift (m+n) x := by
  funext i
  simp [shift,add_assoc]

lemma continuous_reflect (n : ℤ) : Continuous (reflect n) := by
  exact continuous_pi fun i => continuous_apply (n-i)
lemma continuous_shift (n : ℤ) : Continuous (shift n) := by
  exact continuous_pi fun i => continuous_apply (n+i)

def reflectHomeo (n : ℤ) : Ω ≃ₜ Ω where
  toFun := reflect n
  invFun := reflect n
  left_inv := reflect_invol n
  right_inv := reflect_invol n
  continuous_toFun := continuous_reflect n
  continuous_invFun := continuous_reflect n

def shiftHomeo (n : ℤ) : Ω ≃ₜ Ω where
  toFun := shift n
  invFun := shift (-n)
  left_inv := by intro x; rw [shift_add]; funext i; simp [shift]
  right_inv := by intro x; rw [shift_add]; funext i; simp [shift]
  continuous_toFun := continuous_shift n
  continuous_invFun := continuous_shift (-n)

lemma preserving_coord {f : ℤ → ℤ} (hf : Function.Injective f) :
    MeasurePreserving (fun x : Ω => fun i => x (f i)) μ μ := by
  refine ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (f i),?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj hf

lemma preserving_reflect (n : ℤ) : MeasurePreserving (reflect n) μ μ :=
  preserving_coord (by intro i j h; omega)
lemma preserving_shift (n : ℤ) : MeasurePreserving (shift n) μ μ :=
  preserving_coord (by intro i j h; omega)

def Depends (s : Finset ℤ) (C : Set Ω) : Prop :=
  ∀ x y : Ω, (∀ i ∈ s, x i=y i) → (x∈C ↔ y∈C)

lemma depends_cylinder (s : Finset ℤ) (U : Set (∀ _ : s, Bool)) :
    Depends s (cylinder s U) := by
  intro x y h
  have e : s.restrict x=s.restrict y := by
    funext i
    exact h i i.2
  change (s.restrict x∈U ↔ s.restrict y∈U)
  rw [e]

lemma depends_compl {s : Finset ℤ} {C : Set Ω} (hC : Depends s C) :
    Depends s Cᶜ := by
  intro x y h
  exact not_congr (hC x y h)

lemma depends_shift {s : Finset ℤ} {C : Set Ω} (hC : Depends s C) (n : ℤ) :
    Depends (s.image (fun i => n+i)) (shift n ⁻¹' C) := by
  intro x y h
  exact hC (shift n x) (shift n y) (fun i hi => h (n+i) (Finset.mem_image.mpr ⟨i,hi,rfl⟩))

lemma depends_measurable {s : Finset ℤ} {C : Set Ω} (hC : Depends s C) :
    MeasurableSet C := by
  classical
  let extn : (∀ _ : s, Bool) → Ω := fun x i => if h : i∈s then x ⟨i,h⟩ else false
  let U : Set (∀ _ : s, Bool) := extn ⁻¹' C
  have hc : C = cylinder s U := by
    ext x
    change x ∈ C ↔ extn (s.restrict x) ∈ C
    apply hC
    intro i hi
    simp [extn,hi,Finset.restrict]
  rw [hc]
  exact MeasurableSet.of_mem_measurableCylinders (cylinder_mem_measurableCylinders (α := fun _ : ℤ => Bool) s U MeasurableSet.of_discrete)

lemma depends_indep {s t : Finset ℤ} {C D : Set Ω} (hC : Depends s C)
    (hD : Depends t D) (hd : Disjoint s t) : μ.real (C∩D)=μ.real C*μ.real D := by
  classical
  let xs : (∀ _ : s, Bool) → Ω := fun x i => if h : i∈s then x ⟨i,h⟩ else false
  let xt : (∀ _ : t, Bool) → Ω := fun x i => if h : i∈t then x ⟨i,h⟩ else false
  let U : Set (∀ _ : s,Bool) := xs ⁻¹' C
  let V : Set (∀ _ : t,Bool) := xt ⁻¹' D
  have hc : C = s.restrict ⁻¹' U := by
    ext x
    apply hC
    intro i hi
    simp [xs,hi,Finset.restrict]
  have hD' : D = t.restrict ⁻¹' V := by
    ext x
    apply hD
    intro i hi
    simp [xt,hi,Finset.restrict]
  have hi : iIndepFun (fun i (x : Ω) => x i) μ :=
    iIndepFun_infinitePi (X := fun _ z => z) (P := fun _ : ℤ => fairCoin) (fun _ => measurable_id)
  have hind := hi.indepFun_finset s t hd (fun i => measurable_pi_apply i)
  have he := hind.measure_inter_preimage_eq_mul U V MeasurableSet.of_discrete MeasurableSet.of_discrete
  change μ (s.restrict ⁻¹' U ∩ t.restrict ⁻¹' V) = μ (s.restrict ⁻¹' U) * μ (t.restrict ⁻¹' V) at he
  rw [← hc,← hD'] at he
  simp only [measureReal_def,he,ENNReal.toReal_mul]

lemma approx {T : Set Ω} (hT : MeasurableSet T) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (C : Set Ω), Depends s C ∧ μ.real (T∆C) < ε := by
  have hd : μ.MeasureDense (measurableCylinders fun _ : ℤ => Bool) :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ isSetAlgebra_measurableCylinders generateFrom_measurableCylinders.symm
  obtain ⟨C,hC,hεC⟩ := hd.approx T hT (measure_ne_top μ _) ε hε
  obtain ⟨s,U,_,rfl⟩ := (mem_measurableCylinders C).mp hC
  refine ⟨s,_,depends_cylinder s U,?_⟩
  rw [measureReal_def,← ENNReal.toReal_ofReal hε.le]
  exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hεC

lemma shift_disjoint (s t : Finset ℤ) : ∃ n : ℕ,
    Disjoint s (t.image (fun i => (n : ℤ)+i)) := by
  classical
  have hb : BddAbove (↑((s ×ˢ t).image (fun p : ℤ×ℤ => p.1-p.2)) : Set ℤ) :=
    (Finset.finite_toSet _).bddAbove
  obtain ⟨m,hm⟩ := hb
  refine ⟨m.natAbs+1,Finset.disjoint_left.mpr ?_⟩
  intro i hi hj
  obtain ⟨j,hj,e⟩ := Finset.mem_image.mp hj
  have hh := hm (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,rfl⟩))
  omega

lemma real_error {T C : Set Ω} (hT : MeasurableSet T) (hC : MeasurableSet C) :
    |μ.real T - μ.real C| ≤ μ.real (T∆C) :=
  abs_measureReal_sub_le_measureReal_symmDiff hT.nullMeasurableSet hC.nullMeasurableSet

lemma measure_forward_invariance {T : Set Ω} (hT : MeasurableSet T)
    (hfor : ∀ x∈T, shift 1 x∈T) : μ.real T = 0 ∨ μ.real T = 1 := by
  by_contra h
  push Not at h
  have h0 : 0 < μ.real T := lt_of_le_of_ne measureReal_nonneg (Ne.symm h.1)
  have ht1 : μ.real T ≤ 1 := by
    have hu := measureReal_mono (μ := μ) (subset_univ T)
    exact hu.trans (by simp)
  have h1 : 0 < 1-μ.real T := by linarith [lt_of_le_of_ne ht1 h.2]
  let ε := μ.real T*(1-μ.real T)/16
  have he : 0 < ε := by dsimp [ε]; positivity
  have he0 : ε < μ.real T/2 := by dsimp [ε]; nlinarith
  have he1 : ε < (1-μ.real T)/2 := by dsimp [ε]; nlinarith
  obtain ⟨s,C,hC,her⟩ := approx hT he
  have hmC := depends_measurable hC
  have hclose := real_error hT hmC
  have hp : μ.real T/2 < μ.real C := by
    linarith [le_abs_self (μ.real T-μ.real C)]
  have hq : (1-μ.real T)/2 < μ.real Cᶜ := by
    rw [measureReal_compl hmC]; simp
    linarith [neg_le_abs (μ.real T-μ.real C)]
  obtain ⟨n,hn⟩ := shift_disjoint s s
  have hsT : ∀ x∈T, shift (n : ℤ) x∈T := by
    intro x hx
    clear hn
    induction n with
    | zero =>
      have e : shift 0 x=x := by funext i; simp [shift]
      simpa only [Nat.cast_zero,e] using hx
    | succ n ih =>
      have e : shift ((n+1 : ℕ):ℤ) x = shift 1 (shift (n:ℤ) x) := by
        rw [shift_add]; simp
      rw [e]
      exact hfor _ ih
  have hI := depends_indep hC (depends_shift (depends_compl hC) n) hn
  have hpres := preserving_shift n
  rw [hpres.measureReal_preimage hmC.compl.nullMeasurableSet] at hI
  have hdiff : C∩(shift n ⁻¹' Cᶜ) ⊆ (T∆C)∪(shift n ⁻¹' (T∆C)) := by
    intro x hx
    by_cases hxt : x∈T
    · right
      have hp' := hsT x hxt
      exact Or.inl ⟨hp',hx.2⟩
    · left
      exact Or.inr ⟨hx.1,hxt⟩
  have hh := (measureReal_mono (μ := μ) hdiff).trans (measureReal_union_le _ _)
  rw [hI,hpres.measureReal_preimage (hT.symmDiff hmC).nullMeasurableSet] at hh
  have hmul : μ.real T/2*((1-μ.real T)/2) < μ.real C * μ.real Cᶜ :=
    mul_lt_mul hp hq.le (by positivity) (by linarith)
  dsimp [ε] at her
  nlinarith


lemma open_prefix {U : Set Ω} (hU : IsOpen U) {x : Ω} (hx : x∈U) :
    ∃ s : Finset ℤ, ∀ y : Ω, (∀ i∈s,y i=x i) → y∈U := by
  have h := hU.mem_nhds hx
  rw [nhds_pi] at h
  simp_rw [nhds_discrete] at h
  obtain ⟨s,hs,hsub⟩ := Filter.mem_pi_pure.mp h
  exact ⟨hs.toFinset,fun y hy => hsub y (by simpa using hy)⟩

lemma topological_mixing {U V : Set Ω} (hU : IsOpen U) (hV : IsOpen V)
    (hU' : U.Nonempty) (hV' : V.Nonempty) :
    ∃ n : ℕ, (U ∩ shift (n:ℤ) ⁻¹' V).Nonempty := by
  classical
  obtain ⟨x,hx⟩ := hU'
  obtain ⟨y,hy⟩ := hV'
  obtain ⟨s,hs⟩ := open_prefix hU hx
  obtain ⟨t,ht⟩ := open_prefix hV hy
  obtain ⟨n,hn⟩ := shift_disjoint s t
  let z : Ω := fun i => if i∈s then x i else y (i-(n:ℤ))
  refine ⟨n,z,hs z (fun i hi => by simp [z,hi]),ht (shift n z) ?_⟩
  intro i hi
  have hd : (n:ℤ)+i∉s := fun hh => Finset.disjoint_left.mp hn hh (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  simp [shift,z,hd]

lemma category_forward_invariance {T : Set Ω} (hT : BaireMeasurableSet T)
    (hfor : ∀ x∈T, shift 1 x∈T) : IsMeagre T ∨ IsMeagre Tᶜ := by
  by_contra h
  push Not at h
  obtain ⟨U,hU,heU⟩ := hT.residualEq_isOpen
  obtain ⟨V,hV,heV⟩ := hT.compl.residualEq_isOpen
  have hU' : U.Nonempty := by
    by_contra hh
    have hE : U=∅ := Set.not_nonempty_iff_eq_empty.mp hh
    rw [hE] at heU
    exact h.1 (by
      change Tᶜ∈residual Ω
      exact heU.mono (by simp))
  have hV' : V.Nonempty := by
    by_contra hh
    have hE : V=∅ := Set.not_nonempty_iff_eq_empty.mp hh
    rw [hE] at heV
    exact h.2 (by
      change (Tᶜ)ᶜ∈residual Ω
      exact heV.mono (by simp))
  obtain ⟨n,hn⟩ := topological_mixing hU hV hU' hV'
  have ht : ∀ x∈T, shift (n:ℤ) x∈T := by
    intro x hx
    clear hn
    induction n with
    | zero =>
      have e : shift 0 x=x := by funext i; simp [shift]
      simpa only [Nat.cast_zero,e] using hx
    | succ n ih =>
      have e : shift ((n+1 : ℕ):ℤ) x = shift 1 (shift (n:ℤ) x) := by
        rw [shift_add]; simp
      rw [e]
      exact hfor _ ih
  have hpre := tendsto_residual_of_isOpenMap (continuous_shift n) (shiftHomeo n).isOpenMap
  have he : {x : Ω | (x∈T ↔ x∈U) ∧ (shift n x∈Tᶜ ↔ shift n x∈V)} ∈ residual Ω := by
    have h1 : ∀ᶠ x in residual Ω, x∈T ↔ x∈U := heU
    have h2 : ∀ᶠ x in residual Ω, shift n x∈Tᶜ ↔ shift n x∈V :=
      hpre.eventually heV
    exact h1.and h2
  obtain ⟨x,hx,hh⟩ := (dense_of_mem_residual he).inter_open_nonempty
    (U∩shift n ⁻¹' V) (hU.inter (hV.preimage (continuous_shift n))) hn
  exact (hh.2.mpr hx.2) (ht x (hh.1.mpr hx.1))

def Fix (n : ℤ) : Set Ω := {x | reflect n x=x}
def Good : Set Ω := {x | ∀ n : ℤ, reflect n x ≠ x}

lemma fix_closed (n : ℤ) : IsClosed (Fix n) := isClosed_eq (continuous_reflect n) continuous_id

lemma fresh_reflect (s : Finset ℤ) (n : ℤ) :
    ∃ i : ℤ, i∉s ∧ n-i∉s ∧ i≠n-i := by
  classical
  let t := s ∪ s.image (fun j => n-j) ∪ {n,0}
  obtain ⟨m,hm⟩ := t.finite_toSet.bddAbove
  have hmn : n≤m := hm (by simp [t])
  have hm0 : 0≤m := hm (by simp [t])
  refine ⟨m+1,?_,?_,by omega⟩
  · intro h
    have hh := hm (show m+1∈(↑t : Set ℤ) by simp [t,h])
    omega
  · intro h
    have hmem : m+1 ∈ t := by
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨n-(m+1),h,by omega⟩
    have hh := hm (show m+1 ∈ (↑t : Set ℤ) from hmem)
    omega

lemma fix_nowhere_dense (n : ℤ) : IsNowhereDense (Fix n) := by
  classical
  rw [IsNowhereDense,(fix_closed n).closure_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s,hs⟩ := open_prefix isOpen_interior hx
  obtain ⟨i,hi,hj,hne⟩ := fresh_reflect s n
  let y : Ω := fun k => if k=i then true else if k=n-i then false else x k
  have hy : y∈interior (Fix n) := hs y (fun k hk => by
    have hki : k≠i := fun e => hi (e ▸ hk)
    have hkj : k≠n-i := fun e => hj (e ▸ hk)
    simp [y,hki,hkj])
  have hf := congrFun (interior_subset hy : reflect n y=y) i
  simp [reflect,y,Ne.symm hne] at hf

lemma eval_mass (i : ℤ) (v : Bool) : μ.real {x | x i=v} = 1/2 := by
  have h := Measure.infinitePi_map_eval (fun _ : ℤ => fairCoin) i
  have h' := congrArg (fun m : Measure Bool => m {v}) h
  rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _),fairCoin_singleton] at h'
  change μ {x | x i=v} = 1/2 at h'
  simp [measureReal_def,h']

lemma fix_null (n : ℤ) : μ (Fix n)=0 := by
  classical
  apply (measureReal_eq_zero_iff (μ := μ)).mp
  by_contra h
  have hp : 0 < μ.real (Fix n) := lt_of_le_of_ne measureReal_nonneg (Ne.symm h)
  obtain ⟨s,C,hC,her⟩ := approx (fix_closed n).measurableSet (show 0 < μ.real (Fix n)/8 by positivity)
  obtain ⟨i,hi,hj,hne⟩ := fresh_reflect s n
  let U : Set Ω := {x | x i=true}
  let V : Set Ω := {x | x (n-i)=false}
  have hU : Depends {i} U := by intro x y hxy; change (x i=true ↔ y i=true); rw [hxy _ (by simp)]
  have hV : Depends {n-i} V := by intro x y hxy; change (x (n-i)=false ↔ y (n-i)=false); rw [hxy _ (by simp)]
  have hUV : Depends {i,n-i} (U∩V) := by
    intro x y hxy
    exact and_congr (hU x y (by simpa using fun k (hk : k=i) => hxy k (by simp [hk])))
      (hV x y (by simpa using fun k (hk : k=n-i) => hxy k (by simp [hk])))
  have hmass := depends_indep hU hV (by simp [hne])
  have hmass' : μ.real (U∩V)=1/4 := by
    rw [hmass,show μ.real U=1/2 from eval_mass i true,show μ.real V=1/2 from eval_mass (n-i) false]
    norm_num
  have hcUV := depends_indep hC hUV (by simp [Finset.disjoint_insert_right,hi,hj])
  have hsub : C ∩ (U∩V) ⊆ Fix n ∆ C := by
    intro x hx
    right
    refine ⟨hx.1,?_⟩
    intro hfix
    have he := congrFun (show reflect n x=x from hfix) i
    change x (n-i)=x i at he
    rw [show x i=true from hx.2.1,show x (n-i)=false from hx.2.2] at he
    contradiction
  have hbound := measureReal_mono (μ := μ) hsub
  rw [hcUV,hmass'] at hbound
  have hl := real_error (fix_closed n).measurableSet (depends_measurable hC)
  linarith [le_abs_self (μ.real (Fix n)-μ.real C)]

lemma good_compl : Goodᶜ = ⋃ n : ℤ, Fix n := by
  ext x
  simp [Good,Fix]

lemma good_measurable : MeasurableSet Good := by
  rw [← compl_compl Good,good_compl]
  exact (MeasurableSet.iUnion fun n => (fix_closed n).measurableSet).compl

lemma good_conull : μ Goodᶜ=0 := by
  rw [good_compl,measure_iUnion_null_iff]
  exact fix_null

lemma good_comeager : Good ∈ residual Ω := by
  have h : IsMeagre Goodᶜ := by
    rw [good_compl]
    exact isMeagre_iUnion fun n => (fix_nowhere_dense n).isMeagre
  simpa [IsMeagre] using h

lemma good_reflect (k : ℤ) {x : Ω} (hx : x∈Good) : reflect k x∈Good := by
  intro n hn
  apply hx (2*k-n)
  funext i
  have he := congrFun hn (k-i)
  simp only [reflect] at he ⊢
  convert he using 2 <;> omega

lemma good_a {x : Ω} (hx : x∈Good) : a x∈Good := good_reflect 0 hx
lemma good_b {x : Ω} (hx : x∈Good) : b x∈Good := good_reflect 1 hx
lemma good_a_ne {x : Ω} (hx : x∈Good) : a x≠x := hx 0
lemma good_b_ne {x : Ω} (hx : x∈Good) : b x≠x := hx 1


/-- Orientation of the two reflection edges on an invariant set. -/
structure Incoming (A P Q : Set Ω) : Prop where
  invA : ∀ x∈A, a x∈A
  invB : ∀ x∈A, b x∈A
  subP : P⊆A
  subQ : Q⊆A
  flipA : ∀ x∈A, a x∈P ↔ x∉P
  flipB : ∀ x∈A, b x∈Q ↔ x∉Q
  disj : Disjoint P Q

lemma Incoming.forward {A P Q : Set Ω} (h : Incoming A P Q) :
    ∀ x∈P, shift 1 x∈P := by
  intro x hx
  have hA := h.subP hx
  have hQ : x∉Q := fun hq => Set.disjoint_left.mp h.disj hx hq
  have hb : b x∈Q := (h.flipB x hA).mpr hQ
  have hbp : b x∉P := fun hh => Set.disjoint_left.mp h.disj hh hb
  have hbA := h.invB x hA
  rw [← ab_shift]
  exact (h.flipA (b x) hbA).mpr hbp

lemma Incoming.preimage {A P Q : Set Ω} (h : Incoming A P Q) :
    a ⁻¹' P=A\P := by
  ext x
  constructor
  · intro hx
    have hA := h.invA (a x) (h.subP hx)
    rw [a_invol x] at hA
    exact ⟨hA,(h.flipA x hA).mp hx⟩
  · intro hx
    exact (h.flipA x hx.1).mpr hx.2

lemma no_measurable_incoming {A P Q : Set Ω}
    (hA : MeasurableSet A) (hAc : μ Aᶜ=0) (hP : MeasurableSet P)
    (h : Incoming A P Q) : False := by
  have hA1 : μ.real A=1 := by
    have hh := measureReal_add_measureReal_compl (μ := μ) hA
    simp [measureReal_def,hAc] at hh ⊢
    exact hh
  have he := (preserving_reflect 0).measureReal_preimage hP.nullMeasurableSet
  change μ.real (a ⁻¹' P)=μ.real P at he
  rw [h.preimage,measureReal_sdiff h.subP hP,hA1] at he
  rcases measure_forward_invariance hP h.forward with h0|h1 <;> linarith

lemma no_baire_incoming {A P Q : Set Ω}
    (hAc : A∈residual Ω) (hP : BaireMeasurableSet P) (h : Incoming A P Q) : False := by
  have hpre : ∀ {T : Set Ω}, IsMeagre T → IsMeagre (a ⁻¹' T) :=
    fun hT => hT.preimage_of_isOpenMap (continuous_reflect 0) (reflectHomeo 0).isOpenMap
  have hpq : a ⁻¹' (A\P)=P := by
    rw [← h.preimage]
    ext x
    change a (a x)∈P ↔ x∈P
    rw [a_invol x]
  have hAlarge : ¬ IsMeagre A := by
    intro hsmall
    have hc : Aᶜ∈residual Ω := hsmall
    have he : (∅ : Set Ω)∈residual Ω := by simpa using inter_mem hAc hc
    exact (dense_of_mem_residual he).nonempty.ne_empty rfl
  apply hAlarge
  have hBoth : IsMeagre P ∧ IsMeagre (A\P) := by
    rcases category_forward_invariance hP h.forward with hsmall|hsmall
    · exact ⟨hsmall,h.preimage ▸ hpre hsmall⟩
    · have hdiff : IsMeagre (A\P) := hsmall.mono (sdiff_subset_compl A P)
      exact ⟨hpq ▸ hpre hdiff,hdiff⟩
  have hs := hBoth.1.union hBoth.2
  apply hs.mono
  intro x hx
  by_cases hp : x∈P
  · exact Or.inl hp
  · exact Or.inr ⟨hx,hp⟩

abbrev Label := Fin 4 ⊕ Fin 4
local instance : MeasurableSingletonClass Label := ⟨by
  intro l
  rw [measurableSet_sum_iff]
  exact ⟨MeasurableSet.of_discrete,MeasurableSet.of_discrete⟩⟩
local instance : BorelSpace Label := ⟨by
  rw [borel_eq_top_of_discrete]
  apply MeasurableSpace.ext
  intro S
  exact ⟨fun _ => trivial,fun _ => (Set.to_countable S).measurableSet⟩⟩
abbrev Y := Ω × Label
abbrev L : Fin 4 → Label := Sum.inl
abbrev R : Fin 4 → Label := Sum.inr

/-- Color-indexed involutions: K_{4,4} without the (0,0) edge, plus two ports. -/
def step (c : Fin 4) (v : Y) : Y :=
  match v.2 with
  | .inl i => if i=0 ∧ c=0 then (a v.1,L 0) else (v.1,R (i+c))
  | .inr j => if j=0 ∧ c=0 then (b v.1,R 0) else (v.1,L (j-c))

lemma step_invol (c : Fin 4) : Function.Involutive (step c) := by
  rintro ⟨x,i|j⟩ <;> fin_cases c
  all_goals first | fin_cases i | fin_cases j
  all_goals simp [step]
  all_goals first | exact a_invol x | exact b_invol x | decide

lemma step_inj (v : Y) : Function.Injective (fun c => step c v) := by
  rintro c d h
  rcases v with ⟨x,i|j⟩ <;> fin_cases c <;> fin_cases d
  all_goals first | fin_cases i | fin_cases j
  all_goals simp [step] at h ⊢

lemma step_no_fix {v : Y} (hv : v.1∈Good) (c : Fin 4) : step c v≠v := by
  rcases v with ⟨x,i|j⟩ <;> fin_cases c
  all_goals first | fin_cases i | fin_cases j
  all_goals simp [step,good_a_ne hv,good_b_ne hv]

lemma step_good {v : Y} (hv : v.1∈Good) (c : Fin 4) : (step c v).1∈Good := by
  rcases v with ⟨x,i|j⟩
  · by_cases hh : i=0 ∧ c=0
    · simpa [step,hh] using good_a hv
    · simpa [step,hh] using hv
  · by_cases hh : j=0 ∧ c=0
    · simpa [step,hh] using good_b hv
    · simpa [step,hh] using hv

lemma step_continuous (c : Fin 4) : Continuous (step c) := by
  apply continuous_prod_of_discrete_right.mpr
  rintro (i|j)
  · by_cases hh : i=0 ∧ c=0
    · simp only [step,ite_eq_left hh]
      exact (continuous_reflect 0).prodMk continuous_const
    · simp only [step,ite_eq_right hh]
      exact continuous_id.prodMk continuous_const
  · by_cases hh : j=0 ∧ c=0
    · simp only [step,ite_eq_left hh]
      exact (continuous_reflect 1).prodMk continuous_const
    · simp only [step,ite_eq_right hh]
      exact continuous_id.prodMk continuous_const

def Adj (v w : Y) : Prop := v.1∈Good ∧ ∃ c : Fin 4, step c v=w

lemma adj_symm {v w : Y} (h : Adj v w) : Adj w v := by
  obtain ⟨hg,c,rfl⟩ := h
  exact ⟨step_good hg c,c,step_invol c v⟩

lemma adj_irrefl (v : Y) : ¬ Adj v v := by
  rintro ⟨hg,c,hc⟩
  exact step_no_fix hg c hc

lemma adj_borel : MeasurableSet {e : Y×Y | Adj e.1 e.2} := by
  have e : {e : Y×Y | Adj e.1 e.2} =
      (fun e : Y×Y => e.1.1) ⁻¹' Good ∩ ⋃ c : Fin 4,{e | step c e.1=e.2} := by
    ext e; simp [Adj]
  rw [e]
  exact (good_measurable.preimage (measurable_fst.comp measurable_fst)).inter
    (MeasurableSet.iUnion fun c => (isClosed_eq ((step_continuous c).comp continuous_fst) continuous_snd).measurableSet)

lemma neighbors_eq (v : Y) (hv : v.1∈Good) :
    {w : Y | Adj v w}=Set.range (fun c : Fin 4 => step c v) := by
  ext w
  simp [Adj,hv,eq_comm]
lemma degree_good (v : Y) (hv : v.1∈Good) : ({w : Y | Adj v w}).encard=4 := by
  rw [neighbors_eq v hv,(step_inj v).encard_range]
  simp
lemma bounded_degree (v : Y) : ({w : Y | Adj v w}).encard≤4 := by
  by_cases h : v.1∈Good
  · rw [degree_good v h]
  · have e : {w : Y | Adj v w}=∅ := by ext w; simp [Adj,h]
    simp [e]

lemma internal_adj {x : Ω} (hx : x∈Good) (i j : Fin 4) (hij : (i,j)≠(0,0)) :
    Adj (x,L i) (x,R j) := by
  refine ⟨hx,j-i,?_⟩
  have h : ¬ (i=0 ∧ j-i=0) := by
    rintro ⟨rfl,h⟩
    exact hij (by simpa using h)
  simp [step,h]

lemma left_external {x : Ω} (hx : x∈Good) : Adj (x,L 0) (a x,L 0) :=
  ⟨hx,0,by simp [step]⟩
lemma right_external {x : Ω} (hx : x∈Good) : Adj (x,R 0) (b x,R 0) :=
  ⟨hx,0,by simp [step]⟩

/-- Saturation means it includes every neighbor of each of its vertices. -/
def Invariant (C : Set Y) : Prop := ∀ v∈C, ∀ w, Adj v w → w∈C

def Aof (C : Set Y) : Set Ω := Good ∩ (fun x => (x,L 0)) ⁻¹' C

lemma block_in {C : Set Y} (hC : Invariant C) {x : Ω} (hx : x∈Aof C) :
    ∀ l : Label, (x,l)∈C := by
  have hr1 := hC (x,L 0) hx.2 (x,R 1) (internal_adj hx.1 0 1 (by decide))
  have hl : ∀ i : Fin 4, (x,L i)∈C := fun i =>
    hC (x,R 1) hr1 (x,L i) (adj_symm (internal_adj hx.1 i 1 (by simp)))
  have hr : ∀ j : Fin 4, (x,R j)∈C := fun j =>
    hC (x,L 1) (hl 1) (x,R j) (internal_adj hx.1 1 j (by simp))
  rintro (i|j)
  · exact hl i
  · exact hr j

lemma A_invA {C : Set Y} (hC : Invariant C) {x : Ω} (hx : x∈Aof C) :
    a x∈Aof C := ⟨good_a hx.1,hC (x,L 0) hx.2 (a x,L 0) (left_external hx.1)⟩

lemma A_invB {C : Set Y} (hC : Invariant C) {x : Ω} (hx : x∈Aof C) :
    b x∈Aof C := by
  have hx' : (b x,R 0)∈C := hC (x,R 0) (block_in hC hx _) (b x,R 0) (right_external hx.1)
  have hg := good_b hx.1
  have hl : (b x,L 1)∈C := hC _ hx' _ (adj_symm (internal_adj hg 1 0 (by decide)))
  have hr : (b x,R 1)∈C := hC _ hl _ (internal_adj hg 1 1 (by decide))
  exact ⟨hg,hC _ hr _ (adj_symm (internal_adj hg 0 1 (by decide)))⟩

lemma A_measurable {C : Set Y} (hC : MeasurableSet C) : MeasurableSet (Aof C) :=
  good_measurable.inter (hC.preimage (measurable_id.prodMk measurable_const))

def unif : Measure Label := (8:ℝ≥0∞)⁻¹ • Measure.count
instance : IsProbabilityMeasure unif := by
  refine ⟨?_⟩
  simp [unif]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def μY : Measure Y := μ.prod unif
instance : IsProbabilityMeasure μY := inferInstanceAs (IsProbabilityMeasure (μ.prod unif))
lemma unif_single (l : Label) : unif {l}=1/8 := by
  simp [unif,div_eq_mul_inv]

lemma A_conull {C : Set Y} (hnull : μY Cᶜ=0) :
    μ (Aof C)ᶜ=0 := by
  have hS : (Aof C)ᶜ ∩ Good = (fun x => (x,L 0)) ⁻¹' Cᶜ ∩ Good := by
    ext x; simp [Aof]; tauto
  have hsub : ((Aof C)ᶜ ∩ Good) ×ˢ ({L 0} : Set Label) ⊆ Cᶜ := by
    rintro ⟨x,l⟩ ⟨hx,hl⟩
    rw [Set.mem_singleton_iff] at hl
    change l=L 0 at hl
    subst l
    rw [hS] at hx
    exact hx.1
  have hz := measure_mono (μ := μY) hsub
  rw [hnull,μY,Measure.prod_prod,unif_single] at hz
  have h0 : μ ((Aof C)ᶜ∩Good)=0 := by
    have he : μ ((Aof C)ᶜ∩Good)*(1/8:ℝ≥0∞)=0 := le_antisymm hz bot_le
    exact (mul_eq_zero.mp he).resolve_right (by norm_num)
  have he : (Aof C)ᶜ ⊆ ((Aof C)ᶜ∩Good)∪Goodᶜ := by intro x hx; by_cases hh : x∈Good <;> simp [hx,hh]
  exact le_antisymm ((measure_mono he).trans (by
      have hh := measure_union_le (μ := μ) ((Aof C)ᶜ∩Good) Goodᶜ
      simpa only [h0,good_conull,zero_add] using hh)) bot_le

lemma A_comeager {C : Set Y} (hC : C∈residual Y) : Aof C∈residual Ω := by
  have hc : Continuous (fun x : Ω => (x,L 0)) := continuous_id.prodMk continuous_const
  have ho : IsOpenMap (fun x : Ω => (x,L 0)) := by
    intro U hu
    have e : (fun x : Ω => (x,L 0)) '' U=U ×ˢ {L 0} := by ext ⟨x,l⟩; simp [Set.mem_prod]; aesop
    rw [e]
    exact hu.prod (isOpen_discrete _)
  exact inter_mem good_comeager (tendsto_residual_of_isOpenMap hc ho hC)


def Proper {K : Type} (C : Set Y) (f : Y×Y → K) : Prop :=
  (∀ v∈C, ∀ w, Adj v w → f (v,w)=f (w,v)) ∧
  (∀ v∈C, ∀ w z, Adj v w → Adj v z → f (v,w)=f (v,z) → w=z)

noncomputable def ordColor (e : Y×Y) : Fin 4 := by
  classical
  exact if h : ∃ c : Fin 4, step c e.1=e.2 then h.choose else 0

lemma ordColor_eq (v : Y) (c : Fin 4) : ordColor (v,step c v)=c := by
  classical
  unfold ordColor
  have h : ∃ d : Fin 4, step d v=step c v := ⟨c,rfl⟩
  rw [dite_eq_left h]
  exact step_inj v h.choose_spec

lemma ordColor_proper : Proper Set.univ ordColor := by
  constructor
  · rintro v _ w ⟨_,c,rfl⟩
    rw [ordColor_eq]
    have h := ordColor_eq (step c v) c
    rw [step_invol c v] at h
    exact h.symm
  · rintro v _ w z ⟨_,c,rfl⟩ ⟨_,d,rfl⟩ h
    rw [ordColor_eq,ordColor_eq] at h
    rw [h]

lemma ordColor_measurable : Measurable ordColor := by
  classical
  apply measurable_to_countable'
  intro c
  change MeasurableSet {e : Y×Y | ordColor e=c}
  let E (d : Fin 4) : Set (Y×Y) := {e | step d e.1=e.2}
  have hE (d : Fin 4) : MeasurableSet (E d) :=
    (isClosed_eq ((step_continuous d).comp continuous_fst) continuous_snd).measurableSet
  by_cases hc : c=0
  · subst c
    have hEq : {e : Y×Y | ordColor e=0} = E 0 ∪ (⋃ d : Fin 4,E d)ᶜ := by
      ext ⟨v,w⟩
      by_cases h : ∃ d : Fin 4,step d v=w
      · obtain ⟨d,rfl⟩ := h
        have he : ∃ d' : Fin 4,step d' v=step d v := ⟨d,rfl⟩
        simp only [mem_ofPred_eq,ordColor_eq,mem_union,mem_compl_iff,mem_iUnion,E,not_exists]
        have he' : ∀ d' : Fin 4, step d' v = step d v → d'=d := fun d' hh => step_inj v hh
        constructor
        · intro hh
          exact Or.inl (by simp [← hh])
        · rintro (hh|hh)
          · exact (he' 0 hh).symm
          · exact (hh d rfl).elim
      · have h0 : ordColor (v,w)=0 := by
          unfold ordColor
          exact dite_eq_right h
        simp only [mem_ofPred_eq,h0,true_iff,mem_union,mem_compl_iff,mem_iUnion,E]
        exact Or.inr h
    rw [hEq]
    exact (hE 0).union ((MeasurableSet.iUnion hE).compl)
  · have hEq : {e : Y×Y | ordColor e=c}=E c := by
      ext ⟨v,w⟩
      by_cases h : ∃ d : Fin 4,step d v=w
      · obtain ⟨d,rfl⟩ := h
        change ordColor (v,step d v)=c ↔ step c v=step d v
        rw [ordColor_eq]
        exact ⟨fun e => e ▸ rfl,fun e => (step_inj v e).symm⟩
      · have h0 : ordColor (v,w)=0 := by
          unfold ordColor
          exact dite_eq_right h
        change ordColor (v,w)=c ↔ step c v=w
        rw [h0]
        exact ⟨fun he => (hc he.symm).elim,fun he => (h ⟨c,he⟩).elim⟩
    rw [hEq]
    exact hE c

def enum : ℕ → ℤ := (exists_surjective_nat ℤ).choose
lemma enum_surj : Function.Surjective enum := (exists_surjective_nat ℤ).choose_spec

def Lex (x y : Ω) : Prop :=
  ∃ n : ℕ, x (enum n)=false ∧ y (enum n)=true ∧ ∀ m<n,x (enum m)=y (enum m)

lemma lex_asymm {x y : Ω} (h : Lex x y) : ¬ Lex y x := by
  rintro ⟨m,hm1,hm2,hm3⟩
  obtain ⟨n,hn1,hn2,hn3⟩ := h
  rcases lt_trichotomy m n with hmn|hmn|hnm
  · have e := hn3 m hmn
    rw [hm1,hm2] at e
    contradiction
  · subst m
    rw [hn1] at hm2
    contradiction
  · have e := hm3 n hnm
    rw [hn1,hn2] at e
    contradiction

lemma lex_total {x y : Ω} (h : x≠y) : Lex x y ∨ Lex y x := by
  classical
  have he : ∃ n : ℕ, x (enum n)≠y (enum n) := by
    by_contra hn
    push Not at hn
    apply h
    funext i
    obtain ⟨n,rfl⟩ := enum_surj i
    exact hn n
  let n := Nat.find he
  have hn := Nat.find_spec he
  have hmin : ∀ m<n,x (enum m)=y (enum m) := fun m hm => not_not.mp (Nat.find_min he hm)
  cases hx : x (enum n) <;> cases hy : y (enum n)
  · exact (hn (hx.trans hy.symm)).elim
  · exact Or.inl ⟨n,hx,hy,hmin⟩
  · exact Or.inr ⟨n,hy,hx,fun m hm => (hmin m hm).symm⟩
  · exact (hn (hx.trans hy.symm)).elim

lemma lex_measurable : MeasurableSet {p : Ω×Ω | Lex p.1 p.2} := by
  have e : {p : Ω×Ω | Lex p.1 p.2} =
      ⋃ n : ℕ, ({p | p.1 (enum n)=false} ∩ {p | p.2 (enum n)=true}) ∩
        ⋂ m : { m : ℕ // m<n }, {p | p.1 (enum m)=p.2 (enum m)} := by
    ext p; simp [Lex,and_assoc]
  rw [e]
  apply MeasurableSet.iUnion
  intro n
  exact ((measurableSet_singleton false).preimage ((measurable_pi_apply _).comp measurable_fst) |>.inter
    ((measurableSet_singleton true).preimage ((measurable_pi_apply _).comp measurable_snd))).inter
      (MeasurableSet.iInter fun m =>
        (isClosed_eq ((continuous_apply _).comp continuous_fst) ((continuous_apply _).comp continuous_snd)).measurableSet)

def sign (f : Ω → Ω) (x : Ω) : Bool := by
  classical
  exact if Lex x (f x) then true else false

lemma sign_flip {f : Ω → Ω} (hf : Function.Involutive f) {x : Ω} (hx : f x≠x) :
    sign f (f x)≠sign f x := by
  classical
  unfold sign
  rw [hf]
  rcases lex_total hx.symm with h|h
  · simp [h,lex_asymm h]
  · simp [h,lex_asymm h]

lemma sign_measurable {f : Ω → Ω} (hf : Measurable f) : Measurable (sign f) := by
  classical
  have hm : MeasurableSet {x : Ω | Lex x (f x)} :=
    lex_measurable.preimage (measurable_id.prodMk hf)
  unfold sign
  exact Measurable.ite hm measurable_const measurable_const

abbrev VColor := Label × Bool
abbrev Color := VColor × Fin 2

def vcolor (v : Y) : VColor :=
  (v.2,match v.2 with | .inl _ => sign a v.1 | .inr _ => sign b v.1)

lemma vcolor_measurable : Measurable vcolor := by
  apply measurable_snd.prodMk
  apply measurable_from_prod_countable_left
  rintro (i|j)
  · exact sign_measurable (continuous_reflect 0).measurable
  · exact sign_measurable (continuous_reflect 1).measurable

lemma vcolor_adj {v w : Y} (h : Adj v w) : vcolor v≠vcolor w := by
  obtain ⟨hg,c,rfl⟩ := h
  rcases v with ⟨x,i|j⟩
  · by_cases hh : i=0 ∧ c=0
    · obtain ⟨rfl,rfl⟩ := hh
      simpa [step,vcolor] using (sign_flip a_invol (good_a_ne hg)).symm
    · simp [step,hh,vcolor]
  · by_cases hh : j=0 ∧ c=0
    · obtain ⟨rfl,rfl⟩ := hh
      simpa [step,vcolor] using (sign_flip b_invol (good_b_ne hg)).symm
    · simp [step,hh,vcolor]

def palette (v : Y) : Finset Color :=
  Finset.univ.image fun i : Fin 2 => (vcolor v,i)
def edgeList (e : Y×Y) : Finset Color := palette e.1 ∪ palette e.2

lemma mem_palette {v : Y} {k : Color} : k∈palette v ↔ k.1=vcolor v := by
  classical
  simp only [palette,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨_,h⟩ => (congrArg Prod.fst h).symm,fun h => ⟨k.2,Prod.ext h.symm rfl⟩⟩

lemma palette_card (v : Y) : (palette v).card=2 := by
  classical
  rw [palette,Finset.card_image_of_injective]
  · simp
  · exact fun _ _ h => congrArg Prod.snd h

lemma list_card {v w : Y} (h : Adj v w) : (edgeList (v,w)).card=4 := by
  classical
  have hd : Disjoint (palette v) (palette w) := Finset.disjoint_left.mpr fun c hv hw =>
    vcolor_adj h ((mem_palette.mp hv).symm.trans (mem_palette.mp hw))
  rw [edgeList,Finset.card_union_of_disjoint hd,palette_card,palette_card]

lemma list_symm (v w : Y) : edgeList (v,w)=edgeList (w,v) := Finset.union_comm _ _

lemma list_borel (k : Color) : MeasurableSet {e : Y×Y | k∈edgeList e} := by
  classical
  have he : {e : Y×Y | k∈edgeList e} =
    (fun e : Y×Y => vcolor e.1) ⁻¹' {k.1} ∪ (fun e : Y×Y => vcolor e.2) ⁻¹' {k.1} := by
    ext e
    simp [edgeList,mem_palette,eq_comm]
  rw [he]
  exact ((measurableSet_singleton _).preimage (vcolor_measurable.comp measurable_fst)).union
    ((measurableSet_singleton _).preimage (vcolor_measurable.comp measurable_snd))

def ListLegal (C : Set Y) (f : Y×Y → Color) : Prop :=
  Proper C f ∧ ∀ v∈C, ∀ w, Adj v w → f (v,w)∈edgeList (v,w)


abbrev Internal := {p : Fin 4 × Fin 4 // p≠(0,0)}
abbrev EdgeId := Internal ⊕ Bool

def pairs (x : Ω) : EdgeId → Y×Y
  | .inl p => ((x,L p.1.1),(x,R p.1.2))
  | .inr false => ((x,L 0),(a x,L 0))
  | .inr true => ((x,R 0),(b x,R 0))

lemma pairs_adj {x : Ω} (hx : x∈Good) (e : EdgeId) :
    Adj (pairs x e).1 (pairs x e).2 := by
  rcases e with p|q
  · exact internal_adj hx _ _ p.2
  · cases q
    · exact left_external hx
    · exact right_external hx

lemma pairs_first {C : Set Y} (hC : Invariant C) {x : Ω} (hx : x∈Aof C) (e : EdgeId) :
    (pairs x e).1∈C := by
  rcases e with p|q
  · exact block_in hC hx _
  · cases q <;> exact block_in hC hx _

lemma pairs_unique {x : Ω} (_hx : x∈Good) {e d : EdgeId}
    (h : pairs x e=pairs x d ∨ pairs x e=(pairs x d).swap) : e=d := by
  rcases e with ⟨⟨i,j⟩,hp⟩|p <;> rcases d with ⟨⟨k,l⟩,hq⟩|q
  · rcases h with h|h
    · simp [pairs,Prod.ext_iff] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · simp [pairs,Prod.ext_iff] at h
  · cases q <;> simp [pairs,Prod.ext_iff] at h
  · cases p <;> simp [pairs,Prod.ext_iff] at h
  · cases p <;> cases q <;> simp [pairs,Prod.ext_iff] at h ⊢

def owner (f : Y×Y → Color) (e : Y×Y) : Y := by
  classical
  exact if (f e).1=vcolor e.1 then e.1 else e.2

def mate (f : Y×Y → Color) (e : Y×Y) : Y := by
  classical
  exact if (f e).1=vcolor e.1 then e.2 else e.1

lemma owner_mate (f : Y×Y → Color) (e : Y×Y) :
    (owner f e,mate f e)=e ∨ (owner f e,mate f e)=e.swap := by
  classical
  by_cases h : (f e).1=vcolor e.1
  · left; simp [owner,mate,h]
  · right; simp [owner,mate,h,Prod.swap]

lemma owner_chosen {f : Y×Y → Color} {e : Y×Y} (h : f e∈edgeList e) :
    (f e).1=vcolor (owner f e) := by
  classical
  have h' : (f e).1=vcolor e.1 ∨ (f e).1=vcolor e.2 := by
    simpa only [edgeList,Finset.mem_union,mem_palette] using h
  by_cases hh : (f e).1=vcolor e.1
  · simp [owner,hh]
  · simpa [owner,hh] using h'.resolve_left hh

def Pof (C : Set Y) (f : Y×Y → Color) : Set Ω :=
  {x | x∈Aof C ∧ (f ((x,L 0),(a x,L 0))).1=vcolor (x,L 0)}
def Qof (C : Set Y) (f : Y×Y → Color) : Set Ω :=
  {x | x∈Aof C ∧ (f ((x,R 0),(b x,R 0))).1=vcolor (x,R 0)}

lemma capacity {C : Set Y} {f : Y×Y → Color} (hC : Invariant C) (hf : ListLegal C f) :
    Disjoint (Pof C f) (Qof C f) := by
  classical
  apply Set.disjoint_left.mpr
  intro x hP hQ
  have hx : x∈Aof C := hP.1
  have hB : ∀ e : EdgeId, (owner f (pairs x e)).1=x := by
    rintro (p|q)
    · simp only [owner,pairs]
      by_cases hh : (f ((x,L p.1.1),(x,R p.1.2))).1=vcolor (x,L p.1.1) <;> simp [hh]
    · cases q
      · have he := hP.2
        unfold owner
        rw [pairs]
        simp [he]
      · have he := hQ.2
        unfold owner
        rw [pairs]
        simp [he]
  let token : EdgeId → Label × Fin 2 := fun e => ((owner f (pairs x e)).2,(f (pairs x e)).2)
  have hAdj (e : EdgeId) := pairs_adj hx.1 e
  have hFirst (e : EdgeId) := pairs_first hC hx e
  have hSecond (e : EdgeId) := hC _ (hFirst e) _ (hAdj e)
  have hOwner (e : EdgeId) : owner f (pairs x e)∈C := by
    unfold owner
    split
    · exact hFirst e
    · exact hSecond e
  have hOwnerAdj (e : EdgeId) : Adj (owner f (pairs x e)) (mate f (pairs x e)) := by
    unfold owner mate
    by_cases h : (f (pairs x e)).1=vcolor (pairs x e).1
    · simp only [ite_eq_left h]; exact hAdj e
    · simp only [ite_eq_right h]; exact adj_symm (hAdj e)
  have hColor (e : EdgeId) : f (owner f (pairs x e),mate f (pairs x e))=f (pairs x e) := by
    rcases owner_mate f (pairs x e) with h|h
    · rw [h]
    · rw [h]
      exact (hf.1.1 _ (hFirst e) _ (hAdj e)).symm
  have hChosen (e : EdgeId) : (f (pairs x e)).1=vcolor (owner f (pairs x e)) :=
    owner_chosen (hf.2 _ (hFirst e) _ (hAdj e))
  have hInj : Function.Injective token := by
    intro e d h
    have hLabel := congrArg Prod.fst h
    have hLast := congrArg Prod.snd h
    have hOwn : owner f (pairs x e)=owner f (pairs x d) := Prod.ext ((hB e).trans (hB d).symm) hLabel
    have hCol : f (pairs x e)=f (pairs x d) :=
      Prod.ext ((hChosen e).trans ((congrArg vcolor hOwn).trans (hChosen d).symm)) hLast
    have hc : f (owner f (pairs x e),mate f (pairs x e)) =
      f (owner f (pairs x e),mate f (pairs x d)) := by
      rw [hColor e,hOwn,hColor d,hCol]
    have hdAdj : Adj (owner f (pairs x e)) (mate f (pairs x d)) := hOwn ▸ hOwnerAdj d
    have hMate := hf.1.2 _ (hOwner e) _ _ (hOwnerAdj e) hdAdj hc
    have hpair : (owner f (pairs x e),mate f (pairs x e))=(owner f (pairs x d),mate f (pairs x d)) :=
      Prod.ext hOwn hMate
    apply pairs_unique hx.1
    rcases owner_mate f (pairs x e) with he|he <;> rcases owner_mate f (pairs x d) with hd|hd
    · left; exact he.symm.trans (hpair.trans hd)
    · right; exact he.symm.trans (hpair.trans hd)
    · right
      have hh := congrArg Prod.swap (he.symm.trans (hpair.trans hd))
      simpa using hh
    · left
      have hh := congrArg Prod.swap (he.symm.trans (hpair.trans hd))
      simpa using hh
  have hcard := Fintype.card_le_of_injective token hInj
  have he : Fintype.card EdgeId=17 := by decide
  have hd : Fintype.card (Label×Fin 2)=16 := by decide
  omega

lemma orientation_from_list {C : Set Y} {f : Y×Y → Color} (hC : Invariant C) (hf : ListLegal C f) :
    Incoming (Aof C) (Pof C f) (Qof C f) := by
  refine ⟨fun _ hx => A_invA hC hx,fun _ hx => A_invB hC hx,fun _ hx => hx.1,fun _ hx => hx.1,?_,?_,capacity hC hf⟩
  · intro x hx
    have he := hf.1.1 _ hx.2 _ (left_external hx.1)
    have hl := hf.2 _ hx.2 _ (left_external hx.1)
    have hd := vcolor_adj (left_external hx.1)
    have hc : (f ((x,L 0),(a x,L 0))).1=vcolor (x,L 0) ∨
        (f ((x,L 0),(a x,L 0))).1=vcolor (a x,L 0) := by
      simpa only [edgeList,Finset.mem_union,mem_palette] using hl
    change (a x∈Aof C ∧ (f ((a x,L 0),(a (a x),L 0))).1=vcolor (a x,L 0)) ↔
      ¬ (x∈Aof C ∧ (f ((x,L 0),(a x,L 0))).1=vcolor (x,L 0))
    rw [a_invol,← he]
    have ha := A_invA hC hx
    simp only [ha,hx,true_and]
    constructor
    · intro h h'
      exact hd (h'.symm.trans h)
    · intro h
      exact hc.resolve_left h
  · intro x hx
    have hr := block_in hC hx (R 0)
    have he := hf.1.1 _ hr _ (right_external hx.1)
    have hl := hf.2 _ hr _ (right_external hx.1)
    have hd := vcolor_adj (right_external hx.1)
    have hc : (f ((x,R 0),(b x,R 0))).1=vcolor (x,R 0) ∨
        (f ((x,R 0),(b x,R 0))).1=vcolor (b x,R 0) := by
      simpa only [edgeList,Finset.mem_union,mem_palette] using hl
    change (b x∈Aof C ∧ (f ((b x,R 0),(b (b x),R 0))).1=vcolor (b x,R 0)) ↔
      ¬ (x∈Aof C ∧ (f ((x,R 0),(b x,R 0))).1=vcolor (x,R 0))
    rw [b_invol,← he]
    have hb := A_invB hC hx
    simp only [hb,hx,true_and]
    constructor
    · intro h h'
      exact hd (h'.symm.trans h)
    · intro h
      exact hc.resolve_left h

lemma P_measurable {C : Set Y} {f : Y×Y → Color} (hC : MeasurableSet C) (hf : Measurable f) :
    MeasurableSet (Pof C f) := by
  have he : Measurable (fun x : Ω => ((x,L 0),(a x,L 0))) :=
    (measurable_id.prodMk measurable_const).prodMk ((continuous_reflect 0).measurable.prodMk measurable_const)
  have hc : Measurable (fun x : Ω => (f ((x,L 0),(a x,L 0))).1) := measurable_fst.comp (hf.comp he)
  have hv : Measurable (fun x : Ω => vcolor (x,L 0)) := vcolor_measurable.comp (measurable_id.prodMk measurable_const)
  exact (A_measurable hC).inter (measurableSet_eq_fun hc hv)

theorem no_measurable_list {C : Set Y} (hC : Invariant C) (hm : MeasurableSet C)
    (hnull : μY Cᶜ=0) {f : Y×Y → Color} (hf : Measurable f) : ¬ ListLegal C f := by
  intro h
  exact no_measurable_incoming (A_measurable hm) (A_conull hnull) (P_measurable hm hf) (orientation_from_list hC h)

theorem no_baire_list {C : Set Y} (hC : Invariant C) (hm : MeasurableSet C)
    (hres : C∈residual Y) {f : Y×Y → Color} (hf : Measurable f) : ¬ ListLegal C f := by
  intro h
  exact no_baire_incoming (A_comeager hres) (P_measurable hm hf).baireMeasurableSet
    (orientation_from_list hC h)

/-- Problem 8.6, both questions: a bounded-degree Borel graph and Borel probability,
with Borel proper four-edge coloring but no list coloring on any invariant
Borel comeager or conull set, for this Borel list assignment of size four.
The graph has isolated vertices on the null meager complement of Good. -/
theorem KechrisMarks_Problem_8_6 :
    IsProbabilityMeasure μY ∧
    MeasurableSet {e : Y×Y | Adj e.1 e.2} ∧
    (∀ v, ¬ Adj v v) ∧
    (∀ v w, Adj v w → Adj w v) ∧
    (∀ v, ({w : Y | Adj v w}).encard≤4) ∧
    (∃ v, ({w : Y | Adj v w}).encard=4) ∧
    (∃ f : Y×Y → Fin 4, Measurable f ∧ Proper Set.univ f) ∧
    (∀ v w, Adj v w → (edgeList (v,w)).card=4) ∧
    (∀ v w, edgeList (v,w)=edgeList (w,v)) ∧
    (∀ k : Color, MeasurableSet {e : Y×Y | k∈edgeList e}) ∧
    (∀ C : Set Y, Invariant C → MeasurableSet C → C∈residual Y →
      ∀ f : Y×Y → Color, Measurable f → ¬ ListLegal C f) ∧
    (∀ C : Set Y, Invariant C → MeasurableSet C → μY Cᶜ=0 →
      ∀ f : Y×Y → Color, Measurable f → ¬ ListLegal C f) := by
  refine ⟨inferInstance,adj_borel,adj_irrefl,fun _ _ => adj_symm,bounded_degree,?_,
    ⟨ordColor,ordColor_measurable,ordColor_proper⟩,fun _ _ => list_card,list_symm,list_borel,
    fun _ hc hm hr _ hf => no_baire_list hc hm hr hf,
    fun _ hc hm hn _ hf => no_measurable_list hc hm hn hf⟩
  obtain ⟨x,hx⟩ := (dense_of_mem_residual good_comeager).nonempty
  exact ⟨(x,L 0),degree_good _ hx⟩


/- The ordered-pair formulation is exactly the ordinary unordered line graph:
a Borel vertex color orders the two endpoints and gives a canonical Borel
representative. The following lemmas handle Borel colorings defined only
on the restricted edge space, rather than requiring an extension as a hypothesis. -/

lemma finite_discrete_complete (α : Type) [Fintype α] [TopologicalSpace α] [DiscreteTopology α] :
    IsCompletelyMetrizableSpace α := by
  let f : α → ℝ := fun x => (Fintype.equivFin α x).val
  have hf : Continuous f := continuous_of_discreteTopology
  have hi : Function.Injective f := by
    intro x y he
    apply (Fintype.equivFin α).injective
    apply Fin.ext
    change ((Fintype.equivFin α x).val : ℝ)=((Fintype.equivFin α y).val : ℝ) at he
    exact_mod_cast he
  exact (hf.isClosedEmbedding hi).IsCompletelyMetrizableSpace

lemma vertex_polish : PolishSpace Y := by
  have hb : IsCompletelyMetrizableSpace Bool := finite_discrete_complete Bool
  have hl : IsCompletelyMetrizableSpace Label := finite_discrete_complete Label
  constructor

def key (v : Y) : Fin (Fintype.card VColor) := Fintype.equivFin VColor (vcolor v)
lemma key_measurable : Measurable key :=
  (measurable_of_countable (Fintype.equivFin VColor)).comp vcolor_measurable
lemma key_ne {v w : Y} (h : Adj v w) : key v≠key w := by
  intro e
  exact vcolor_adj h ((Fintype.equivFin VColor).injective e)

def canon (e : Y×Y) : Y×Y :=
  if key e.1 < key e.2 then e else e.swap

lemma canon_measurable : Measurable canon :=
  Measurable.ite (measurableSet_lt (key_measurable.comp measurable_fst) (key_measurable.comp measurable_snd))
    measurable_id (measurable_snd.prodMk measurable_fst)

lemma canon_cases (e : Y×Y) : canon e=e ∨ canon e=e.swap := by
  unfold canon
  split <;> simp

lemma canon_swap {v w : Y} (h : Adj v w) : canon (v,w)=canon (w,v) := by
  rcases lt_or_gt_of_ne (key_ne h) with hlt|hgt
  · simp [canon,hlt,not_lt_of_gt hlt,Prod.swap]
  · simp [canon,hgt,not_lt_of_gt hgt,Prod.swap]

def UEdges (C : Set Y) : Set (Y×Y) :=
  {e | e.1∈C ∧ e.2∈C ∧ Adj e.1 e.2 ∧ key e.1 < key e.2}

lemma uedges_measurable {C : Set Y} (hC : MeasurableSet C) : MeasurableSet (UEdges C) :=
  (hC.preimage measurable_fst).inter
    ((hC.preimage measurable_snd).inter
      (adj_borel.inter (measurableSet_lt (key_measurable.comp measurable_fst) (key_measurable.comp measurable_snd))))

lemma canon_mem {C : Set Y} (hC : Invariant C) {v w : Y} (hv : v∈C) (h : Adj v w) :
    canon (v,w)∈UEdges C := by
  have hw := hC v hv w h
  rcases lt_or_gt_of_ne (key_ne h) with hlt|hgt
  · simpa only [canon,ite_eq_left hlt] using (show (v,w)∈UEdges C from ⟨hv,hw,h,hlt⟩)
  · simpa only [canon,ite_eq_right (not_lt_of_gt hgt),Prod.swap] using
      (show (w,v)∈UEdges C from ⟨hw,hv,adj_symm h,hgt⟩)

lemma canon_inj_at {v w z : Y} (hw : Adj v w) (hz : Adj v z)
    (h : canon (v,w)=canon (v,z)) : w=z := by
  rcases canon_cases (v,w) with h1|h1 <;> rcases canon_cases (v,z) with h2|h2
  · exact congrArg Prod.snd (h1.symm.trans (h.trans h2))
  · have e := congrArg Prod.fst (h1.symm.trans (h.trans h2))
    change v=z at e
    subst z
    exact (adj_irrefl v hz).elim
  · have e := congrArg Prod.fst (h1.symm.trans (h.trans h2))
    change w=v at e
    subst w
    exact (adj_irrefl v hw).elim
  · exact congrArg Prod.fst (h1.symm.trans (h.trans h2))

def attachColor {C : Set Y} (g : UEdges C → Color) (e : Y×Y) : Color := by
  classical
  exact if h : e∈UEdges C then g ⟨e,h⟩ else ((L 0,false),0)

lemma attachColor_measurable {C : Set Y} (hC : MeasurableSet C) {g : UEdges C → Color}
    (hg : Measurable g) : Measurable (attachColor g) := by
  classical
  exact hg.dite measurable_const (uedges_measurable hC)

lemma attachColor_eq {C : Set Y} (g : UEdges C → Color) {e : Y×Y} (h : e∈UEdges C) :
    attachColor g e=g ⟨e,h⟩ := by
  unfold attachColor
  exact dite_eq_left h

def UnorderedLegal {C : Set Y} (g : UEdges C → Color) : Prop :=
  (∀ e : UEdges C, g e∈edgeList e.1) ∧
  ∀ e d : UEdges C, e≠d →
    (e.1.1=d.1.1 ∨ e.1.1=d.1.2 ∨ e.1.2=d.1.1 ∨ e.1.2=d.1.2) → g e≠g d

lemma canonical_bridge {C : Set Y} (hC : Invariant C) {g : UEdges C → Color}
    (hg : UnorderedLegal g) : ListLegal C (attachColor g ∘ canon) := by
  constructor
  · constructor
    · intro v hv w haw
      exact congrArg (attachColor g) (canon_swap haw)
    · intro v hv w z hw hz he
      let e : UEdges C := ⟨canon (v,w),canon_mem hC hv hw⟩
      let d : UEdges C := ⟨canon (v,z),canon_mem hC hv hz⟩
      have hc : g e=g d := by
        change attachColor g (canon (v,w))=attachColor g (canon (v,z)) at he
        rw [attachColor_eq g e.2,attachColor_eq g d.2] at he
        exact he
      have hIncident : e.1.1=d.1.1 ∨ e.1.1=d.1.2 ∨ e.1.2=d.1.1 ∨ e.1.2=d.1.2 := by
        rcases canon_cases (v,w) with h1|h1 <;> rcases canon_cases (v,z) with h2|h2 <;>
          simp [e,d,h1,h2,Prod.swap]
      have hSame : e=d := by
        by_contra hne
        exact hg.2 e d hne hIncident hc
      exact canon_inj_at hw hz (congrArg Subtype.val hSame)
  · intro v hv w hw
    let e : UEdges C := ⟨canon (v,w),canon_mem hC hv hw⟩
    change attachColor g (canon (v,w))∈edgeList (v,w)
    rw [attachColor_eq g e.2]
    have hl := hg.1 e
    change g e ∈ edgeList (canon (v,w)) at hl
    rcases canon_cases (v,w) with h|h
    · rwa [h] at hl
    · rwa [h,show (v,w).swap=(w,v) from rfl,list_symm w v] at hl

theorem no_unordered_measurable_list {C : Set Y} (hC : Invariant C) (hm : MeasurableSet C)
    (hn : μY Cᶜ=0) {g : UEdges C → Color} (hg : Measurable g) : ¬ UnorderedLegal g :=
  fun h => no_measurable_list hC hm hn ((attachColor_measurable hm hg).comp canon_measurable)
    (canonical_bridge hC h)

theorem no_unordered_baire_list {C : Set Y} (hC : Invariant C) (hm : MeasurableSet C)
    (hr : C∈residual Y) {g : UEdges C → Color} (hg : Measurable g) : ¬ UnorderedLegal g :=
  fun h => no_baire_list hC hm hr ((attachColor_measurable hm hg).comp canon_measurable)
    (canonical_bridge hC h)

#print axioms measure_forward_invariance
#print axioms category_forward_invariance
#print axioms capacity
#print axioms KechrisMarks_Problem_8_6
#print axioms no_unordered_measurable_list
#print axioms no_unordered_baire_list
#print axioms vertex_polish

end
end MeasurableListEdge
