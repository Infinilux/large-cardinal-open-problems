import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Tactic

/-!
# Müller--Schlicht--Schrittesser--Weinert Q8.1

A nonergodic mixture of two Bernoulli product probabilities on the actual
Cantor space: ccc, but no fixed-family shift-density property.
-/

open MeasureTheory ProbabilityTheory MeasureTheory.Measure Filter Set Function
open scoped ENNReal NNReal Topology symmDiff

namespace NonergodicIdeal

noncomputable section

abbrev X := ℕ → Bool
abbrev Param := unitInterval

def p : Param := ⟨1/3,by constructor <;> norm_num⟩
def q : Param := ⟨2/3,by constructor <;> norm_num⟩

noncomputable def marginal (r : Param) : Measure Bool :=
  bernoulliMeasure true false r
instance (r : Param) : IsProbabilityMeasure (marginal r) := by
  unfold marginal
  infer_instance

noncomputable def nu (r : Param) : Measure X :=
  Measure.infinitePi (fun _ : ℕ => marginal r)
instance (r : Param) : IsProbabilityMeasure (nu r) := by
  unfold nu
  infer_instance

noncomputable def mu : Measure X :=
  (1/2 : ℝ≥0∞) • nu p + (1/2 : ℝ≥0∞) • nu q

lemma mu_apply (A : Set X) :
    mu A = (1/2 : ℝ≥0∞) * nu p A + (1/2 : ℝ≥0∞) * nu q A := by
  simp [mu]

instance : IsProbabilityMeasure mu := by
  constructor
  rw [mu_apply,measure_univ,measure_univ]
  simpa only [mul_one] using ENNReal.add_halves 1

lemma mu_zero_iff (A : Set X) : mu A = 0 ↔ nu p A = 0 ∧ nu q A = 0 := by
  rw [mu_apply]
  simp [add_eq_zero, mul_eq_zero]

def tail (x : X) : X := fun n => x (n+1)
def prepend (b : Bool) (x : X) : X
  | 0 => b
  | n+1 => x n

@[simp] lemma tail_prepend (b : Bool) (x : X) : tail (prepend b x) = x := rfl
@[simp] lemma prepend_tail (x : X) : prepend (x 0) (tail x) = x := by
  funext n; cases n <;> rfl

lemma prepend_continuous (b : Bool) : Continuous (prepend b) := by
  refine continuous_pi fun n => ?_
  cases n
  · exact continuous_const
  · exact continuous_apply _

lemma tail_measurable : Measurable tail := by
  unfold tail
  fun_prop

lemma tail_preserving (r : Param) : MeasurePreserving tail (nu r) (nu r) := by
  refine ⟨tail_measurable,?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℕ => marginal r) (f := fun n : ℕ => n+1) (by intro i j h; change i+1=j+1 at h; omega)

/-- The head bit and the infinite tail are independent, by the actual
product-measure independence theorem. -/
lemma head_tail_independent (r : Param) :
    IndepFun (fun x : X => x 0) tail (nu r) := by
  let S : Set ℕ := {0}
  let T : Set ℕ := {n | 0 < n}
  have hd : Disjoint S T := by
    rw [Set.disjoint_left]
    intro i hi ht
    have heq : i=0 := hi
    change 0 < i at ht
    omega
  have hind : iIndepFun (fun i (x : X) => x i) (nu r) :=
    iIndepFun_infinitePi (P := (fun _ : ℕ => marginal r))
      (X := fun _ b => b) (fun _ => measurable_id)
  have h := iIndepFun.indepFun_set S T hd hind (fun i => measurable_pi_apply i)
  let f : (S → Bool) → Bool := fun y => y ⟨0,rfl⟩
  let g : (T → Bool) → X := fun y n => y ⟨n+1,by change 0 < n+1; omega⟩
  have hf : Measurable f := measurable_pi_apply _
  have hg : Measurable g := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply _
  exact h.comp hf hg

lemma prepend_image_eq (b : Bool) (A : Set X) :
    prepend b '' A = (fun x : X => x 0) ⁻¹' {b} ∩ tail ⁻¹' A := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨rfl,hy⟩
  · rintro ⟨hb,hy⟩
    have hb' : x 0=b := hb
    exact ⟨tail x,hy,by rw [← hb',prepend_tail]⟩

lemma prepend_measure (r : Param) (b : Bool) {A : Set X} (hA : MeasurableSet A) :
    nu r (prepend b '' A) = marginal r {b} * nu r A := by
  rw [prepend_image_eq, (head_tail_independent r).measure_inter_preimage_eq_mul
    _ _ (measurableSet_singleton b) hA]
  rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton b),
    ← Measure.map_apply tail_measurable hA]
  rw [(tail_preserving r).map_eq]
  rw [show (nu r).map (fun x : X => x 0) = marginal r from
    Measure.infinitePi_map_eval (fun _ : ℕ => marginal r) 0]

lemma marginal_nonzero (r : Param) (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (b : Bool) : marginal r {b} ≠ 0 := by
  classical
  cases b
  · unfold marginal
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (by simp)]
    simp only [ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero, unitInterval.coe_toNNReal]
    change 1 - (r : ℝ) ≠ 0
    linarith
  · unfold marginal
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (by simp) (by simp)]
    simp only [ENNReal.coe_ne_zero, ← NNReal.coe_ne_zero, unitInterval.coe_toNNReal]
    exact hr₀.ne'

lemma prepend_null_iff (r : Param) (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (b : Bool) (A : Set X) :
    nu r (prepend b '' A) = 0 ↔ nu r A = 0 := by
  constructor
  · intro h
    obtain ⟨H,hAH,hH,hH0⟩ := exists_measurable_superset_of_null h
    let D := prepend b ⁻¹' H
    have hD : MeasurableSet D := hH.preimage (prepend_continuous b).measurable
    have hsub : prepend b '' D ⊆ H := by rintro _ ⟨x,hx,rfl⟩; exact hx
    have hh := measure_mono_null hsub hH0
    rw [prepend_measure r b hD, mul_eq_zero] at hh
    have hD0 := hh.resolve_left (marginal_nonzero r hr₀ hr₁ b)
    have hsub' : A ⊆ D := fun x hx => hAH ⟨x,hx,rfl⟩
    exact measure_mono_null hsub' hD0
  · intro h
    obtain ⟨H,hAH,hH,hH0⟩ := exists_measurable_superset_of_null h
    apply measure_mono_null (Set.image_mono hAH)
    rw [prepend_measure r b hH,hH0,mul_zero]

lemma mu_prepend_null_iff (b : Bool) (A : Set X) :
    mu (prepend b '' A) = 0 ↔ mu A = 0 := by
  rw [mu_zero_iff,mu_zero_iff,prepend_null_iff p (by norm_num [p]) (by norm_num [p]),
    prepend_null_iff q (by norm_num [q]) (by norm_num [q])]

/-- Finite prefixing exactly as in Definition 2.3. -/
def prefixSeq : List Bool → X → X
  | [], x => x
  | b::s, x => prepend b (prefixSeq s x)

def initial (x : X) (n : ℕ) : List Bool := List.ofFn fun i : Fin n => x i

lemma prefix_null_iff (s : List Bool) (A : Set X) :
    mu (prefixSeq s '' A) = 0 ↔ mu A = 0 := by
  induction s with
  | nil => simp [prefixSeq]
  | cons b s ih =>
    change mu ((prepend b ∘ prefixSeq s) '' A) = 0 ↔ _
    rw [Set.image_comp,mu_prepend_null_iff,ih]

lemma prefix_preimage_null (s : List Bool) {A : Set X} (hA : mu A = 0) :
    mu (prefixSeq s ⁻¹' A) = 0 := by
  apply (prefix_null_iff s _).mp
  exact measure_mono_null (Set.image_preimage_subset _ _) hA

/-- Real-valued coordinates for the strong law. -/
def bit (b : Bool) : ℝ := if b then 1 else 0
def coord (i : ℕ) (x : X) : ℝ := bit (x i)
def avg (n : ℕ) (x : X) : ℝ := (∑ i ∈ Finset.range n, coord i x) / n

lemma bit_measurable : Measurable bit := (continuous_of_discreteTopology : Continuous bit).measurable
@[fun_prop] lemma coord_measurable (i : ℕ) : Measurable (coord i) :=
  bit_measurable.comp (measurable_pi_apply i)
lemma avg_measurable (n : ℕ) : Measurable (avg n) := by
  unfold avg
  fun_prop

lemma coord_ident (r : Param) (i : ℕ) :
    IdentDistrib (coord i) bit (nu r) (marginal r) := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => marginal r) i
  have h' : IdentDistrib (fun x : X => x i) (id : Bool → Bool) (nu r) (marginal r) := by
    refine ⟨(measurable_pi_apply i).aemeasurable,measurable_id.aemeasurable,?_⟩
    rw [Measure.map_id]
    exact h.map_eq
  exact h'.comp bit_measurable

lemma strong_law (r : Param) :
    ∀ᵐ x ∂nu r, Tendsto (fun n => avg n x) atTop (𝓝 (r : ℝ)) := by
  have hind : iIndepFun coord (nu r) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => marginal r)
      (X := fun _ => bit) (fun _ => bit_measurable)
  have hint : Integrable (coord 0) (nu r) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => marginal r) 0).integrable_comp_of_integrable
      (integrable_bernoulliMeasure true false r bit)
  have hident : ∀ i, IdentDistrib (coord i) (coord 0) (nu r) (nu r) :=
    fun i => (coord_ident r i).trans (coord_ident r 0).symm
  have heq : ∫ x, coord 0 x ∂nu r = (r : ℝ) := by
    rw [(coord_ident r 0).integral_eq, marginal, integral_bernoulliMeasure]
    simp [bit]
  simpa only [avg,heq] using
    strong_law_ae_real coord hint (fun _ _ hij => hind.indepFun hij) hident

def A0 : Set X := {x | Tendsto (fun n => avg n x) atTop (𝓝 (p : ℝ))}
lemma A0_measurable : MeasurableSet A0 :=
  measurableSet_tendsto _ avg_measurable

lemma A0_ae_p : ∀ᵐ x ∂nu p, x ∈ A0 := strong_law p
lemma A0_ae_q : ∀ᵐ x ∂nu q, x ∉ A0 := by
  filter_upwards [strong_law q] with x hx
  intro h
  have heq := tendsto_nhds_unique h hx
  norm_num [p,q] at heq

/-- Infinitely often a tail belongs to A0. This saturation has literal
prefix-invariance, without needing any null-set argument for that fact. -/
def A : Set X := {x | ∀ N : ℕ, ∃ k ≥ N, (tail^[k]) x ∈ A0}

lemma A_measurable : MeasurableSet A := by
  have heq : A = ⋂ N, ⋃ k : ℕ, ⋃ _h : N≤k, (tail^[k]) ⁻¹' A0 := by
    ext x
    simp [A]
  rw [heq]
  exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
    MeasurableSet.iUnion fun _ => A0_measurable.preimage (tail_measurable.iterate k)

lemma A_prepend_iff (b : Bool) (x : X) : prepend b x ∈ A ↔ x ∈ A := by
  constructor
  · intro h N
    obtain ⟨k,hk,hm⟩ := h (N+1)
    have heq : k-1+1=k := by omega
    refine ⟨k-1,by omega,?_⟩
    rwa [← heq,Function.iterate_succ_apply,tail_prepend] at hm
  · intro h N
    obtain ⟨k,hk,hm⟩ := h N
    refine ⟨k+1,by omega,?_⟩
    rwa [Function.iterate_succ_apply,tail_prepend]

lemma A_prefix_preimage (s : List Bool) : prefixSeq s ⁻¹' A = A := by
  ext x
  induction s with
  | nil => rfl
  | cons b s ih =>
    change prepend b (prefixSeq s x) ∈ A ↔ x ∈ A
    exact (A_prepend_iff _ _).trans ih

lemma A_ae_p : ∀ᵐ x ∂nu p, x ∈ A := by
  have h : ∀ᵐ x ∂nu p, ∀ k : ℕ, (tail^[k]) x ∈ A0 :=
    ae_all_iff.mpr fun k => ((tail_preserving p).iterate k).quasiMeasurePreserving.ae A0_ae_p
  filter_upwards [h] with x hx
  exact fun N => ⟨N,le_rfl,hx N⟩

lemma A_ae_q : ∀ᵐ x ∂nu q, x ∉ A := by
  have h : ∀ᵐ x ∂nu q, ∀ k : ℕ, (tail^[k]) x ∉ A0 :=
    ae_all_iff.mpr fun k => ((tail_preserving q).iterate k).quasiMeasurePreserving.ae A0_ae_q
  filter_upwards [h] with x hx
  intro hA
  obtain ⟨k,_,hk⟩ := hA 0
  exact hx k hk

lemma A_values : mu A = 1/2 ∧ mu Aᶜ = 1/2 := by
  have hp : nu p Aᶜ = 0 := ae_iff.mp A_ae_p
  have hq : nu q A = 0 := by
    simpa only [not_not,Set.ofPred_mem_eq] using ae_iff.mp A_ae_q
  have hp' : nu p A = 1 := by
    rw [← compl_compl A,measure_compl A_measurable.compl (by simp [hp]),measure_univ,hp,tsub_zero]
  have hq' : nu q Aᶜ = 1 := by rw [measure_compl A_measurable (by simp [hq]),measure_univ,hq,tsub_zero]
  constructor <;> rw [mu_apply] <;> simp [hp,hp',hq,hq']

/-- Both Bernoulli components are nonatomic. -/
lemma marginal_lt_one (r : Param) (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (b : Bool) : marginal r {b} < 1 := by
  classical
  cases b
  · unfold marginal
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) (by simp)]
    have h : ((unitInterval.toNNReal (unitInterval.symm r) : ℝ≥0) : ℝ) < 1 := by
      change 1 - (r : ℝ) < 1
      linarith
    exact_mod_cast h
  · unfold marginal
    rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      (by simp) (by simp)]
    have h : ((unitInterval.toNNReal r : ℝ≥0) : ℝ) < 1 := hr₁
    exact_mod_cast h

lemma nu_singleton_zero (r : Param) (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (x : X) : nu r {x} = 0 := by
  let w : ℝ≥0∞ := max (marginal r {false}) (marginal r {true})
  have hlt : w < 1 := max_lt (marginal_lt_one r hr₀ hr₁ false) (marginal_lt_one r hr₀ hr₁ true)
  have hw (b : Bool) : marginal r {b} ≤ w := by cases b <;> simp [w]
  have hn (n : ℕ) (x : X) : nu r {x} ≤ w^n := by
    induction n generalizing x with
    | zero => simpa using (prob_le_one : nu r {x} ≤ 1)
    | succ n ih =>
      have heq : nu r {x} = marginal r {x 0} * nu r {tail x} := by
        have hset : prepend (x 0) '' {tail x} = {x} := by simp [prepend_tail]
        rw [← hset,prepend_measure r _ (measurableSet_singleton _)]
      rw [heq,pow_succ']
      exact mul_le_mul' (hw _) (ih _)
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt
  exact le_antisymm (ge_of_tendsto' hlim (fun n => hn n x)) bot_le

lemma mu_singleton_zero (x : X) : mu {x} = 0 :=
  (mu_zero_iff _).mpr ⟨nu_singleton_zero p (by norm_num [p]) (by norm_num [p]) x,
    nu_singleton_zero q (by norm_num [q]) (by norm_num [q]) x⟩

/-- The actual proper null σ-ideal, including all singletons. -/
def I : Set (Set X) := {C | mu C = 0}

def IsProperSigmaIdeal (J : Set (Set X)) : Prop :=
  (Set.univ : Set X) ∉ J ∧
    (∀ x : X, {x} ∈ J) ∧
    (∀ ⦃C D : Set X⦄, C ⊆ D → D ∈ J → C ∈ J) ∧
    (∀ f : ℕ → Set X, (∀ n, f n ∈ J) → (⋃ n, f n) ∈ J)

theorem null_sigmaIdeal : IsProperSigmaIdeal I := by
  refine ⟨?_,mu_singleton_zero,fun _ _ h h' => measure_mono_null h h',
    fun _ hf => measure_iUnion_null hf⟩
  simp [I]

/-- The Borel quotient has the countable-chain condition. -/
def CCC (J : Set (Set X)) : Prop :=
  ∀ (ι : Type) (B : ι → Set X), (∀ i, MeasurableSet (B i)) →
    (∀ i, B i ∉ J) → (∀ i j, i ≠ j → B i ∩ B j ∈ J) → Countable ι

theorem null_ccc : CCC I := by
  intro ι B hB hpos hdisj
  have h : Set.Countable {i | 0 < mu (B i)} :=
    Measure.countable_meas_pos_of_disjoint_iUnion₀
      (fun i => (hB i).nullMeasurableSet) (fun i j hij => hdisj i j hij)
  have heq : {i | 0 < mu (B i)} = (Set.univ : Set ι) :=
    Set.eq_univ_of_forall fun i => bot_lt_iff_ne_bot.mpr (hpos i)
  rw [heq] at h
  exact Set.countable_univ_iff.mp h

theorem null_shift_invariant :
    (∀ s : List Bool, ∀ C : Set X, prefixSeq s '' C ∈ I ↔ C ∈ I) ∧
      (∀ s : List Bool, ∀ C ∈ I, prefixSeq s ⁻¹' C ∈ I) :=
  ⟨prefix_null_iff,fun s _ h => prefix_preimage_null s h⟩

/-- Definition 2.3 with the fixed family L of large test sets. -/
def density (L : Set (Set X)) (B : Set X) : Set X :=
  {x | ∃ m : ℕ, ∀ n ≥ m, ∀ C ∈ L, prefixSeq (initial x n) '' C ∩ B ∉ I}

def ShiftDensityProperty (L : Set (Set X)) : Prop :=
  ∀ B : Set X, MeasurableSet B → density L B ∆ B ∈ I

lemma prefix_inter_A (s : List Bool) (C : Set X) :
    prefixSeq s '' C ∩ A = prefixSeq s '' (C ∩ A) := by
  have heq := A_prefix_preimage s
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,ha⟩
    exact ⟨y,⟨hy,show y ∈ A from heq ▸ (show y ∈ prefixSeq s ⁻¹' A from ha)⟩,rfl⟩
  · rintro ⟨y,⟨hy,ha⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,show y ∈ prefixSeq s ⁻¹' A from heq.symm ▸ ha⟩

lemma density_constant (L : Set (Set X)) (x : X) :
    x ∈ density L A ↔ ∀ C ∈ L, C ∩ A ∉ I := by
  constructor
  · rintro ⟨m,hm⟩ C hC
    have hh := hm m le_rfl C hC
    rw [prefix_inter_A] at hh
    exact fun h => hh ((prefix_null_iff _ _).mpr h)
  · intro h
    refine ⟨0,fun n _ C hC => ?_⟩
    rw [prefix_inter_A]
    exact fun hh => h C hC ((prefix_null_iff _ _).mp hh)

theorem shift_density_fails (L : Set (Set X)) : ¬ ShiftDensityProperty L := by
  classical
  intro h
  have hA := h A A_measurable
  change mu (density L A ∆ A) = 0 at hA
  by_cases hall : ∀ C ∈ L, C ∩ A ∉ I
  · have heq : density L A = Set.univ :=
      Set.eq_univ_of_forall (fun x => (density_constant L x).mpr hall)
    rw [heq] at hA
    have hh : Set.univ ∆ A = Aᶜ := by ext x; simp [symmDiff]
    rw [hh,A_values.2] at hA
    norm_num at hA
  · have heq : density L A = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr (fun x hx => hall ((density_constant L x).mp hx))
    rw [heq] at hA
    have hh : ∅ ∆ A = A := by ext x; simp [symmDiff]
    rw [hh,A_values.1] at hA
    norm_num at hA

#print axioms null_sigmaIdeal
#print axioms null_ccc
#print axioms null_shift_invariant
#print axioms shift_density_fails



section TreePresentation

/-- Standard finite word type (equivalent to List Bool), with its length
in the first coordinate. A tree is coded by Bool-valued membership. -/
abbrev Word := Σ n : ℕ, Fin n → Bool
abbrev TreeCode := Word → Bool

def wordOf (x : X) (n : ℕ) : Word := ⟨n,fun i => x i⟩
def root : Word := wordOf (fun _ => false) 0

def Cylinder (s : Word) : Set X := {x | ∀ i : Fin s.1, x i = s.2 i}

lemma cylinder_word (x : X) (n : ℕ) : x ∈ Cylinder (wordOf x n) := fun _ => rfl

lemma word_eq_of_cylinder {s : Word} {x : X} (h : x ∈ Cylinder s) :
    wordOf x s.1 = s := by
  rcases s with ⟨n,f⟩
  have heq : (fun i : Fin n => x i) = f := funext h
  exact congrArg (Sigma.mk n) heq

lemma cylinder_root : Cylinder root = univ := by
  ext x
  simp [Cylinder,root,wordOf]

lemma cylinder_clopen (s : Word) : IsClopen (Cylinder s) := by
  have heq : Cylinder s = ⋂ i : Fin s.1, (fun x : X => x i) ⁻¹' {s.2 i} := by
    ext x
    simp [Cylinder]
  rw [heq]
  exact ⟨isClosed_iInter (fun i => (isClosed_singleton).preimage (continuous_apply i.val)),
    isOpen_iInter_of_finite (fun i => (isOpen_discrete _).preimage (continuous_apply i.val))⟩

lemma cylinder_positive (s : Word) : 0 < mu (Cylinder s) := by
  classical
  let t : ℕ → Set Bool := fun i => if h : i < s.1 then {s.2 ⟨i,h⟩} else univ
  have heq : Cylinder s = ((Finset.range s.1 : Finset ℕ) : Set ℕ).pi t := by
    ext x
    rw [Set.mem_pi]
    constructor
    · intro h i hi
      have hlt : i < s.1 := Finset.mem_range.mp hi
      simpa [t,hlt] using h ⟨i,hlt⟩
    · intro h i
      have hi : i.val ∈ (Finset.range s.1 : Finset ℕ) := Finset.mem_range.mpr i.isLt
      simpa [t,i.isLt] using h i hi
  have hp : nu p (Cylinder s) ≠ 0 := by
    rw [heq,nu,Measure.infinitePi_pi _ (fun i hi => ?_)]
    · apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      have hlt : i < s.1 := Finset.mem_range.mp hi
      simpa [t,hlt] using marginal_nonzero p (by norm_num [p]) (by norm_num [p]) (s.2 ⟨i,hlt⟩)
    · have hlt : i < s.1 := Finset.mem_range.mp hi
      simp [t,hlt]
  exact bot_lt_iff_ne_bot.mpr (fun h => hp ((mu_zero_iff _).mp h).1)

def extendWord (s : Word) : X := fun i =>
  if h : i < s.1 then s.2 ⟨i,h⟩ else false

lemma extendWord_mem (s : Word) : extendWord s ∈ Cylinder s := by
  intro i
  simp [extendWord,i.isLt]

/-- The cylinder inclusion form of the ordinary finite-prefix relation:
one length is no larger and the first coordinates agree. -/
def Prefix (s t : Word) : Prop :=
  s.1 ≤ t.1 ∧ Cylinder t ⊆ Cylinder s

lemma Prefix.refl (s : Word) : Prefix s s := ⟨le_rfl,Set.Subset.rfl⟩

lemma prefix_iff_coordinates (s t : Word) :
    Prefix s t ↔ ∃ h : s.1 ≤ t.1, ∀ i : Fin s.1,
      s.2 i = t.2 ⟨i.val,i.isLt.trans_le h⟩ := by
  constructor
  · rintro ⟨hle,hsub⟩
    refine ⟨hle,fun i => ?_⟩
    have hs := hsub (extendWord_mem t)
    exact (hs i).symm.trans (extendWord_mem t ⟨i.val,i.isLt.trans_le hle⟩)
  · rintro ⟨hle,h⟩
    refine ⟨hle,fun x hx i => ?_⟩
    exact (hx ⟨i.val,i.isLt.trans_le hle⟩).trans (h i).symm

lemma prefix_common_branch {s t : Word} {x : X}
    (hs : x ∈ Cylinder s) (ht : x ∈ Cylinder t) (hle : s.1 ≤ t.1) : Prefix s t := by
  refine ⟨hle,?_⟩
  intro y hy i
  let j : Fin t.1 := ⟨i.val,i.isLt.trans_le hle⟩
  have h₁ : y i.val = x i.val := (hy j).trans (ht j).symm
  exact h₁.trans (hs i)

lemma prefix_comparable {s t : Word} {x : X} (hs : x ∈ Cylinder s)
    (ht : x ∈ Cylinder t) : Prefix s t ∨ Prefix t s := by
  rcases le_total s.1 t.1 with h | h
  · exact Or.inl (prefix_common_branch hs ht h)
  · exact Or.inr (prefix_common_branch ht hs h)

def body (T : TreeCode) : Set X := {x | ∀ n, T (wordOf x n) = true}

def IsTree (T : TreeCode) : Prop :=
  T root = true ∧ ∀ s t, Prefix s t → T t = true → T s = true

def PositiveSlices (T : TreeCode) : Prop :=
  ∀ s, T s = true → 0 < mu (body T ∩ Cylinder s)

def P : Set TreeCode := {T | IsTree T ∧ PositiveSlices T}

def TreeOf (K : Set X) : TreeCode := by
  classical
  exact fun s => if (K ∩ Cylinder s).Nonempty then true else false

lemma treeOf_iff (K : Set X) (s : Word) :
    TreeOf K s = true ↔ (K ∩ Cylinder s).Nonempty := by
  classical
  simp [TreeOf]

lemma body_closed (T : TreeCode) : IsClosed (body T) := by
  classical
  have heq : body T = ⋂ n : ℕ, ⋃ f : Fin n → Bool,
      if T ⟨n,f⟩ = true then Cylinder ⟨n,f⟩ else ∅ := by
    ext x
    simp only [body,Set.mem_ofPred_eq,mem_iInter,mem_iUnion]
    constructor
    · intro h n
      refine ⟨fun i => x i,?_⟩
      have hh := h n
      change T ⟨n,fun i => x i⟩ = true at hh
      simp [hh,Cylinder]
    · intro h n
      obtain ⟨f,hf⟩ := h n
      by_cases he : T ⟨n,f⟩ = true
      · have hc : x ∈ Cylinder ⟨n,f⟩ := by simpa [he] using hf
        have hw := word_eq_of_cylinder hc
        exact hw.symm ▸ he
      · simp [he] at hf
  rw [heq]
  apply isClosed_iInter
  intro n
  apply isClosed_iUnion_of_finite
  intro f
  split_ifs
  · exact (cylinder_clopen _).isClosed
  · exact isClosed_empty

lemma body_measurable (T : TreeCode) : MeasurableSet (body T) :=
  (body_closed T).measurableSet

lemma body_treeOf {K : Set X} (hK : IsClosed K) : body (TreeOf K) = K := by
  classical
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨F,V,hV,hsub⟩ := isOpen_pi_iff.mp hK.isOpen_compl x hn
    let n := F.sup id + 1
    obtain ⟨y,hyK,hyC⟩ := (treeOf_iff K (wordOf x n)).mp (hx n)
    have hyU : y ∈ Kᶜ := by
      apply hsub
      intro i hi
      have hlt : i < n :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
      have heq : y i = x i := hyC ⟨i,hlt⟩
      exact heq.symm ▸ (hV i hi).2
    exact hyU hyK
  · intro hx n
    exact (treeOf_iff K _).mpr ⟨x,hx,cylinder_word x n⟩

lemma treeOf_isTree {K : Set X} (hK : K.Nonempty) : IsTree (TreeOf K) := by
  refine ⟨(treeOf_iff _ _).mpr ?_,?_⟩
  · rwa [cylinder_root,inter_univ]
  · intro s t hst ht
    obtain ⟨x,hxK,hxt⟩ := (treeOf_iff K t).mp ht
    exact (treeOf_iff K s).mpr ⟨x,hxK,hst.2 hxt⟩

lemma P_body_positive {T : TreeCode} (hT : T ∈ P) : 0 < mu (body T) := by
  simpa [cylinder_root] using hT.2 root hT.1.1

lemma P_node_iff {T : TreeCode} (hT : T ∈ P) (s : Word) :
    T s = true ↔ (body T ∩ Cylinder s).Nonempty := by
  constructor
  · intro h
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty] at hn
    have hp := hT.2 s h
    simp [hn] at hp
  · rintro ⟨x,hx,hs⟩
    have heq := word_eq_of_cylinder hs
    exact heq ▸ hx s.1

lemma treeOf_body {T : TreeCode} (hT : T ∈ P) : TreeOf (body T) = T := by
  funext s
  apply Bool.eq_iff_iff.mpr
  exact (treeOf_iff _ _).trans (P_node_iff hT s).symm

lemma nodeOrder_of_bodySubset {S T : TreeCode} (hS : S ∈ P) (hST : body S ⊆ body T) :
    ∀ s, S s = true → T s = true := by
  intro s hs
  obtain ⟨x,hxS,hxs⟩ := (P_node_iff hS s).mp hs
  have hxT := hST hxS
  exact word_eq_of_cylinder hxs ▸ hxT s.1

/-- Remove the union of all null intersections with cylinders.
The remaining closed support has the same positive measure and every
cylinder which meets it has a positive slice. -/
def bad (K : Set X) : Set X := by
  classical
  exact ⋃ s : Word, if mu (K ∩ Cylinder s) = 0 then K ∩ Cylinder s else ∅

lemma bad_null (K : Set X) : mu (bad K) = 0 := by
  classical
  unfold bad
  apply measure_iUnion_null
  intro s
  split_ifs with h
  · exact h
  · exact measure_empty

def support (K : Set X) : Set X := K \ bad K

lemma support_closed {K : Set X} (hK : IsClosed K) : IsClosed (support K) := by
  classical
  let U : Set X := ⋃ s : Word, if mu (K ∩ Cylinder s) = 0 then Cylinder s else ∅
  have heq : support K = K ∩ Uᶜ := by
    ext x
    simp only [support,bad,Set.mem_sdiff,mem_inter_iff,mem_compl_iff,U,mem_iUnion,not_exists]
    constructor
    · rintro ⟨hx,hbad⟩
      refine ⟨hx,fun s hs => hbad s ?_⟩
      by_cases h : mu (K ∩ Cylinder s) = 0
      · simp [h] at hs ⊢
        exact ⟨hx,hs⟩
      · simp [h] at hs
    · rintro ⟨hx,hU⟩
      refine ⟨hx,fun s hs => hU s ?_⟩
      by_cases h : mu (K ∩ Cylinder s) = 0
      · simp [h] at hs ⊢
        exact hs.2
      · simp [h] at hs
  rw [heq]
  refine hK.inter (isClosed_compl_iff.mpr ?_)
  apply isOpen_iUnion
  intro s
  split_ifs
  · exact (cylinder_clopen s).isOpen
  · exact isOpen_empty

lemma support_positive {K : Set X} (hK : 0 < mu K) : 0 < mu (support K) := by
  by_contra! hn
  have hzero : mu (support K) = 0 := le_antisymm hn bot_le
  have hcover : K ⊆ support K ∪ bad K := by
    intro x hx
    by_cases hb : x ∈ bad K
    · exact Or.inr hb
    · exact Or.inl ⟨hx,hb⟩
  exact hK.ne' (measure_mono_null hcover (measure_union_null hzero (bad_null K)))

lemma support_positive_slice {K : Set X} (s : Word)
    (hs : (support K ∩ Cylinder s).Nonempty) :
    0 < mu (support K ∩ Cylinder s) := by
  classical
  by_contra! hn
  have hzero : mu (support K ∩ Cylinder s) = 0 := le_antisymm hn bot_le
  have hcover : K ∩ Cylinder s ⊆ (support K ∩ Cylinder s) ∪ bad K := by
    rintro x ⟨hxK,hxs⟩
    by_cases hb : x ∈ bad K
    · exact Or.inr hb
    · exact Or.inl ⟨⟨hxK,hb⟩,hxs⟩
  have hnull : mu (K ∩ Cylinder s) = 0 :=
    measure_mono_null hcover (measure_union_null hzero (bad_null K))
  obtain ⟨x,hx,hxs⟩ := hs
  apply hx.2
  unfold bad
  exact mem_iUnion.mpr ⟨s,by simp [hnull,hx.1,hxs]⟩

lemma positive_tree_of_closed {K : Set X} (hK : IsClosed K) (hp : 0 < mu K)
    (hs : ∀ s : Word, (K ∩ Cylinder s).Nonempty → 0 < mu (K ∩ Cylinder s)) :
    TreeOf K ∈ P := by
  have hn : K.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at hp
    exact lt_irrefl _ hp
  refine ⟨treeOf_isTree hn,?_⟩
  intro s hs'
  simpa only [body_treeOf hK] using hs s ((treeOf_iff _ _).mp hs')

/-- Every positive Borel set contains the body of a positive-slice
perfect tree; inner regularity is Mathlib's actual probability regularity. -/
lemma positive_borel_has_condition {C : Set X} (hC : MeasurableSet C)
    (hpos : 0 < mu C) : ∃ T ∈ P, body T ⊆ C := by
  obtain ⟨K,hKC,hK,hKpos⟩ := hC.exists_lt_isCompact_of_ne_top
    (μ := mu) (measure_ne_top _ _) (r := 0) hpos
  let K' := support K
  have hK' : IsClosed K' := support_closed hK.isClosed
  have hp : 0 < mu K' := support_positive hKpos
  have hT : TreeOf K' ∈ P :=
    positive_tree_of_closed hK' hp (support_positive_slice (K := K))
  refine ⟨TreeOf K',hT,?_⟩
  rw [body_treeOf hK']
  exact Set.sdiff_subset.trans hKC



/-- Every node in a condition has two incompatible descendants. In the
ordinary tree of finite words this is precisely the perfect-tree
condition (no terminal nodes and a splitting node above each node). -/
def Perfect (T : TreeCode) : Prop :=
  ∀ s, T s = true → ∃ t u,
    T t = true ∧ T u = true ∧ Prefix s t ∧ Prefix s u ∧
      t.1 = u.1 ∧ t ≠ u

lemma P_perfect {T : TreeCode} (hT : T ∈ P) : Perfect T := by
  classical
  intro s hs
  obtain ⟨x,hxT,hxs⟩ := (P_node_iff hT s).mp hs
  have hpos := hT.2 s hs
  have hy : ∃ y ∈ body T ∩ Cylinder s, y ≠ x := by
    by_contra! h
    have hsng : body T ∩ Cylinder s ⊆ {x} := fun y hy => h y hy
    exact hpos.ne' (measure_mono_null hsng (mu_singleton_zero x))
  obtain ⟨y,⟨hyT,hys⟩,hyx⟩ := hy
  have hd : ∃ i : ℕ, x i ≠ y i := by
    by_contra! h
    exact hyx (funext fun i => (h i).symm)
  obtain ⟨i,hi⟩ := hd
  let n := max s.1 (i+1)
  let t := wordOf x n
  let u := wordOf y n
  have ht := cylinder_word x n
  have hu := cylinder_word y n
  refine ⟨t,u,hxT n,hyT n,prefix_common_branch hxs ht (le_max_left _ _),
    prefix_common_branch hys hu (le_max_left _ _),rfl,?_⟩
  intro heq
  have hy' : y ∈ Cylinder t := heq.symm ▸ hu
  let k : Fin n := ⟨i,(Nat.lt_succ_self i).trans_le (le_max_right _ _)⟩
  exact hi ((ht k).trans (hy' k).symm)

def fullTree : TreeCode := fun _ => true

lemma fullTree_body : body fullTree = univ := by
  ext x
  simp [body,fullTree]

lemma fullTree_mem : fullTree ∈ P := by
  refine ⟨⟨rfl,fun _ _ _ _ => rfl⟩,?_⟩
  intro s _
  simpa [fullTree_body] using cylinder_positive s

/-- The ordinary node inclusion order. -/
def Subtree (S T : TreeCode) : Prop := ∀ w, S w = true → T w = true

lemma bodySubset_of_nodeOrder {S T : TreeCode} (h : Subtree S T) :
    body S ⊆ body T :=
  fun _ hx n => h _ (hx n)

lemma order_eq_bodyOrder {S T : TreeCode} (hS : S ∈ P) :
    Subtree S T ↔ body S ⊆ body T :=
  ⟨bodySubset_of_nodeOrder,nodeOrder_of_bodySubset hS⟩

/-- The exact node-cone restriction T_s from §4.1. -/
def nodeRestriction (T : TreeCode) (s : Word) : TreeCode := by
  classical
  exact fun w => if Prefix s w ∨ Prefix w s then T w else false

lemma nodeRestriction_eq {T : TreeCode} (hT : T ∈ P) (s : Word)
    (hs : T s = true) : nodeRestriction T s = TreeOf (body T ∩ Cylinder s) := by
  classical
  funext w
  apply Bool.eq_iff_iff.mpr
  rw [treeOf_iff]
  constructor
  · intro hw
    unfold nodeRestriction at hw
    split_ifs at hw with hc
    · rcases hc with hsw | hws
      · obtain ⟨x,hxT,hxw⟩ := (P_node_iff hT w).mp hw
        exact ⟨x,⟨hxT,hsw.2 hxw⟩,hxw⟩
      · obtain ⟨x,hxT,hxs⟩ := (P_node_iff hT s).mp hs
        exact ⟨x,⟨hxT,hxs⟩,hws.2 hxs⟩
  · rintro ⟨x,⟨hxT,hxs⟩,hxw⟩
    have hcmp := prefix_comparable hxs hxw
    have hw : T w = true := (P_node_iff hT w).mpr ⟨x,hxT,hxw⟩
    simp [nodeRestriction,hcmp,hw]

lemma nodeRestriction_mem {T : TreeCode} (hT : T ∈ P) (s : Word)
    (hs : T s = true) : nodeRestriction T s ∈ P := by
  rw [nodeRestriction_eq hT s hs]
  apply positive_tree_of_closed ((body_closed T).inter (cylinder_clopen s).isClosed) (hT.2 s hs)
  intro w hw
  obtain ⟨x,⟨hxT,hxs⟩,hxw⟩ := hw
  have hwT : T w = true := (P_node_iff hT w).mpr ⟨x,hxT,hxw⟩
  rcases prefix_comparable hxs hxw with hsw | hws
  · have heq : (body T ∩ Cylinder s) ∩ Cylinder w = body T ∩ Cylinder w := by
      ext z
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hsw.2 h.2⟩,h.2⟩⟩
    rw [heq]
    exact hT.2 w hwT
  · have heq : (body T ∩ Cylinder s) ∩ Cylinder w = body T ∩ Cylinder s :=
      Set.inter_eq_left.mpr (fun _ h => hws.2 h.2)
    rw [heq]
    exact hT.2 s hs

/-- The joint branch relation on the actual code space and Cantor space
is Borel. Each level tests finitely many code coordinates. -/
lemma joint_body_measurable :
    MeasurableSet {z : TreeCode × X | z.2 ∈ body z.1} := by
  classical
  have heq : {z : TreeCode × X | z.2 ∈ body z.1} =
      ⋂ n : ℕ, ⋃ f : Fin n → Bool,
        ({T : TreeCode | T ⟨n,f⟩ = true} ×ˢ Cylinder ⟨n,f⟩) := by
    ext z
    simp only [mem_ofPred_eq,body,mem_iInter,mem_iUnion,mem_prod]
    constructor
    · intro h n
      exact ⟨fun i => z.2 i,h n,cylinder_word z.2 n⟩
    · intro h n
      obtain ⟨f,hf,hc⟩ := h n
      exact (word_eq_of_cylinder hc).symm ▸ hf
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun f => ?_
  have hc : MeasurableSet {T : TreeCode | T ⟨n,f⟩ = true} := by
    change MeasurableSet ((fun T : TreeCode => T ⟨n,f⟩) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply (⟨n,f⟩ : Word)) (measurableSet_singleton true)
  exact hc.prod (cylinder_clopen ⟨n,f⟩).isClosed.measurableSet

lemma slice_measure_measurable (s : Word) :
    Measurable (fun T : TreeCode => mu (body T ∩ Cylinder s)) := by
  let R : Set (TreeCode × X) := {z | z.2 ∈ body z.1} ∩ (Set.univ ×ˢ Cylinder s)
  have hR : MeasurableSet R :=
    joint_body_measurable.inter (MeasurableSet.univ.prod (cylinder_clopen s).isClosed.measurableSet)
  have h := measurable_measure_prodMk_left (ν := mu) hR
  convert h using 1
  funext T
  congr 1
  ext x
  simp [R]

/-- In the standard closed-set code space, null membership itself is Borel. -/
theorem closed_code_null_measurable :
    MeasurableSet {T : TreeCode | body T ∈ I} := by
  have h := slice_measure_measurable root
  simp only [cylinder_root, inter_univ] at h
  change MeasurableSet ((fun T : TreeCode => mu (body T)) ⁻¹' ({0} : Set ℝ≥0∞))
  exact h (measurableSet_singleton 0)

def codeMember (w : Word) : Set TreeCode := {T | T w = true}

lemma codeMember_measurable (w : Word) : MeasurableSet (codeMember w) := by
  change MeasurableSet ((fun T : TreeCode => T w) ⁻¹' ({true} : Set Bool))
  exact (measurable_pi_apply w) (measurableSet_singleton true)

/-- This is a Borel (hence simply definable) family in the standard space
of tree codes, not an arbitrary nondefinable collection of conditions. -/
theorem P_measurable : MeasurableSet P := by
  classical
  let D : Word → Word → Set TreeCode := fun s t =>
    if Prefix s t then (codeMember t)ᶜ ∪ codeMember s else univ
  let E : Word → Set TreeCode := fun s =>
    (codeMember s)ᶜ ∪ {T | 0 < mu (body T ∩ Cylinder s)}
  have hD (s t : Word) : MeasurableSet (D s t) := by
    unfold D
    split_ifs
    · exact (codeMember_measurable t).compl.union (codeMember_measurable s)
    · exact MeasurableSet.univ
  have hE (s : Word) : MeasurableSet (E s) :=
    (codeMember_measurable s).compl.union
      (measurableSet_lt measurable_const (slice_measure_measurable s))
  have heq : P = codeMember root ∩ (⋂ s, ⋂ t, D s t) ∩ (⋂ s, E s) := by
    ext T
    simp only [P,mem_ofPred_eq,IsTree,PositiveSlices,mem_inter_iff,mem_iInter]
    constructor
    · rintro ⟨⟨hroot,hdown⟩,hpos⟩
      refine ⟨⟨hroot,fun s t => ?_⟩,fun s => ?_⟩
      · by_cases hst : Prefix s t
        · simp only [D,hst,ite_true,mem_union,mem_compl_iff,codeMember,mem_ofPred_eq]
          by_cases ht : T t = true
          · exact Or.inr (hdown s t hst ht)
          · exact Or.inl ht
        · simp [D,hst]
      · simp only [E,mem_union,mem_compl_iff,codeMember,mem_ofPred_eq]
        by_cases hs : T s = true
        · exact Or.inr (hpos s hs)
        · exact Or.inl hs
    · rintro ⟨⟨hroot,hdown⟩,hpos⟩
      refine ⟨⟨hroot,fun s t hst ht => ?_⟩,fun s hs => ?_⟩
      · have h := hdown s t
        simpa [D,hst,codeMember,ht] using h
      · have h := hpos s
        simpa [E,codeMember,hs] using h
  rw [heq]
  exact ((codeMember_measurable root).inter
    (MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => hD s t)).inter
      (MeasurableSet.iInter hE)

/-- Even the order is Borel on tree codes. -/
lemma subtree_measurable :
    MeasurableSet {z : TreeCode × TreeCode | Subtree z.1 z.2} := by
  have heq : {z : TreeCode × TreeCode | Subtree z.1 z.2} =
      ⋂ w : Word, (Prod.fst ⁻¹' (codeMember w)ᶜ) ∪ (Prod.snd ⁻¹' codeMember w) := by
    ext z
    simp [Subtree,codeMember,imp_iff_not_or]
  rw [heq]
  exact MeasurableSet.iInter fun w =>
    ((codeMember_measurable w).compl.preimage measurable_fst).union
      ((codeMember_measurable w).preimage measurable_snd)

/-- Definition 4.2(a), with all sets, not just Borel sets. -/
def PNowhereDense (C : Set X) : Prop :=
  ∀ T ∈ P, ∃ S ∈ P, Subtree S T ∧ Disjoint (body S) C

theorem nowhereDense_iff_null (C : Set X) : PNowhereDense C ↔ C ∈ I := by
  classical
  constructor
  · intro hN
    by_contra hC
    have hCp : 0 < mu C := bot_lt_iff_ne_bot.mpr hC
    obtain ⟨H,hCH,hH,hHm⟩ := exists_measurable_superset mu C
    have hp : 0 < mu H := hHm ▸ hCp
    obtain ⟨T,hT,hTH⟩ := positive_borel_has_condition hH hp
    obtain ⟨S,hS,hST,hSC⟩ := hN T hT
    have hSH : body S ⊆ H := (bodySubset_of_nodeOrder hST).trans hTH
    have hsub : C ⊆ H \ body S := by
      intro x hx
      exact ⟨hCH hx,fun hs => Set.disjoint_left.mp hSC hs hx⟩
    have hless : mu (H \ body S) < mu H := by
      rw [measure_sdiff hSH (body_measurable S).nullMeasurableSet (measure_ne_top _ _)]
      exact ENNReal.sub_lt_self (measure_ne_top _ _) hp.ne' (P_body_positive hS).ne'
    exact hless.not_ge (hHm.symm ▸ measure_mono hsub)
  · intro hC T hT
    obtain ⟨H,hCH,hH,hH0⟩ := exists_measurable_superset_of_null hC
    have hD : MeasurableSet (body T \ H) := (body_measurable T).diff hH
    have hp : 0 < mu (body T \ H) := by
      rw [measure_sdiff_null' (measure_mono_null Set.inter_subset_right hH0)]
      exact P_body_positive hT
    obtain ⟨S,hS,hsub⟩ := positive_borel_has_condition hD hp
    refine ⟨S,hS,nodeOrder_of_bodySubset hS (hsub.trans Set.sdiff_subset),?_⟩
    rw [Set.disjoint_left]
    intro x hxS hxC
    exact (hsub hxS).2 (hCH hxC)

/-- Definition 4.2(b): downward closure of countable unions. -/
def TreeIdeal : Set (Set X) :=
  {C | ∃ f : ℕ → Set X, (∀ n, PNowhereDense (f n)) ∧ C ⊆ ⋃ n, f n}

theorem treeIdeal_eq_null : TreeIdeal = I := by
  ext C
  constructor
  · rintro ⟨f,hf,hsub⟩
    exact null_sigmaIdeal.2.2.1 hsub
      (null_sigmaIdeal.2.2.2 f (fun n => (nowhereDense_iff_null _).mp (hf n)))
  · intro h
    exact ⟨fun _ => C,fun _ => (nowhereDense_iff_null _).mpr h,subset_iUnion (fun _ : ℕ => C) 0⟩

/-- Two positive-slice trees with positive intersection have a genuine
common stronger tree condition. -/
lemma compatible_of_positive_inter {S T : TreeCode}
    (hpos : 0 < mu (body S ∩ body T)) :
    ∃ R ∈ P, Subtree R S ∧ Subtree R T := by
  obtain ⟨R,hR,hsub⟩ := positive_borel_has_condition
    ((body_measurable S).inter (body_measurable T)) hpos
  exact ⟨R,hR,nodeOrder_of_bodySubset hR (hsub.trans Set.inter_subset_left),
    nodeOrder_of_bodySubset hR (hsub.trans Set.inter_subset_right)⟩

theorem P_ccc (ι : Type) (T : ι → TreeCode) (hT : ∀ i, T i ∈ P)
    (hanti : ∀ i j, i ≠ j → ¬ ∃ R ∈ P, Subtree R (T i) ∧ Subtree R (T j)) :
    Countable ι := by
  refine null_ccc ι (fun i => body (T i)) (fun i => body_measurable _) (fun i => (P_body_positive (hT i)).ne') ?_
  intro i j hij
  by_contra hn
  exact hanti i j hij (compatible_of_positive_inter (bot_lt_iff_ne_bot.mpr hn))

/-- Complete negative answer to Q8.1. The example is in the source's
simply definable tree-ideal class: P is a Borel family of perfect trees,
contains the full tree, is closed under exact node restrictions, has a
Borel order, induces the null σ-ideal on *all* subsets, and is ccc.
For every fixed family of large tests, the shift-density property fails.
These two properties already refute the claimed three-way equivalence;
no claim is made here about a selector on all Borel codes. -/
theorem question81_counterexample :
    BorelSpace TreeCode ∧
    MeasurableSet {T : TreeCode | body T ∈ I} ∧
    MeasurableSet P ∧
    MeasurableSet {z : TreeCode × TreeCode | Subtree z.1 z.2} ∧
    (∀ T ∈ P, IsTree T ∧ Perfect T) ∧
    fullTree ∈ P ∧
    (∀ T ∈ P, ∀ s, T s = true → nodeRestriction T s ∈ P) ∧
    (∀ S ∈ P, ∀ T ∈ P, Subtree S T ↔ body S ⊆ body T) ∧
    (∀ (ι : Type) (T : ι → TreeCode), (∀ i, T i ∈ P) →
       (∀ i j, i ≠ j → ¬ ∃ R ∈ P, Subtree R (T i) ∧ Subtree R (T j)) →
       Countable ι) ∧
    TreeIdeal = I ∧ IsProperSigmaIdeal I ∧ CCC I ∧
    ((∀ s : List Bool, ∀ C : Set X, prefixSeq s '' C ∈ I ↔ C ∈ I) ∧
      (∀ s : List Bool, ∀ C ∈ I, prefixSeq s ⁻¹' C ∈ I)) ∧
    (∀ L, ¬ ShiftDensityProperty L) :=
  ⟨inferInstance,closed_code_null_measurable,P_measurable,subtree_measurable,
    fun _ hT => ⟨hT.1,P_perfect hT⟩,
    fullTree_mem,fun _ hT s hs => nodeRestriction_mem hT s hs,
    fun _ hS _ _ => order_eq_bodyOrder hS,P_ccc,
    treeIdeal_eq_null,null_sigmaIdeal,null_ccc,null_shift_invariant,shift_density_fails⟩

#print axioms closed_code_null_measurable
#print axioms P_ccc
#print axioms P_measurable
#print axioms treeIdeal_eq_null
#print axioms question81_counterexample

end TreePresentation

end

end NonergodicIdeal

