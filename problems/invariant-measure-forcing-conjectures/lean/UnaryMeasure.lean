import UnaryFraisse
import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

namespace UnaryRandomCounterexample
open FirstOrder FirstOrder.Language
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
open scoped Classical

/-- The actual fair coin product probability on all interpretations of a
single unary predicate on the natural numbers. -/
def fairCoin : Measure Bool :=
  (1/2 : ℝ≥0∞) • Measure.dirac false + (1/2 : ℝ≥0∞) • Measure.dirac true

instance : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin]
  rw [← two_mul,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

theorem coin_singleton (b : Bool) : fairCoin {b} = 1/2 := by
  cases b <;> simp [fairCoin]

def randomUnary : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => fairCoin

instance : IsProbabilityMeasure randomUnary := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))

def permAction (e : Equiv.Perm ℕ) (x : ℕ → Bool) : ℕ → Bool := x ∘ e.symm

theorem invariant_randomUnary (e : Equiv.Perm ℕ) :
    randomUnary.map (permAction e) = randomUnary := by
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => fairCoin) e
  have he : (MeasurableEquiv.piCongrLeft (fun _ : ℕ => Bool) e : (ℕ → Bool) → (ℕ → Bool))
      = permAction e := by
    funext x i
    nth_rw 1 [← e.apply_symm_apply i]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  simpa only [randomUnary,he] using h

theorem random_singleton_null (x : ℕ → Bool) : randomUnary {x} = 0 := by
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2 : ℝ≥0∞) < 1))
  intro n
  calc
    randomUnary {x} ≤ randomUnary ((Finset.range n : Set ℕ).pi (fun i => {x i})) := by
      apply measure_mono
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      simp
    _ = (1/2 : ℝ≥0∞) ^ n := by
      unfold randomUnary
      rw [Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton (x i))]
      simp [coin_singleton]

instance : NullSingletonClass randomUnary := ⟨random_singleton_null⟩

/-- A color occurring finitely often determines the entire binary sequence
from the finite set where that color occurs. -/
theorem finite_color_sequences_countable (b : Bool) :
    {x : ℕ → Bool | Set.Finite {i | x i = b}}.Countable := by
  apply (Set.countable_range (fun F : Finset ℕ => fun i => if i ∈ F then b else !b)).mono
  intro x hx
  change Set.Finite {i | x i = b} at hx
  refine ⟨hx.toFinset,?_⟩
  funext i
  change (if i ∈ hx.toFinset then b else !b) = x i
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  by_cases h : x i = b
  · simp [h]
  · simp only [h,↓reduceIte]
    cases b <;> cases h' : x i <;> simp_all

theorem almost_every_both_colors :
    ∀ᵐ x ∂randomUnary, ∀ b : Bool, Infinite {i // x i = b} := by
  have h (b : Bool) : ∀ᵐ x ∂randomUnary, Infinite {i // x i = b} := by
    filter_upwards [(finite_color_sequences_countable b).ae_notMem randomUnary] with x hx
    exact not_finite_iff_infinite.mp hx
  filter_upwards [h true,h false] with x ht hf b
  cases b <;> assumption

/-- The random interpretations with both fibers infinite are isomorphic
to the actual countable Fraïssé limit. -/
theorem iso_std_of_fibers (x : ℕ → Bool) (h : ∀ b : Bool, Infinite {i // x i = b}) :
    Nonempty (@L.Equiv ℕ (ℕ × Bool) (unaryStructure x) std) := by
  let _ : L.Structure ℕ := unaryStructure x
  have he (b : Bool) : Nonempty ({i // x i = b} ≃ ℕ) := by
    let _ : Infinite {i // x i = b} := h b
    infer_instance
  let e : ℕ ≃ (ℕ × Bool) :=
    (Equiv.sigmaFiberEquiv x).symm.trans
      ((Equiv.sigmaCongrRight (fun b => (he b).some)).trans
        ((Equiv.sigmaEquivProd Bool ℕ).trans (Equiv.prodComm Bool ℕ)))
  refine ⟨coloredEquiv e (fun n => ?_)⟩
  rw [color_std,color_of]
  rfl

theorem concentrated_on_standard_limit :
    ∀ᵐ x ∂randomUnary, Nonempty (@L.Equiv ℕ (ℕ × Bool) (unaryStructure x) std) :=
  almost_every_both_colors.mono (fun x hx => iso_std_of_fibers x hx)

#print axioms invariant_randomUnary
#print axioms almost_every_both_colors
#print axioms concentrated_on_standard_limit
end
end UnaryRandomCounterexample
