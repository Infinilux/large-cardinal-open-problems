import FreezeComparison

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

/-- The syntactic object being tested arithmetically; it has the same
PA-provability as the true comparative consistency sentence. -/
noncomputable def proofComparison (χ ψ : ArithmeticSentence) : ArithmeticSentence :=
  provabilityPred 𝗣𝗔 (∼ψ) 🡒 provabilityPred 𝗣𝗔 (∼χ)

theorem proofComparison_iff {χ ψ : ArithmeticSentence} :
    (𝗣𝗔 ⊢ proofComparison χ ψ) ↔
    (𝗣𝗔 ⊢ (𝗣𝗔 ∪ {χ}).consistent.val 🡒 (𝗣𝗔 ∪ {ψ}).consistent.val) := by
  have hχ := adjoin_consistency χ
  have hψ := adjoin_consistency ψ
  constructor
  · intro h
    exact C_trans (K_left hχ) (C_trans (contra h) (K_right hψ))
  · intro h
    have hc := C_trans (K_right hχ) (C_trans h (K_left hψ))
    exact C_trans dni (C_trans (contra hc) dne)

noncomputable def fixedTest (M : 𝚺ᴬ₁.Semisentence 2) : ArithmeticSemisentence 1 :=
  parameterizedFixedpoint M.val

/-- The formula inspected by the self-referential checker has a *single* Σ₁
representative, without choosing a new sentence at each index. -/
noncomputable def fixedCE (M : 𝚺ᴬ₁.Semisentence 2) : CECode :=
  M.rew (Rew.subst ![⌜fixedTest M⌝, #0])

theorem fixedTest_congr (M : 𝚺ᴬ₁.Semisentence 2) :
    𝗣𝗔 ⊢ ∀¹ (fixedTest M 🡘 (fixedCE M).val) := by
  have he := parameterized_diagonal₁ (T := 𝗣𝗔) M.val
  simpa only [fixedTest, fixedCE, Bounding.HierarchySymbol.Semiformula.val_rew] using he

theorem fixedTest_at (M : 𝚺ᴬ₁.Semisentence 2) (n : ℕ) :
    𝗣𝗔 ⊢ (fixedTest M)/[↑n] 🡘 (fixedCE M).At n := by
  apply complete.{0} _ _
  intro V _ hV
  have hh := models_of_provable hV (fixedTest_congr M)
  simp [models_iff] at hh
  simpa [models_iff, CECode.At, Semiformula.eval_substs, Matrix.constant_eq_singleton]
    using hh (ORingStructure.numeral n)


/-- The semantic candidate sentence whose consistency is being compared. -/
def pol (nonmembership : Bool) (χ : ArithmeticSentence) : ArithmeticSentence :=
  if nonmembership then ∼χ else χ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
noncomputable def opposingCode (b : Bool) (x : V) : V :=
  if b then x else neg ℒₒᵣ x

private lemma qneg (χ : ArithmeticSentence) :
    (⌜∼χ⌝ : V) = neg ℒₒᵣ (⌜χ⌝ : V) := by
  change (⌜∼χ⌝ : Bootstrapping.Formula V ℒₒᵣ).val = (∼(⌜χ⌝ : Bootstrapping.Formula V ℒₒᵣ)).val
  simp

private theorem opposingCode_spec (b : Bool) (χ : ArithmeticSentence) :
    (opposingCode b (⌜χ⌝ : V)) = ⌜∼(pol b χ)⌝ := by
  cases b
  · simp only [opposingCode, pol, Bool.false_eq_true, ↓reduceIte]; exact (qneg _).symm
  · simp only [opposingCode, pol, ↓reduceIte]
    rw [show (∼∼χ : ArithmeticSentence) = χ from FirstOrder.Semiformula.neg_neg χ]

private theorem sub_one_num (φ : ArithmeticSemisentence 1) (n : ℕ) :
    substNumeral (⌜φ⌝ : V) (↑n) = ⌜(φ/[↑n] : ArithmeticSentence)⌝ := by
  simpa [substNumeral, substNumerals, Matrix.fun_eq_vec_one] using
    substNumerals_app_quote (V := V) φ ![n]

private theorem boxcode_spec (φ : ArithmeticSentence) :
    substNumeral (⌜(provable 𝗣𝗔).val⌝ : V) (⌜φ⌝ : V) = ⌜provabilityPred 𝗣𝗔 φ⌝ := by
  simpa only [provabilityPred, Sentence.coe_quote_eq_quote, Sentence.coe_quote]
    using sub_one_num (V := V) (provable 𝗣𝗔).val (⌜φ⌝ : ℕ)

noncomputable def cmpCode (b : Bool) (e i j : V) : V :=
  imp ℒₒᵣ (substNumeral ⌜(provable 𝗣𝗔).val⌝ (opposingCode b (substNumeral e i)))
           (substNumeral ⌜(provable 𝗣𝗔).val⌝ (opposingCode b (substNumeral e j)))

/-- A decidable arithmetic certificate targets the actual comparison formula
of the very template whose Gödel number the self-reference supplies. -/
theorem cmpCode_spec (b : Bool) (φ : ArithmeticSemisentence 1) (i j : ℕ) :
    cmpCode b (⌜φ⌝ : V) i j =
      ⌜proofComparison (pol b (φ/[↑j])) (pol b (φ/[↑i]))⌝ := by
  rw [cmpCode, sub_one_num, sub_one_num, opposingCode_spec, opposingCode_spec,
    boxcode_spec, boxcode_spec]
  have qi (X Y : ArithmeticSentence) :
      imp ℒₒᵣ (⌜X⌝ : V) (⌜Y⌝ : V) = ⌜X 🡒 Y⌝ := by
    change ((⌜X⌝ : Bootstrapping.Formula V ℒₒᵣ) 🡒 (⌜Y⌝ : Bootstrapping.Formula V ℒₒᵣ)).val =
      (⌜X 🡒 Y⌝ : Bootstrapping.Formula V ℒₒᵣ).val
    rw [LCWQIsoGödelQuote.imply]
  exact qi _ _

#print axioms proofComparison_iff
#print axioms fixedTest_congr
#print axioms fixedTest_at
#print axioms cmpCode_spec
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
