import FreezeEvent
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem first_up (E : EdgeMatrix) (b : Bool) (e d u : ℕ) :
    FirstColor E b e d u → FirstColor E b (e : V) (d : V) (u : V) := by
  have h := sigmaOne_upward_absolute V (firstGraph E b) ![e,d,u]
  simpa using h

theorem bad_up (E : EdgeMatrix) (b : Bool) (e d u : ℕ) :
    ¬Good E b e d u → ¬Good E b (e : V) (d : V) (u : V) := by
  have h := sigmaOne_upward_absolute V (badGraph E b) ![e,d,u]
  simpa using h

noncomputable abbrev codeNum (E : EdgeMatrix) (b : Bool) : ℕ :=
  ⌜fixedTest (machine E b)⌝

theorem code_eval (E : EdgeMatrix) (b : Bool) (n : ℕ) :
  V↓[ℒₒᵣ] ⊧ (fixedCE (machine E b)).At n ↔
    ∃ d u : V, FirstColor E b (codeNum E b : V) d u ∧ Tag b (n : V) u := by
  have hs := machine_spec E b (![(codeNum E b : V), (n : V)])
  simpa [fixedCE, CECode.At, models_iff, Semiformula.eval_substs, numeral_eq_natCast, codeNum,
    Sentence.coe_quote_eq_quote] using hs

variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
theorem test_eval (E : EdgeMatrix) (b : Bool) (n : ℕ) :
  V↓[ℒₒᵣ] ⊧ ((fixedTest (machine E b))/[↑n] : ArithmeticSentence) ↔
    ∃ d u : V, FirstColor E b (codeNum E b : V) d u ∧ Tag b (n : V) u := by
  have hf := models_of_provable (M := V) (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗣𝗔)
    (fixedTest_at (machine E b) n)
  exact (by simpa [models_iff] using hf : _ ↔ _).trans (code_eval E b n)

theorem decided_test (E : EdgeMatrix) (b : Bool) (d u n : ℕ)
    (h : FirstColor E b (codeNum E b) d u) :
    V↓[ℒₒᵣ] ⊧ pol b ((fixedTest (machine E b))/[↑n]) ↔ n ∈ u := by
  have hu := first_up (V := V) E b (codeNum E b) d u h
  have htag : (∃ t v : V, FirstColor E b (codeNum E b : V) t v ∧ Tag b (n : V) v) ↔
      Tag b (n : V) (u : V) := by
    constructor
    · rintro ⟨t,v,hf,hb⟩
      exact (first_unique hf hu).2 ▸ hb
    · exact fun hb ↦ ⟨_,_,hu,hb⟩
  have ht := (test_eval (V := V) E b n).trans htag
  have hm := mem_absolute (V := V) n u
  cases b
  · simpa [pol, Tag] using ht.trans hm.symm
  · simp [pol, models_iff]
    simp [Tag, models_iff] at ht
    tauto

theorem no_standard_first (E : EdgeMatrix) (b : Bool) (d u : ℕ) :
    ¬FirstColor E b (codeNum E b) d u := by
  intro hf
  obtain ⟨_, i, _, j, _, p, _, hju, hiu, hp⟩ := hf.2.1
  let χ (k : ℕ) : ArithmeticSentence := pol b ((fixedTest (machine E b))/[↑k])
  have hχj : 𝗣𝗔 ⊢ χ j := by
    apply complete.{0} _ _; intro V _ _
    exact (decided_test (V := V) E b d u j hf).mpr hju
  have hχi : 𝗣𝗔 ⊢ ∼χ i := by
    apply complete.{0} _ _; intro V _ _
    simpa [models_iff] using mt (decided_test (V := V) E b d u i hf).mp hiu
  have hp' : Proof 𝗣𝗔 p (⌜proofComparison (χ j) (χ i)⌝ : ℕ) := by
    rw [← cmpCode_spec (V := ℕ) b (fixedTest (machine E b)) i j]
    simpa [codeNum] using hp
  exact unprovable_cross_comparison hχj hχi (proofComparison_iff.mp
    (provable_iff_provable.mp ⟨p, hp'⟩))

theorem first_of_good (E : EdgeMatrix) (b : Bool) (e : ℕ)
    (h : ∃ d u : ℕ, u < Exp.exp d ∧ Good E b e d u) : ∃ d u, FirstColor E b e d u := by
  classical
  let d := Nat.find h
  have hu : ∃ u : ℕ, u < Exp.exp d ∧ Good E b e d u := Nat.find_spec h
  let u := Nat.find hu
  obtain ⟨hul, hgu⟩ := Nat.find_spec hu
  exact ⟨d, u, hul, hgu, fun v hv hgood ↦
    Nat.find_min hu hv ⟨lt_trans hv hul, hgood⟩, fun t ht v hv hgood ↦
    Nat.find_min h ht ⟨v,hv,hgood⟩⟩

theorem no_standard_good (E : EdgeMatrix) (b : Bool) (d u : ℕ)
    (hu : u < Exp.exp d) : ¬Good E b (codeNum E b) d u := by
  intro hg
  obtain ⟨t, v, hf⟩ := first_of_good E b _ ⟨d,u,hu,hg⟩
  exact no_standard_first E b t v hf

#print axioms no_standard_good
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
