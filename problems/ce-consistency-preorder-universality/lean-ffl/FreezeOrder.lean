import FreezeModel
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open FFL.Entailment Bootstrapping Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Any event in a nonstandard model is later than *each* standard stage. -/
theorem first_after (E : EdgeMatrix) (b : Bool) {d u : V}
    (h : FirstColor E b (codeNum E b : V) d u) (n : ℕ) : (n : V) < d := by
  by_contra! hd
  obtain ⟨k,rfl⟩ := eq_nat_of_le_nat hd
  have hul : u < ((Exp.exp k : ℕ) : V) := by simpa [nat_cast_exp] using h.1
  obtain ⟨l,rfl⟩ := eq_nat_of_lt_nat hul
  have hl : l < Exp.exp k := Nat.cast_lt.mp hul
  exact bad_up (V := V) E b (codeNum E b) k l (no_standard_good E b k l hl) h.2.1

theorem true_edge (E : EdgeMatrix) (b : Bool) {i j : ℕ}
    (he : ∃ w, ℕ ⊧/![w,i,j] E.val) :
    𝗣𝗔 ⊢ (pol b ((fixedCE (machine E b)).At j)) 🡒
          (pol b ((fixedCE (machine E b)).At i)) := by
  obtain ⟨w, hw⟩ := he
  apply complete.{0} _ _
  intro V _ _
  have hd (b : Bool) {d u : V} (hf : FirstColor E b (codeNum E b : V) d u) :
      (j : V) ∈ u → (i : V) ∈ u := by
    apply hf.2.1.1 _ (first_after E b hf i) _ (first_after E b hf j) _ (first_after E b hf w)
    have he := (sigmaZero_absolute V E ![w,i,j]).mp hw
    simpa [Matrix.comp_vecCons'] using he
  cases b with
  | false =>
    suffices h : (V↓[ℒₒᵣ] ⊧ (fixedCE (machine E false)).At j) →
           (V↓[ℒₒᵣ] ⊧ (fixedCE (machine E false)).At i) by simpa [pol, models_iff] using h
    intro hj
    obtain ⟨d,u,hf,hy⟩ := (code_eval E false j).mp hj
    exact (code_eval E false i).mpr ⟨d,u,hf,hd false hf hy⟩
  | true =>
    suffices h : (¬V↓[ℒₒᵣ] ⊧ (fixedCE (machine E true)).At j) →
           (¬V↓[ℒₒᵣ] ⊧ (fixedCE (machine E true)).At i) by simpa [pol, models_iff] using h
    intro hj hi
    obtain ⟨d,u,hf,hx⟩ := (code_eval E true i).mp hi
    exact hj ((code_eval E true j).mpr ⟨d,u,hf,fun h ↦ hx (hd true hf h)⟩)

theorem pol_test_congr (M : 𝚺ᴬ₁.Semisentence 2) (b : Bool) (n : ℕ) :
    𝗣𝗔 ⊢ pol b ((fixedTest M)/[↑n]) 🡘 pol b ((fixedCE M).At n) := by
  cases b
  · exact fixedTest_at M n
  · exact K_intro (contra (K_right (fixedTest_at M n))) (contra (K_left (fixedTest_at M n)))

theorem proof_from_comparison (E : EdgeMatrix) (b : Bool) (i j : ℕ)
    (h : 𝗣𝗔 ⊢ (𝗣𝗔 ∪ {pol b ((fixedCE (machine E b)).At j)}).consistent.val 🡒
               (𝗣𝗔 ∪ {pol b ((fixedCE (machine E b)).At i)}).consistent.val) :
    ∃ p, Proof 𝗣𝗔 p (cmpCode b (codeNum E b) i j) := by
  have hj := pol_test_congr (machine E b) b j
  have hi := pol_test_congr (machine E b) b i
  have hh := C_trans (consistency_of_imp (K_left hj)) (C_trans h (consistency_of_imp (K_right hi)))
  have hh' := internalize_provability (V := ℕ) (proofComparison_iff.mpr hh)
  have hc := cmpCode_spec (V := ℕ) b (fixedTest (machine E b)) i j
  change Provable 𝗣𝗔 (cmpCode b (codeNum E b) i j)
  simpa [codeNum, ←hc] using hh'

#print axioms true_edge
#print axioms proof_from_comparison
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
