import FreezeRealization
import FreezeRepresentation
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Arithmetic.HamkinsStonestrom
open FFL.Entailment

/-- One arithmetical membership presentation for a genuinely c.e. subset of ℕ
simultaneously realizes *all* positive and negative comparisons of the input
preorder. Existential witnesses may differ between the two polarities. -/
theorem ce_preorder_universality (P : ℕ → ℕ → Prop) (hP : CEPreorder P) (b : Bool) :
    ∃ A : CECode, REPred A.Holds ∧ ∀ i j, P i j ↔
      𝗣𝗔 ⊢ (𝗣𝗔 ∪ {pol b (A.At j)}).consistent.val 🡒
           (𝗣𝗔 ∪ {pol b (A.At i)}).consistent.val := by
  obtain ⟨hr, ht, hre⟩ := hP
  obtain ⟨E,he⟩ := edge_matrix_of_re P hre
  obtain ⟨A,hA⟩ := realization_of_matrix P E hr ht he b
  exact ⟨A, (ce_code_iff A.Holds).2 ⟨A, fun _ ↦ Iff.rfl⟩, hA⟩

/-- The output is more than a merely extensionally equivalent c.e. set: PA
proves, uniformly in the numeral, that its membership formula is a search
for a witness in a specific primitive-recursive bounded predicate. -/
theorem provable_witness_search (A : CECode) :
    ∃ D : 𝚺ᴬ₀.Semisentence 2,
      PrimrecPred (fun v : List.Vector ℕ 2 ↦ D.val.Eval v.get (Empty.elim : Empty → ℕ)) ∧
      𝗣𝗔 ⊢ ∀¹* (A.val 🡘 ∃¹ D.val) := by
  obtain ⟨B,hB⟩ := ISigma1.exists_matrix_provable A.sigma_prop
  let D : 𝚺ᴬ₀.Semisentence 2 := .mkSigma B.val
  exact ⟨D, delta0_primrec Empty.elim D.sigma_prop, WeakerThan.pbl hB⟩

/-- Hamkins–Stonestrom Question 9, membership in a single c.e. set.
The metatheory contains ℕ as a model of actual PA; no soundness or
representability premise is postulated. -/
theorem question9 : MembershipQuestion := by
  intro _ P hP
  obtain ⟨A,_,hA⟩ := ce_preorder_universality P hP false
  exact ⟨A,hA⟩

/-- Hamkins–Stonestrom Question 13, nonmembership in a single c.e. set. -/
theorem question13 : NonmembershipQuestion := by
  intro _ P hP
  obtain ⟨A,_,hA⟩ := ce_preorder_universality P hP true
  exact ⟨A,hA⟩

#print axioms ce_preorder_universality
#print axioms provable_witness_search
#print axioms question9
#print axioms question13
end FFL.FirstOrder.Arithmetic.HamkinsStonestrom
