import Lean

set_option autoImplicit false

/-!
Khan, "Modal Logics for Covering Systems in Rough Set Theory",
arXiv:2612.32970v1, Definition 15 and §8(c).

We formalize the precise syntactic redundancy of Box-T in the stated
Hilbert calculus, following the repository's existing C3RedundantBoxT.md.
Propositional tautologies interpret each boxed subformula as an independent
propositional letter (identical boxed formulas have identical values).
RM is a rule on unconditional theorems.
-/
namespace C3Basis

inductive Form where
  | atom : Nat → Form
  | top : Form
  | bot : Form
  | conj : Form → Form → Form
  | imp : Form → Form → Form
  | neg : Form → Form
  | box : Form → Form

open Form

def eval (v : Nat → Prop) (w : Form → Prop) : Form → Prop
  | atom n => v n
  | top => True
  | bot => False
  | conj p q => eval v w p ∧ eval v w q
  | imp p q => eval v w p → eval v w q
  | neg p => ¬ eval v w p
  | box p => w p

def boxK (p q : Form) : Form :=
  imp (box (imp p q)) (imp (box p) (box q))

def boxT (g p : Form) : Form :=
  imp (box g) (box (conj g (imp (box p) p)))

/-- True means the original system (including Box-T);
false means the five retained modal schemes. -/
inductive Deriv (withT : Bool) : Form → Prop where
  | prop (f : Form) : (∀ v w, eval v w f) → Deriv withT f
  | normal : Deriv withT (box top)
  | consistent : Deriv withT (neg (box bot))
  | four (a : Form) : Deriv withT (imp (box a) (box (conj a (box a))))
  | negPull (a b : Form) :
      Deriv withT (imp (conj (box a) (neg (box b))) (box (conj a (neg (box b)))))
  | k (g p q : Form) : Deriv withT (imp (box g) (box (conj g (boxK p q))))
  | t (g p : Form) : withT = true → Deriv withT (boxT g p)
  | mp {p q : Form} : Deriv withT (imp p q) → Deriv withT p → Deriv withT q
  | rm {p q : Form} : Deriv withT (imp p q) → Deriv withT (imp (box p) (box q))

theorem compose {m : Bool} {a b c : Form}
    (hab : Deriv m (imp a b)) (hbc : Deriv m (imp b c)) :
    Deriv m (imp a c) := by
  apply Deriv.mp (Deriv.mp ?_ hab) hbc
  apply Deriv.prop
  intro v w
  change (_ → _) → (_ → _) → _
  intro h₁ h₂ h
  exact h₂ (h₁ h)

/-- The exact omitted axiom scheme is derivable in the reduced calculus. -/
theorem boxT_redundant (g p : Form) : Deriv false (boxT g p) := by
  let d := conj g p
  let a := conj g (box g)
  let k := boxK g d
  let b := conj a k
  let h := conj g (imp (box p) p)
  have step1 : Deriv false (imp (box d) (box h)) := by
    apply Deriv.rm
    apply Deriv.prop
    intro v w
    change (eval v w g ∧ eval v w p) → (eval v w g ∧ (w p → eval v w p))
    exact fun hd => ⟨hd.1, fun _ => hd.2⟩
  have step2 : Deriv false (imp (box g) (box b)) :=
    compose (Deriv.four g) (Deriv.k a g d)
  have step3 : Deriv false (imp (conj (box b) (neg (box d)))
      (box (conj b (neg (box d))))) := Deriv.negPull b d
  have step4 : Deriv false (imp (box p) (box (imp g d))) := by
    apply Deriv.rm
    apply Deriv.prop
    intro v w
    change eval v w p → eval v w g → eval v w g ∧ eval v w p
    exact fun hp hg => ⟨hg, hp⟩
  have step5 : Deriv false (imp (conj b (neg (box d))) h) := by
    apply Deriv.mp ?_ step4
    apply Deriv.prop
    intro v w
    change (w p → w (imp g d)) →
      (((eval v w g ∧ w g) ∧ (w (imp g d) → w g → w d)) ∧ ¬ w d) →
      eval v w g ∧ (w p → eval v w p)
    intro hp hb
    refine ⟨hb.1.1.1, ?_⟩
    intro hbp
    exact False.elim (hb.2 (hb.1.2 (hp hbp) hb.1.1.2))
  have step6 : Deriv false (imp (box (conj b (neg (box d)))) (box h)) :=
    Deriv.rm step5
  have step7 : Deriv false (imp (conj (box g) (neg (box d))) (box h)) := by
    apply compose ?_ (compose step3 step6)
    apply Deriv.mp ?_ step2
    apply Deriv.prop
    intro v w
    change (w g → w b) → (w g ∧ ¬ w d) → (w b ∧ ¬ w d)
    exact fun ht hg => ⟨ht hg.1, hg.2⟩
  change Deriv false (imp (box g) (box h))
  apply Deriv.mp (Deriv.mp ?_ step1) step7
  apply Deriv.prop
  intro v w
  change (w d → w h) → (w g ∧ ¬ w d → w h) → w g → w h
  intro hd hnd hg
  by_cases hd' : w d
  · exact hd hd'
  · exact hnd ⟨hg, hd'⟩

/-- Every original theorem is a reduced-system theorem.
The proof transforms all uses of RM only on unconditional derivations. -/
theorem original_to_reduced {f : Form} (hf : Deriv true f) : Deriv false f := by
  induction hf with
  | prop f h => exact Deriv.prop f h
  | normal => exact Deriv.normal
  | consistent => exact Deriv.consistent
  | four a => exact Deriv.four a
  | negPull a b => exact Deriv.negPull a b
  | k g p q => exact Deriv.k g p q
  | t g p _ => exact boxT_redundant g p
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | rm _ ih => exact Deriv.rm ih

theorem reduced_to_original {f : Form} (hf : Deriv false f) : Deriv true f := by
  induction hf with
  | prop f h => exact Deriv.prop f h
  | normal => exact Deriv.normal
  | consistent => exact Deriv.consistent
  | four a => exact Deriv.four a
  | negPull a b => exact Deriv.negPull a b
  | k g p q => exact Deriv.k g p q
  | t _ _ h => cases h
  | mp _ _ ih₁ ih₂ => exact Deriv.mp ih₁ ih₂
  | rm _ ih => exact Deriv.rm ih

theorem same_theorems (f : Form) : Deriv true f ↔ Deriv false f :=
  ⟨original_to_reduced, reduced_to_original⟩

/-- Derivations from premises may use any unconditional theorem and MP.
RM is deliberately not applied to local premises. -/
inductive DerivFrom (m : Bool) (Γ : Form → Prop) : Form → Prop where
  | hyp {f : Form} : Γ f → DerivFrom m Γ f
  | thm {f : Form} : Deriv m f → DerivFrom m Γ f
  | mp {p q : Form} : DerivFrom m Γ (imp p q) → DerivFrom m Γ p → DerivFrom m Γ q

theorem same_consequences (Γ : Form → Prop) (f : Form) :
    DerivFrom true Γ f ↔ DerivFrom false Γ f := by
  constructor
  · intro h
    induction h with
    | hyp h => exact DerivFrom.hyp h
    | thm h => exact DerivFrom.thm (original_to_reduced h)
    | mp _ _ h₁ h₂ => exact DerivFrom.mp h₁ h₂
  · intro h
    induction h with
    | hyp h => exact DerivFrom.hyp h
    | thm h => exact DerivFrom.thm (reduced_to_original h)
    | mp _ _ h₁ h₂ => exact DerivFrom.mp h₁ h₂

#print axioms boxT_redundant
#print axioms same_theorems
#print axioms same_consequences

end C3Basis
