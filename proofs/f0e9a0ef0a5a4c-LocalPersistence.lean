import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

/-!
Sato, Intuitionistic and Constructive Modal Logics for Classical Modal
Logicians, arXiv:2608.29708v2, Problem 3.10 (extrinsic local persistence).

Four worlds: a is isolated and b < c < d. The R-neighbors of a and b
are c; the R-neighbor of c is b; the R-neighbors of d are a,c,d.
Every atom is true at a,d. We give a finite countermodel satisfying
persistence of *all* box-only and diamond-only formulas, by structural
induction through two finite closed truth-set families.
-/
namespace SatoLocalPersistence

abbrev World := Fin 4
abbrev Val := World → Bool

def leWorld (x y : World) : Bool := decide (x = y ∨ (0 < x.val ∧ x.val ≤ y.val))

def rel (x y : World) : Bool :=
  if x = 0 ∨ x = 1 then decide (y = 2)
  else if x = 2 then decide (y = 1)
  else decide (y = 0 ∨ y = 2 ∨ y = 3)

def mask (n : Nat) : Val := fun w => n.testBit w.val

def botVal : Val := fun _ => false
def andVal (a b : Val) : Val := fun w => a w && b w
def orVal (a b : Val) : Val := fun w => a w || b w

/-- Intuitionistic implication, including the current world. -/
def impVal (a b : Val) : Val := fun w =>
  decide (∀ v : World, leWorld w v = true → a v = true → b v = true)

/-- Extrinsic modal clauses, with no extra order quantifier. -/
def boxVal (a : Val) : Val := fun w =>
  decide (∀ v : World, rel w v = true → a v = true)

def diamondVal (a : Val) : Val := fun w =>
  decide (∃ v : World, rel w v = true ∧ a v = true)

def Persistent (a : Val) : Prop :=
  ∀ w v : World, leWorld w v = true → a w = true → a v = true

inductive Form where
  | atom : Nat → Form
  | bot : Form
  | conj : Form → Form → Form
  | disj : Form → Form → Form
  | impl : Form → Form → Form
  | box : Form → Form
  | diamond : Form → Form

def eval : Form → Val
  | .atom _ => mask 9
  | .bot => botVal
  | .conj p q => andVal (eval p) (eval q)
  | .disj p q => orVal (eval p) (eval q)
  | .impl p q => impVal (eval p) (eval q)
  | .box p => boxVal (eval p)
  | .diamond p => diamondVal (eval p)

def BoxOnly : Form → Prop
  | .atom _ | .bot => True
  | .conj p q | .disj p q | .impl p q => BoxOnly p ∧ BoxOnly q
  | .box p => BoxOnly p
  | .diamond _ => False

def DiamondOnly : Form → Prop
  | .atom _ | .bot => True
  | .conj p q | .disj p q | .impl p q => DiamondOnly p ∧ DiamondOnly q
  | .box _ => False
  | .diamond p => DiamondOnly p

/-- The paper proof's two finite Heyting subalgebras of upward truth sets. -/
def boxVals : List Val := [mask 0, mask 15, mask 9]
def diamondVals : List Val := [mask 0, mask 1, mask 8, mask 9, mask 14, mask 15]

/-- Exact finite truth-table checks by kernel reduction, not a bounded
enumeration of formulas. Structural induction below handles every formula. -/
theorem box_conj_closed : ∀ p ∈ boxVals, ∀ q ∈ boxVals, andVal p q ∈ boxVals := by
  decide

theorem box_disj_closed : ∀ p ∈ boxVals, ∀ q ∈ boxVals, orVal p q ∈ boxVals := by
  decide

theorem box_impl_closed : ∀ p ∈ boxVals, ∀ q ∈ boxVals, impVal p q ∈ boxVals := by
  decide

theorem box_box_closed : ∀ p ∈ boxVals, boxVal p ∈ boxVals := by
  decide

theorem box_vals_persistent : ∀ p ∈ boxVals, Persistent p := by
  unfold Persistent
  decide

theorem dia_conj_closed : ∀ p ∈ diamondVals, ∀ q ∈ diamondVals,
    andVal p q ∈ diamondVals := by decide

theorem dia_disj_closed : ∀ p ∈ diamondVals, ∀ q ∈ diamondVals,
    orVal p q ∈ diamondVals := by decide

theorem dia_impl_closed : ∀ p ∈ diamondVals, ∀ q ∈ diamondVals,
    impVal p q ∈ diamondVals := by decide

theorem dia_dia_closed : ∀ p ∈ diamondVals, diamondVal p ∈ diamondVals := by decide

theorem dia_vals_persistent : ∀ p ∈ diamondVals, Persistent p := by
  unfold Persistent
  decide

theorem box_only_closed (f : Form) (hf : BoxOnly f) : eval f ∈ boxVals := by
  induction f with
  | atom _ => change mask 9 ∈ boxVals; decide
  | bot => decide
  | conj p q ihp ihq =>
    exact box_conj_closed _ (ihp hf.1) _ (ihq hf.2)
  | disj p q ihp ihq =>
    exact box_disj_closed _ (ihp hf.1) _ (ihq hf.2)
  | impl p q ihp ihq =>
    exact box_impl_closed _ (ihp hf.1) _ (ihq hf.2)
  | box p ih => exact box_box_closed _ (ih hf)
  | diamond _ _ => exact False.elim hf

theorem diamond_only_closed (f : Form) (hf : DiamondOnly f) : eval f ∈ diamondVals := by
  induction f with
  | atom _ => change mask 9 ∈ diamondVals; decide
  | bot => decide
  | conj p q ihp ihq =>
    exact dia_conj_closed _ (ihp hf.1) _ (ihq hf.2)
  | disj p q ihp ihq =>
    exact dia_disj_closed _ (ihp hf.1) _ (ihq hf.2)
  | impl p q ihp ihq =>
    exact dia_impl_closed _ (ihp hf.1) _ (ihq hf.2)
  | box _ _ => exact False.elim hf
  | diamond p ih => exact dia_dia_closed _ (ih hf)

def mixed : Form := .box (.impl (.atom 0) (.diamond (.atom 0)))

/-- The local persistence implication of Problem 3.10 is false. -/
theorem problem_3_10_countermodel :
    (∀ w, leWorld w w = true) ∧
    (∀ w v u, leWorld w v = true → leWorld v u = true → leWorld w u = true) ∧
    (∀ f, BoxOnly f → Persistent (eval f)) ∧
    (∀ f, DiamondOnly f → Persistent (eval f)) ∧
    ¬ Persistent (eval mixed) := by
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro f hf
    exact box_vals_persistent _ (box_only_closed f hf)
  · intro f hf
    exact dia_vals_persistent _ (diamond_only_closed f hf)
  · intro h
    have hbad := h 1 3 (by decide) (by decide)
    have hn : eval mixed 3 = false := by decide
    rw [hn] at hbad
    contradiction

#print axioms problem_3_10_countermodel
end SatoLocalPersistence
