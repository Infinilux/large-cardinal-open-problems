import Mathlib.Tactic

/-!
# Finite atomic tests determine a one-variable sentence

Formalization of §1 of
`problems/one-variable-commutativity/paper/NoLeastCoJacobsonSentence.md`
in Infinilux/xiaoti-kuangzuo.

Every term in the ring language involving at most one variable `x`
evaluates as an integer polynomial in `x`, also in a noncommutative
associative unital ring.  Hence each atomic formula of a fixed
one-variable sentence `φ` is a polynomial equality `p_j(x) = 0` for
one of a finite list `p_j ∈ ℤ[X]`.  For a nonempty ring `S`, the
realized types for this list are the tuples `(1_{p_j(s)=0})_j` with
`s ∈ S`.  If two rings realize exactly the same types for the list,
they agree on `φ`: structural induction shows evaluations at elements
with identical test tuples agree, since quantification over `x`
replaces the previous assignment to the sole variable and a witness
in either ring can be matched by an element of the same type in the
other.

Here a one-variable formula is an inductive type whose atoms are
indexed by `Fin n` (the `j`-th atom is the test `p_j(x) = 0` for a
fixed list `p : Fin n → ℤ[X]`), with Boolean connectives and the two
quantifiers binding the sole variable.  Truth of a formula in a ring
is taken to mean truth under every assignment; for a genuine sentence
(no free occurrence of `x`) this is the same as truth under any
assignment.  The preliminary reduction of terms to integer polynomials
is formalized as well (`Term.eval_eq_aeval` and
`Term.eq_iff_sub_aeval_eq_zero`).

The finite commutative ring / matrix ring construction of §2, the
order sentences of §3, and the conclusion of §4 (no least element of
`B`) are not formalized here.

No `sorry`, no custom axioms.
-/

namespace OneVariableCommutativity

open Polynomial

/-! ## Terms in one variable are integer polynomials -/

/-- Terms in the ring language involving at most the single variable `x`. -/
inductive Term
  | var : Term
  | zero : Term
  | one : Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | neg : Term → Term
deriving DecidableEq

namespace Term

/-- Evaluation of a one-variable term in a (possibly noncommutative)
unital ring at the element assigned to `x`. -/
def eval {S : Type*} [Ring S] (s : S) : Term → S
  | .var => s
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval s + t₂.eval s
  | .mul t₁ t₂ => t₁.eval s * t₂.eval s
  | .neg t => -t.eval s

/-- The integer polynomial associated to a one-variable term. -/
noncomputable def poly : Term → ℤ[X]
  | .var => X
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.poly + t₂.poly
  | .mul t₁ t₂ => t₁.poly * t₂.poly
  | .neg t => -t.poly

/-- A one-variable term evaluates as its integer polynomial: powers of
one element commute with each other and integer multiples of `1` are
central, so no noncommutativity issue arises. -/
theorem eval_eq_aeval {S : Type*} [Ring S] (s : S) (t : Term) :
    t.eval s = aeval s t.poly := by
  induction t with
  | var => simp [eval, poly]
  | zero => simp [eval, poly]
  | one => simp [eval, poly]
  | add t₁ t₂ ih₁ ih₂ => simp [eval, poly, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [eval, poly, ih₁, ih₂]
  | neg t ih => simp [eval, poly, ih]

/-- An atomic formula `t₁ = t₂` is a single polynomial equation
`p(x) = 0` with `p = t₁.poly - t₂.poly ∈ ℤ[X]`. -/
theorem eq_iff_sub_aeval_eq_zero {S : Type*} [Ring S] (s : S) (t₁ t₂ : Term) :
    t₁.eval s = t₂.eval s ↔ aeval s (t₁.poly - t₂.poly) = 0 := by
  rw [eval_eq_aeval, eval_eq_aeval, map_sub, sub_eq_zero]

end Term

/-! ## One-variable formulas and realized types -/

/-- One-variable formulas whose atomic tests are indexed by `Fin n`:
the `j`-th atom stands for the polynomial equation `p_j(x) = 0` for a
fixed finite list `p` of integer polynomials.  The quantifiers bind
the sole variable `x`. -/
inductive Formula (n : ℕ)
  | atom : Fin n → Formula n
  | falsum : Formula n
  | not : Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n
  | imp : Formula n → Formula n → Formula n
  | ex : Formula n → Formula n
  | all : Formula n → Formula n

namespace Formula

variable {n : ℕ} {S T : Type*} [Ring S] [Ring T]

/-- Evaluation of a one-variable formula in a ring `S`, relative to the
finite test list `p : Fin n → ℤ[X]` and the element `s` assigned to
the sole variable.  Quantification replaces the assignment. -/
def eval (p : Fin n → ℤ[X]) (s : S) : Formula n → Prop
  | .atom j => aeval s (p j) = 0
  | .falsum => False
  | .not φ => ¬ φ.eval p s
  | .and φ ψ => φ.eval p s ∧ ψ.eval p s
  | .or φ ψ => φ.eval p s ∨ ψ.eval p s
  | .imp φ ψ => φ.eval p s → ψ.eval p s
  | .ex φ => ∃ s' : S, φ.eval p s'
  | .all φ => ∀ s' : S, φ.eval p s'

/-- The type of an element `s` for the test list `p`: the tuple of
truth values of the tests `p_j(s) = 0`. -/
noncomputable def typeOf (p : Fin n → ℤ[X]) (s : S) : Fin n → Bool :=
  fun j => @ite Bool (aeval s (p j) = 0) (Classical.propDecidable _) true false

/-- The set of types realized in `S` for the test list `p`. -/
noncomputable def realizedTypes (p : Fin n → ℤ[X]) (S : Type*) [Ring S] :
    Set (Fin n → Bool) :=
  Set.range (typeOf p : S → Fin n → Bool)

/-- Truth of a formula in a ring: truth under every assignment to the
sole variable.  For a sentence this agrees with truth under any
assignment. -/
def Holds (p : Fin n → ℤ[X]) (S : Type*) [Ring S] (φ : Formula n) : Prop :=
  ∀ s : S, φ.eval p s

/-- Atomic agreement: elements with the same type pass the same tests. -/
theorem atom_eval_iff_of_typeOf_eq {p : Fin n → ℤ[X]} {s : S} {t : T}
    (h : typeOf p s = typeOf p t) (j : Fin n) :
    aeval s (p j) = 0 ↔ aeval t (p j) = 0 := by
  by_cases hs : aeval s (p j) = 0 <;> by_cases ht : aeval t (p j) = 0
  · simp [hs, ht]
  · exfalso
    have hj := congrFun h j
    simp [typeOf, hs, ht] at hj
  · exfalso
    have hj := congrFun h j
    simp [typeOf, hs, ht] at hj
  · simp [hs, ht]

/-- The structural induction of §1: if two (nonempty) rings realize
exactly the same types for the test list `p`, then evaluations of any
one-variable formula at elements with identical test tuples agree.
In a quantifier step, a witness in either ring is matched by an
element with the same tuple in the other ring. -/
theorem eval_iff_of_typeOf_eq [Nonempty S] [Nonempty T]
    {p : Fin n → ℤ[X]}
    (hreal : realizedTypes p S = realizedTypes p T)
    (φ : Formula n) {s : S} {t : T} (h : typeOf p s = typeOf p t) :
    φ.eval p s ↔ φ.eval p t := by
  induction φ generalizing s t with
  | atom j => exact atom_eval_iff_of_typeOf_eq h j
  | falsum => exact Iff.rfl
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ h) (ihψ h)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ h) (ihψ h)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ h) (ihψ h)
  | ex φ ih =>
      constructor
      · rintro ⟨s', hs'⟩
        -- Match the witness `s'` by an element of `T` with the same type.
        have hmem : typeOf p s' ∈ realizedTypes p T := by
          rw [← hreal]
          exact ⟨s', rfl⟩
        obtain ⟨t', ht'⟩ := hmem
        exact ⟨t', (ih ht'.symm).mp hs'⟩
      · rintro ⟨t', ht'⟩
        have hmem : typeOf p t' ∈ realizedTypes p S := by
          rw [hreal]
          exact ⟨t', rfl⟩
        obtain ⟨s', hs'⟩ := hmem
        exact ⟨s', (ih hs').mpr ht'⟩
  | all φ ih =>
      constructor
      · intro hS t'
        have hmem : typeOf p t' ∈ realizedTypes p S := by
          rw [hreal]
          exact ⟨t', rfl⟩
        obtain ⟨s', hs'⟩ := hmem
        exact (ih hs').mp (hS s')
      · intro hT s'
        have hmem : typeOf p s' ∈ realizedTypes p T := by
          rw [← hreal]
          exact ⟨s', rfl⟩
        obtain ⟨t', ht'⟩ := hmem
        exact (ih ht'.symm).mpr (hT t')

/-- Main theorem of §1: two nonempty rings realizing exactly the same
types for the finite test list `p` agree on every one-variable
formula, in particular on the sentence `φ` whose atomic formulas the
list `p` enumerates. -/
theorem holds_iff_of_realizedTypes_eq [Nonempty S] [Nonempty T]
    {p : Fin n → ℤ[X]}
    (hreal : realizedTypes p S = realizedTypes p T) (φ : Formula n) :
    Holds p S φ ↔ Holds p T φ := by
  constructor
  · intro hS t
    have hmem : typeOf p t ∈ realizedTypes p S := by
      rw [hreal]
      exact ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := hmem
    exact (eval_iff_of_typeOf_eq hreal φ hs).mp (hS s)
  · intro hT s
    have hmem : typeOf p s ∈ realizedTypes p T := by
      rw [← hreal]
      exact ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := hmem
    exact (eval_iff_of_typeOf_eq hreal φ ht.symm).mpr (hT t)

/-- A formula is a sentence if `x` has no free occurrence: every atom
occurs under a quantifier binding the sole variable. -/
def IsSentence : Formula n → Prop
  | .atom _ => False
  | .falsum => True
  | .not φ => φ.IsSentence
  | .and φ ψ => φ.IsSentence ∧ ψ.IsSentence
  | .or φ ψ => φ.IsSentence ∧ ψ.IsSentence
  | .imp φ ψ => φ.IsSentence ∧ ψ.IsSentence
  | .ex _ => True
  | .all _ => True

/-- A sentence's truth does not depend on the assigned element. -/
theorem eval_iff_eval_of_isSentence {p : Fin n → ℤ[X]} {φ : Formula n}
    (hφ : φ.IsSentence) (s t : S) :
    φ.eval p s ↔ φ.eval p t := by
  induction φ with
  | atom j => exact absurd hφ (by simp [IsSentence])
  | falsum => exact Iff.rfl
  | not φ ih => exact not_congr (ih hφ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hφ.1) (ihψ hφ.2)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ hφ.1) (ihψ hφ.2)
  | imp φ ψ ihφ ihψ => exact imp_congr (ihφ hφ.1) (ihψ hφ.2)
  | ex φ _ => exact Iff.rfl
  | all φ _ => exact Iff.rfl

/-- For a sentence, `Holds` is truth at any single assignment. -/
theorem holds_iff_eval_of_isSentence [Nonempty S] {p : Fin n → ℤ[X]}
    {φ : Formula n} (hφ : φ.IsSentence) (s : S) :
    Holds p S φ ↔ φ.eval p s :=
  ⟨fun h => h s, fun h t => (eval_iff_eval_of_isSentence hφ s t).mp h⟩

/-- §1 as stated in the paper: two nonempty rings with the same
realized types for the test list of a one-variable sentence `φ` agree
on `φ`, evaluated at arbitrary elements of each. -/
theorem sentence_eval_iff_of_realizedTypes_eq [Nonempty S] [Nonempty T]
    {p : Fin n → ℤ[X]}
    (hreal : realizedTypes p S = realizedTypes p T)
    {φ : Formula n} (hφ : φ.IsSentence) (s : S) (t : T) :
    φ.eval p s ↔ φ.eval p t := by
  rw [← holds_iff_eval_of_isSentence hφ s,
    ← holds_iff_eval_of_isSentence hφ t]
  exact holds_iff_of_realizedTypes_eq hreal φ

end Formula

end OneVariableCommutativity
