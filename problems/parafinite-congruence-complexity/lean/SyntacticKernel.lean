/-
Formalization of §1 ("The syntactic-kernel test") of
`problems/parafinite-congruence-complexity/paper/ParafiniteCongruenceComplexity.md`
in Infinilux/xiaoti-kuangzuo.

Scope: only §1.  For an arbitrary algebra `B` (operations indexed by `Op`,
`arity f` finite arity, interpretation `interp`) and an equivalence relation
`E` on `B`, the relation
  `R_E u v ↔ ∀ p, E (eval p u) (eval p v)`
(`p` ranging over unary polynomials: terms in one variable with constants
from `B`) is the largest congruence contained in `E`.  Consequently a
congruence `ρ` on `A` is parafinite (i.e. `ρ = R_E` for some equivalence
relation `E` with finitely many classes) iff the quotient algebra `A/ρ`
admits a finite coloring `c` such that any two distinct elements `u ≠ v`
are separated by some unary polynomial: `c (p u) ≠ c (p v)`.

The Borel-complexity results (§§2–5) are in PcDefs/PcUpper/PcExample/
PcComplete/PcMain.lean in the same directory: good-for-k characterization,
Σ⁰₃ upper bound, the one-operation example attaining it, Σ⁰₃-completeness
and non-Σ⁰₂.  Together this is the whole paper.
-/
import Mathlib.Data.Quot
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Set

namespace ParafiniteCongruence

/-- Unary polynomials of an algebra: terms in one variable `var`, with
constants from the carrier `B`, built from operations `Op` of finite arity. -/
inductive Term (B Op : Type*) (arity : Op → Nat) where
  | var : Term B Op arity
  | const : B → Term B Op arity
  | app (f : Op) (args : Fin (arity f) → Term B Op arity) : Term B Op arity

namespace Term

variable {B Op : Type*} {arity : Op → Nat}

/-- Evaluate a unary polynomial at a point of the algebra. -/
def eval (interp : ∀ f, (Fin (arity f) → B) → B) : Term B Op arity → B → B
  | .var, u => u
  | .const b, _ => b
  | .app f args, u => interp f (fun i => eval interp (args i) u)

/-- Substitute a term for the variable. -/
def subst : Term B Op arity → Term B Op arity → Term B Op arity
  | .var, t => t
  | .const b, _ => .const b
  | .app f args, t => .app f (fun i => subst (args i) t)

theorem eval_subst (interp : ∀ f, (Fin (arity f) → B) → B)
    (p t : Term B Op arity) (u : B) :
    eval interp (subst p t) u = eval interp p (eval interp t u) := by
  induction p with
  | var => rfl
  | const b => rfl
  | app f args ih =>
    simp only [subst, eval]
    congr 1
    funext i
    exact ih i

/-- Push constants along a map of carriers. -/
def mapConst {C : Type*} (g : B → C) : Term B Op arity → Term C Op arity
  | .var => .var
  | .const b => .const (g b)
  | .app f args => .app f (fun i => mapConst g (args i))

end Term

variable {B Op : Type*} {arity : Op → Nat}
variable (interp : ∀ f, (Fin (arity f) → B) → B)

/-- Compatibility of a relation with all basic operations. -/
def Compatible (R : B → B → Prop) : Prop :=
  ∀ (f : Op) (u v : Fin (arity f) → B), (∀ i, R (u i) (v i)) →
    R (interp f u) (interp f v)

/-- A congruence: an equivalence relation compatible with the operations. -/
def IsCongruence (R : B → B → Prop) : Prop :=
  Equivalence R ∧ Compatible interp R

/-- The syntactic kernel of `E`: `u` and `v` agree under `E` after every
unary polynomial. -/
def kernel (E : B → B → Prop) (u v : B) : Prop :=
  ∀ p : Term B Op arity, E (p.eval interp u) (p.eval interp v)

/-- A congruence is preserved by every unary polynomial. -/
theorem IsCongruence.eval_rel {ρ : B → B → Prop} (hρ : IsCongruence interp ρ)
    {u v : B} (h : ρ u v) (p : Term B Op arity) :
    ρ (p.eval interp u) (p.eval interp v) := by
  induction p with
  | var => exact h
  | const b => exact hρ.1.refl b
  | app f args ih => exact hρ.2 f _ _ ih

/-- The kernel is contained in `E` (identity polynomial). -/
theorem kernel_le {E : B → B → Prop} {u v : B} (h : kernel interp E u v) :
    E u v :=
  h .var

/-- The kernel of an equivalence relation is an equivalence relation. -/
theorem equivalence_kernel {E : B → B → Prop} (hE : Equivalence E) :
    Equivalence (kernel interp E) := by
  refine ⟨fun u p => hE.refl _, fun h p => hE.symm (h p),
    fun h₁ h₂ p => hE.trans (h₁ p) (h₂ p)⟩

/-- Compatibility of the kernel: replace the arguments of an operation one
at a time; each single replacement is a unary polynomial in the replaced
argument, with the other arguments held as parameters. -/
theorem compatible_kernel {E : B → B → Prop} (hE : Equivalence E) :
    Compatible interp (kernel interp E) := by
  intro f u v h p
  -- Intermediate tuples: first `k` arguments already replaced by `v`'s.
  set w : Nat → Fin (arity f) → B :=
    fun k i => if i.val < k then v i else u i with hw
  have hw0 : w 0 = u := by
    funext i; simp [hw]
  have hwn : w (arity f) = v := by
    funext i; simp [hw, i.isLt]
  -- One replacement step.
  have step : ∀ k (hk : k < arity f),
      E (p.eval interp (interp f (w k))) (p.eval interp (interp f (w (k + 1)))) := by
    intro k hk
    set j : Fin (arity f) := ⟨k, hk⟩ with hj
    -- The unary polynomial `z ↦ p (f (w k with j-th argument z))`.
    set q : Term B Op arity :=
      p.subst (.app f (fun i => if i = j then .var else .const (w k i))) with hq
    have hqeval : ∀ z : B,
        q.eval interp z = p.eval interp (interp f (Function.update (w k) j z)) := by
      intro z
      rw [hq, Term.eval_subst]
      congr 1
      simp only [Term.eval]
      congr 1
      funext i
      by_cases hi : i = j
      · subst hi; rw [if_pos rfl, Function.update_self]; rfl
      · rw [if_neg hi, Function.update_of_ne hi]; rfl
    have h1 : Function.update (w k) j (u j) = w k := by
      have : w k j = u j := by simp [hw, hj]
      rw [← this, Function.update_eq_self]
    have h2 : Function.update (w k) j (v j) = w (k + 1) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [hw, hj]
      · have hival : i.val ≠ k := fun h => hi (Fin.ext h)
        simp only [Function.update_of_ne hi, hw]
        by_cases hlt : i.val < k
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    have := h j q
    rwa [hqeval, hqeval, h1, h2] at this
  -- Chain the steps.
  have chain : ∀ k, k ≤ arity f →
      E (p.eval interp (interp f (w 0))) (p.eval interp (interp f (w k))) := by
    intro k
    induction k with
    | zero => intro _; exact hE.refl _
    | succ k ih =>
      intro hk
      exact hE.trans (ih (by omega)) (step k (by omega))
  have := chain (arity f) (Nat.le_refl _)
  rwa [hw0, hwn] at this

/-- Main statement of §1, first part: `R_E` is the largest congruence
contained in `E`. -/
theorem kernel_is_largest_congruence {E : B → B → Prop} (hE : Equivalence E) :
    IsCongruence interp (kernel interp E) ∧
    (∀ u v, kernel interp E u v → E u v) ∧
    ∀ ρ : B → B → Prop, IsCongruence interp ρ →
      (∀ u v, ρ u v → E u v) → ∀ u v, ρ u v → kernel interp E u v := by
  refine ⟨⟨equivalence_kernel interp hE, compatible_kernel interp hE⟩,
    fun _ _ h => kernel_le interp h, ?_⟩
  intro ρ hρ hρE u v huv p
  exact hρE _ _ (hρ.eval_rel interp huv p)

/-- A congruence is parafinite if it is the syntactic kernel of an
equivalence relation with finitely many classes (witnessed by a coloring
with `k > 0` colors). -/
def Parafinite (ρ : B → B → Prop) : Prop :=
  ∃ (E : B → B → Prop) (k : Nat), 0 < k ∧ Equivalence E ∧
    (∃ c : B → Fin k, ∀ u v, E u v ↔ c u = c v) ∧
    ∀ u v, ρ u v ↔ kernel interp E u v

section Quotient

variable {A : Type*} (interpA : ∀ f, (Fin (arity f) → A) → A)
variable {ρ : A → A → Prop} (hρ : IsCongruence interpA ρ)

/-- The quotient algebra `A/ρ`: operations computed on chosen
representatives (well-defined up to `ρ` by compatibility). -/
noncomputable def quotientInterp :
    ∀ f, (Fin (arity f) → Quotient ⟨ρ, hρ.1⟩) → Quotient ⟨ρ, hρ.1⟩ :=
  fun f x => Quotient.mk _ (interpA f (fun i => Quotient.out (x i)))

/-- The quotient map intertwines the operations. -/
theorem quotient_mk_interp (f : Op) (u : Fin (arity f) → A) :
    Quotient.mk ⟨ρ, hρ.1⟩ (interpA f u) =
      quotientInterp interpA hρ f (fun i => Quotient.mk ⟨ρ, hρ.1⟩ (u i)) := by
  apply Quotient.sound
  apply hρ.2
  intro i
  exact Quotient.exact (s := ⟨ρ, hρ.1⟩) (by rw [Quotient.out_eq])

/-- The quotient map intertwines unary polynomials: a polynomial of `A`
pushes forward to a polynomial of `A/ρ`. -/
theorem quotient_mk_eval (p : Term A Op arity) (a : A) :
    Quotient.mk ⟨ρ, hρ.1⟩ (p.eval interpA a) =
      (p.mapConst (Quotient.mk ⟨ρ, hρ.1⟩)).eval (quotientInterp interpA hρ)
        (Quotient.mk ⟨ρ, hρ.1⟩ a) := by
  induction p with
  | var => rfl
  | const b => rfl
  | app f args ih =>
    simp only [Term.mapConst, Term.eval]
    rw [quotient_mk_interp interpA hρ]
    congr 1
    funext i
    exact ih i

/-- Every unary polynomial of the quotient lifts to one of `A` (choose
representatives of its constants). -/
theorem exists_lift_eval (p : Term (Quotient ⟨ρ, hρ.1⟩) Op arity) :
    ∃ q : Term A Op arity, ∀ a : A,
      Quotient.mk ⟨ρ, hρ.1⟩ (q.eval interpA a) =
        p.eval (quotientInterp interpA hρ) (Quotient.mk ⟨ρ, hρ.1⟩ a) := by
  induction p with
  | var => exact ⟨.var, fun _ => rfl⟩
  | const b =>
    refine ⟨.const (Quotient.out b), fun _ => ?_⟩
    simp only [Term.eval]
    exact Quotient.out_eq b
  | app f args ih =>
    choose q hq using ih
    refine ⟨.app f q, fun a => ?_⟩
    simp only [Term.eval]
    rw [quotient_mk_interp interpA hρ]
    congr 1
    funext i
    exact hq i a

/-- Main statement of §1, second part: a congruence `ρ` is parafinite iff
the quotient algebra admits a finite coloring separating any two distinct
elements by some unary polynomial (equation (1) of the paper). -/
theorem parafinite_iff_exists_coloring :
    Parafinite interpA ρ ↔
    ∃ (k : Nat), 0 < k ∧ ∃ c : Quotient ⟨ρ, hρ.1⟩ → Fin k,
      ∀ u v : Quotient ⟨ρ, hρ.1⟩, u ≠ v →
        ∃ p : Term (Quotient ⟨ρ, hρ.1⟩) Op arity,
          c (p.eval (quotientInterp interpA hρ) u) ≠
            c (p.eval (quotientInterp interpA hρ) v) := by
  constructor
  · rintro ⟨E, k, hk, hE, ⟨cA, hcA⟩, hρE⟩
    -- `ρ ⊆ E`, so the coloring descends to the quotient.
    have hρle : ∀ u v, ρ u v → E u v := by
      intro u v huv
      exact kernel_le interpA ((hρE u v).mp huv)
    refine ⟨k, hk, Quotient.lift cA (fun u v huv => (hcA u v).mp (hρle u v huv)), ?_⟩
    intro u v huv
    obtain ⟨a, rfl⟩ := Quotient.exists_rep u
    obtain ⟨b, rfl⟩ := Quotient.exists_rep v
    have hρab : ¬ ρ a b := fun h => huv (Quotient.sound h)
    have hker : ¬ kernel interpA E a b := fun h => hρab ((hρE a b).mpr h)
    simp only [kernel, not_forall] at hker
    obtain ⟨p, hp⟩ := hker
    refine ⟨p.mapConst (Quotient.mk ⟨ρ, hρ.1⟩), ?_⟩
    rw [← quotient_mk_eval interpA hρ p a, ← quotient_mk_eval interpA hρ p b]
    exact fun h => hp ((hcA _ _).mpr h)
  · rintro ⟨k, hk, c, hc⟩
    -- Pull the coloring back to `A`; its kernel relation has `k` classes.
    refine ⟨fun u v => c (Quotient.mk ⟨ρ, hρ.1⟩ u) = c (Quotient.mk ⟨ρ, hρ.1⟩ v),
      k, hk, ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩,
      ⟨fun u => c (Quotient.mk ⟨ρ, hρ.1⟩ u), fun _ _ => Iff.rfl⟩, ?_⟩
    intro a b
    constructor
    · intro hab p
      have : Quotient.mk ⟨ρ, hρ.1⟩ (p.eval interpA a) =
          Quotient.mk ⟨ρ, hρ.1⟩ (p.eval interpA b) :=
        Quotient.sound (hρ.eval_rel interpA hab p)
      rw [this]
    · intro hker
      by_contra hab
      have hne : Quotient.mk ⟨ρ, hρ.1⟩ a ≠ Quotient.mk ⟨ρ, hρ.1⟩ b :=
        fun h => hab (Quotient.exact h)
      obtain ⟨p, hp⟩ := hc _ _ hne
      obtain ⟨q, hq⟩ := exists_lift_eval interpA hρ p
      have hqq : c (Quotient.mk ⟨ρ, hρ.1⟩ (q.eval interpA a)) =
          c (Quotient.mk ⟨ρ, hρ.1⟩ (q.eval interpA b)) := hker q
      rw [hq a, hq b] at hqq
      exact hp hqq

end Quotient

end ParafiniteCongruence
