import KYFinalRankSemantics
import InternalLos

/-! Exact compilation of Mathlib's pure membership bounded formulas into
the InternalLos de Bruijn language. The binder conventions differ:
Mathlib appends a bound value, while InternalLos prepends it. -/

namespace KYFinalRank.MembershipLanguage

open FirstOrder
open scoped FirstOrder Classical
open KaragilaYuan

universe u w
variable {α : Type w}

private def termVar : memLanguage.Term α → α
  | .var i => i
  | .func f _ => Empty.elim f

private theorem term_realize_var {X : Set ZFSet.{u}} (t : memLanguage.Term α) (ρ : α → X) :
    t.realize ρ = ρ (termVar t) := by
  cases t with
  | var i => rfl
  | func f ts => exact Empty.elim f

abbrev Slots (α : Type w) (n m : ℕ) := α ⊕ Fin n → Fin m

/-- Preserve old slots under successor, and put the newly appended
Mathlib bound variable in the new first InternalLos slot. -/
def nextSlots {n m : ℕ} (c : Slots α n m) : Slots α (n+1) (m+1) :=
  Sum.elim (fun a ↦ (c (Sum.inl a)).succ)
    (Fin.lastCases 0 (fun i ↦ (c (Sum.inr i)).succ))

private theorem nextSlots_compatible {A : Type*} {n m : ℕ} (c : Slots α n m)
    (v : α → A) (xs : Fin n → A) (env : Fin m → A)
    (h : ∀ i, env (c i) = Sum.elim v xs i) (a : A) :
    ∀ i, InternalLos.extend a env (nextSlots c i) = Sum.elim v (Fin.snoc xs a) i := by
  rintro (x | i)
  · exact h (Sum.inl x)
  · refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change InternalLos.extend a env (Fin.lastCases 0 _ (Fin.last n)) = (@Fin.snoc n (fun _ ↦ A) xs a) (Fin.last n)
      rw [Fin.lastCases_last, Fin.snoc_last]
      rfl
    · change InternalLos.extend a env (Fin.lastCases 0 _ j.castSucc) = (@Fin.snoc n (fun _ ↦ A) xs a) j.castSucc
      rw [Fin.lastCases_castSucc, Fin.snoc_castSucc]
      exact h (Sum.inr j)

private theorem relArity {n : ℕ} (r : memLanguage.Relations n) : n = 2 := r.down

/-- Compile a bounded formula with a given placement of its free/bound
variables. Falsum is existential self-inequality, also false on empty domains. -/
def translateBounded : ∀ {n m : ℕ}, memLanguage.BoundedFormula α n → Slots α n m →
    InternalLos.Formula m
  | _, _, .falsum, _ => .ex (.not (.eq 0 0))
  | _, _, .equal t s, c => .eq (c (termVar t)) (c (termVar s))
  | _, _, .rel R ts, c =>
    .mem (c (termVar (ts (Fin.cast (relArity R).symm (0 : Fin 2)))))
      (c (termVar (ts (Fin.cast (relArity R).symm (1 : Fin 2)))))
  | _, _, .imp φ ψ, c => .not (.and (translateBounded φ c) (.not (translateBounded ψ c)))
  | _, _, .all φ, c => .not (.ex (.not (translateBounded φ (nextSlots c))))

/-- Correctness for the actual Mathlib membership structures on arbitrary
sets of ZF sets; no transitivity, closure, or extra relation is required. -/
theorem realize_translateBounded {X : Set ZFSet.{u}} {n m : ℕ}
    (φ : memLanguage.BoundedFormula α n) (c : Slots α n m)
    (v : α → X) (xs : Fin n → X) (env : Fin m → X)
    (h : ∀ i, env (c i) = Sum.elim v xs i) :
    InternalLos.realize PartMem (translateBounded φ c) env ↔ φ.Realize v xs := by
  induction φ generalizing m with
  | falsum =>
    simp [translateBounded, InternalLos.realize, Language.BoundedFormula.Realize]
  | equal t s =>
    simp only [translateBounded, InternalLos.realize, Language.BoundedFormula.Realize,
      term_realize_var, h]
  | @rel n l R ts =>
    have hR := relArity R
    subst l
    have hEq : R = memRel := by cases R; rfl
    subst R
    change PartMem (env (c (termVar (ts 0)))) (env (c (termVar (ts 1)))) ↔
      PartMem ((ts 0).realize (Sum.elim v xs)) ((ts 1).realize (Sum.elim v xs))
    simp only [term_realize_var, h]
  | imp φ ψ ihφ ihψ =>
    simp only [translateBounded, InternalLos.realize, Language.BoundedFormula.Realize]
    rw [ihφ c xs env h, ihψ c xs env h]
    constructor
    · intro h hφ
      by_contra hψ
      exact h ⟨hφ, hψ⟩
    · intro h hc
      exact hc.2 (h hc.1)
  | all φ ih =>
    simp only [translateBounded, InternalLos.realize, Language.BoundedFormula.Realize]
    push Not
    exact forall_congr' fun a ↦ ih (nextSlots c) (Fin.snoc xs a) (InternalLos.extend a env)
      (nextSlots_compatible c v xs env h a)

/-- An arbitrary Mathlib bounded formula uses only finitely many of its
free variable names. Compile it using those names and all in-scope bound
slots, with a decoder back into the original variable type. -/
theorem exists_finite_translation {n : ℕ} (φ : memLanguage.BoundedFormula α n) :
    ∃ (m : ℕ) (ψ : InternalLos.Formula m) (read : Fin m → α ⊕ Fin n),
      ∀ (X : Set ZFSet.{u}) (v : α → X) (xs : Fin n → X),
        InternalLos.realize PartMem ψ (Sum.elim v xs ∘ read) ↔ φ.Realize v xs := by
  classical
  let A := φ.freeVarFinset
  let slots := Fintype.equivFin (A ⊕ Fin n)
  let read := Sum.map (fun a : A ↦ a.1) id ∘ slots.symm
  refine ⟨_, translateBounded (φ.restrictFreeVar id) slots, read, ?_⟩
  intro X v xs
  have h (i : A ⊕ Fin n) :
      (Sum.elim v xs ∘ read) (slots i) = Sum.elim (v ∘ Subtype.val) xs i := by
    simp only [read, Function.comp_apply, Equiv.symm_apply_apply]
    cases i <;> rfl
  exact (realize_translateBounded (φ.restrictFreeVar id) slots (v ∘ Subtype.val) xs _ h).trans
    (Language.BoundedFormula.realize_restrictFreeVar v (fun _ ↦ rfl))

/-- Compile every pure membership formula with the given finite variable set. -/
def translateFormula {n : ℕ} (φ : memLanguage.Formula (Fin n)) : InternalLos.Formula n :=
  translateBounded φ (Sum.elim id Fin.elim0)

theorem realize_translateFormula {X : Set ZFSet.{u}} {n : ℕ}
    (φ : memLanguage.Formula (Fin n)) (ρ : Fin n → X) :
    InternalLos.realize PartMem (translateFormula φ) ρ ↔ φ.Realize ρ := by
  change _ ↔ Language.BoundedFormula.Realize φ ρ default
  apply realize_translateBounded
  rintro (i | i)
  · rfl
  · exact Fin.elim0 i

/-- Construct an actual Mathlib elementary embedding from full InternalLos
elementarity on the same underlying source and target membership parts. -/
def elementaryEmbedding {X Y : Set ZFSet.{u}} (f : X → Y)
    (h : ∀ {n : ℕ} (φ : InternalLos.Formula n) (ρ : Fin n → X),
      InternalLos.realize PartMem φ (f ∘ ρ) ↔ InternalLos.realize PartMem φ ρ) :
    X ↪ₑ[memLanguage] Y where
  toFun := f
  map_formula' := by
    intro n φ ρ
    exact (realize_translateFormula φ (f ∘ ρ)).symm.trans
      ((h (translateFormula φ) ρ).trans (realize_translateFormula φ ρ))

@[simp] theorem elementaryEmbedding_apply {X Y : Set ZFSet.{u}} (f : X → Y)
    (h : ∀ {n : ℕ} (φ : InternalLos.Formula n) (ρ : Fin n → X),
      InternalLos.realize PartMem φ (f ∘ ρ) ↔ InternalLos.realize PartMem φ ρ)
    (x : X) : elementaryEmbedding f h x = f x := rfl

#print axioms realize_translateBounded
#print axioms realize_translateFormula
#print axioms exists_finite_translation
#print axioms elementaryEmbedding

end KYFinalRank.MembershipLanguage
