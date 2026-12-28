import KYOriginal33TarskiRules

namespace KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski

open InternalLos InternalSeed KYGroundModel ZFSyntax GroundHS
open TarskiCertificate (Expr compare)
open scoped Classical
set_option Elab.async false
universe u
variable {A : Type u} (R : A → A → Prop) (M : WModelOfZF R)

abbrev D (S : Fin 10 → A) := {x : A // R x (S 0)}
abbrev E (S : Fin 10 → A) := {x : A // R x (S 1)}

def DomainMem {A : Type u} {R : A → A → Prop} {S : Fin 10 → A} (x y : D R S) : Prop := R x.val y.val

/-- Exact data of the syntax declarations and elementary assignment
operations, without any field for truth or elementarity. -/
structure Coding (S : Fin 10 → A) where
  node : Expr → A
  numeral : ℕ → A
  get : E R S → ℕ → D R S
  push : D R S → E R S → E R S
  get_zero : ∀ a r, get (push a r) 0 = a
  get_succ : ∀ a r n, get (push a r) (n+1) = get r n
  lookup : ∀ r i a, Triple R M (S 2) r.val (numeral i) a ↔ a = (get r i).val
  extend : ∀ r x t, Triple R M (S 3) r.val x.val t.val ↔ t = push x r
  eqDecl : ∀ i j, Triple R M (S 5) (node (.eq i j)) (numeral i) (numeral j)
  memDecl : ∀ i j, Triple R M (S 6) (node (.mem i j)) (numeral i) (numeral j)
  notDecl : ∀ a, Edge R M (S 7) (node (.neg a)) (node a)
  andDecl : ∀ a b, Triple R M (S 8) (node (.conj a b)) (node a) (node b)
  exDecl : ∀ a, Edge R M (S 9) (node (.ex a)) (node a)

variable {R M}

def sat {S : Fin 10 → A} (X : Coding R M S) : Expr → E R S → Prop
  | .eq i j, r => X.get r i = X.get r j
  | .mem i j, r => DomainMem (X.get r i) (X.get r j)
  | .neg φ, r => ¬ sat X φ r
  | .conj φ ψ, r => sat X φ r ∧ sat X ψ r
  | .ex φ, r => ∃ a : D R S, sat X φ (X.push a r)

/-- Every marked syntax node has the actual first-order truth value, on
a set-sized structure, for all its environments, and at every depth. -/
theorem marked_iff_sat {S : Fin 10 → A} (X : Coding R M S) (hRules : Rules R M S)
    (φ : Expr) (r : E R S) :
    Edge R M (S 4) (X.node φ) r.val ↔ sat X φ r := by
  induction φ generalizing r with
  | eq i j =>
    rw [hRules.eqRule _ _ _ _ (X.eqDecl i j) r.property]
    simp only [X.lookup,sat]
    refine ⟨?_,?_⟩
    · rintro ⟨a,b,rfl,rfl,h⟩
      exact Subtype.ext h
    · intro h
      exact ⟨_,_,rfl,rfl,congrArg Subtype.val h⟩
  | mem i j =>
    rw [hRules.memRule _ _ _ _ (X.memDecl i j) r.property]
    simp only [X.lookup,sat]
    refine ⟨?_,?_⟩
    · rintro ⟨a,b,rfl,rfl,h⟩
      exact h
    · intro h
      exact ⟨_,_,rfl,rfl,h⟩
  | neg φ ih =>
    exact (hRules.notRule _ _ _ (X.notDecl φ) r.property).trans (not_congr (ih r))
  | conj φ ψ ih₁ ih₂ =>
    exact (hRules.andRule _ _ _ _ (X.andDecl φ ψ) r.property).trans ((ih₁ r).and (ih₂ r))
  | ex φ ih =>
    rw [hRules.exRule _ _ _ (X.exDecl φ) r.property]
    constructor
    · rintro ⟨x,t,hx,ht,he,hmark⟩
      let x' : D R S := ⟨x,hx⟩
      let t' : E R S := ⟨t,ht⟩
      have h' := (X.extend r x' t').mp he
      exact ⟨x',h' ▸ (ih t').mp hmark⟩
    · rintro ⟨x,hx⟩
      let t := X.push x r
      exact ⟨x.val,t.val,x.property,t.property,(X.extend r x t).mpr rfl,(ih t).mpr hx⟩

/-- The unannotated syntax has the exact ordinary finite-arity semantics
on the finite tuple of values read from an assignment. -/
theorem sat_ofFormula {S : Fin 10 → A} (X : Coding R M S)
    {n} (φ : Formula n) (r : E R S) :
    sat X (Expr.ofFormula φ) r ↔ realize DomainMem φ (fun i => X.get r i.val) := by
  induction φ generalizing r with
  | eq i j => exact Iff.rfl
  | mem i j => exact Iff.rfl
  | not φ ih => exact not_congr (ih r)
  | and φ ψ ih₁ ih₂ => exact (ih₁ r).and (ih₂ r)
  | @ex k φ ih =>
    change (∃ x, sat X (Expr.ofFormula φ) (X.push x r)) ↔
      ∃ x, realize DomainMem φ (KaragilaYuan.InternalLos.extend x (fun i => X.get r i.val))
    apply exists_congr
    intro x
    rw [ih]
    have h : (fun i : Fin (k+1) => X.get (X.push x r) i.val) =
        KaragilaYuan.InternalLos.extend x (fun i => X.get r i.val) := by
      funext i
      refine Fin.cases (X.get_zero x r) (fun j => ?_) i
      exact X.get_succ x r j.val
    rw [h]

/-- The single certificate specializes to the full language: there is no
complexity cutoff and no bound on the arity n. -/
theorem marked_iff_realize {S : Fin 10 → A} (X : Coding R M S)
    (hRules : Rules R M S) {n} (φ : Formula n) (r : E R S) :
    Edge R M (S 4) (X.node (Expr.ofFormula φ)) r.val ↔
      realize DomainMem φ (fun i => X.get r i.val) :=
  (marked_iff_sat X hRules _ r).trans (sat_ofFormula X φ r)


theorem realize_native_compare (truthA truthB corr : A) :
    realize R compare ![truthA,truthB,corr] ↔
      ∀ f r s : A, Edge R M corr r s →
        (Edge R M truthA f r ↔ Edge R M truthB f s) := by
  simp only [TarskiCertificate.compare,Edge,Axioms.realize_all,Axioms.realize_imp,Axioms.realize_equiv,
    realize_pairMemAt_any R M]
  rfl


/-- A checked pair of Tarski tables and a single matching condition imply
full first-order elementarity of the indicated map of set domains. All
finite parameter tuples, not just empty environments, are tested. -/
theorem elementary_of_checked_compare {S T : Fin 10 → A}
    (X : Coding R M S) (B : Coding R M T) (hS : Rules R M S) (hT : Rules R M T)
    (same : ∀ φ, X.node φ=B.node φ)
    (e : D R S → D R T) (corr : A)
    (comp : realize R compare ![S 4,T 4,corr])
    (cover : ∀ {n} (ρ : Fin n → D R S), ∃ r : E R S, ∃ t : E R T,
      Edge R M corr r.val t.val ∧
      (∀ i, X.get r i.val=ρ i) ∧ (∀ i, B.get t i.val=e (ρ i))) :
    ∀ {n} (φ : Formula n) (ρ : Fin n → D R S),
      realize DomainMem φ ρ ↔ realize DomainMem φ (e ∘ ρ) := by
  intro n φ ρ
  obtain ⟨r,t,hc,hr,ht⟩ := cover ρ
  have ha := marked_iff_realize X hS φ r
  have hb := marked_iff_realize B hT φ t
  have he := ((realize_native_compare _ _ _).mp comp) (X.node (Expr.ofFormula φ)) r.val t.val hc
  rw [← same (Expr.ofFormula φ)] at hb
  rw [funext hr] at ha
  rw [show (fun i : Fin n => B.get t i.val) = e ∘ ρ from funext ht] at hb
  exact ha.symm.trans (he.trans hb)



end KaragilaYuan.SyntacticForcingModel.InternalZF.NativeTarski
