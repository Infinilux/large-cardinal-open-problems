import Std

/-!
# Chan–Jackson–Trang, Question 8.1(ii)

Work with subsets of ℕ as reals. One existential assertion and its
matrix are enough to contradict Łoś. Representatives are related to
quotient elements, never selected as a family.
-/
namespace CJT
universe u v w
abbrev Real := Nat → Prop

/-- Finite definitions over earlier levels of L(ℝ,μ). A uniquely
definable μ does not require an additional free parameter. -/
structure Hierarchy where
  Obj : Type w
  named : Real → Obj → Prop
  earlier : Obj → Obj → Prop
  wf : WellFounded earlier
  base : Obj → Prop
  start : ∀ a, base a → ∃ x, named x a
  build : ∀ a, base a ∨ ∃ ps : List Obj, (∀ b ∈ ps, earlier b a) ∧
    ∀ x, (∀ b ∈ ps, named x b) → named x a
  pair : ∀ x y, ∃ z, ∀ b, named x b ∨ named y b → named z b

theorem one_parameter (H : Hierarchy) (a : H.Obj) : ∃ x, H.named x a := by
  induction a using H.wf.induction with
  | h a ih =>
    rcases H.build a with base | ⟨ps,lower,define⟩
    · exact H.start a base
    have bundle (l : List H.Obj) (lt : ∀ b ∈ l, H.earlier b a) :
        ∃ x, ∀ b ∈ l, H.named x b := by
      induction l with
      | nil => exact ⟨fun _ => False, fun _ m => (List.not_mem_nil m).elim⟩
      | cons b l tail =>
        obtain ⟨x,hx⟩ := ih b (lt b List.mem_cons_self)
        obtain ⟨y,hy⟩ := tail (fun c m => lt c (List.mem_cons_of_mem _ m))
        obtain ⟨z,hz⟩ := H.pair x y
        refine ⟨z, fun c m => hz c ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact Or.inl hx
        · exact Or.inr (hy c m)
    obtain ⟨x,hx⟩ := bundle ps lower
    exact ⟨x,define x hx⟩

/-- I codes countable sets of reals, M is the fixed transitive factor,
Q is the ultrapower. Only the predicates needed in the argument appear.
The dichotomy is restricted to digit tests on genuine representatives. -/
structure Data (I : Type u) (M : Type v) (Q : Type w) where
  cone : Real → I → Prop
  large : (I → Prop) → Prop
  full : large (fun _ => True)
  mono : ∀ {A B}, large A → (∀ i, A i → B i) → large B
  fine : ∀ x, large (cone x)
  intersect : ∀ A B (C : Nat → I → Prop), large A → large B →
    (∀ n, large (C n)) → ∃ i, A i ∧ B i ∧ ∀ n, C n i
  /-- OD x y means that y is ordinal definable from x. -/
  OD : Real → Real → Prop
  outside : ∀ x, ∃ y, ¬ OD x y
  /-- φ(f, σ, A) in M, for A(x,y) iff y is not OD from x. -/
  phi : I → M → Prop
  /-- Reading a graph, with arbitrary default off its domain. -/
  read : M → Real → Real
  /-- Local countable choice for one σ and decoding in the transitive factor. -/
  code : ∀ i, (∀ x, cone x i → ∃ y, ¬ OD x y) → ∃ m, phi i m
  absolute : ∀ i m x, phi i m → cone x i → ¬ OD x (read m x)
  rep : Q → (I → M) → Prop
  hasRep : ∀ q, ∃ F, rep q F
  measure : ∀ q F, rep q F → ∀ x n,
    large (fun i => read (F i) x n) ∨ large (fun i => ¬ read (F i) x n)
  /-- Definability inputs from L(ℝ,μ). Parameter substitution gives
  a definition of the sequence of events. The unique measure is OD. -/
  H : Hierarchy.{w}
  definable : Real → (Nat → I → Prop) → Prop
  substitution : ∀ q F, rep q F → ∃ a : H.Obj, ∀ x, H.named x a →
    definable x (fun n i => read (F i) x n)
  trace : ∀ x B, definable x B → OD x (fun n => large (B n))

variable {I : Type u} {M : Type v} {Q : Type w} (D : Data I M Q)

def value (F : I → M) (x : Real) : Real := fun n => D.large (fun i => D.read (F i) x n)

theorem digit {q : Q} {F : I → M} (rep : D.rep q F) (x : Real) (n : Nat) :
    D.large (fun i => D.read (F i) x n ↔ value D F x n) := by
  rcases D.measure q F rep x n with h | h
  · exact D.mono h (fun _ bit => ⟨fun _ => h, fun _ => bit⟩)
  · have no : ¬ value D F x n := by
      intro yes
      obtain ⟨_,pos,neg,_⟩ := D.intersect _ _ (fun _ _ => True) yes h (fun _ => D.full)
      exact neg pos
    exact D.mono h (fun _ off => ⟨fun bit => (off bit).elim, fun pos => (no pos).elim⟩)

/-- A representative which is locally correct almost everywhere
uniformizes the entire relation by a single defining formula. -/
theorem uniformizes {q : Q} {F : I → M} (rep : D.rep q F)
    (h : D.large (fun i => D.phi i (F i))) : ∀ x, ¬ D.OD x (value D F x) := by
  intro x
  obtain ⟨i,good,inside,agree⟩ := D.intersect _ _ _ h (D.fine x) (digit D rep x)
  have eq : D.read (F i) x = value D F x := funext fun n => propext (agree n)
  rw [← eq]
  exact D.absolute i _ x good inside

/-- Pointwise existence and failure of a witness in the internal product. -/
theorem obstruction : D.large (fun i => ∃ m, D.phi i m) ∧
    ∀ q F, D.rep q F → ¬ D.large (fun i => D.phi i (F i)) := by
  refine ⟨D.mono D.full (fun i _ => D.code i (fun x _ => D.outside x)), ?_⟩
  intro q F rep h
  obtain ⟨a,subst⟩ := D.substitution q F rep
  obtain ⟨x,named⟩ := one_parameter D.H a
  exact uniformizes D rep h x (D.trace x _ (subst x named))

/-- Just the two instances of Łoś needed here. No truth predicate for
other formulas is needed. -/
def Los (matrix : Q → Prop) :=
  ((∃ q, matrix q) ↔ D.large (fun i => ∃ m, D.phi i m)) ∧
  ∀ q F, D.rep q F → (matrix q ↔ D.large (fun i => D.phi i (F i)))

theorem q81ii (matrix : Q → Prop) : ¬ Los D matrix := by
  rintro ⟨existential, transfer⟩
  obtain ⟨all,none⟩ := obstruction D
  obtain ⟨q,witness⟩ := existential.mpr all
  obtain ⟨F,rep⟩ := D.hasRep q
  exact none q F rep ((transfer q F rep).mp witness)

#print axioms one_parameter
#print axioms digit
#print axioms uniformizes
#print axioms obstruction
#print axioms q81ii
end CJT
