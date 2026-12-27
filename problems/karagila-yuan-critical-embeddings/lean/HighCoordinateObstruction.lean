import UniformNameGluing

/-! Section 5: the bounded tail and internal countable closure arguments.
The first-order elementary-transfer law is kept explicit. In particular,
countable closure refers only to sequences which belong to W. -/
namespace UniformNameGluing

def AgreeOnTail {I B : Type*} [Preorder I] (f g : I → B) (b : I) : Prop :=
  ∀ i, b ≤ i → f i = g i

def ImagesAgreeAbove {I J B C : Type*} [Preorder I] [Preorder J]
    (eI : I → J) (eF : (I → B) → J → C) : Prop :=
  ∀ {f g b}, AgreeOnTail f g b → AgreeOnTail (eF f) (eF g) (eI b)

/-- Any moved indices are below a bound that is fixed by the embedding.
The bound may depend on the automorphism; there is no common bound assumption. -/
theorem highCoordinate_eq {I B C : Type*} [Preorder I] {κ η : I}
    {f g : I → B} (eI : I → I) (eF : (I → B) → I → C)
    (transfer : ImagesAgreeAbove eI eF)
    (fix : ∀ b, b < κ → eI b = b) (high : κ ≤ η)
    (bound : ∃ b, b < κ ∧ AgreeOnTail f g b) :
    eF f η = eF g η := by
  obtain ⟨b, hb, hagree⟩ := bound
  have hle : eI b ≤ η := by
    rw [fix b hb]
    exact (le_of_lt hb).trans high
  exact transfer hagree _ hle

/-- The orbit union of names of high-coordinate values evaluates correctly
even when the original condition is absent from some translated branches. -/
theorem interpret_highCoordinate_glue
    {P A V G I B : Type*} [Preorder P] [Group G] [MulAction G P] [MulAction G A]
    [Preorder I] {κ η : I}
    (H : Subgroup G) (z : Set (P × A)) (p : P)
    (F : Set P) (ev : A → V)
    (eI : I → I) (eF : (I → B) → I → Set V)
    (fg : H → I → B) (f : I → B)
    (transfer : ImagesAgreeAbove eI eF)
    (fix : ∀ b, b < κ → eI b = b) (high : κ ≤ η)
    (bounds : ∀ h : H, ∃ b : I, b < κ ∧ AgreeOnTail (fg h) f b)
    (hp : p ∈ F)
    (up : ∀ {p q}, p ∈ F → p ≤ q → q ∈ F)
    (dir : ∀ {p q}, p ∈ F → q ∈ F → ∃ r ∈ F, r ≤ p ∧ r ≤ q)
    (ord : ∀ (g : H) (x y : P), (g : G) • x ≤ (g : G) • y ↔ x ≤ y)
    (active : ∀ g : H, (g : G) • p ∈ F →
      interpret (translate (g : G) z) F ev = eF (fg g) η) :
    interpret (glue H z p) F ev = eF f η := by
  apply interpret_glue_of_active H z p F ev (eF f η) hp up dir ord
  intro g hg
  exact (active g hg).trans (highCoordinate_eq eI eF transfer fix high (bounds g))

/-- The closure property is relative to W. A constructed W-sequence, not
metatheoretic countable choice, refutes the closure of the target model. -/
theorem not_closed_of_witness {X : Type*} (D : Nat → Set X) (N : Set X)
    (WSeq NSeq : Set (Nat → X))
    (transitive : ∀ n x, x ∈ D n → x ∈ N)
    (noChoice : ∀ f ∈ NSeq, ¬ ∀ n, f n ∈ D n)
    (f : Nat → X) (fw : f ∈ WSeq) (fchoice : ∀ n, f n ∈ D n) :
    ¬ ∀ s ∈ WSeq, (∀ n, s n ∈ N) → s ∈ NSeq := by
  intro closed
  exact noChoice f (closed f fw (fun n => transitive n _ (fchoice n))) fchoice

#print axioms highCoordinate_eq
#print axioms interpret_highCoordinate_glue
#print axioms not_closed_of_witness

end UniformNameGluing
