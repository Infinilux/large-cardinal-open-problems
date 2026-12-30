import Mathlib.Tactic

/-!
# Minimal nonzero subpositions of short game forms

Formalization of the Lemma and the first part of the Corollary in
`adjacent-math/p-free-misere/paper/IntegerFreeComparison.md`
in Infinilux/xiaoti-kuangzuo, a literature audit of Open Problem 4.1
of Huntemann–Maciosowski–Milley, *Recursive Comparison and
Canonical Forms for Invertible Subgroups of Blocking Universes*.

**Scope and provenance.**  As the source note itself states, this is
**not a new solution**: Davies–Miller–Milley (2025,
arXiv:2506.05257, §5, p. 30) already explicitly observe that the
sole literally `𝒫`-free dicot form is zero and that the literal
`𝒫`-free subgroup is trivial precisely in universes without `1`.
The note independently checks that observation; this file
formalizes exactly the elementary structural fact behind it:

* **Lemma.** Every nonzero short game form `G` has at least one of
  `1 = {0|}`, `1̄ = {|0}`, `* = {0|0}` as a subposition.
* **Corollary (structural part).** In any hereditary set `A` of
  games containing no literal `1` or `1̄`, every nonzero `G ∈ A`
  has a `*` subposition (which then also lies in `A`).

**Not formalized:** misère outcomes (`𝒩/ℛ/ℒ/𝒫`), the definition of
`𝒫`-free, the conclusion `pf(A) ⊆ {0}`, universes and integer
forms, and the recursive comparison test.  Those need outcome
machinery that the Lemma and Corollary above do not.

**Encoding.**  A short game form is a pair of finite lists of
options (left and right).  The paper identifies repeated identical
options; accordingly "is `1`" etc. are stated as shape predicates
(`OneShape`, `NegOneShape`, `StarShape`): the relevant side is
nonempty, every option on it is the zero form `{|}`, and the other
side is empty (resp. both sides nonempty for `*`).  With the
identification of repeated options these are exactly the literal
forms `1`, `1̄`, `*`.  The paper's proof chooses a nonzero
subposition of smallest birthday; here the same descent is done by
structural induction on the game form.

No `sorry`, no custom axioms.
-/

namespace PFreeMisere

/-- A finite short partizan game form: finite lists of left and
right options. -/
inductive Game where
  | mk (L R : List Game)

/-- Left options of a game form. -/
def Game.left : Game → List Game
  | .mk L _ => L

/-- Right options of a game form. -/
def Game.right : Game → List Game
  | .mk _ R => R

/-- Structural induction for game forms: to prove `P` of
`{L | R}` one may assume `P` of every option in `L` and in `R`.
(`Game` is a nested inductive type, so the `induction` tactic does
not apply directly; this is its recursor with the list motive
instantiated to "every member satisfies `P`".) -/
theorem Game.induction' {P : Game → Prop}
    (h : ∀ L R : List Game,
      (∀ g ∈ L, P g) → (∀ g ∈ R, P g) → P (.mk L R)) :
    ∀ G : Game, P G :=
  fun G => Game.rec (motive_1 := P)
    (motive_2 := fun L => ∀ g ∈ L, P g)
    h
    (fun g hg => by simp at hg)
    (fun _ _ ihHead ihTail g hg =>
      match List.mem_cons.mp hg with
      | Or.inl rfl => ihHead
      | Or.inr hgt => ihTail g hgt)
    G

/-- The zero form `0 = {|}`. -/
def zero : Game := .mk [] []

/-- A game form is nonzero if it has at least one option. -/
def Nonzero (G : Game) : Prop :=
  G.left ≠ [] ∨ G.right ≠ []

/-- `H` is a subposition of `G`: `H = G`, or `H` is a subposition
of an option of `G`. -/
inductive Subposition : Game → Game → Prop where
  | refl (G : Game) : Subposition G G
  | ofOption {H g G : Game} :
      (g ∈ G.left ∨ g ∈ G.right) → Subposition H g →
      Subposition H G

/-- The shape of `1 = {0|}` (repeated options identified): left
options exist and are all zero, no right options. -/
def OneShape (G : Game) : Prop :=
  G.left ≠ [] ∧ (∀ g ∈ G.left, g = zero) ∧ G.right = []

/-- The shape of `1̄ = {|0}`: right options exist and are all
zero, no left options. -/
def NegOneShape (G : Game) : Prop :=
  G.left = [] ∧ G.right ≠ [] ∧ (∀ g ∈ G.right, g = zero)

/-- The shape of `* = {0|0}`: options on both sides exist and are
all zero. -/
def StarShape (G : Game) : Prop :=
  G.left ≠ [] ∧ (∀ g ∈ G.left, g = zero) ∧
    G.right ≠ [] ∧ (∀ g ∈ G.right, g = zero)

/-- **Lemma** (source note): every nonzero short game form `G` has
at least one of `1`, `1̄`, `*` as a subposition.

Proof: structural induction.  If some option of `G` is nonzero,
apply the induction hypothesis to it.  Otherwise every option is
the zero form, and `G` itself has one of the three shapes,
according to which sides are nonempty.  This is the paper's
smallest-birthday argument, with structural recursion in place of
birthday minimization. -/
theorem exists_minimal_subposition :
    ∀ G : Game, Nonzero G →
      ∃ H, Subposition H G ∧
        (OneShape H ∨ NegOneShape H ∨ StarShape H) := by
  apply Game.induction'
  intro L R ihL ihR hG
  by_cases hL : ∃ g ∈ L, Nonzero g
  · obtain ⟨g, hgL, hg⟩ := hL
    obtain ⟨H, hsub, hshape⟩ := ihL g hgL hg
    exact ⟨H, Subposition.ofOption (Or.inl hgL) hsub, hshape⟩
  · by_cases hR : ∃ g ∈ R, Nonzero g
    · obtain ⟨g, hgR, hg⟩ := hR
      obtain ⟨H, hsub, hshape⟩ := ihR g hgR hg
      exact ⟨H, Subposition.ofOption (Or.inr hgR) hsub, hshape⟩
    · -- Every option is the zero form; `G` itself is `1`, `1̄`, or `*`.
      have hallL : ∀ g ∈ L, g = zero := by
        intro g hg
        by_contra hne
        apply hL
        refine ⟨g, hg, ?_⟩
        cases g with
        | mk l r =>
          by_cases hl : l = []
          · right
            intro hr
            apply hne
            have hr' : r = [] := hr
            simp [zero, hl, hr']
          · left
            exact hl
      have hallR : ∀ g ∈ R, g = zero := by
        intro g hg
        by_contra hne
        apply hR
        refine ⟨g, hg, ?_⟩
        cases g with
        | mk l r =>
          by_cases hl : l = []
          · right
            intro hr
            apply hne
            have hr' : r = [] := hr
            simp [zero, hl, hr']
          · left
            exact hl
      refine ⟨.mk L R, Subposition.refl _, ?_⟩
      by_cases hLne : L = []
      · -- `G` is nonzero, so `R` is nonempty: shape `1̄`.
        have hRne : R ≠ [] := by
          rcases hG with h | h
          · exact absurd hLne h
          · exact h
        exact Or.inr (Or.inl ⟨hLne, hRne, hallR⟩)
      · by_cases hRne : R = []
        · exact Or.inl ⟨hLne, hallL, hRne⟩
        · exact Or.inr (Or.inr ⟨hLne, hallL, hRne, hallR⟩)

/-- A set of games is hereditary if it contains every option of
each of its members. -/
def Hereditary (A : Set Game) : Prop :=
  ∀ G ∈ A, ∀ g, (g ∈ G.left ∨ g ∈ G.right) → g ∈ A

/-- Subpositions of a member of a hereditary set lie in the set. -/
theorem mem_of_subposition {A : Set Game} (hA : Hereditary A)
    {H G : Game} (hsub : Subposition H G) (hG : G ∈ A) : H ∈ A := by
  induction hsub with
  | refl => exact hG
  | ofOption hopt _ ih => exact ih (hA _ hG _ hopt)

/-- **Corollary** (structural part of the source note): in any
hereditary set `A` of games containing no literal `1` or `1̄`,
every nonzero `G ∈ A` has a `*` subposition, and that subposition
lies in `A`. -/
theorem exists_star_subposition {A : Set Game} (hA : Hereditary A)
    (h1 : ∀ G ∈ A, ¬ OneShape G)
    (h1bar : ∀ G ∈ A, ¬ NegOneShape G)
    {G : Game} (hG : G ∈ A) (hne : Nonzero G) :
    ∃ H ∈ A, Subposition H G ∧ StarShape H := by
  obtain ⟨H, hsub, hshape⟩ := exists_minimal_subposition G hne
  have hHA : H ∈ A := mem_of_subposition hA hsub hG
  refine ⟨H, hHA, hsub, ?_⟩
  rcases hshape with h | h | h
  · exact absurd h (h1 H hHA)
  · exact absurd h (h1bar H hHA)
  · exact h

end PFreeMisere
