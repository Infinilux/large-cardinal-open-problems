import Mathlib.Tactic

/-!
# Constrained self-crossover: structural criterion

Formalization of the "Structural criterion" section of
`adjacent-math/constrained-crossover/paper/OneStepComplexity.md`
in Infinilux/xiaoti-kuangzuo.

For a language `L`, constrained self-crossover `C(L)` forms the words
`wz` and `yx` from `wx, yz ∈ L` with `|w| = |y|` and `|x| = |z|`: only
equal-length words participate, switching at a common cut position.
Writing `Lₙ` for the length-`n` part of `L` and `A_{n,i}` for its
projection onto coordinate `i`, the paper proves

  `C(L) = L` iff every nonempty `Lₙ` is the full product
  `A_{n,1} × ⋯ × A_{n,n}`.

This file formalizes that criterion one length at a time.  Words of
length `n` over an alphabet `α` are encoded as `Fin n → α`; splicing
two words at cut position `k` takes the first `k` coordinates from the
first word and the remaining coordinates from the second.  The
complexity classification in the paper (Π⁰₁ / NL / PSPACE) is not
formalized here.

No `sorry`, no custom axioms.
-/

namespace ConstrainedCrossover

variable {α : Type*} {n : ℕ}

/-- Splice two length-`n` words at cut position `k`: coordinates
`< k` come from `a`, the rest from `b`. -/
def splice (a b : Fin n → α) (k : ℕ) : Fin n → α :=
  fun i => if (i : ℕ) < k then a i else b i

/-- A set of length-`n` words is closed under constrained
self-crossover if every splice of two of its words is again in it.
This is the length-`n` content of `C(L) = L`. -/
def CrossClosed (S : Set (Fin n → α)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ k : ℕ, splice a b k ∈ S

/-- The full product of the coordinate projections of `S`:
words whose every coordinate value occurs at that coordinate in
some word of `S`. -/
def projProduct (S : Set (Fin n → α)) : Set (Fin n → α) :=
  {f | ∀ i, ∃ g ∈ S, g i = f i}

theorem subset_projProduct (S : Set (Fin n → α)) : S ⊆ projProduct S :=
  fun _ hf _i => ⟨_, hf, rfl⟩

/-- The full product of coordinate projections is always
crossover-closed. -/
theorem crossClosed_projProduct (S : Set (Fin n → α)) :
    CrossClosed (projProduct S) := by
  intro a ha b hb k i
  by_cases hi : (i : ℕ) < k
  · obtain ⟨g, hg, hgi⟩ := ha i
    exact ⟨g, hg, by rw [hgi]; simp [splice, hi]⟩
  · obtain ⟨g, hg, hgi⟩ := hb i
    exact ⟨g, hg, by rw [hgi]; simp [splice, hi]⟩

/-- Key construction from the paper: if `S` is crossover-closed and
nonempty, then every word in the full product of its coordinate
projections already lies in `S`.  The target word is built one
coordinate at a time: once the first `j` coordinates are realized by
a word of `S`, splice at position `j` with an original word carrying
the desired `j`-th letter. -/
theorem projProduct_subset_of_crossClosed {S : Set (Fin n → α)}
    (hS : CrossClosed S) (hne : S.Nonempty) :
    projProduct S ⊆ S := by
  intro f hf
  -- Claim: for every `j ≤ n` there is a word of `S` agreeing with
  -- `f` on the first `j` coordinates.
  have claim : ∀ j : ℕ, j ≤ n →
      ∃ g ∈ S, ∀ i : Fin n, (i : ℕ) < j → g i = f i := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨g, hg⟩ := hne
      exact ⟨g, hg, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨g, hg, hagree⟩ := ih (Nat.le_of_succ_le hj)
      -- A word of `S` carrying the desired `j`-th letter.
      obtain ⟨w, hw, hwi⟩ := hf ⟨j, hj⟩
      refine ⟨splice g w j, hS g hg w hw j, ?_⟩
      intro i hi
      by_cases hij : (i : ℕ) < j
      · simp [splice, hij, hagree i hij]
      · have hi' : (i : ℕ) = j := by omega
        have : i = ⟨j, hj⟩ := Fin.ext hi'
        subst this
        simp [splice, hwi]
  obtain ⟨g, hg, hagree⟩ := claim n le_rfl
  have : g = f := funext fun i => hagree i i.isLt
  rwa [this] at hg

/-- **Structural criterion** (one length at a time): a nonempty set
of length-`n` words is closed under constrained self-crossover if
and only if it is the full product of its coordinate projections.
This is the length-`n` case of the paper's criterion
"`C(L) = L` iff every nonempty `Lₙ` is the full product
`A_{n,1} × ⋯ × A_{n,n}`". -/
theorem crossClosed_iff_eq_projProduct {S : Set (Fin n → α)}
    (hne : S.Nonempty) :
    CrossClosed S ↔ S = projProduct S := by
  constructor
  · intro hS
    exact Set.Subset.antisymm (subset_projProduct S)
      (projProduct_subset_of_crossClosed hS hne)
  · intro hS
    rw [hS]
    exact crossClosed_projProduct S

end ConstrainedCrossover
