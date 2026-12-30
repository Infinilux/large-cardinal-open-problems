import Mathlib.Order.Atoms
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Interval.Set.Basic

/-!
# Finite lattices with a unique atom: the set-level decomposition

Formalization of §1, first paragraph, of
`problems/abdul-quader-pa-lattices/paper/UniqueAtomAndDoubling.md`
("A new family of finite PA lattices realized by elementary end extensions").

Scope: only the elementary lattice-theoretic observation at the start of §1.
Let `L` be a finite (bounded) lattice with a unique atom `a` (an element
immediately above the bottom `⊥`).  Each nonzero element is above an atom
(finiteness), hence above `a`.  Thus `L` consists exactly of its bottom plus
the interval `[a, ⊤]`, i.e. `L ≅ 2 ⊕ K` with `K = [a, ⊤]` at the level of
underlying sets.

Not formalized: everything about models of PA (Theorem A, Schmerl's results,
elementary end extensions), the lattice isomorphism `L ≅ 2 ⊕ K` as lattices,
and §2 (principal-filter doubling).  The hypothesis "nontrivial" in the paper
is automatic once an atom exists (`⊥ < a`), so it is not assumed separately.
The lattice operations are in fact not used: the statement holds for any
finite bounded partial order.
-/

namespace UniqueAtom

variable {L : Type*} [PartialOrder L] [BoundedOrder L] [Finite L] {a : L}

/-- In a finite bounded order, every nonzero element lies above an atom:
take a minimal element of `{y | ⊥ < y ∧ y ≤ x}`. -/
theorem exists_atom_le_of_ne_bot {x : L} (hx : x ≠ ⊥) :
    ∃ b : L, IsAtom b ∧ b ≤ x := by
  have hx' : ⊥ < x := bot_lt_iff_ne_bot.mpr hx
  obtain ⟨b, hb⟩ := (Set.toFinite {y : L | ⊥ < y ∧ y ≤ x}).exists_minimal ⟨x, hx', le_rfl⟩
  refine ⟨b, ⟨ne_of_gt hb.1.1, ?_⟩, hb.1.2⟩
  intro y hyb
  by_contra hy
  exact absurd (hb.2 ⟨bot_lt_iff_ne_bot.mpr hy, hyb.le.trans hb.1.2⟩ hyb.le) (not_le_of_gt hyb)

/-- §1 of the paper: if `a` is the unique atom of a finite lattice, then
every nonzero element is above `a`. -/
theorem le_of_ne_bot_of_unique_atom (huniq : ∀ b : L, IsAtom b → b = a)
    {x : L} (hx : x ≠ ⊥) : a ≤ x := by
  obtain ⟨b, hb, hbx⟩ := exists_atom_le_of_ne_bot hx
  rwa [huniq b hb] at hbx

/-- Every element is either the bottom or lies in the interval `[a, ⊤]`. -/
theorem eq_bot_or_mem_Icc (_ha : IsAtom a)
    (huniq : ∀ b : L, IsAtom b → b = a) (x : L) :
    x = ⊥ ∨ x ∈ Set.Icc a ⊤ := by
  by_cases hx : x = ⊥
  · exact Or.inl hx
  · exact Or.inr ⟨le_of_ne_bot_of_unique_atom huniq hx, le_top⟩

/-- The bottom does not lie in `[a, ⊤]`, since `a` is an atom. -/
theorem bot_not_mem_Icc (ha : IsAtom a) : (⊥ : L) ∉ Set.Icc a ⊤ := by
  simp only [Set.mem_Icc, not_and]
  intro h _
  exact ha.1 (le_antisymm (by simpa using h) bot_le)

/-- Set-level decomposition `L = {⊥} ∪ [a, ⊤]`, the two parts disjoint:
the paper's "`L` consists exactly of its bottom plus the interval `K = [a, 1]`". -/
theorem univ_eq_singleton_union_Icc (ha : IsAtom a)
    (huniq : ∀ b : L, IsAtom b → b = a) :
    (Set.univ : Set L) = {⊥} ∪ Set.Icc a ⊤ ∧ Disjoint ({⊥} : Set L) (Set.Icc a ⊤) := by
  constructor
  · ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, true_iff]
    exact eq_bot_or_mem_Icc ha huniq x
  · rw [Set.disjoint_singleton_left]
    exact bot_not_mem_Icc ha

/-- Converse: if `a` is an atom and every nonzero element is above `a`,
then `a` is the unique atom.  Together with `le_of_ne_bot_of_unique_atom`
this characterizes unique-atom finite lattices. -/
theorem unique_atom_of_forall_le (ha : IsAtom a)
    (h : ∀ x : L, x ≠ ⊥ → a ≤ x) : ∀ b : L, IsAtom b → b = a := by
  intro b hb
  rcases hb.le_iff.mp (h b hb.1) with h1 | h1
  · exact absurd h1 ha.1
  · exact h1.symm

end UniqueAtom
