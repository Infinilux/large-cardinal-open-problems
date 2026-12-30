import Mathlib.Tactic

/-!
# Antichain blocks of a legal (induced-$(2+1)$-free) family

Formalization of the first paragraph of §1 ("Antichain blocks") of
`adjacent-math/strong-lubell-2-plus-1/paper/StrongLubell2Plus1.md`
in Infinilux/xiaoti-kuangzuo.

A family `F` of subsets of a ground set is *legal* if neither `∅` nor
the whole ground set belongs to it and there are no three members
`A, B, C` with `A ⊂ B` and `C` incomparable with each of `A, B`
(the paper's ground set is `[n]`; finiteness and the cardinality `n`
play no role in this paragraph, so the ground set here is an arbitrary
type).

On `F`, declare two sets equivalent if equal or incomparable.  We show:

* this is an equivalence relation on `F` (the only nontrivial
  transitivity case is exactly the forbidden configuration);
* each equivalence class (block) is an antichain: distinct members of
  one block are incomparable;
* two different blocks are completely comparable in a uniform
  direction: if `A ⊂ B` for representatives, then `A' ⊂ B'` for every
  `A'` in `A`'s block and every `B'` in `B`'s block;
* consequently the blocks carry a linear order (`blockLe`, proved
  reflexive, transitive, antisymmetric and total), and every element
  of an earlier block is a proper subset of every element of a later
  block.

Not formalized here: everything after that paragraph — the
intersection/union intervals of nonsingleton classes, the LYM estimate
and the Lubell bound (1)–(4), the segment/boundary accounting, the
sharp bound `1 + 1 / C(n,2)`, the attaining family, and the equality
classification.

No `sorry`, no custom axioms.
-/

namespace StrongLubell

variable {α : Type*} {F : Set (Set α)}

/-- Two sets are incomparable if neither is a subset of the other. -/
def Incomp (A B : Set α) : Prop := ¬ A ⊆ B ∧ ¬ B ⊆ A

/-- A legal family: neither `∅` nor the whole ground set is a member,
and there is no forbidden triple `A ⊂ B` with `C` incomparable with
each of `A, B`. -/
structure Legal (F : Set (Set α)) : Prop where
  empty_not_mem : (∅ : Set α) ∉ F
  univ_not_mem : (Set.univ : Set α) ∉ F
  no_forbidden : ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
    A ⊂ B → ¬ (Incomp C A ∧ Incomp C B)

/-- The block relation on members of `F`: equal or incomparable. -/
def BlockRel (A B : Set α) : Prop := A = B ∨ Incomp A B

theorem blockRel_refl (A : Set α) : BlockRel A A := Or.inl rfl

theorem blockRel_symm {A B : Set α} (h : BlockRel A B) : BlockRel B A := by
  rcases h with rfl | ⟨h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨h2, h1⟩

/-- Transitivity of the block relation inside a legal family: the only
nontrivial case is one set incomparable with two comparable sets,
which legality forbids. -/
theorem blockRel_trans (hF : Legal F) {A B C : Set α}
    (hA : A ∈ F) (hB : B ∈ F) (hC : C ∈ F)
    (hAB : BlockRel A B) (hBC : BlockRel B C) : BlockRel A C := by
  rcases hAB with rfl | hAB
  · exact hBC
  rcases hBC with rfl | hBC
  · exact Or.inr hAB
  by_contra hAC
  -- `A` and `C` are distinct and comparable.
  have hne : A ≠ C := fun h => hAC (Or.inl h)
  have hcomp : A ⊆ C ∨ C ⊆ A := by
    by_contra h
    push Not at h
    exact hAC (Or.inr ⟨h.1, h.2⟩)
  rcases hcomp with hsub | hsub
  · -- `A ⊂ C`, and `B` is incomparable with both: forbidden.
    have hss : A ⊂ C := hsub.ssubset_of_ne hne
    exact hF.no_forbidden A hA C hC B hB hss
      ⟨⟨hAB.2, hAB.1⟩, hBC⟩
  · have hss : C ⊂ A := hsub.ssubset_of_ne (Ne.symm hne)
    exact hF.no_forbidden C hC A hA B hB hss
      ⟨hBC, ⟨hAB.2, hAB.1⟩⟩

/-- The block relation is an equivalence relation on the subtype of
members of a legal family. -/
theorem blockRel_equivalence (hF : Legal F) :
    Equivalence (fun A B : {X // X ∈ F} => BlockRel A.1 B.1) where
  refl A := blockRel_refl A.1
  symm h := blockRel_symm h
  trans {A B C} h₁ h₂ := blockRel_trans hF A.2 B.2 C.2 h₁ h₂

/-- The setoid of blocks of a legal family. -/
def blockSetoid (hF : Legal F) : Setoid {X // X ∈ F} where
  r A B := BlockRel A.1 B.1
  iseqv := blockRel_equivalence hF

/-- A block (equivalence class) is an antichain: two distinct members
of the same block are incomparable. -/
theorem incomp_of_blockRel_of_ne {A B : Set α}
    (h : BlockRel A B) (hne : A ≠ B) : Incomp A B := by
  rcases h with h | h
  · exact absurd h hne
  · exact h

/-- Uniform direction, one side at a time: if `A ⊂ B` and `A'` lies in
`A`'s block, then `A' ⊂ B`.  Indeed `A'` cannot be incomparable with
`B` (that, with `A' ` incomparable with `A`, is the forbidden
configuration), and `B ⊆ A'` would give `A ⊆ A'`. -/
theorem ssubset_of_blockRel_left (hF : Legal F) {A A' B : Set α}
    (hA : A ∈ F) (hA' : A' ∈ F) (hB : B ∈ F)
    (hAA' : BlockRel A' A) (hAB : A ⊂ B) : A' ⊂ B := by
  rcases hAA' with rfl | hinc
  · exact hAB
  -- `A'` is incomparable with `A`, so it must be comparable with `B`.
  have hcomp : A' ⊆ B ∨ B ⊆ A' := by
    by_contra h
    push Not at h
    exact hF.no_forbidden A hA B hB A' hA' hAB ⟨hinc, ⟨h.1, h.2⟩⟩
  rcases hcomp with hsub | hsub
  · refine hsub.ssubset_of_ne fun h => ?_
    -- `A' = B` would give `A ⊆ A'`, contradicting incomparability.
    exact hinc.2 (h ▸ hAB.subset)
  · -- `B ⊆ A'` would give `A ⊆ A'`, again a contradiction.
    exact absurd (hAB.subset.trans hsub) hinc.2

/-- Uniform direction, both sides: if `A ⊂ B`, `A'` is in `A`'s block
and `B'` is in `B`'s block, then `A' ⊂ B'`. -/
theorem ssubset_of_blockRel (hF : Legal F) {A A' B B' : Set α}
    (hA : A ∈ F) (hA' : A' ∈ F) (hB : B ∈ F) (hB' : B' ∈ F)
    (hAA' : BlockRel A' A) (hBB' : BlockRel B' B) (hAB : A ⊂ B) :
    A' ⊂ B' := by
  have h1 : A' ⊂ B := ssubset_of_blockRel_left hF hA hA' hB hAA' hAB
  -- Now move the right-hand representative from `B` to `B'`, using the
  -- same lemma on complements of the roles: `B'` incomparable with
  -- `B` must be comparable with `A'`, and `B' ⊆ A'` would give
  -- `B' ⊆ B` via `A' ⊂ B`... more precisely `A' ⊆ B` and `B' ⊆ A'`
  -- give `B' ⊆ B`, contradicting incomparability of `B'` and `B`.
  rcases hBB' with rfl | hinc
  · exact h1
  have hcomp : A' ⊆ B' ∨ B' ⊆ A' := by
    by_contra h
    push Not at h
    exact hF.no_forbidden A' hA' B hB B' hB' h1 ⟨⟨h.2, h.1⟩, hinc⟩
  rcases hcomp with hsub | hsub
  · refine hsub.ssubset_of_ne fun h => ?_
    exact hinc.1 (h ▸ h1.subset)
  · exact absurd (hsub.trans h1.subset) hinc.1

/-- Two members of different blocks are comparable, in one strict
direction. -/
theorem ssubset_or_ssubset_of_not_blockRel {A B : Set α}
    (h : ¬ BlockRel A B) : A ⊂ B ∨ B ⊂ A := by
  have hne : A ≠ B := fun he => h (Or.inl he)
  have hcomp : A ⊆ B ∨ B ⊆ A := by
    by_contra hc
    push Not at hc
    exact h (Or.inr ⟨hc.1, hc.2⟩)
  rcases hcomp with hsub | hsub
  · exact Or.inl (hsub.ssubset_of_ne hne)
  · exact Or.inr (hsub.ssubset_of_ne (Ne.symm hne))

section BlockOrder

variable (hF : Legal F)

/-- The order on blocks: `x ≤ y` if representatives are in the same
block or the first is a proper subset of the second.  Well-defined by
the uniform-direction lemma. -/
def blockLe : Quotient (blockSetoid hF) → Quotient (blockSetoid hF) → Prop :=
  Quotient.lift₂
    (fun A B : {X // X ∈ F} => BlockRel A.1 B.1 ∨ A.1 ⊂ B.1)
    (by
      intro A B A' B' hA hB
      -- `hA : BlockRel A.1 A'.1`, `hB : BlockRel B.1 B'.1`
      apply propext
      constructor
      · rintro (h | h)
        · exact Or.inl (blockRel_trans hF A'.2 B.2 B'.2
            (blockRel_trans hF A'.2 A.2 B.2 (blockRel_symm hA) h) hB)
        · exact Or.inr (ssubset_of_blockRel hF A.2 A'.2 B.2 B'.2
            (blockRel_symm hA) (blockRel_symm hB) h)
      · rintro (h | h)
        · exact Or.inl (blockRel_trans hF A.2 A'.2 B.2 hA
            (blockRel_trans hF A'.2 B'.2 B.2 h (blockRel_symm hB)))
        · exact Or.inr (ssubset_of_blockRel hF A'.2 A.2 B'.2 B.2
            hA hB h))

theorem blockLe_mk {A B : {X // X ∈ F}} :
    blockLe hF (Quotient.mk (blockSetoid hF) A) (Quotient.mk (blockSetoid hF) B) ↔
      BlockRel A.1 B.1 ∨ A.1 ⊂ B.1 := Iff.rfl

theorem blockLe_refl (x : Quotient (blockSetoid hF)) : blockLe hF x x := by
  induction x using Quotient.inductionOn with
  | _ A => exact Or.inl (blockRel_refl A.1)

theorem blockLe_total (x y : Quotient (blockSetoid hF)) :
    blockLe hF x y ∨ blockLe hF y x := by
  induction x using Quotient.inductionOn with
  | _ A =>
    induction y using Quotient.inductionOn with
    | _ B =>
      by_cases h : BlockRel A.1 B.1
      · exact Or.inl (Or.inl h)
      · rcases ssubset_or_ssubset_of_not_blockRel h with hlt | hlt
        · exact Or.inl (Or.inr hlt)
        · exact Or.inr (Or.inr hlt)

theorem blockLe_trans {x y z : Quotient (blockSetoid hF)}
    (hxy : blockLe hF x y) (hyz : blockLe hF y z) : blockLe hF x z := by
  induction x using Quotient.inductionOn with
  | _ A =>
    induction y using Quotient.inductionOn with
    | _ B =>
      induction z using Quotient.inductionOn with
      | _ C =>
        rcases hxy with hxy | hxy <;> rcases hyz with hyz | hyz
        · exact Or.inl (blockRel_trans hF A.2 B.2 C.2 hxy hyz)
        · exact Or.inr (ssubset_of_blockRel hF B.2 A.2 C.2 C.2
            hxy (blockRel_refl C.1) hyz)
        · exact Or.inr (ssubset_of_blockRel hF A.2 A.2 B.2 C.2
            (blockRel_refl A.1) (blockRel_symm hyz) hxy)
        · exact Or.inr (hxy.trans hyz)

theorem blockLe_antisymm {x y : Quotient (blockSetoid hF)}
    (hxy : blockLe hF x y) (hyx : blockLe hF y x) : x = y := by
  induction x using Quotient.inductionOn with
  | _ A =>
    induction y using Quotient.inductionOn with
    | _ B =>
      apply Quotient.sound
      rcases hxy with hxy | hxy
      · exact hxy
      rcases hyx with hyx | hyx
      · exact blockRel_symm hyx
      · exact absurd (hxy.trans hyx) (lt_irrefl A.1)

/-- Every element of an earlier block is a proper subset of every
element of a later (distinct) block. -/
theorem ssubset_of_blockLe_of_ne {x y : Quotient (blockSetoid hF)}
    (hxy : blockLe hF x y) (hne : x ≠ y)
    {A B : {X // X ∈ F}} (hA : Quotient.mk (blockSetoid hF) A = x)
    (hB : Quotient.mk (blockSetoid hF) B = y) : A.1 ⊂ B.1 := by
  subst hA; subst hB
  rcases hxy with h | h
  · exact absurd (Quotient.sound h) hne
  · exact h

/-- Summary: the blocks of a legal family are linearly ordered by
`blockLe` (reflexive, transitive, antisymmetric, total), each block
is an antichain, and distinct comparable blocks are completely
comparable in the uniform direction. -/
theorem blocks_linearly_ordered :
    (∀ x, blockLe hF x x) ∧
    (∀ x y z, blockLe hF x y → blockLe hF y z → blockLe hF x z) ∧
    (∀ x y, blockLe hF x y → blockLe hF y x → x = y) ∧
    (∀ x y, blockLe hF x y ∨ blockLe hF y x) :=
  ⟨blockLe_refl hF, fun _ _ _ => blockLe_trans hF,
    fun _ _ => blockLe_antisymm hF, blockLe_total hF⟩

end BlockOrder

end StrongLubell
