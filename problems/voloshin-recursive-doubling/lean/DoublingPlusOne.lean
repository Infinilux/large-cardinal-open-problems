/-
Doubling-plus-one preserves Steiner triple systems.

Source: `problems/voloshin-recursive-doubling/paper/ExtendedBicoloring2047.md`,
introduction.  The operation starts with an STS on `X` and a 1-factorization
`(F_x : x ∈ X)` of the complete graph on a disjoint set `Y`; it keeps all old
blocks and adds precisely the blocks `{x, y, z}` for `{y, z} ∈ F_x`.  The paper
notes the result is again an STS: old pairs have their old block, mixed pairs
use the unique incident edge in the corresponding factor, and pairs from `Y`
belong to exactly one factor.  That statement is formalized here, with the
disjoint union of the two point sets encoded as `X ⊕ Y`.

Not formalized: the detachment lemma (§1), the integer criterion (§2), the
order-2047 certificate and chromatic numbers (§3), and the least-order
enumeration (§4).
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Logic.Function.Basic

namespace VoloshinDoubling

/-- A Steiner triple system on `V`: blocks are 3-element sets, and every pair
of distinct points lies in exactly one block. -/
def IsSTS (V : Type*) (blocks : Set (Finset V)) : Prop :=
  (∀ B ∈ blocks, B.card = 3) ∧
    ∀ a b : V, a ≠ b → ∃! B, B ∈ blocks ∧ a ∈ B ∧ b ∈ B

/-- A 1-factorization of the complete graph on `Y`, indexed by `X`: each
`F x` is a perfect matching (2-element edges, every point in exactly one of
them), and every pair of distinct points of `Y` is an edge of exactly one
factor. -/
def IsOneFactorization (X Y : Type*) [DecidableEq Y] (F : X → Set (Finset Y)) : Prop :=
  (∀ x, ∀ e ∈ F x, e.card = 2) ∧
    (∀ x y, ∃! e, e ∈ F x ∧ y ∈ e) ∧
    ∀ y z : Y, y ≠ z → ∃! x, ({y, z} : Finset Y) ∈ F x

/-- The doubled block set on `X ⊕ Y`: old blocks embedded on the left, plus
`{x} ∪ e` (with `x` on the left, `e` on the right) for every edge `e ∈ F x`. -/
def doubledBlocks {X Y : Type*} [DecidableEq X] [DecidableEq Y] (blocks : Set (Finset X))
    (F : X → Set (Finset Y)) : Set (Finset (X ⊕ Y)) :=
  {B | (∃ B₀ ∈ blocks, B = B₀.image Sum.inl) ∨
    ∃ x e, e ∈ F x ∧ B = insert (Sum.inl x) (e.image Sum.inr)}

/-- Membership in a doubled block, spelled out. -/
theorem mem_doubledBlocks {X Y : Type*} [DecidableEq X] [DecidableEq Y] {blocks : Set (Finset X)}
    {F : X → Set (Finset Y)} {B : Finset (X ⊕ Y)} :
    B ∈ doubledBlocks blocks F ↔
      (∃ B₀ ∈ blocks, B = B₀.image Sum.inl) ∨
        ∃ x e, e ∈ F x ∧ B = insert (Sum.inl x) (e.image Sum.inr) :=
  Iff.rfl

/-- The doubling-plus-one operation: an STS on `X` together with a
1-factorization of the complete graph on `Y` indexed by `X` yields an STS
on `X ⊕ Y`. -/
theorem isSTS_doubledBlocks {X Y : Type*} [DecidableEq X] [DecidableEq Y] {blocks : Set (Finset X)}
    {F : X → Set (Finset Y)} (hSTS : IsSTS X blocks)
    (hF : IsOneFactorization X Y F) :
    IsSTS (X ⊕ Y) (doubledBlocks blocks F) := by
  obtain ⟨hcard, hpair⟩ := hSTS
  obtain ⟨hedge, hmatch, hfactor⟩ := hF
  constructor
  · -- Every doubled block has three points.
    rintro B (⟨B₀, hB₀, rfl⟩ | ⟨x, e, he, rfl⟩)
    · rw [Finset.card_image_of_injective _ Sum.inl_injective]
      exact hcard B₀ hB₀
    · have hnot : Sum.inl x ∉ e.image Sum.inr := by
        simp
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_image_of_injective _ Sum.inr_injective, hedge x e he]
  · intro a b hab
    -- A point of the form `Sum.inr y` never lies in an old block, and a new
    -- block contains exactly one point of the form `Sum.inl _`.
    match a, b with
    | Sum.inl a, Sum.inl b =>
      have hab' : a ≠ b := fun h => hab (by rw [h])
      obtain ⟨B₀, ⟨hB₀, haB₀, hbB₀⟩, huniq⟩ := hpair a b hab'
      refine ⟨B₀.image Sum.inl, ⟨Or.inl ⟨B₀, hB₀, rfl⟩, ?_, ?_⟩, ?_⟩
      · exact Finset.mem_image_of_mem _ haB₀
      · exact Finset.mem_image_of_mem _ hbB₀
      · rintro B' ⟨(⟨B₁, hB₁, rfl⟩ | ⟨x, e, -, rfl⟩), ha', hb'⟩
        · rw [Finset.mem_image] at ha' hb'
          obtain ⟨a', ha'₁, ha'₂⟩ := ha'
          obtain ⟨b', hb'₁, hb'₂⟩ := hb'
          have : a' = a := Sum.inl_injective ha'₂
          have : b' = b := Sum.inl_injective hb'₂
          subst this; subst this
          rw [huniq B₁ ⟨hB₁, ha'₁, hb'₁⟩]
        · simp only [Finset.mem_insert, Finset.mem_image] at ha' hb'
          rcases ha' with h | ⟨y, -, hy⟩
          · rcases hb' with h' | ⟨z, -, hz⟩
            · exact absurd (Sum.inl_injective (h.trans h'.symm)) hab'
            · exact absurd hz (by simp)
          · exact absurd hy (by simp)
    | Sum.inr a, Sum.inr b =>
      have hab' : a ≠ b := fun h => hab (by rw [h])
      obtain ⟨x, hx, huniq⟩ := hfactor a b hab'
      refine ⟨insert (Sum.inl x) (({a, b} : Finset Y).image Sum.inr),
        ⟨Or.inr ⟨x, {a, b}, hx, rfl⟩, ?_, ?_⟩, ?_⟩
      · simp
      · simp [hab'.symm]
      · rintro B' ⟨(⟨B₁, -, rfl⟩ | ⟨x', e, he, rfl⟩), ha', hb'⟩
        · rw [Finset.mem_image] at ha'
          obtain ⟨a', -, ha'₂⟩ := ha'
          exact absurd ha'₂ (by simp)
        · simp only [Finset.mem_insert, Finset.mem_image] at ha' hb'
          have hae : a ∈ e := by
            rcases ha' with h | ⟨y, hy, hy'⟩
            · exact absurd h (by simp)
            · rwa [Sum.inr_injective hy'] at hy
          have hbe : b ∈ e := by
            rcases hb' with h | ⟨y, hy, hy'⟩
            · exact absurd h (by simp)
            · rwa [Sum.inr_injective hy'] at hy
          have heq : e = {a, b} := by
            apply Eq.symm
            apply Finset.eq_of_subset_of_card_le _ (le_of_eq ?_)
            · intro y hy
              simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl <;> assumption
            · rw [Finset.card_pair hab', hedge x' e he]
          subst heq
          rw [huniq x' he]
    | Sum.inl a, Sum.inr b =>
      obtain ⟨e, ⟨he, hbe⟩, huniq⟩ := hmatch a b
      refine ⟨insert (Sum.inl a) (e.image Sum.inr),
        ⟨Or.inr ⟨a, e, he, rfl⟩, ?_, ?_⟩, ?_⟩
      · simp
      · simp [hbe]
      · rintro B' ⟨(⟨B₁, -, rfl⟩ | ⟨x', e', he', rfl⟩), ha', hb'⟩
        · rw [Finset.mem_image] at hb'
          obtain ⟨b', -, hb'₂⟩ := hb'
          exact absurd hb'₂ (by simp)
        · simp only [Finset.mem_insert, Finset.mem_image] at ha' hb'
          have hxa : x' = a := by
            rcases ha' with h | ⟨y, -, hy⟩
            · exact (Sum.inl_injective h).symm
            · exact absurd hy (by simp)
          have hbe' : b ∈ e' := by
            rcases hb' with h | ⟨y, hy, hy'⟩
            · exact absurd h (by simp)
            · rwa [Sum.inr_injective hy'] at hy
          subst hxa
          rw [huniq e' ⟨he', hbe'⟩]
    | Sum.inr a, Sum.inl b =>
      obtain ⟨e, ⟨he, hae⟩, huniq⟩ := hmatch b a
      refine ⟨insert (Sum.inl b) (e.image Sum.inr),
        ⟨Or.inr ⟨b, e, he, rfl⟩, ?_, ?_⟩, ?_⟩
      · simp [hae]
      · simp
      · rintro B' ⟨(⟨B₁, -, rfl⟩ | ⟨x', e', he', rfl⟩), ha', hb'⟩
        · rw [Finset.mem_image] at ha'
          obtain ⟨a', -, ha'₂⟩ := ha'
          exact absurd ha'₂ (by simp)
        · simp only [Finset.mem_insert, Finset.mem_image] at ha' hb'
          have hxb : x' = b := by
            rcases hb' with h | ⟨y, -, hy⟩
            · exact (Sum.inl_injective h).symm
            · exact absurd hy (by simp)
          have hae' : a ∈ e' := by
            rcases ha' with h | ⟨y, hy, hy'⟩
            · exact absurd h (by simp)
            · rwa [Sum.inr_injective hy'] at hy
          subst hxb
          rw [huniq e' ⟨he', hae'⟩]

end VoloshinDoubling
