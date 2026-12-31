/-
Formalization of one sub-result from
`adjacent-math/reversible-critical-set/paper/QuadraticExponentAndKernelLowerBound.md`:
the Set Cover gadget of Section 2 and its correctness equivalence.

What is formalized
------------------
The construction of Section 2, with the graph modelled by explicit neighbour
finsets (no `SimpleGraph` wrapper): vertices are `Fin M ⊕ A ⊕ U` — `M` common
roots, one candidate vertex per set `a : A` with `inc a : Finset U`, one element
vertex per `u : U`.  Edges: every root adjacent to every candidate; candidate
`a` adjacent to element `u` iff `u ∈ inc a`.  Thresholds as in the paper:
`f root = d root + 1`, `f candidate = M`, `f element = 1`, under the paper's
hypothesis `|inc a| < M` for all `a` (there `M = 1 + max |A|`).
A set `S` is critical in the paper's sense:
`|N(v) ∩ S| ≥ f(v)` for `v ∉ S` and `|N(v) ∩ S| ≥ d(v) - f(v) + 1` for
`v ∈ S` (the latter written without truncated subtraction as
`d(v) + 1 ≤ f(v) + |N(v) ∩ S|`).

Main results (`critical_iff`): assuming every element lies in some `inc a`,
there is a critical set of size `≤ M + b` iff there is a cover `C` of `U` with
`|C| ≤ b`.  The two directions are proved separately, as in the paper:
roots are forced into every critical set, candidates are stable regardless of
selection once the roots are in, and the selected candidates of a critical set
cover `U` (an unselected element needs a selected neighbouring candidate; a
selected element, threshold one, forces all its neighbouring candidates in).

What is not formalized
----------------------
Everything else in the paper: the `2^{O(k²)}` algorithm (§1), the ETH lower
bound (§3), the kernel/compression lower bound (§4), the approximation
transfer (§5), and the dynamical characterization of critical sets quoted in
the introduction (criticality is taken here in its stated static form).
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

namespace ReversibleCriticalSet

open Finset

variable {A U : Type*} [Fintype A] [DecidableEq A] [DecidableEq U]
variable {M : ℕ} (inc : A → Finset U)

/-- Vertices of the Section 2 gadget: roots, candidates, elements. -/
abbrev V (M : ℕ) (A U : Type*) := Fin M ⊕ A ⊕ U

/-- Neighbour finsets of the gadget graph. -/
def nbrs (v : V M A U) : Finset (V M A U) :=
  match v with
  | .inl _ => univ.image (Sum.inr ∘ Sum.inl)
  | .inr (.inl a) =>
      univ.image Sum.inl ∪ (inc a).image (Sum.inr ∘ Sum.inr)
  | .inr (.inr u) =>
      (univ.filter fun a => u ∈ inc a).image (Sum.inr ∘ Sum.inl)

/-- Thresholds of the gadget: `d + 1` on roots, `M` on candidates, `1` on
elements. -/
def thr : V M A U → ℕ
  | .inl _ => Fintype.card A + 1
  | .inr (.inl _) => M
  | .inr (.inr _) => 1

/-- Critical set in the static form stated in the paper's introduction. -/
def Critical (S : Finset (V M A U)) : Prop :=
  (∀ v ∉ S, thr (M := M) v ≤ (nbrs inc v ∩ S).card) ∧
  (∀ v ∈ S, (nbrs inc v).card + 1 ≤ thr (M := M) v + (nbrs inc v ∩ S).card)

/-- The root vertices, as a finset. -/
def roots : Finset (V M A U) := univ.image Sum.inl

/-- The candidate vertices indexed by `C`, as a finset. -/
def cands (C : Finset A) : Finset (V M A U) := C.image (Sum.inr ∘ Sum.inl)

@[simp] lemma card_roots : (roots (M := M) (A := A) (U := U)).card = M := by
  rw [roots, card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_fin]

@[simp] lemma card_cands (C : Finset A) : (cands (M := M) (U := U) C).card = C.card := by
  apply Finset.card_image_of_injective
  intro x y h
  exact Sum.inl_injective (Sum.inr_injective h)

lemma roots_disjoint_cands (C : Finset A) :
    Disjoint (roots (M := M) (A := A) (U := U)) (cands (M := M) (U := U) C) := by
  rw [Finset.disjoint_left]
  rintro v hv hv'
  simp only [roots, cands, mem_image, mem_univ, true_and, Function.comp_apply] at hv hv'
  obtain ⟨r, rfl⟩ := hv
  obtain ⟨a, -, h⟩ := hv'
  exact absurd h (by simp)

/-- Roots are forced: every critical set contains all roots, since a root
outside `S` would need `|A| + 1` selected neighbours among the `|A|`
candidates. -/
lemma roots_subset_of_critical {S : Finset (V M A U)} (hS : Critical inc S) :
    roots (M := M) (A := A) (U := U) ⊆ S := by
  intro v hv
  simp only [roots, mem_image, mem_univ, true_and] at hv
  obtain ⟨r, rfl⟩ := hv
  by_contra hr
  have h := hS.1 _ hr
  have hle : (nbrs inc (Sum.inl r) ∩ S).card ≤ Fintype.card A := by
    calc (nbrs inc (Sum.inl r) ∩ S).card
        ≤ (nbrs inc (Sum.inl r)).card := card_le_card inter_subset_left
      _ = Fintype.card A := by
          rw [nbrs, card_image_of_injective _
            (Sum.inr_injective.comp Sum.inl_injective), card_univ]
  simp only [thr] at h
  omega

/-- Candidates are stable regardless of selection once the roots are in:
unselected, the `M` selected roots meet the threshold `M`; selected, at most
`|inc a| < M` neighbours are unselected. -/
lemma candidate_ok (hM : ∀ a, (inc a).card < M) {S : Finset (V M A U)}
    (hroots : roots (M := M) (A := A) (U := U) ⊆ S) (a : A) :
    ((Sum.inr (Sum.inl a) : V M A U) ∉ S →
      thr (M := M) (Sum.inr (Sum.inl a) : V M A U) ≤
        (nbrs inc (Sum.inr (Sum.inl a) : V M A U) ∩ S).card) ∧
    ((Sum.inr (Sum.inl a) : V M A U) ∈ S →
      (nbrs inc (Sum.inr (Sum.inl a) : V M A U)).card + 1 ≤
        thr (M := M) (Sum.inr (Sum.inl a) : V M A U) +
          (nbrs inc (Sum.inr (Sum.inl a) : V M A U) ∩ S).card) := by
  have hsub : roots (M := M) (A := A) (U := U) ⊆
      nbrs inc (Sum.inr (Sum.inl a)) ∩ S := by
    intro v hv
    simp only [roots, mem_image, mem_univ, true_and] at hv
    obtain ⟨r, rfl⟩ := hv
    exact mem_inter.mpr ⟨by simp [nbrs], hroots (by simp [roots])⟩
  have hcard : M ≤ (nbrs inc (Sum.inr (Sum.inl a)) ∩ S).card := by
    calc M = (roots (M := M) (A := A) (U := U)).card := card_roots.symm
      _ ≤ _ := card_le_card hsub
  have hdeg : (nbrs inc (Sum.inr (Sum.inl a) : V M A U)).card ≤ M + (inc a).card := by
    calc (nbrs inc (Sum.inr (Sum.inl a) : V M A U)).card
        ≤ (univ.image (Sum.inl : Fin M → V M A U)).card +
            ((inc a).image (Sum.inr ∘ Sum.inr)).card :=
          card_union_le _ _
      _ ≤ M + (inc a).card := by
          gcongr
          · rw [card_image_of_injective _ Sum.inl_injective, card_univ,
              Fintype.card_fin]
          · exact card_image_le
  constructor
  · intro _
    simpa [thr] using hcard
  · intro _
    simp only [thr]
    have := hM a
    omega

/-- Forward direction: the selected candidates of a critical set of size
`≤ M + b` cover `U` and number at most `b`. -/
theorem cover_of_critical (hcov : ∀ u, ∃ a, u ∈ inc a)
    {S : Finset (V M A U)} (hS : Critical inc S) {b : ℕ}
    (hsize : S.card ≤ M + b) :
    ∃ C : Finset A, C.card ≤ b ∧ ∀ u, ∃ a ∈ C, u ∈ inc a := by
  refine ⟨univ.filter fun a => Sum.inr (Sum.inl a) ∈ S, ?_, ?_⟩
  · -- `roots ∪ cands C ⊆ S`, disjoint, so `M + |C| ≤ |S| ≤ M + b`.
    have hsub : roots (M := M) (A := A) (U := U) ∪
        cands (M := M) (U := U) (univ.filter fun a => Sum.inr (Sum.inl a) ∈ S) ⊆ S := by
      apply union_subset (roots_subset_of_critical inc hS)
      intro v hv
      simp only [cands, mem_image, mem_filter, mem_univ, true_and,
        Function.comp_apply] at hv
      obtain ⟨a, ha, rfl⟩ := hv
      exact ha
    have hcard := card_le_card hsub
    rw [card_union_of_disjoint (roots_disjoint_cands _), card_roots, card_cands] at hcard
    omega
  · intro u
    by_cases hu : Sum.inr (Sum.inr u) ∈ S
    · -- Selected element, threshold one: all neighbouring candidates are in.
      obtain ⟨a, ha⟩ := hcov u
      have h := hS.2 _ hu
      simp only [thr] at h
      have heq : nbrs inc (Sum.inr (Sum.inr u)) ∩ S =
          nbrs inc (Sum.inr (Sum.inr u)) :=
        eq_of_subset_of_card_le inter_subset_left (by omega)
      have hmem : (Sum.inr (Sum.inl a) : V M A U) ∈ nbrs inc (Sum.inr (Sum.inr u) : V M A U) := by
        simp [nbrs, ha]
      have haS : Sum.inr (Sum.inl a) ∈ S := (mem_inter.mp (heq ▸ hmem)).2
      exact ⟨a, by simp [haS], ha⟩
    · -- Unselected element needs a selected neighbouring candidate.
      have h := hS.1 _ hu
      simp only [thr] at h
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 <
        (nbrs inc (Sum.inr (Sum.inr u)) ∩ S).card)
      rw [mem_inter] at hv
      simp only [nbrs, mem_image, mem_filter, mem_univ, true_and,
        Function.comp_apply] at hv
      obtain ⟨⟨a, ha, rfl⟩, haS⟩ := hv
      exact ⟨a, by simp [haS], ha⟩

/-- Backward direction: roots together with the candidates of a cover `C`
form a critical set of size `M + |C|`. -/
theorem critical_of_cover (hM : ∀ a, (inc a).card < M)
    {C : Finset A} (hC : ∀ u, ∃ a ∈ C, u ∈ inc a) :
    Critical inc (roots (M := M) (A := A) (U := U) ∪ cands (M := M) (U := U) C) ∧
    (roots (M := M) (A := A) (U := U) ∪ cands (M := M) (U := U) C).card = M + C.card := by
  set S := roots (M := M) (A := A) (U := U) ∪ cands (M := M) (U := U) C with hSdef
  have hroots : roots (M := M) (A := A) (U := U) ⊆ S := subset_union_left
  refine ⟨⟨?_, ?_⟩, by rw [card_union_of_disjoint (roots_disjoint_cands C),
    card_roots, card_cands]⟩
  · rintro (r | a | u) hv
    · exact absurd (hroots (by simp [roots])) hv
    · exact (candidate_ok inc hM hroots a).1 hv
    · -- Unselected element: some covering candidate is a selected neighbour.
      obtain ⟨a, haC, hau⟩ := hC u
      have hmem : Sum.inr (Sum.inl a) ∈ nbrs inc (Sum.inr (Sum.inr u)) ∩ S := by
        refine mem_inter.mpr ⟨by simp [nbrs, hau], ?_⟩
        apply mem_union_right
        simp [cands, haC]
      have hpos : 0 < (nbrs inc (Sum.inr (Sum.inr u)) ∩ S).card :=
        card_pos.mpr ⟨_, hmem⟩
      simpa [thr] using hpos
  · rintro (r | a | u) hv
    · -- Selected root: threshold is `d + 1`, so the inequality is automatic.
      have hdeg : (nbrs inc (Sum.inl r)).card = Fintype.card A := by
        rw [nbrs, card_image_of_injective _
          (Sum.inr_injective.comp Sum.inl_injective), card_univ]
      simp only [thr]
      omega
    · exact (candidate_ok inc hM hroots a).2 hv
    · -- No element vertex is in `S`.
      simp only [hSdef, roots, cands, mem_union, mem_image, mem_univ, true_and,
        Function.comp_apply] at hv
      rcases hv with ⟨r, h⟩ | ⟨a, -, h⟩ <;> simp at h

/-- Section 2 equivalence: a critical set of size `≤ M + b` exists iff a
cover of `U` of size `≤ b` exists. -/
theorem critical_iff (hM : ∀ a, (inc a).card < M)
    (hcov : ∀ u, ∃ a, u ∈ inc a) (b : ℕ) :
    (∃ S : Finset (V M A U), Critical inc S ∧ S.card ≤ M + b) ↔
    (∃ C : Finset A, C.card ≤ b ∧ ∀ u, ∃ a ∈ C, u ∈ inc a) := by
  constructor
  · rintro ⟨S, hS, hsize⟩
    exact cover_of_critical inc hcov hS hsize
  · rintro ⟨C, hcard, hC⟩
    obtain ⟨hcrit, hsize⟩ := critical_of_cover inc hM hC
    exact ⟨_, hcrit, by omega⟩

end ReversibleCriticalSet
