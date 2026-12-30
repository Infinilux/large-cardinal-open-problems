import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Galvin failure spectrum: the general filter lemma

Formalization of the "General filter lemma" in
`problems/galvin-failure-short-cofinality-closure/paper/PaperProof.md`
in Infinilux/xiaoti-kuangzuo.

The paper states: let `κ` be an infinite regular cardinal and `F` a
proper filter on `κ` containing every end segment `[i, κ)`.  A bad
family is `A ⊆ F` such that `⋂ B ∉ F` for every `B ⊆ A` of
cardinality `κ`.  If `μ > κ` is a limit cardinal of cofinality
`θ ≤ κ` and there is a bad family of cardinality `σ` for a cofinal
collection of cardinals `σ < μ`, then there is a bad family of
cardinality exactly `μ`.

Formalized here in the equivalent sequence form used in the paper's
proof: the cofinal collection is presented as a family `σ : ι → Cardinal`
with `#ι ≤ κ` (so `θ = #ι`), `κ ≤ σ i < μ` (discarding the finitely
many small values, as the paper does), strictly cofinal in `μ`
(equivalent to cofinality when `μ` is a limit cardinal), each `σ i`
realized by a bad family.  The cardinal `κ` as an ordered set is
presented abstractly as a linear order `α` with `#α = κ` and every
initial segment `Set.Iic a` of cardinality `< κ` (e.g. the initial
ordinal of `κ`); end segments are `Set.Ici a`.

Both cases of the proof are formalized: `#ι < κ` by a plain union and
regularity pigeonhole, and `#ι = κ` by truncating the `i`-th family
with the end segment at the `i`-th point of `α`, retaining
cardinalities because each truncation fiber has size `< κ`, and
splitting a `κ`-sized subfamily according to whether its least
indices are bounded in `α`.

Not formalized: the application to the club filter on `ω₁` and the
source question about the Galvin number.
-/

open Cardinal Filter Set

universe u

namespace GalvinFilter

variable {α ι : Type u} [LinearOrder α] {κ μ : Cardinal.{u}} {F : Filter α}

/-- A bad family for the filter `F` at `κ`: a family of members of `F`
every `κ`-sized subfamily of which has intersection outside `F`. -/
def IsBad (F : Filter α) (κ : Cardinal.{u}) (A : Set (Set α)) : Prop :=
  (∀ C ∈ A, C ∈ F) ∧ ∀ B ⊆ A, #B = κ → ⋂₀ B ∉ F

/-- Every set of cardinality at least `c` has a subset of cardinality
exactly `c`. -/
theorem exists_subset_mk_eq {β : Type u} {s : Set β} {c : Cardinal.{u}}
    (h : c ≤ #s) : ∃ t ⊆ s, #t = c := by
  have hc : #(c.ord.ToType) = c := by
    rw [Cardinal.mk_toType, Cardinal.card_ord]
  obtain ⟨f⟩ : Nonempty (c.ord.ToType ↪ s) := by
    rw [← Cardinal.le_def, hc]; exact h
  refine ⟨Subtype.val '' Set.range f, ?_, ?_⟩
  · rintro x ⟨⟨y, hy⟩, -, rfl⟩; exact hy
  · rw [Cardinal.mk_image_eq Subtype.val_injective,
      Cardinal.mk_range_eq f f.injective, hc]

/-- Badness applies to subfamilies of cardinality at least `κ`, not
just exactly `κ`: pass to a `κ`-sized sub-subfamily, whose
intersection is larger. -/
theorem IsBad.sInter_not_mem_of_le {A B : Set (Set α)} (hA : IsBad F κ A)
    (hB : B ⊆ A) (hcard : κ ≤ #B) : ⋂₀ B ∉ F := by
  obtain ⟨t, htB, htcard⟩ := exists_subset_mk_eq hcard
  intro hmem
  exact hA.2 t (htB.trans hB) htcard (F.sets_of_superset hmem (sInter_subset_sInter htB))

/-- If some piece of a union meets `B` in at least `κ` members and
every piece is bad, then `⋂₀ B ∉ F`. -/
theorem sInter_not_mem_of_exists_le_mk_inter {A : ι → Set (Set α)}
    {B : Set (Set α)} (hbad : ∀ i, IsBad F κ (A i))
    (h : ∃ i, κ ≤ #↥(B ∩ A i)) : ⋂₀ B ∉ F := by
  obtain ⟨i, hi⟩ := h
  intro hmem
  exact (hbad i).sInter_not_mem_of_le Set.inter_subset_right hi
    (F.sets_of_superset hmem (sInter_subset_sInter Set.inter_subset_left))

/-- Regularity pigeonhole: a `κ`-sized `B` covered by fewer than `κ`
pieces meets some piece in at least `κ` members. -/
theorem exists_le_mk_inter_of_mk_lt (hκ : κ.IsRegular) (hι : #ι < κ)
    {A : ι → Set (Set α)} {B : Set (Set α)} (hB : B ⊆ ⋃ i, A i)
    (hcard : #B = κ) : ∃ i, κ ≤ #↥(B ∩ A i) := by
  by_contra h
  push Not at h
  have hB' : B = ⋃ i, B ∩ A i := by
    rw [← Set.inter_iUnion, Set.inter_eq_left.mpr hB]
  have hlt : #(⋃ i, B ∩ A i) < κ :=
    (card_iUnion_lt_iff_forall_of_isRegular hκ hι).mpr h
  rw [← hB', hcard] at hlt
  exact lt_irrefl _ hlt

/-- The union of bad families of strictly cofinal sizes `σ i < μ`,
indexed by at most `κ` indices, has cardinality exactly `μ`. -/
theorem mk_iUnion_eq_of_cofinal (hκ : κ.IsRegular) (hκμ : κ < μ)
    (hι : #ι ≤ κ) {σ : ι → Cardinal.{u}} (hσlt : ∀ i, σ i < μ)
    (hcof : ∀ ν < μ, ∃ i, ν < σ i)
    {A : ι → Set (Set α)} (hsize : ∀ i, #(A i) = σ i) :
    #(⋃ i, A i) = μ := by
  obtain ⟨i₀, -⟩ := hcof κ hκμ
  haveI : Nonempty ι := ⟨i₀⟩
  apply le_antisymm
  · calc #(⋃ i, A i) ≤ #ι * ⨆ i, #(A i) := Cardinal.mk_iUnion_le A
      _ ≤ κ * μ := by
          apply mul_le_mul' hι
          apply ciSup_le
          intro i; rw [hsize i]; exact (hσlt i).le
      _ = μ := Cardinal.mul_eq_right (hκ.aleph0_le.trans hκμ.le) hκμ.le
          (ne_of_gt hκ.pos)
  · by_contra hlt
    push Not at hlt
    obtain ⟨i, hi⟩ := hcof _ hlt
    have hle : #(A i) ≤ #(⋃ i, A i) :=
      Cardinal.mk_le_mk_of_subset (Set.subset_iUnion A i)
    rw [hsize i] at hle
    exact not_lt.mpr hle hi

/-- Truncating a bad family by an end segment in `F` keeps it bad. -/
theorem IsBad.truncate {A : Set (Set α)} (hA : IsBad F κ A) {a : α}
    (htail : Set.Ici a ∈ F) :
    IsBad F κ ((fun C => C ∩ Set.Ici a) '' A) := by
  constructor
  · rintro _ ⟨C, hC, rfl⟩
    exact F.inter_mem (hA.1 C hC) htail
  · intro B' hB' hcard hmem
    -- Choose one original representative for each truncated member.
    have hrep : ∀ C' : B', ∃ C, C ∈ A ∧ C ∩ Set.Ici a = C'.1 := by
      intro C'
      obtain ⟨C, hC, hC'⟩ := hB' C'.2
      exact ⟨C, hC, hC'⟩
    choose rep hrep_mem hrep_eq using hrep
    have hinj : Function.Injective rep := by
      intro x y hxy
      apply Subtype.ext
      rw [← hrep_eq x, ← hrep_eq y, hxy]
    -- The representatives form a `κ`-sized subfamily of `A` whose
    -- intersection contains `⋂₀ B'`.
    apply hA.2 (Set.range rep) (by rintro _ ⟨C', rfl⟩; exact hrep_mem C')
      (by rw [Cardinal.mk_range_eq rep hinj]; exact hcard)
    apply F.sets_of_superset hmem
    intro x hx
    simp only [Set.mem_sInter] at hx ⊢
    rintro _ ⟨C', rfl⟩
    have hxC' : x ∈ C'.1 := hx C'.1 C'.2
    rw [← hrep_eq C'] at hxC'
    exact hxC'.1

/-- Truncation by an end segment retains the cardinality of a bad
family of size at least `κ`: each fiber has size `< κ`, since `κ`
members with the same truncation would have intersection containing
that truncation, a member of `F`. -/
theorem mk_truncate_eq (hκ : κ.IsRegular) {A : Set (Set α)}
    (hA : IsBad F κ A) (hsize : κ ≤ #A) {a : α} (htail : Set.Ici a ∈ F) :
    #((fun C => C ∩ Set.Ici a) '' A) = #A := by
  set A' := (fun C => C ∩ Set.Ici a) '' A with hA'def
  apply le_antisymm (Cardinal.mk_image_le)
  -- Every fiber of the truncation map has size `< κ`.
  have hfiber : ∀ C' : Set α, #{C ∈ A | C ∩ Set.Ici a = C'} < κ := by
    intro C'
    by_contra hge
    push Not at hge
    obtain ⟨t, ht, htcard⟩ := exists_subset_mk_eq hge
    -- `C'` lies in `F`, being a truncation of a member of `A`.
    have hC'F : C' ∈ F := by
      obtain ⟨C, hC⟩ : ∃ C, C ∈ t := by
        by_contra hempty
        push Not at hempty
        rw [Set.eq_empty_of_forall_notMem hempty] at htcard
        simp at htcard
        exact absurd htcard.symm (ne_of_gt hκ.pos)
      have hCmem : C ∈ A ∧ C ∩ Set.Ici a = C' := ht hC
      rw [← hCmem.2]
      exact F.inter_mem (hA.1 C hCmem.1) htail
    apply hA.2 t (fun C hC => (ht hC).1) htcard
    apply F.sets_of_superset hC'F
    intro x hx
    simp only [Set.mem_sInter]
    intro C hC
    have hCeq : C ∩ Set.Ici a = C' := (ht hC).2
    rw [← hCeq] at hx
    exact hx.1
  -- `A` is covered by the fibers over `A'`.
  have hcover : A = ⋃ C' ∈ A', {C ∈ A | C ∩ Set.Ici a = C'} := by
    ext C
    constructor
    · intro hC
      exact Set.mem_biUnion ⟨C, hC, rfl⟩ ⟨hC, rfl⟩
    · intro hC
      obtain ⟨C', -, hCmem⟩ := Set.mem_iUnion₂.mp hC
      exact hCmem.1
  by_cases hsmall : #A' < κ
  · -- Fewer than `κ` fibers of size `< κ` cover `A`, so `#A < κ`,
    -- contradicting `κ ≤ #A`.
    have hlt : #A < κ := by
      rw [hcover, Set.biUnion_eq_iUnion]
      exact (card_iUnion_lt_iff_forall_of_isRegular hκ hsmall).mpr
        (fun C' => hfiber C'.1)
    exact absurd (hsize.trans_lt hlt) (lt_irrefl κ)
  · -- Otherwise `#A ≤ #A' * κ = #A'`.
    push Not at hsmall
    have hAne : A.Nonempty := by
      have hpos : 0 < #A := hκ.pos.trans_le hsize
      obtain ⟨C⟩ := Cardinal.mk_ne_zero_iff.mp hpos.ne'
      exact ⟨C.1, C.2⟩
    obtain ⟨C, hC⟩ := hAne
    haveI : Nonempty A' := ⟨⟨C ∩ Set.Ici a, C, hC, rfl⟩⟩
    calc #A ≤ #A' * κ := by
            rw [hcover]
            refine (Cardinal.mk_biUnion_le _ _).trans ?_
            apply mul_le_mul' le_rfl
            exact ciSup_le (fun C' => (hfiber C'.1).le)
      _ = #A' := Cardinal.mul_eq_left (hκ.aleph0_le.trans hsmall) hsmall
            (ne_of_gt hκ.pos)

/-- **General filter lemma.**  Let `κ` be an infinite regular cardinal,
presented as a linear order `α` with `#α = κ` and all initial segments
of size `< κ`, and let `F` be a proper filter on `α` containing every
end segment.  If bad families exist in strictly cofinal sizes below
`μ > κ`, with at most `κ` many sizes needed, then there is a bad
family of cardinality exactly `μ`. -/
theorem exists_isBad_mk_eq (hκ : κ.IsRegular) (hα : #α = κ)
    (hinit : ∀ a : α, #(Set.Iic a) < κ) [NeBot F]
    (htail : ∀ a : α, Set.Ici a ∈ F) (hκμ : κ < μ)
    (hι : #ι ≤ κ) {σ : ι → Cardinal.{u}} (hσge : ∀ i, κ ≤ σ i)
    (hσlt : ∀ i, σ i < μ) (hcof : ∀ ν < μ, ∃ i, ν < σ i)
    {A : ι → Set (Set α)} (hbad : ∀ i, IsBad F κ (A i))
    (hsize : ∀ i, #(A i) = σ i) :
    ∃ A₀ : Set (Set α), IsBad F κ A₀ ∧ #A₀ = μ := by
  rcases eq_or_lt_of_le hι with hιeq | hιlt
  · -- Case `#ι = κ`: truncate the `i`-th family by the end segment at
    -- the `i`-th point of `α`.
    obtain ⟨e⟩ : Nonempty (ι ≃ α) := Cardinal.eq.mp (hιeq.trans hα.symm)
    set A' : ι → Set (Set α) :=
      fun i => (fun C => C ∩ Set.Ici (e i)) '' A i with hA'def
    have hbad' : ∀ i, IsBad F κ (A' i) :=
      fun i => (hbad i).truncate (htail (e i))
    have hsize' : ∀ i, #(A' i) = σ i := by
      intro i
      rw [hA'def]
      simp only []
      rw [mk_truncate_eq hκ (hbad i) (by rw [hsize i]; exact hσge i) (htail (e i)),
        hsize i]
    refine ⟨⋃ i, A' i, ⟨?_, ?_⟩,
      mk_iUnion_eq_of_cofinal hκ hκμ hι hσlt hcof hsize'⟩
    · intro C hC
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hC
      exact (hbad' i).1 C hi
    · intro B hB hcard
      -- Choose a least index for each member of `B`.
      have hchoice : ∀ C : B, ∃ i, C.1 ∈ A' i := by
        intro C
        exact Set.mem_iUnion.mp (hB C.2)
      choose idx hidx using hchoice
      by_cases hbounded : ∃ a : α, ∀ C : B, e (idx C) ≤ a
      · -- Bounded indices: fewer than `κ` indices occur, so regularity
        -- pigeonhole applies over the bounded index subtype.
        obtain ⟨a, ha⟩ := hbounded
        have hsub : B ⊆ ⋃ i : {i // e i ≤ a}, A' i.1 := by
          intro C hC
          exact Set.mem_iUnion.mpr ⟨⟨idx ⟨C, hC⟩, ha ⟨C, hC⟩⟩, hidx ⟨C, hC⟩⟩
        have hindex_lt : #{i // e i ≤ a} < κ := by
          apply lt_of_le_of_lt _ (hinit a)
          apply Cardinal.mk_le_of_injective (f := fun i : {i // e i ≤ a} =>
            (⟨e i.1, i.2⟩ : Set.Iic a))
          intro i j hij
          apply Subtype.ext
          apply e.injective
          exact Subtype.ext_iff.mp hij
        obtain ⟨i, hi⟩ := exists_le_mk_inter_of_mk_lt hκ hindex_lt hsub hcard
        exact sInter_not_mem_of_exists_le_mk_inter (fun i => hbad' i.1) ⟨i, hi⟩
      · -- Unbounded indices: every point is excluded by some member,
        -- so `⋂₀ B = ∅ ∉ F`.
        push Not at hbounded
        have hempty : ⋂₀ B = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨C, hC⟩ := hbounded x
          have hxC : x ∈ C.1 := by
            have := hx
            simp only [Set.mem_sInter] at this
            exact this C.1 C.2
          obtain ⟨D, hD, hDeq⟩ := hidx C
          rw [← hDeq] at hxC
          exact not_lt.mpr hxC.2 hC
        rw [hempty]
        exact F.empty_notMem
  · -- Case `#ι < κ`: plain union, regularity pigeonhole.
    refine ⟨⋃ i, A i, ⟨?_, ?_⟩,
      mk_iUnion_eq_of_cofinal hκ hκμ hι hσlt hcof hsize⟩
    · intro C hC
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hC
      exact (hbad i).1 C hi
    · intro B hB hcard
      exact sInter_not_mem_of_exists_le_mk_inter hbad
        (exists_le_mk_inter_of_mk_lt hκ hιlt hB hcard)

end GalvinFilter
