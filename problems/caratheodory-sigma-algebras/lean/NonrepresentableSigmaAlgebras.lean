import Mathlib.Tactic
import Mathlib.MeasureTheory.OuterMeasure.Caratheodory
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A point-separating σ-algebra without singletons is not a Carathéodory class

Formalization of **Theorem 1** in §1 of
`problems/caratheodory-sigma-algebras/paper/NonrepresentableSigmaAlgebras.md`
in Infinilux/xiaoti-kuangzuo:

> Let `X ≠ ∅`, and let `Σ` be a σ-algebra that separates all distinct points
> of `X`, but contains no singleton. Then `Σ` cannot equal `ℳ(μ)` for any
> outer measure `μ`.

Here `ℳ(μ)` is Mathlib's `MeasureTheory.OuterMeasure.caratheodory μ`, the
measurable space of Carathéodory-measurable sets.  Point separation is stated
as: for distinct `x y` there is a measurable set containing exactly one of
them.

The proof follows the paper: singleton outer measures are positive; a finite
sum of singleton outer measures inside a set `B` is at most `μ B` (proved by
induction, splitting `B` along a measurable set that isolates one point from
the finitely many others, instead of the paper's finite partition); hence a
set of finite outer measure is countable; on a countable set every trace is
the trace of a measurable set; so every set is Carathéodory-measurable,
contradicting the absence of singletons.

**Scope.** Only Theorem 1 is formalized.  The concrete product-σ-algebra
counterexample, the local necessary condition, Theorem 2 (universal
completion), its Borel corollary, and the sufficient conditions in §3 are
**not** formalized here.
-/

open MeasureTheory Set

namespace CaratheodorySigmaAlgebras

variable {X : Type*} (m : MeasurableSpace X)

/-- Point separation, in oriented form: for distinct `x y` there is a
measurable set containing `x` but not `y`. -/
theorem exists_measurable_mem_not_mem
    (hsep : ∀ x y : X, x ≠ y → ∃ S : Set X, MeasurableSet[m] S ∧
      ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)))
    {x y : X} (hxy : x ≠ y) :
    ∃ S : Set X, MeasurableSet[m] S ∧ x ∈ S ∧ y ∉ S := by
  obtain ⟨S, hS, h | h⟩ := hsep x y hxy
  · exact ⟨S, hS, h.1, h.2⟩
  · exact ⟨Sᶜ, hS.compl, h.2, by simpa using h.1⟩

/-- **Theorem 1.** A σ-algebra on a nonempty set that separates points but
contains no singleton is not the Carathéodory measurable class of any outer
measure. -/
theorem ne_caratheodory [Nonempty X]
    (hsep : ∀ x y : X, x ≠ y → ∃ S : Set X, MeasurableSet[m] S ∧
      ((x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)))
    (hsingle : ∀ x : X, ¬ MeasurableSet[m] {x})
    (μ : OuterMeasure X) :
    m ≠ μ.caratheodory := by
  classical
  intro h
  -- Measurability in `m` is Carathéodory measurability for `μ`.
  have key : ∀ S : Set X, MeasurableSet[m] S ↔ μ.IsCaratheodory S := by
    intro S
    rw [h]
    exact OuterMeasure.isCaratheodory_iff μ
  -- Singleton outer measures are positive, else the singleton would be
  -- Carathéodory-measurable.
  have hpos : ∀ x : X, 0 < μ {x} := by
    intro x
    rcases eq_zero_or_pos (μ {x}) with h0 | h0
    · exact absurd ((key {x}).2 (μ.isCaratheodory_of_measure_eq_zero h0))
        (hsingle x)
    · exact h0
  -- Finite sums of singleton outer measures inside `B` are at most `μ B`.
  have hsum : ∀ (F : Finset X) (B : Set X), ↑F ⊆ B →
      ∑ x ∈ F, μ {x} ≤ μ B := by
    intro F
    induction F using Finset.induction with
    | empty => intro B _; simp
    | insert a F ha ih =>
      intro B hFB
      -- A measurable set containing `a` and no point of `F`.
      have hex : ∀ y : X, ∃ S : Set X,
          MeasurableSet[m] S ∧ a ∈ S ∧ (y ≠ a → y ∉ S) := by
        intro y
        by_cases hy : y = a
        · exact ⟨univ, MeasurableSet.univ, mem_univ a, fun h => absurd hy h⟩
        · obtain ⟨S, h1, h2, h3⟩ :=
            exists_measurable_mem_not_mem m hsep (Ne.symm hy)
          exact ⟨S, h1, h2, fun _ => h3⟩
      choose S hSmeas haS hyS using hex
      set C : Set X := ⋂ y ∈ F, S y with hCdef
      have hCmeas : MeasurableSet[m] C :=
        MeasurableSet.biInter F.countable_toSet (fun y _ => hSmeas y)
      have haC : a ∈ C :=
        mem_biInter (fun y _ => haS y)
      have hFC : ∀ y ∈ F, y ∉ C := by
        intro y hy hyC
        exact hyS y (fun hya => ha (hya ▸ hy)) (mem_iInter₂.1 hyC y hy)
      have haB : a ∈ B := hFB (by simp)
      have hFsub : ↑F ⊆ B \ C := by
        intro y hy
        exact ⟨hFB (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hy))),
          hFC y (Finset.mem_coe.1 hy)⟩
      calc ∑ x ∈ insert a F, μ {x} = μ {a} + ∑ x ∈ F, μ {x} :=
            Finset.sum_insert ha
        _ ≤ μ (B ∩ C) + μ (B \ C) :=
            add_le_add (measure_mono (singleton_subset_iff.2 ⟨haB, haC⟩))
              (ih (B \ C) hFsub)
        _ = μ B := ((key C).1 hCmeas B).symm
  -- Hence every set of finite outer measure is countable: the singleton
  -- outer measures over it form a finite `ℝ≥0∞` sum with full support.
  have hcount : ∀ B : Set X, μ B ≠ ⊤ → B.Countable := by
    intro B hB
    have htsum : ∑' x : B, μ {(x : X)} ≤ μ B := by
      rw [tsum_eq_iSup_sum]
      apply iSup_le
      intro F
      rw [← Finset.sum_image (s := F) (g := Subtype.val) (f := fun z : X => μ {z})
        (fun x _ y _ hxy => Subtype.ext hxy)]
      exact hsum (F.image Subtype.val) B (by
        intro z hz
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact x.2)
    have hsupp := Summable.countable_support_ennreal
      (ne_top_of_le_ne_top hB htsum)
    have hsupport : Function.support (fun x : B => μ {(x : X)}) = univ := by
      ext x
      simp [Function.support, (hpos x.1).ne']
    rw [hsupport] at hsupp
    exact Set.countable_univ_iff.1 hsupp
  -- On a countable set `B`, every trace `A ∩ B` is the trace of a measurable
  -- set: singletons of `B` are traces, by intersecting separating sets.
  have htrace : ∀ (A B : Set X), B.Countable →
      ∃ C : Set X, MeasurableSet[m] C ∧ A ∩ B = C ∩ B := by
    intro A B hB
    have hpoint : ∀ x ∈ B, ∃ D : Set X, MeasurableSet[m] D ∧ D ∩ B = {x} := by
      intro x hxB
      have hex : ∀ y : X, ∃ S : Set X,
          MeasurableSet[m] S ∧ x ∈ S ∧ (y ≠ x → y ∉ S) := by
        intro y
        by_cases hy : y = x
        · exact ⟨univ, MeasurableSet.univ, mem_univ x, fun h => absurd hy h⟩
        · obtain ⟨S, h1, h2, h3⟩ :=
            exists_measurable_mem_not_mem m hsep (Ne.symm hy)
          exact ⟨S, h1, h2, fun _ => h3⟩
      choose S hSmeas hxS hyS using hex
      refine ⟨⋂ y ∈ B \ {x}, S y, ?_, ?_⟩
      · exact MeasurableSet.biInter (hB.mono sdiff_subset)
          (fun y _ => hSmeas y)
      · ext z
        constructor
        · rintro ⟨hz, hzB⟩
          by_contra hzx
          have hzmem : z ∈ B \ {x} := ⟨hzB, by simpa using hzx⟩
          exact hyS z (by simpa using hzx) (mem_iInter₂.1 hz z hzmem)
        · intro hz
          rw [mem_singleton_iff] at hz
          subst hz
          exact ⟨mem_biInter (fun y _ => hxS y), hxB⟩
    have hexD : ∀ x : X, ∃ D : Set X,
        MeasurableSet[m] D ∧ (x ∈ B → D ∩ B = {x}) := by
      intro x
      by_cases hx : x ∈ B
      · obtain ⟨D, h1, h2⟩ := hpoint x hx
        exact ⟨D, h1, fun _ => h2⟩
      · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hx⟩
    choose D hDmeas hD using hexD
    refine ⟨⋃ x ∈ A ∩ B, D x, ?_, ?_⟩
    · exact MeasurableSet.biUnion (hB.mono inter_subset_right)
        (fun x _ => hDmeas x)
    · ext z
      constructor
      · intro hz
        refine ⟨mem_biUnion hz ?_, hz.2⟩
        have hzz : z ∈ D z ∩ B := by
          rw [hD z hz.2]
          exact mem_singleton z
        exact hzz.1
      · rintro ⟨hz, hzB⟩
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
        have : z ∈ D x ∩ B := ⟨hzx, hzB⟩
        rw [hD x hx.2] at this
        rw [mem_singleton_iff] at this
        exact this ▸ hx
  -- Therefore every set is Carathéodory-measurable.
  have hall : ∀ A : Set X, μ.IsCaratheodory A := by
    intro A B
    by_cases hB : μ B = ⊤
    · have hle := measure_le_inter_add_sdiff μ B A
      rw [hB] at hle
      rw [hB]
      exact (top_unique hle).symm
    · obtain ⟨C, hCmeas, hCB⟩ := htrace A B (hcount B hB)
      have h1 : B ∩ A = B ∩ C := by rw [inter_comm B A, inter_comm B C]; exact hCB
      have h2 : B \ A = B \ C := by
        ext z
        simp only [mem_sdiff]
        constructor
        · rintro ⟨hzB, hzA⟩
          refine ⟨hzB, fun hzC => hzA ?_⟩
          have : z ∈ C ∩ B := ⟨hzC, hzB⟩
          rw [← hCB] at this
          exact this.1
        · rintro ⟨hzB, hzC⟩
          refine ⟨hzB, fun hzA => hzC ?_⟩
          have : z ∈ A ∩ B := ⟨hzA, hzB⟩
          rw [hCB] at this
          exact this.1
      rw [h1, h2]
      exact (key C).1 hCmeas B
  -- In particular a singleton is measurable, contradiction.
  obtain ⟨x⟩ := ‹Nonempty X›
  exact hsingle x ((key {x}).2 (hall {x}))

end CaratheodorySigmaAlgebras
