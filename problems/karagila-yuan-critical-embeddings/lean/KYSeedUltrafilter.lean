import KYDerivedSeedSet
import GroundActualChoice

/-! Real seed sets decide internal relative complements of subsets of the
index. The subset hypothesis must not be dropped: a non-subset containing
the entire index and an outside point need not be measured at all. -/

namespace KYGroundModel
open KaragilaYuan InternalLos
open UniformSupportChoice.ActualNameBridge
universe u v

def relativeComplementFormula : Formula 3 :=
  Formula.all ((Formula.mem 0 1).iff ((Formula.mem 0 2).and (.not (.mem 0 3))))

theorem realize_relativeComplement {A : Type*} (R : A → A → Prop) (B I X : A) :
    realize R relativeComplementFormula (vec3 B I X) ↔
      ∀ z, R z B ↔ R z I ∧ ¬ R z X := by
  simp only [relativeComplementFormula, realize_all, realize_iff, realize]
  rfl

def emptyFormula : Formula 1 :=
  Formula.all (.not (.mem 0 1))

theorem realize_emptyFormula {A : Type*} (R : A → A → Prop) (z : A) :
    realize R emptyFormula (extend z emptyEnv) ↔ ∀ x, ¬ R x z := by
  simp only [emptyFormula, realize_all, realize]
  rfl

variable {P : Type u} {G : Type v} [Group G] [MulAction G P]

/-- Derive nontriviality and relative-complement decisions for the actual
internal derived seed set, using ordinary first-order elementarity and
the internal power set criterion. -/
theorem derivedSeed_subset_decide
    (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    {I : Type*} (idx : I → ZFSet.{u})
    (U index empty : WType V (acceptable H) F) (hEmpty : empty.1 = ∅)
    (idx_eq : ∀ x : WType V (acceptable H) F, WMem x index ↔ ∃ i, idx i = x.val)
    {N : Type*} (R : N → N → Prop)
    (j : WType V (acceptable H) F → N) (seed : N) (seedIndex : R seed (j index))
    (elementary : ∀ {n} (φ : Formula n) (ρ : Fin n → WType V (acceptable H) F),
      realize R φ (fun i => j (ρ i)) ↔ realize WMem φ ρ)
    (power : WType V (acceptable H) F)
    (power_spec : ∀ A : WType V (acceptable H) F, WMem A power ↔ A.val ⊆ index.val)
    (derived : ∀ A : WType V (acceptable H) F, WMem A U ↔ WMem A power ∧ R seed (j A)) :
    (∅ : ZFSet.{u}) ∉ U.val ∧
      ∀ A B : WType V (acceptable H) F, A.val ⊆ index.val →
        (∀ z, z ∈ B.val ↔ (∃ i, idx i = z) ∧ z ∉ A.val) →
        A.val ∈ U.val ∨ B.val ∈ U.val := by
  constructor
  · intro hem
    have hW : WMem empty U := by simpa only [WMem, hEmpty] using hem
    have htarget : realize R emptyFormula (extend (j empty) emptyEnv) := by
      have hsrc : realize WMem emptyFormula (extend empty emptyEnv) :=
        (realize_emptyFormula WMem empty).2 fun x => by
          show ¬ x.val ∈ empty.val
          rw [hEmpty]
          exact ZFSet.notMem_empty _
      have he := (elementary emptyFormula (extend empty emptyEnv)).2 hsrc
      rwa [map_extend, map_empty] at he
    exact (realize_emptyFormula R _).1 htarget seed ((derived empty).1 hW).2
  · intro A B ha hB
    have hBsub : B.val ⊆ index.val := by
      intro x hx
      have xW : InW V (acceptable H) F x := transitive B.2 hx
      exact (idx_eq ⟨x,xW⟩).2 ((hB x).1 hx).1
    have hground : realize WMem relativeComplementFormula (vec3 B index A) := by
      apply (realize_relativeComplement WMem B index A).2
      intro x
      exact (hB x.val).trans ((idx_eq x).symm.and Iff.rfl)
    have htarget : realize R relativeComplementFormula (vec3 (j B) (j index) (j A)) := by
      rw [← map_vec3]
      exact (elementary relativeComplementFormula _).2 hground
    have eq := (realize_relativeComplement R (j B) (j index) (j A)).1 htarget seed
    by_cases hA : R seed (j A)
    · exact Or.inl ((derived A).2 ⟨(power_spec A).2 ha,hA⟩)
    · exact Or.inr ((derived B).2 ⟨(power_spec B).2 hBsub,eq.2 ⟨seedIndex,hA⟩⟩)

/-- The corrected choice interface asks only relative complements of
subsets of the index, so the derived measure supplies it in the same W. -/
theorem derivedSeed_indexedUltra
    (V : GroundArena P) (H : ℕ → Subgroup G) (F : Set P)
    {I : Type u} (idx : I → ZFSet.{u})
    (U index empty : WType V (acceptable H) F) (hEmpty : empty.1 = ∅)
    (idx_eq : ∀ x : WType V (acceptable H) F, WMem x index ↔ ∃ i, idx i = x.val)
    {N : Type*} (R : N → N → Prop)
    (j : WType V (acceptable H) F → N) (seed : N) (seedIndex : R seed (j index))
    (elementary : ∀ {n} (φ : Formula n) (ρ : Fin n → WType V (acceptable H) F),
      realize R φ (fun i => j (ρ i)) ↔ realize WMem φ ρ)
    (power : WType V (acceptable H) F)
    (power_spec : ∀ A : WType V (acceptable H) F, WMem A power ↔ A.val ⊆ index.val)
    (derived : ∀ A : WType V (acceptable H) F, WMem A U ↔ WMem A power ∧ R seed (j A)) :
    WIndexedUltra V H F idx U := by
  obtain ⟨hn, hd⟩ := derivedSeed_subset_decide V H F idx U index empty hEmpty idx_eq
    R j seed seedIndex elementary power power_spec derived
  refine ⟨hn, ?_⟩
  intro A B hA hB
  exact hd A B (fun z hz => (idx_eq ⟨z,transitive A.2 hz⟩).2 (hA z hz)) hB

#print axioms derivedSeed_subset_decide
#print axioms derivedSeed_indexedUltra

end KYGroundModel
