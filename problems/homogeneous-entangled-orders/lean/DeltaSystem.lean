import CHGenericSequence
import Mathlib.Order.Zorn
import Mathlib.Data.Finset.Sort

noncomputable section
open Set Filter Function Topology TopologicalSpace
open scoped BigOperators Cardinal Ordinal Pointwise

namespace HomogeneousEntanglement

theorem uncountable_fiber {T C : Type*} [Countable C] {A : Set T}
    (hA : ¬A.Countable) (f : T→C) :
    ∃ c, ¬({t∈A | f t=c} : Set T).Countable := by
  by_contra! h
  apply hA
  apply (Set.countable_iUnion h).mono
  intro t ht
  exact mem_iUnion.mpr ⟨f t,ht,rfl⟩

/-- If each point occurs in only countably many finite sets, an uncountable
indexed family contains uncountably many pairwise disjoint members. -/
theorem disjoint_uncountable {T I : Type*} {A : Set T} (hA : ¬A.Countable)
    (F : T→Finset I) (hf : ∀ i, ({t∈A | i∈F t} : Set T).Countable) :
    ∃ M⊆A, ¬(M : Set T).Countable ∧ M.Pairwise (fun t u => Disjoint (F t) (F u)) := by
  classical
  let S : Set (Set T) := {M | M⊆A ∧ M.Pairwise (fun t u => Disjoint (F t) (F u))}
  obtain ⟨M,hM⟩ := zorn_subset S (by
    intro C hC hc
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun s hs => subset_sUnion_of_mem hs⟩
    · rintro t ⟨s,hs,ht⟩
      exact (hC hs).1 ht
    · rintro t ⟨s,hs,ht⟩ u ⟨s',hs',hu⟩ hne
      rcases hc.total hs hs' with hle|hle
      · exact (hC hs').2 (hle ht) hu hne
      · exact (hC hs).2 ht (hle hu) hne)
  refine ⟨M,hM.1.1,?_,hM.1.2⟩
  intro hc
  let U : Set I := ⋃ t : M, (F t.val : Set I)
  have : Countable M := hc
  have hU : U.Countable := Set.countable_iUnion (fun t => (F t.val).countable_toSet)
  have : Countable U := hU
  have hcov : A⊆ M ∪ ⋃ i : U, {t∈A | i.val∈F t} := by
    intro t ht
    by_cases htm : t∈M
    · exact Or.inl htm
    · right
      by_contra hdis
      have hpair (u : T) (hu : u∈M) : Disjoint (F t) (F u) := by
        rw [Finset.disjoint_left]
        intro i hi h'i
        have hiU : i∈U := mem_iUnion.mpr ⟨⟨u,hu⟩,h'i⟩
        exact hdis (mem_iUnion.mpr ⟨⟨i,hiU⟩,ht,hi⟩)
      have him : insert t M ∈ S := ⟨insert_subset ht hM.1.1,
        Set.pairwise_insert_of_notMem htm |>.mpr ⟨hM.1.2,fun u hu => ⟨hpair u hu,(hpair u hu).symm⟩⟩⟩
      exact htm (hM.2 him (subset_insert _ _) (mem_insert _ _))
  exact hA ((hc.union (Set.countable_iUnion (fun i : U => hf i.val))).mono hcov)

theorem delta_uniform {T I : Type*} [DecidableEq I] (F : T→Finset I) (k : ℕ) :
    ∀ A : Set T, ¬A.Countable → (∀ t∈A,(F t).card=k) →
      ∃ M⊆A, ¬(M : Set T).Countable ∧ ∃ R : Finset I,
        M.Pairwise (fun t u => F t ∩ F u=R) := by
  classical
  induction k generalizing F with
  | zero =>
    intro A hA hc
    refine ⟨A,Subset.rfl,hA,∅,?_⟩
    intro t ht u hu _
    simp [Finset.card_eq_zero.mp (hc t ht),Finset.card_eq_zero.mp (hc u hu)]
  | succ k ih =>
    intro A hA hc
    by_cases h : ∃ i, ¬({t∈A | i∈F t} : Set T).Countable
    · obtain ⟨i,hi⟩ := h
      let A' := {t∈A | i∈F t}
      have hcard (t : T) (ht : t∈A') : ((F t).erase i).card=k := by
        rw [Finset.card_erase_of_mem ht.2,hc t ht.1]
        omega
      obtain ⟨M,hM,hMnc,R,hR⟩ := ih (fun t => (F t).erase i) A' hi hcard
      refine ⟨M,fun t ht => (hM ht).1,hMnc,insert i R,?_⟩
      intro t ht u hu hne
      have he := hR ht hu hne
      ext j
      by_cases hj : j=i
      · subst j
        simp [(hM ht).2,(hM hu).2]
      · have he' : j∈(F t).erase i ∩ (F u).erase i ↔ j∈R := by rw [he]
        simpa [hj] using he'
    · push Not at h
      obtain ⟨M,hM,hMnc,hpair⟩ := disjoint_uncountable hA F h
      exact ⟨M,hM,hMnc,∅,fun _ ht _ hu hn => Finset.disjoint_iff_inter_eq_empty.mp (hpair ht hu hn)⟩

/-- Uncountable Δ-system lemma for indexed finite supports; no distinctness
hypothesis on the supports themselves is needed. -/
theorem delta_system {T I : Type*} [DecidableEq I] (F : T→Finset I) (A : Set T) (hA : ¬A.Countable) :
    ∃ M⊆A, ¬(M : Set T).Countable ∧ ∃ R : Finset I,
      M.Pairwise (fun t u => F t ∩ F u=R) := by
  classical
  obtain ⟨k,hk⟩ := uncountable_fiber hA (fun t => (F t).card)
  obtain ⟨M,hM,hMnc,R,hR⟩ := delta_uniform F k _ hk (fun _ ht => ht.2)
  exact ⟨M,fun t ht => (hM ht).1,hMnc,R,hR⟩

/-- In a Δ-system with at least two members the common root is contained
in every support. -/
theorem delta_root_subset {T I : Type*} [DecidableEq I] {F : T→Finset I} {M : Set T}
    {R : Finset I} (hM : ¬M.Countable) (hp : M.Pairwise (fun t u => F t ∩ F u=R)) :
    ∀ t∈M,R⊆F t := by
  intro t ht
  have hne : ∃ u∈M,u≠t := by
    by_contra! h
    exact hM ((countable_singleton t).mono (fun u hu => h u hu))
  obtain ⟨u,hu,hut⟩ := hne
  rw [← hp ht hu hut.symm]
  exact Finset.inter_subset_left

theorem delta_petals_disjoint {T I : Type*} [DecidableEq I] {F : T→Finset I} {M : Set T}
    {R : Finset I} (hp : M.Pairwise (fun t u => F t ∩ F u=R)) :
    M.Pairwise (fun t u => Disjoint (F t \ R) (F u \ R)) := by
  intro t ht u hu hne
  rw [Finset.disjoint_left]
  intro i hi hj
  have hm : i∈F t∩F u := Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hj).1⟩
  rw [hp ht hu hne] at hm
  exact (Finset.mem_sdiff.mp hi).2 hm

#print axioms delta_system

end HomogeneousEntanglement
