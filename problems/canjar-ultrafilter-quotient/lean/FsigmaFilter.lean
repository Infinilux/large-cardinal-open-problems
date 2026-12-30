/-
Formalization of Lemmas 2 and 3 of §2 of
`problems/canjar-ultrafilter-quotient/PaperProof.md`
("An atomless quotient adding a Canjar ultrafilter without adding reals").

Scope: only the two elementary compactness lemmas about an F_σ free filter
F on ω, identified with a subset of Cantor space `Set ℕ` (Pi topology):

* Lemma 2 (positive pseudointersection): if `D i ∈ F` for all `i`, there is
  an F-positive `B` with `B ⊆* D i` for every `i` (here `AlmostSubset`, i.e. `B \ D i` is finite).
* Lemma 3 (continuum many almost disjoint positive sets): there is a family
  of F-positive sets indexed by `ℕ → Bool` (a type of cardinality the
  continuum), pairwise almost disjoint.

F-positive is stated in the strong form used in the paper's proof: every
member of F meets B in an infinite set (for a free filter this is equivalent
to merely meeting B).

Not formalized: Lemma 1 (permanent Canjar requirement), the tree of filters,
the forcing construction, and the quotient realization (§§1, 3–6).
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Order.Filter.Cofinite
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Filter Set Topology

/-- Cantor space topology on `Set ℕ`, via the identification with `ℕ → Prop`. -/
noncomputable instance : TopologicalSpace (Set ℕ) :=
  TopologicalSpace.induced (fun A : Set ℕ => fun j => @decide (j ∈ A) (Classical.propDecidable _)) Pi.topologicalSpace

namespace CanjarFsigma

/-- An F_σ free filter on `ω`: a proper filter containing all cofinite sets
which, as a subset of Cantor space `Set ℕ`, is an increasing countable union
of compact sets. -/
def IsFsigmaFreeFilter (F : Filter ℕ) : Prop :=
  NeBot F ∧ F ≤ cofinite ∧
    ∃ K : ℕ → Set (Set ℕ), Monotone K ∧ (∀ n, IsCompact (K n)) ∧
      ⋃ n, K n = F.sets

/-- Almost containment: `B \ D` is finite. -/
def AlmostSubset (B D : Set ℕ) : Prop := (B \ D).Finite

/-- `B` is F-positive: every member of `F` meets `B` in an infinite set. -/
def IsPositive (F : Filter ℕ) (B : Set ℕ) : Prop :=
  ∀ A ∈ F, (A ∩ B).Infinite

/-- The clopen set of subsets of `ω` containing `j` is open in Cantor space. -/
lemma isOpen_mem (j : ℕ) : IsOpen {A : Set ℕ | j ∈ A} := by
  have : {A : Set ℕ | j ∈ A} =
      (fun A : Set ℕ => fun j => @decide (j ∈ A) (Classical.propDecidable _)) ⁻¹' {f : ℕ → Bool | f j = true} := by
    ext A
    simp
  rw [this]
  apply IsOpen.preimage continuous_induced_dom
  have : {f : ℕ → Bool | f j = true} = (fun f : ℕ → Bool => f j) ⁻¹' {true} := by
    ext f
    simp
  rw [this]
  exact (isOpen_discrete {true}).preimage (continuous_apply j)

/-- Block choice: given a compact family `K` of members of a proper filter
`F`, a member `T ∈ F` and a bound `m`, there is a finite set of points of
`T` above `m` meeting every member of `K`.  This is the open-cover argument
of Lemma 2 in the paper. -/
lemma exists_finite_block {F : Filter ℕ} [NeBot F] (hcof : F ≤ cofinite) {K : Set (Set ℕ)}
    (hK : IsCompact K) (hKF : K ⊆ F.sets) {T : Set ℕ} (hT : T ∈ F) (m : ℕ) :
    ∃ b : Finset ℕ, (∀ j ∈ b, j ∈ T ∧ m < j) ∧
      ∀ A ∈ K, ∃ j ∈ b, j ∈ A := by
  -- The set of allowable points is in `F`, hence meets every `A ∈ K`.
  have hT' : T ∩ Ioi m ∈ F :=
    inter_mem hT (hcof (mem_cofinite.2 (by simpa using Set.finite_Iic m)))
  have hcover : K ⊆ ⋃ j : ↥(T ∩ Ioi m), {A : Set ℕ | (j : ℕ) ∈ A} := by
    intro A hA
    have hAF : A ∈ F := hKF hA
    obtain ⟨j, hjA, hjT⟩ := Filter.nonempty_of_mem (inter_mem hAF hT')
    exact mem_iUnion.2 ⟨⟨j, hjT⟩, hjA⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun j : ↥(T ∩ Ioi m) => {A : Set ℕ | (j : ℕ) ∈ A})
    (fun j => isOpen_mem j) hcover
  refine ⟨t.image (fun j : ↥(T ∩ Ioi m) => (j : ℕ)), ?_, ?_⟩
  · intro j hj
    obtain ⟨⟨j', hj'T, hj'm⟩, -, rfl⟩ := Finset.mem_image.1 hj
    exact ⟨hj'T, hj'm⟩
  · intro A hA
    obtain ⟨j, hjt, hjA⟩ := mem_iUnion₂.1 (ht hA)
    exact ⟨j, Finset.mem_image.2 ⟨j, hjt, rfl⟩, hjA⟩

/-- Normalize the compact exhaustion: we may assume `Set.univ ∈ K n` for
every `n` (so blocks meeting `K n` are nonempty). -/
lemma exists_exhaustion {F : Filter ℕ} (hF : IsFsigmaFreeFilter F) :
    NeBot F ∧ F ≤ cofinite ∧
      ∃ K : ℕ → Set (Set ℕ), Monotone K ∧ (∀ n, IsCompact (K n)) ∧
        (∀ n, K n ⊆ F.sets) ∧ (∀ n, Set.univ ∈ K n) ∧
        ∀ A ∈ F, ∃ N, ∀ n ≥ N, A ∈ K n := by
  obtain ⟨hNe, hcof, K, hmono, hcomp, hunion⟩ := hF
  refine ⟨hNe, hcof, fun n => K n ∪ {Set.univ}, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Set.union_subset_union (hmono hab) (Set.Subset.refl _)
  · intro n
    exact (hcomp n).union isCompact_singleton
  · intro n A hA
    rcases hA with hA | rfl
    · have : A ∈ ⋃ n, K n := mem_iUnion.2 ⟨n, hA⟩
      rw [hunion] at this
      exact this
    · exact univ_mem
  · intro n
    exact Or.inr rfl
  · intro A hA
    have : A ∈ ⋃ n, K n := by rw [hunion]; exact hA
    obtain ⟨N, hN⟩ := mem_iUnion.1 this
    exact ⟨N, fun n hn => Or.inl (hmono hn hN)⟩

/-- **Lemma 2 (positive pseudointersection).** If `F` is an F_σ free filter
and `D i ∈ F` for every `i`, there is an F-positive set `B` almost contained
in every `D i`. -/
theorem exists_positive_pseudointersection {F : Filter ℕ}
    (hF : IsFsigmaFreeFilter F) {D : ℕ → Set ℕ} (hD : ∀ i, D i ∈ F) :
    ∃ B : Set ℕ, IsPositive F B ∧ ∀ i, AlmostSubset B (D i) := by
  obtain ⟨hNe, hcof, K, -, hcomp, hKF, -, hmem⟩ := exists_exhaustion hF
  -- Choose the block `b n ⊆ ⋂ i ≤ n, D i` above `n`, meeting every `A ∈ K n`.
  have hex : ∀ n, ∃ b : Finset ℕ,
      (∀ j ∈ b, j ∈ ⋂ i ∈ Finset.range (n + 1), D i ∧ n < j) ∧
      ∀ A ∈ K n, ∃ j ∈ b, j ∈ A := by
    intro n
    have hT : (⋂ i ∈ Finset.range (n + 1), D i) ∈ F :=
      (biInter_finset_mem _).2 (fun i _ => hD i)
    exact exists_finite_block hcof (hcomp n) (hKF n) hT n
  choose b hbT hbK using hex
  refine ⟨⋃ n, (b n : Set ℕ), ?_, ?_⟩
  · -- Positivity: `A ∈ K n` for all large `n`, and `b n` meets `A` above `n`.
    intro A hA
    obtain ⟨N, hN⟩ := hmem A hA
    apply Set.infinite_of_forall_exists_gt
    intro m
    obtain ⟨j, hjb, hjA⟩ := hbK (max N m) A (hN _ (le_max_left _ _))
    exact ⟨j, ⟨hjA, mem_iUnion.2 ⟨max N m, Finset.mem_coe.2 hjb⟩⟩,
      lt_of_le_of_lt (le_max_right N m) (hbT _ j hjb).2⟩
  · -- Almost containment: only the blocks `b n` with `n < i` can escape `D i`.
    intro i
    apply Set.Finite.subset
      (s := ⋃ n ∈ Finset.range i, (b n : Set ℕ))
    · exact Set.Finite.biUnion (Finset.finite_toSet _)
        (fun n _ => (b n).finite_toSet)
    · intro j hj
      obtain ⟨hjB, hjD⟩ := hj
      obtain ⟨n, hjn⟩ := mem_iUnion.1 hjB
      rw [Finset.mem_coe] at hjn
      by_cases hn : n < i
      · exact mem_biUnion (Finset.mem_range.2 hn) (Finset.mem_coe.2 hjn)
      · exfalso
        exact hjD (Set.mem_iInter₂.1 (hbT n j hjn).1 i (Finset.mem_range.2 (by omega)))

/-- **Lemma 3 (continuum many almost disjoint positive sets).** Every F_σ
free filter has a family of F-positive sets indexed by `ℕ → Bool`, pairwise
almost disjoint. -/
theorem exists_almost_disjoint_positive_family {F : Filter ℕ}
    (hF : IsFsigmaFreeFilter F) :
    ∃ E : (ℕ → Bool) → Set ℕ, (∀ r, IsPositive F (E r)) ∧
      ∀ r r', r ≠ r' → (E r ∩ E r').Finite := by
  obtain ⟨hNe, hcof, K, hmono, hcomp, hKF, huniv, hmem⟩ := exists_exhaustion hF
  -- Blocks for the nodes of the binary tree, chosen in code order so that
  -- blocks for distinct nodes are pairwise disjoint: the block at stage `n`
  -- lies above a bound exceeding every point of all earlier blocks.
  have hex : ∀ (m : ℕ) (t : List Bool), ∃ b : Finset ℕ,
      (∀ j ∈ b, m < j) ∧ ∀ A ∈ K t.length, ∃ j ∈ b, j ∈ A := by
    intro m t
    obtain ⟨b, hb, hbK⟩ := exists_finite_block hcof (hcomp _) (hKF _) univ_mem m
    exact ⟨b, fun j hj => (hb j hj).2, hbK⟩
  -- The node handled at stage `n` (via the standard encoding of lists).
  set node : ℕ → List Bool := fun n => (Encodable.decode n).getD [] with hnode
  -- Recursive choice of bound and block.
  let step : ℕ → ℕ × Finset ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ × Finset ℕ)
      (0, Classical.choose (hex 0 (node 0)))
      (fun n p =>
        let m := p.1 + p.2.sum id + 1
        (m, Classical.choose (hex m (node (n + 1))))) n
  have hstep_spec : ∀ n, (∀ j ∈ (step n).2, (step n).1 < j) ∧
      ∀ A ∈ K (node n).length, ∃ j ∈ (step n).2, j ∈ A := by
    intro n
    cases n with
    | zero => exact Classical.choose_spec (hex 0 (node 0))
    | succ n => exact Classical.choose_spec (hex _ (node (n + 1)))
  have hbound_succ : ∀ n, (step (n + 1)).1 = (step n).1 + (step n).2.sum id + 1 := by
    intro n
    rfl
  have hbound_mono : Monotone fun n => (step n).1 := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hbound_succ n]
    omega
  -- Distinct stages have disjoint blocks.
  have hdisj : ∀ n m, n < m → Disjoint (step n).2 (step m).2 := by
    intro n m hnm
    rw [Finset.disjoint_left]
    intro j hjn hjm
    have hj1 : j < (step (n + 1)).1 := by
      rw [hbound_succ n]
      have : j ≤ (step n).2.sum id :=
        Finset.single_le_sum (fun i _ => Nat.zero_le i) hjn
      omega
    have hj2 : (step m).1 < j := (hstep_spec m).1 j hjm
    have : (step (n + 1)).1 ≤ (step m).1 := hbound_mono hnm
    omega
  -- The block attached to a node `t`.
  set blk : List Bool → Finset ℕ := fun t => (step (Encodable.encode t)).2 with hblk
  have hblk_spec : ∀ t, ∀ A ∈ K t.length, ∃ j ∈ blk t, j ∈ A := by
    intro t A hA
    have h := (hstep_spec (Encodable.encode t)).2
    rw [hnode] at h
    simp only [Encodable.encodek, Option.getD_some] at h
    exact h A hA
  have hblk_disj : ∀ s t : List Bool, s ≠ t → Disjoint (blk s) (blk t) := by
    intro s t hst
    have hne : Encodable.encode s ≠ Encodable.encode t :=
      fun h => hst (Encodable.encode_injective h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdisj _ _ h
    · exact (hdisj _ _ h).symm
  -- The node of length `n` on the branch `r`.
  set branch : (ℕ → Bool) → ℕ → List Bool :=
    fun r n => List.ofFn (fun i : Fin n => r i) with hbranch
  have hbranch_length : ∀ r n, (branch r n).length = n := by
    intro r n
    simp [hbranch]
  refine ⟨fun r => ⋃ n, (blk (branch r n) : Set ℕ), ?_, ?_⟩
  · -- Positivity: `A ∈ K n` for large `n`; the block on the branch at level
    -- `n` meets `A`, and distinct levels give disjoint blocks.
    intro r A hA
    obtain ⟨N, hN⟩ := hmem A hA
    -- Pick a point of `A` in the block at each level `n ≥ N`.
    have hpoint : ∀ n ≥ N, ∃ j, j ∈ A ∧ j ∈ blk (branch r n) := by
      intro n hn
      obtain ⟨j, hjb, hjA⟩ := hblk_spec (branch r n) A (by
        rw [hbranch_length]; exact hN n hn)
      exact ⟨j, hjA, hjb⟩
    choose pt hptA hptb using fun n => hpoint (n + N) (Nat.le_add_left N n)
    apply Set.Infinite.mono (s := Set.range pt)
    · rintro _ ⟨n, rfl⟩
      exact ⟨hptA n, mem_iUnion.2 ⟨n + N, Finset.mem_coe.2 (hptb n)⟩⟩
    · apply Set.infinite_range_of_injective
      intro n m hnm
      -- The point lies in two blocks, so the nodes agree, so `n = m`.
      by_contra hne
      have hnode_ne : branch r (n + N) ≠ branch r (m + N) := by
        intro h
        have := congrArg List.length h
        rw [hbranch_length, hbranch_length] at this
        exact hne (by omega)
      have hdis := hblk_disj _ _ hnode_ne
      rw [Finset.disjoint_left] at hdis
      exact hdis (hptb n) (hnm ▸ hptb m)
  · -- Almost disjointness: distinct branches share only finitely many nodes.
    intro r r' hrr
    obtain ⟨k, hk⟩ : ∃ k, r k ≠ r' k := by
      by_contra h
      push_neg at h
      exact hrr (funext h)
    apply Set.Finite.subset
      (s := ⋃ n ∈ Finset.range (k + 1), (blk (branch r n) : Set ℕ))
    · exact Set.Finite.biUnion (Finset.finite_toSet _)
        (fun n _ => (blk _).finite_toSet)
    · rintro j ⟨hj, hj'⟩
      obtain ⟨n, hjn⟩ := mem_iUnion.1 hj
      obtain ⟨m, hjm⟩ := mem_iUnion.1 hj'
      rw [Finset.mem_coe] at hjn hjm
      -- The two blocks share `j`, hence are the same node; so `n = m ≤ k`.
      have hnode_eq : branch r n = branch r' m := by
        by_contra hne
        have hdis := hblk_disj _ _ hne
        rw [Finset.disjoint_left] at hdis
        exact hdis hjn hjm
      have hnm : n = m := by
        have := congrArg List.length hnode_eq
        rwa [hbranch_length, hbranch_length] at this
      subst hnm
      have hn : n ≤ k := by
        by_contra hgt
        push_neg at hgt
        apply hk
        have h1 : (branch r n)[k]? = some (r k) := by
          simp [hbranch, List.getElem?_ofFn, hgt]
        have h2 : (branch r' n)[k]? = some (r' k) := by
          simp [hbranch, List.getElem?_ofFn, hgt]
        rw [hnode_eq] at h1
        rw [h1] at h2
        exact Option.some.inj h2
      exact mem_biUnion (Finset.mem_range.2 (by omega)) (Finset.mem_coe.2 hjn)

end CanjarFsigma
