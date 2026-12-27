import ConnectedChordalCore
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace WhiskerMatching

open scoped BigOperators

def PairApart (a b : All × All) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

/-- A matching described independently of the edge catalogue, using adjacency
and the pairwise disjointness of the endpoints of a list of oriented edges. -/
def HasAdjacencyMatching (U : Finset All) : Prop :=
  ∃ M : List (All × All), M.length=4 ∧ M.Pairwise PairApart ∧
    ∀ a ∈ M, whisker.Adj a.1 a.2 ∧ a.1 ∈ U ∧ a.2 ∈ U

theorem matching_semantics (U : Finset All) : HasMatching U ↔ HasAdjacencyMatching U := by
  constructor
  · rintro ⟨M,hl,hM,hU⟩
    refine ⟨M.map (fun e => (src e,dst e)),by simpa using hl,List.pairwise_map.mpr hM,?_⟩
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨e,.inl ⟨rfl,rfl⟩⟩,hU e he⟩
  · rintro ⟨M,hl,hM,hU⟩
    let idOf (p : All × All) : Id :=
      if h : whisker.Adj p.1 p.2 then Classical.choose h else 0
    have ends (p : All × All) (hp : p ∈ M) :
        (src (idOf p)=p.1 ∧ dst (idOf p)=p.2) ∨
          (src (idOf p)=p.2 ∧ dst (idOf p)=p.1) := by
      have h := (hU p hp).1
      unfold idOf
      rw [dite_eq_left h]
      rcases Classical.choose_spec h with h | h
      · exact .inl h
      · exact .inr ⟨h.1,h.2⟩
    refine ⟨M.map idOf,by simpa using hl,List.pairwise_map.mpr ?_,?_⟩
    · apply List.Pairwise.imp_mem.mpr
      apply hM.imp
      intro a b hab ha hb
      rcases ends a ha with h1 | h1 <;> rcases ends b hb with h2 | h2 <;>
        simp only [Apart,h1.1,h1.2,h2.1,h2.2]
      · exact hab
      · exact ⟨hab.2.1,hab.1,hab.2.2.2,hab.2.2.1⟩
      · exact ⟨hab.2.2.1,hab.2.2.2,hab.1,hab.2.1⟩
      · exact ⟨hab.2.2.2,hab.2.2.1,hab.2.1,hab.1⟩
    · intro e he
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      have h := (hU a ha).2
      rcases ends a ha with hs | hs <;> simp only [hs.1,hs.2]
      · exact h
      · exact ⟨h.2,h.1⟩

def PureSkeleton (faces : Finset All → Prop) (size : Nat) (F : Finset All) : Prop :=
  ∃ Y : Finset All, faces Y ∧ Y.card = size ∧ F ⊆ Y

def pureLink (T : Finset Orig) : Prop :=
  PureSkeleton MatchingFree 8 (withLeaves T)

theorem disjoint_original_leaves (T : Finset Orig) : Disjoint allOriginal (T.map leafEmb) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp ha
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hb
  have hv := congrArg (fun x : All => x.val) (hi.trans hj.symm)
  change i.val=6+j.val at hv
  omega

theorem card_withLeaves (T : Finset Orig) : (withLeaves T).card=6+T.card := by
  rw [withLeaves,Finset.card_union_of_disjoint (disjoint_original_leaves T)]
  simp [allOriginal]

theorem withLeaves_mono {T S : Finset Orig} (hSub : T ⊆ S) : withLeaves T ⊆ withLeaves S := by
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · exact Finset.mem_union_left _ h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i,hSub hi,rfl⟩)

theorem leaf_complement (x : All) :
    x ∉ allOriginal ↔ ∃ i : Orig, leaf i=x := by
  constructor
  · intro hn
    rcases base_leaf_exhaustive x with ⟨i,hi⟩ | h
    · exact (hn (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)).elim
    · exact h
  · rintro ⟨i,rfl⟩ h
    exact Finset.disjoint_left.mp (disjoint_original_leaves {i}) h
      (Finset.mem_map.mpr ⟨i,Finset.mem_singleton_self _,rfl⟩)

private theorem original_is_face : MatchingFree allOriginal := by
  have h : cFace ∅ := by decide
  simpa [withLeaves] using (link_iff_two_paths ∅).mpr h

theorem pure_link_iff_two_paths (T : Finset Orig) : pureLink T ↔ cFace T := by
  constructor
  · rintro ⟨Y,hY,_,hTY⟩
    exact (link_iff_two_paths T).mp (matching_free_downward hY hTY)
  · intro hT
    have H (D : Finset Orig) (hh : T ⊆ D) (hd : cFace D) (h2 : D.card=2) : pureLink T :=
      ⟨withLeaves D, (link_iff_two_paths D).mpr hd, by rw [card_withLeaves, h2],
        withLeaves_mono hh⟩
    rcases hT with ht | ht | ht | ht
    · exact H {0,1} ht (by decide) (by decide)
    · exact H {0,2} ht (by decide) (by decide)
    · exact H {3,4} ht (by decide) (by decide)
    · exact H {3,5} ht (by decide) (by decide)

theorem original_in_pure_seven_skeleton : PureSkeleton MatchingFree 8 allOriginal := by
  have h : pureLink ∅ := (pure_link_iff_two_paths ∅).mpr (by decide)
  simpa [pureLink,withLeaves] using h

theorem pure_link_dimension_one :
    (∃ T : Finset Orig, pureLink T ∧ T.card=2) ∧
    (∀ T : Finset Orig, pureLink T → ∃ S : Finset Orig, pureLink S ∧ T ⊆ S ∧ S.card=2) := by
  constructor
  · exact ⟨{0,1},(pure_link_iff_two_paths _).mpr (by decide), by decide⟩
  · intro T h
    rcases (pure_link_iff_two_paths T).mp h with hT | hT | hT | hT
    · exact ⟨{0,1},(pure_link_iff_two_paths _).mpr (by decide),hT,by decide⟩
    · exact ⟨{0,2},(pure_link_iff_two_paths _).mpr (by decide),hT,by decide⟩
    · exact ⟨{3,4},(pure_link_iff_two_paths _).mpr (by decide),hT,by decide⟩
    · exact ⟨{3,5},(pure_link_iff_two_paths _).mpr (by decide),hT,by decide⟩

section Coefficients
variable (K : Type*) [Field K]

def basis0 (i : Orig) (j : Orig) : K := if j=i then 1 else 0

def sumOn (S : Finset Orig) : (Orig → K) →ₗ[K] K where
  toFun f := ∑ j ∈ S, f j
  map_add' f g := by simp [Pi.add_apply,Finset.sum_add_distrib]
  map_smul' a f := by simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem sumOn_basis0 (S : Finset Orig) (i : Orig) :
    sumOn K S (basis0 K i) = if i ∈ S then 1 else 0 := by
  simp [sumOn,basis0,Finset.sum_ite_eq']

def aug0 : (Orig → K) →ₗ[K] K := sumOn K Finset.univ

def generators0 (C : Finset Orig → Prop) : Set (Orig → K) :=
  {v | ∃ i j : Orig, C {i,j} ∧ v = basis0 K i - basis0 K j}

def boundaries0 (C : Finset Orig → Prop) : Submodule K (Orig → K) :=
  Submodule.span K (generators0 K C)

/-- A nonzero class in the reduced simplicial homology in degree zero:
an augmentation-zero 0-chain not in the span of boundaries of edges.
All singleton vertices must be present for this formulation. -/
def ReducedH0Nonzero (C : Finset Orig → Prop) : Prop :=
  (∀ i : Orig, C {i}) ∧ ∃ v : Orig → K, aug0 K v = 0 ∧ v ∉ boundaries0 K C

theorem boundary_is_cycle (C : Finset Orig → Prop) :
    boundaries0 K C ≤ LinearMap.ker (aug0 K) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,_,rfl⟩
  simp [LinearMap.mem_ker,aug0,sumOn_basis0]

def leftTriangle : Finset Orig := {0,1,2}

private theorem face_edge_block : ∀ i j : Orig,
    cFace {i,j} → (i ∈ leftTriangle ↔ j ∈ leftTriangle) := by decide

theorem boundaries_killed_by_left_sum :
    boundaries0 K pureLink ≤ LinearMap.ker (sumOn K leftTriangle) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,h,rfl⟩
  have he := face_edge_block i j ((pure_link_iff_two_paths _).mp h)
  simp [LinearMap.mem_ker,sumOn_basis0,he]

theorem reducedH0_nonzero : ReducedH0Nonzero K pureLink := by
  constructor
  · intro i
    apply (pure_link_iff_two_paths _).mpr
    fin_cases i <;> decide
  · refine ⟨basis0 K 0 - basis0 K 3, ?_, ?_⟩
    · simp [aug0,sumOn_basis0]
    · intro h
      have hz := boundaries_killed_by_left_sum K h
      change sumOn K leftTriangle (basis0 K 0-basis0 K 3)=0 at hz
      rw [map_sub,sumOn_basis0,sumOn_basis0] at hz
      have h0 : (0 : Orig) ∈ leftTriangle := by decide
      have h3 : (3 : Orig) ∉ leftTriangle := by decide
      simp [h0,h3] at hz

/-- The link in a pure skeleton, relabelled by its six complement vertices. -/
def ComplementLink (faces : Finset All → Prop) (size : Nat) (F : Finset All)
    (label : Orig ↪ All) (T : Finset Orig) : Prop :=
  PureSkeleton faces size (F ∪ T.map label)

/-- The degree-zero vanishing condition for nonzero-dimensional links in
pure skeleta, restricted to the six-complement-vertex case to match this
example. This is a necessary condition in the homological characterization
of sequential Cohen–Macaulay complexes. -/
def PassesSequentialCMZeroTest (faces : Finset All → Prop) : Prop :=
  ∀ size F (label : Orig ↪ All), PureSkeleton faces size F →
    (∀ x, x ∉ F ↔ ∃ i : Orig, label i=x) →
    (∃ T : Finset Orig, ComplementLink faces size F label T ∧ T.card=2) →
    ¬ ReducedH0Nonzero K (ComplementLink faces size F label)

theorem fails_sequential_cm_zero_test : ¬ PassesSequentialCMZeroTest K MatchingFree := by
  intro h
  exact h 8 allOriginal leafEmb original_in_pure_seven_skeleton leaf_complement
    pure_link_dimension_one.1 (reducedH0_nonzero K)

end Coefficients

/-- Concrete connected chordal witness and the reduced-H₀ obstruction in
a positive-dimensional link of a pure skeleton, over any field. -/
theorem connected_chordal_homology_counterexample (K : Type*) [Field K] :
    (∀ a b, CoreWalk a b) ∧ ChordalCore ∧ MatchingFree allOriginal ∧
    PureSkeleton MatchingFree 8 allOriginal ∧
    (∃ T : Finset Orig, pureLink T ∧ T.card=2) ∧ ReducedH0Nonzero K pureLink :=
  ⟨core_connected,core_chordal,original_is_face,original_in_pure_seven_skeleton,
    pure_link_dimension_one.1,reducedH0_nonzero K⟩

#print axioms connected_chordal_homology_counterexample
#print axioms fails_sequential_cm_zero_test

end WhiskerMatching
