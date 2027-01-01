/-
Formalization of §1 ("Elimination of the partition variable") of
`problems/tree-admissible-matchings/paper/TreeAdmissibleDP.md`
in the repository Infinilux/xiaoti-kuangzuo.

Scope: this file formalizes the Lemma of §1.  The rest of the paper is
formalized in the companion files TamTree.lean / TamCorrect.lean
(§2 three-state DP correctness and root formula (3)), TamComplexity.lean
(§3 clipped-convolution complexity) and TamMain.lean (§4 path closed
form (5); §5 regularity identity of Crupi–Ficarra–Lax as the named
cited hypothesis `CflRegularity`).  §4's Python implementation and
finite enumeration check are program/experiment, not formalized.

Statement (原文): for a nonempty matching `M` in a tree `T`, `M` is
`k`-admissible iff `c_T(M) ≤ k - 1`, where `c_T(M)` counts the edges of
`T` not in `M` whose two endpoints are both incident to edges of `M`,
and `k`-admissible means `M` can be partitioned into `r` nonempty groups
such that edges in different groups always form a gap (an induced
matching of size two), with `|M| ≤ r + k - 1`.

Encoding notes:
* A matching is a `Finset (Sym2 V)` of edges of `T`, pairwise
  vertex-disjoint.
* A partition into `r` nonempty groups is encoded as a surjection
  `g : M → ι` onto a finite type `ι` (so `r = Fintype.card ι`); the
  gap condition is that no edge of `T` joins an endpoint of `e` to an
  endpoint of `f` whenever `g e ≠ g f` (disjointness of `e, f` is part
  of being a matching).
* The inequalities are written in the equivalent subtraction-free form
  `|M| + 1 ≤ r + k` and `c_T(M) + 1 ≤ k`, which also makes sense for
  `k = 0`; the original form `c_T(M) ≤ k - 1` for `1 ≤ k` is the
  corollary `admissible_iff_conflict_le`.

Proof route (following 原文): the subgraph induced by the matched
vertices is a forest with `|M| + c_T(M)` edges and `2|M|` vertices, so
it has `q = |M| - c_T(M)` connected components (this is the graph `H_M`
of 原文 before contracting the matching edges; contraction does not
change the component count).  In any admissible partition, matching
edges joined by a connecting edge lie in the same group, so the group
label is constant on components and `r ≤ q`.  Conversely the partition
into components satisfies the gap condition and achieves `r = q`.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Sym

namespace TreeAdmissible

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
  [DecidableRel T.Adj] {M : Finset (Sym2 V)}

/-- A matching: a finset of edges of `T`, pairwise vertex-disjoint. -/
def IsMatching (T : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ T.edgeSet) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ a, a ∈ e → a ∉ f

/-- The set of vertices incident to an edge of `M`. -/
def matchedVerts (M : Finset (Sym2 V)) : Finset V :=
  M.biUnion Sym2.toFinset

/-- `c_T(M)`: the number of edges of `T` not in `M` whose endpoints are
both incident to edges of `M`. -/
def conflictCount (T : SimpleGraph V) [DecidableRel T.Adj] (M : Finset (Sym2 V)) : ℕ :=
  #{e ∈ T.edgeFinset | e ∉ M ∧ e.toFinset ⊆ matchedVerts M}

/-- Two (disjoint) edges form a gap if no edge of `T` joins their
endpoints. -/
def Gap (T : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∀ a ∈ e, ∀ b ∈ f, ¬ T.Adj a b

/-- `M` is `k`-admissible: it can be partitioned into `r` nonempty
groups (a surjection `g : M → ι`, `r = Fintype.card ι`) such that edges
in different groups form a gap, and `|M| ≤ r + k - 1`, written as
`|M| + 1 ≤ r + k`. -/
def KAdmissible (T : SimpleGraph V) (M : Finset (Sym2 V)) (k : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (g : M → ι), Function.Surjective g ∧
    (∀ e f : M, g e ≠ g f → Gap T e.1 f.1) ∧
    #M + 1 ≤ Fintype.card ι + k

theorem mem_matchedVerts {a : V} :
    a ∈ matchedVerts M ↔ ∃ e ∈ M, a ∈ e := by
  simp [matchedVerts, Sym2.mem_toFinset]

/-- Every matched vertex lies on a unique edge of the matching. -/
theorem existsUnique_edge_of_mem (hM : IsMatching T M) {a : V}
    (ha : a ∈ matchedVerts M) : ∃! e, e ∈ M ∧ a ∈ e := by
  obtain ⟨e, heM, hae⟩ := mem_matchedVerts.mp ha
  refine ⟨e, ⟨heM, hae⟩, ?_⟩
  rintro f ⟨hfM, haf⟩
  by_contra hne
  exact hM.2 f hfM e heM hne a haf hae

/-- A matching on `|M|` edges has `2|M|` matched vertices. -/
theorem card_matchedVerts (hM : IsMatching T M) :
    #(matchedVerts M) = 2 * #M := by
  rw [matchedVerts, card_biUnion]
  · rw [sum_congr rfl (g := fun _ => 2) ?_, sum_const, smul_eq_mul, mul_comm]
    intro e heM
    exact Sym2.card_toFinset_of_not_isDiag _
      (T.not_isDiag_of_mem_edgeSet (hM.1 e heM))
  · intro e heM f hfM hne
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    rw [Sym2.mem_toFinset] at ha hb
    exact hM.2 e heM f hfM hne a ha hb

/-- The edges of `T` with both endpoints matched are exactly the
matching edges together with the conflict edges. -/
theorem card_filter_edgeFinset (hM : IsMatching T M) :
    #{e ∈ T.edgeFinset | e.toFinset ⊆ matchedVerts M}
      = #M + conflictCount T M := by
  have hset : {e ∈ T.edgeFinset | e.toFinset ⊆ matchedVerts M}
      = M ∪ {e ∈ T.edgeFinset | e ∉ M ∧ e.toFinset ⊆ matchedVerts M} := by
    ext e
    simp only [mem_filter, mem_union, mem_edgeFinset]
    constructor
    · rintro ⟨he, hsub⟩
      by_cases heM : e ∈ M
      · exact Or.inl heM
      · exact Or.inr ⟨he, heM, hsub⟩
    · rintro (heM | ⟨he, -, hsub⟩)
      · refine ⟨hM.1 e heM, ?_⟩
        intro a ha
        rw [Sym2.mem_toFinset] at ha
        exact mem_matchedVerts.mpr ⟨e, heM, ha⟩
      · exact ⟨he, hsub⟩
  rw [hset, card_union_of_disjoint]
  · simp [conflictCount]
  · rw [Finset.disjoint_left]
    intro e heM he
    exact (mem_filter.mp he).2.1 heM

/-- The induced subgraph on the matched vertices: its edge count plus
its number of connected components equals `2|M|`.  In particular the
number of components is `|M| - c_T(M)`. -/
theorem card_add_components (hT : T.IsTree) (hM : IsMatching T M) :
    (#M + conflictCount T M)
      + Nat.card (T.induce (matchedVerts M : Set V)).ConnectedComponent
      = 2 * #M := by
  have hforest := (hT.isAcyclic.induce (matchedVerts M : Set V))
    |>.ncard_edgeSet_add_card_connectedComponent
  have hedge : (T.induce (matchedVerts M : Set V)).edgeSet.ncard
      = #M + conflictCount T M := by
    rw [← card_filter_edgeFinset hM,
      T.card_filter_edgeFinset_toFinset_subset (matchedVerts M)]
    rw [Set.ncard_eq_toFinset_card']
    congr 1
  rw [hedge] at hforest
  have hverts : Nat.card (matchedVerts M : Set V) = 2 * #M := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, card_matchedVerts hM]
  rw [hverts] at hforest
  exact hforest

/-- The two endpoints of a matching edge lie in the same component of
the induced subgraph on matched vertices. -/
theorem component_eq_of_mem_edge (hM : IsMatching T M) {e : Sym2 V}
    (heM : e ∈ M) {a b : V} (ha : a ∈ e) (hb : b ∈ e) :
    (T.induce (matchedVerts M : Set V)).connectedComponentMk
        ⟨a, mem_matchedVerts.mpr ⟨e, heM, ha⟩⟩
      = (T.induce (matchedVerts M : Set V)).connectedComponentMk
        ⟨b, mem_matchedVerts.mpr ⟨e, heM, hb⟩⟩ := by
  by_cases hab : a = b
  · subst hab; rfl
  · apply ConnectedComponent.sound
    refine ⟨Walk.cons ?_ Walk.nil⟩
    show T.Adj a b
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.mem_iff] at ha hb
      have hadj : T.Adj x y := by
        have := hM.1 _ heM
        rwa [mem_edgeSet] at this
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hadj
      · exact hadj.symm
      · exact absurd rfl hab

/-- **Lemma (§1 of 原文).**  For a nonempty matching `M` in a tree,
`M` is `k`-admissible iff `c_T(M) + 1 ≤ k` (i.e. `c_T(M) ≤ k - 1`). -/
theorem admissible_iff (hT : T.IsTree) (hM : IsMatching T M)
    (_hMne : M.Nonempty) (k : ℕ) :
    KAdmissible T M k ↔ conflictCount T M + 1 ≤ k := by
  classical
  set S : Finset V := matchedVerts M with hS
  set G := T.induce (S : Set V) with hG
  have hcount := card_add_components hT hM
  rw [← hS, ← hG] at hcount
  constructor
  · -- Forward: the group label is constant on components, so `r ≤ q`.
    rintro ⟨ι, _, g, hg_surj, hg_gap, hg_ineq⟩
    -- Each matched vertex belongs to a unique matching edge.
    have hex : ∀ v : S, ∃ e : M, v.1 ∈ e.1 := by
      intro v
      obtain ⟨e, heM, hve⟩ := mem_matchedVerts.mp v.2
      exact ⟨⟨e, heM⟩, hve⟩
    choose E hE using hex
    have hE_unique : ∀ (v : S) (e : M), v.1 ∈ e.1 → E v = e := by
      intro v e hve
      apply Subtype.ext
      exact (existsUnique_edge_of_mem hM v.2).unique
        ⟨(E v).2, hE v⟩ ⟨e.2, hve⟩
    -- The group label of a matched vertex.
    set φ : S → ι := fun v => g (E v) with hφ
    have hφ_adj : ∀ x y : S, G.Adj x y → φ x = φ y := by
      intro x y hxy
      by_contra hne
      exact hg_gap (E x) (E y) hne x.1 (hE x) y.1 (hE y) hxy
    have hφ_reach : ∀ x y : S, G.Reachable x y → φ x = φ y := by
      intro x y hxy
      obtain ⟨p⟩ := hxy
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hφ_adj _ _ hadj).trans ih
    -- Hence the label factors through the connected components.
    set ψ : G.ConnectedComponent → ι :=
      Quot.lift φ (fun x y h => hφ_reach x y h) with hψ
    have hψ_surj : Function.Surjective ψ := by
      intro i
      obtain ⟨e, he⟩ := hg_surj i
      obtain ⟨a, ha⟩ : ∃ a, a ∈ e.1 := ⟨e.1.out.1, Sym2.out_fst_mem _⟩
      refine ⟨G.connectedComponentMk ⟨a, mem_matchedVerts.mpr ⟨e.1, e.2, ha⟩⟩, ?_⟩
      show φ _ = i
      rw [hφ]
      simp only
      rw [hE_unique _ e ha]
      exact he
    have hcard : Fintype.card ι ≤ Nat.card G.ConnectedComponent := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_surjective ψ hψ_surj
    omega
  · -- Reverse: partition into the connected components.
    intro hk
    have hex : ∀ e : M, ∃ a : S, a.1 ∈ e.1 := by
      intro e
      exact ⟨⟨e.1.out.1, mem_matchedVerts.mpr ⟨e.1, e.2, Sym2.out_fst_mem _⟩⟩,
        Sym2.out_fst_mem _⟩
    choose A hA using hex
    letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
    refine ⟨G.ConnectedComponent, inferInstance,
      fun e => G.connectedComponentMk (A e), ?_, ?_, ?_⟩
    · -- Surjectivity: every component contains a matched vertex, hence
      -- a matching edge.
      intro C
      induction C using Quot.inductionOn with
      | _ v =>
        obtain ⟨e, heM, hve⟩ := mem_matchedVerts.mp v.2
        refine ⟨⟨e, heM⟩, ?_⟩
        show G.connectedComponentMk (A ⟨e, heM⟩) = G.connectedComponentMk v
        have h := component_eq_of_mem_edge hM heM (hA ⟨e, heM⟩) hve
        convert h using 2
    · -- Gap condition: a connecting edge would join the components.
      intro e f hne a hae b hbf hadj
      apply hne
      have haS : a ∈ S := mem_matchedVerts.mpr ⟨e.1, e.2, hae⟩
      have hbS : b ∈ S := mem_matchedVerts.mpr ⟨f.1, f.2, hbf⟩
      have h1 : G.connectedComponentMk (A e)
          = G.connectedComponentMk ⟨a, haS⟩ := by
        have h := component_eq_of_mem_edge hM e.2 (hA e) hae
        convert h using 2
      have h2 : G.connectedComponentMk (A f)
          = G.connectedComponentMk ⟨b, hbS⟩ := by
        have h := component_eq_of_mem_edge hM f.2 (hA f) hbf
        convert h using 2
      show G.connectedComponentMk (A e) = G.connectedComponentMk (A f)
      rw [h1, h2]
      exact ConnectedComponent.sound ⟨Walk.cons (u := (⟨a, haS⟩ : S)) (v := (⟨b, hbS⟩ : S)) (w := (⟨b, hbS⟩ : S)) hadj Walk.nil⟩
    · -- The size inequality, from the component count.
      have hcard : Fintype.card G.ConnectedComponent
          = Nat.card G.ConnectedComponent := Nat.card_eq_fintype_card.symm
      omega

/-- The Lemma in the original form: for `1 ≤ k`, `M` is `k`-admissible
iff `c_T(M) ≤ k - 1`. -/
theorem admissible_iff_conflict_le (hT : T.IsTree) (hM : IsMatching T M)
    (hMne : M.Nonempty) {k : ℕ} (hk : 1 ≤ k) :
    KAdmissible T M k ↔ conflictCount T M ≤ k - 1 := by
  rw [admissible_iff hT hM hMne k]
  omega

end TreeAdmissible
