/-
Formalization of §2 (the pure graph theory) of
`problems/borel-line-graphs/PaperProof.md` in Infinilux/xiaoti-kuangzuo:
"Countable Borel coloring with two forbidden induced structures".

Scope.  Only the graph-theoretic content of §2 is formalized:
  * for a `p`-element clique `t`, the set
    `C(t) = {x | ∀ z ∈ t, x = z ∨ x ∼ z}` is a maximal clique,
    provided there is no induced `K_{p+2} - e`;
  * a maximal clique with a `p`-element subset `t` equals `C(t)`, so two
    distinct (infinite) maximal cliques share no `p`-element subset, and a
    vertex exterior to a maximal clique has no `p` neighbours inside it;
  * if moreover there is no induced `K_{1,ω}` (no vertex has an infinite
    independent set in its neighbourhood), then every vertex lies in only
    finitely many infinite maximal cliques.
The Borel descriptive set theory (§§3–7: Lusin–Novikov, smoothness,
the separation lemma, Borel colorings) is not formalized.

Encoding notes.
  * "No induced `K_{p+2} - e`" is encoded directly as `NoKMinusEdge G p`:
    there are no `p`-clique `t` and distinct nonadjacent `x y` each equal or
    adjacent to every member of `t`.  (Such `x y` automatically lie outside
    `t`, and `t ∪ {x, y}` then induces `K_{p+2} - e` with the missing edge
    `xy`; conversely any induced copy gives such data.)
  * "No induced `K_{1,ω}`" is `NoInfiniteStar G`: no vertex has an infinite
    pairwise-nonadjacent set of neighbours.
  * The paper assumes `p ≥ 2`; everything here works for `p ≥ 1`, and the
    finiteness theorem is proved by induction on `p` (the cliques through
    two adjacent vertices `v u` correspond to infinite maximal cliques
    through `u` in the induced subgraph on the neighbourhood of `v`, where
    the forbidden configuration drops to `K_{p+1} - e`; the leaves of the
    star are then chosen greedily, using that each earlier leaf lies in
    only finitely many of the cliques).
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

namespace BorelLineGraphs

variable {V : Type*} {G : SimpleGraph V} {p : ℕ}

/-- A clique, as a pairwise-adjacent set (Mathlib's `SimpleGraph.IsClique`,
defined here to keep imports light). -/
def IsClique (G : SimpleGraph V) (C : Set V) : Prop := C.Pairwise G.Adj

/-- No induced `K_{p+2} - e`, in the form used in §2 of the paper. -/
def NoKMinusEdge (G : SimpleGraph V) (p : ℕ) : Prop :=
  ∀ (t : Finset V) (x y : V), t.card = p → IsClique G t → x ≠ y → ¬ G.Adj x y →
    (∀ z ∈ t, x = z ∨ G.Adj x z) → (∀ z ∈ t, y = z ∨ G.Adj y z) → False

/-- No induced `K_{1,ω}`: no vertex has infinitely many pairwise
nonadjacent neighbours. -/
def NoInfiniteStar (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (I : Set V), I.Infinite → (∀ x ∈ I, G.Adj v x) →
    I.Pairwise (fun x y => ¬ G.Adj x y) → False

/-- Inclusion-maximal clique. -/
def IsMaxClique (G : SimpleGraph V) (C : Set V) : Prop :=
  IsClique G C ∧ ∀ D : Set V, IsClique G D → C ⊆ D → D = C

/-- The set `C(t)` of the paper. -/
def closure (G : SimpleGraph V) (t : Finset V) : Set V :=
  {x | ∀ z ∈ t, x = z ∨ G.Adj x z}

/-- A vertex equal-or-adjacent to every member of a maximal clique lies in it. -/
theorem mem_of_isMaxClique (hC : IsMaxClique G C) {w : V}
    (hw : ∀ z ∈ C, w = z ∨ G.Adj w z) : w ∈ C := by
  have hclique : IsClique G (insert w C) := by
    intro a ha b hb hab
    simp only [Set.mem_insert_iff] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · rcases hw b hb with rfl | h
      · exact absurd rfl hab
      · exact h
    · rcases hw a ha with rfl | h
      · exact absurd rfl hab
      · exact h.symm
    · exact hC.1 ha hb hab
  have heq := hC.2 _ hclique (Set.subset_insert w C)
  have hwmem : w ∈ insert w C := Set.mem_insert w C
  rwa [heq] at hwmem

theorem subset_closure {t : Finset V} (ht : IsClique G t) : ↑t ⊆ closure G t := by
  intro x hx z hz
  by_cases h : x = z
  · exact Or.inl h
  · exact Or.inr (ht hx hz h)

/-- §2, first claim: `C(t)` is a clique.  Two nonadjacent members of `C(t)`
together with `t` would induce `K_{p+2} - e`. -/
theorem isClique_closure (hG : NoKMinusEdge G p) {t : Finset V}
    (hcard : t.card = p) (ht : IsClique G t) : IsClique G (closure G t) := by
  intro x hx y hy hxy
  apply Classical.byContradiction; intro hnonadj
  exact hG t x y hcard ht hxy hnonadj hx hy

/-- §2: `C(t)` is a maximal clique. -/
theorem isMaxClique_closure (hG : NoKMinusEdge G p) {t : Finset V}
    (hcard : t.card = p) (ht : IsClique G t) : IsMaxClique G (closure G t) := by
  refine ⟨isClique_closure hG hcard ht, fun D hD hsub => ?_⟩
  apply Set.Subset.antisymm _ hsub
  intro w hw z hz
  have hzD : z ∈ D := hsub (subset_closure ht hz)
  by_cases h : w = z
  · exact Or.inl h
  · exact Or.inr (hD hw hzD h)

/-- §2: every maximal clique containing a `p`-element subset `t` is `C(t)`.
In particular an infinite clique lies in a unique maximal clique. -/
theorem eq_closure_of_isMaxClique (hG : NoKMinusEdge G p) {C : Set V} {t : Finset V}
    (hC : IsMaxClique G C) (hcard : t.card = p) (htC : ↑t ⊆ C) :
    C = closure G t := by
  have ht : IsClique G t := fun a ha b hb hab => hC.1 (htC ha) (htC hb) hab
  have hsub : C ⊆ closure G t := by
    intro x hx z hz
    by_cases h : x = z
    · exact Or.inl h
    · exact Or.inr (hC.1 hx (htC hz) h)
  exact (hC.2 _ (isClique_closure hG hcard ht) hsub).symm

/-- §2: two maximal cliques sharing a `p`-element subset are equal; hence
distinct infinite maximal cliques intersect in fewer than `p` vertices. -/
theorem eq_of_isMaxClique_of_subset (hG : NoKMinusEdge G p) {C D : Set V} {t : Finset V}
    (hC : IsMaxClique G C) (hD : IsMaxClique G D) (hcard : t.card = p)
    (htC : ↑t ⊆ C) (htD : ↑t ⊆ D) : C = D := by
  rw [eq_closure_of_isMaxClique hG hC hcard htC,
    eq_closure_of_isMaxClique hG hD hcard htD]

/-- §2: a vertex with `p` neighbours in a maximal clique lies in the clique;
hence an exterior vertex has fewer than `p` neighbours in it. -/
theorem mem_of_isMaxClique_of_adj (hG : NoKMinusEdge G p) {C : Set V} {t : Finset V} {u : V}
    (hC : IsMaxClique G C) (hcard : t.card = p) (htC : ↑t ⊆ C)
    (hu : ∀ z ∈ t, G.Adj u z) : u ∈ C := by
  rw [eq_closure_of_isMaxClique hG hC hcard htC]
  exact fun z hz => Or.inr (hu z hz)

/-- The neighbours of an exterior vertex inside a maximal clique form a
finite set (indeed of size `< p`). -/
theorem finite_neighbors_in_maxClique (hG : NoKMinusEdge G p) {C : Set V} {u : V}
    (hC : IsMaxClique G C) (hu : u ∉ C) :
    {w ∈ C | G.Adj u w}.Finite := by
  apply Classical.byContradiction; intro hinf
  obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq
    hinf p
  exact hu (mem_of_isMaxClique_of_adj hG hC hcard
    (fun z hz => (ht (Finset.mem_coe.mpr hz)).1)
    (fun z hz => (ht (Finset.mem_coe.mpr hz)).2))

/-- §2, main claim: with no induced `K_{1,ω}` and no induced `K_{p+2} - e`
(`p ≥ 1`; the paper takes `p ≥ 2`), every vertex belongs to only finitely
many infinite maximal cliques. -/
theorem finite_infiniteMaxCliques :
    ∀ p : ℕ, 1 ≤ p → ∀ {V : Type*} (G : SimpleGraph V),
      NoKMinusEdge G p → NoInfiniteStar G → ∀ v : V,
      {C : Set V | IsMaxClique G C ∧ C.Infinite ∧ v ∈ C}.Finite := by
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    intro hp V G hG hstar v
    classical
    -- Each neighbour `u` of `v` lies, together with `v`, in only finitely
    -- many infinite maximal cliques.
    have key : ∀ u : V, G.Adj v u →
        {C : Set V | IsMaxClique G C ∧ C.Infinite ∧ v ∈ C ∧ u ∈ C}.Finite := by
      intro u hu
      by_cases hp1 : p = 1
      · -- Two such cliques share the `1`-element subset `{v}`, hence coincide.
        apply Set.Subsingleton.finite
        intro C hC D hD
        exact eq_of_isMaxClique_of_subset (p := p) (t := {v}) hG hC.1 hD.1
          (by simp [hp1]) (by simpa using hC.2.2.1) (by simpa using hD.2.2.1)
      · -- Pass to the induced subgraph on the neighbourhood of `v`, where
        -- the forbidden configuration is `K_{p+1} - e`.
        have hp2 : 2 ≤ p := by omega
        set G' : SimpleGraph (G.neighborSet v) :=
          ⟨fun a b => G.Adj a.1 b.1, ⟨fun {a b} h => h.symm⟩,
            ⟨fun a h => G.ne_of_adj h rfl⟩⟩ with hG'def
        have hu' : u ∈ G.neighborSet v := hu
        have hG' : NoKMinusEdge G' (p - 1) := by
          intro t' x' y' hcard ht' hxy hnonadj hx hy
          -- `t = insert v (t'.image Subtype.val)` is a `p`-clique in `G`.
          have himg_card : (t'.image Subtype.val).card = p - 1 := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard]
          have hv_not_mem : v ∉ t'.image Subtype.val := by
            simp only [Finset.mem_image, not_exists, not_and]
            intro a _ hav
            have : G.Adj v a.1 := a.2
            rw [hav] at this
            exact G.ne_of_adj this rfl
          refine hG (insert v (t'.image Subtype.val)) x'.1 y'.1 ?_ ?_ ?_ ?_ ?_ ?_
          · rw [Finset.card_insert_of_notMem hv_not_mem, himg_card]; omega
          · intro a ha b hb hab
            simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
              Set.mem_image, Finset.mem_coe] at ha hb
            rcases ha with rfl | ⟨a', ha', rfl⟩ <;> rcases hb with rfl | ⟨b', hb', rfl⟩
            · exact absurd rfl hab
            · exact b'.2
            · exact a'.2.symm
            · exact ht' ha' hb' (fun h => hab (by rw [h]))
          · exact fun h => hxy (Subtype.ext h)
          · exact hnonadj
          · intro z hz
            rw [Finset.mem_insert, Finset.mem_image] at hz
            rcases hz with rfl | ⟨a, ha, rfl⟩
            · exact Or.inr x'.2.symm
            · rcases hx a ha with h | h
              · exact Or.inl (by rw [h])
              · exact Or.inr h
          · intro z hz
            rw [Finset.mem_insert, Finset.mem_image] at hz
            rcases hz with rfl | ⟨a, ha, rfl⟩
            · exact Or.inr y'.2.symm
            · rcases hy a ha with h | h
              · exact Or.inl (by rw [h])
              · exact Or.inr h
        have hstar' : NoInfiniteStar G' := by
          intro v' I' hI' hadj hpair
          refine hstar v'.1 (Subtype.val '' I') ?_ ?_ ?_
          · exact hI'.image Subtype.val_injective.injOn
          · rintro _ ⟨a, ha, rfl⟩
            exact hadj a ha
          · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
            exact hpair ha hb (fun h => hab (by rw [h]))
        have hfin := ih (p - 1) (by omega) (by omega) G' hG' hstar' ⟨u, hu'⟩
        -- Map `C ↦ Subtype.val ⁻¹' C`, injective on the family in question.
        apply Set.Finite.of_finite_image (f := fun C : Set V => Subtype.val ⁻¹' C)
        · apply hfin.subset
          rintro _ ⟨C, ⟨hC, hCinf, hvC, huC⟩, rfl⟩
          refine ⟨⟨?_, ?_⟩, ?_, huC⟩
          · intro a ha b hb hab
            exact hC.1 ha hb (fun h => hab (Subtype.ext h))
          · intro D' hD' hsub
            apply Set.Subset.antisymm _ hsub
            intro a ha
            apply mem_of_isMaxClique hC
            intro z hzC
            by_cases hz : z = v
            · subst hz
              exact Or.inr a.2.symm
            · have hzv : G.Adj v z := hC.1 hvC hzC (Ne.symm hz)
              have hzD' : (⟨z, hzv⟩ : G.neighborSet v) ∈ D' := hsub hzC
              by_cases h : a = ⟨z, hzv⟩
              · exact Or.inl (by rw [h])
              · exact Or.inr (hD' ha hzD' h)
          · apply Classical.byContradiction; intro hfin'
            apply hCinf
            apply Set.Finite.subset (s := insert v (Subtype.val '' (Subtype.val ⁻¹' C)))
            · exact Set.Finite.insert v ((Classical.byContradiction fun h => hfin' h).image _)
            · intro w hwC
              by_cases hw : w = v
              · exact Set.mem_insert_iff.mpr (Or.inl hw)
              · exact Set.mem_insert_of_mem v
                  ⟨⟨w, hC.1 hvC hwC (Ne.symm hw)⟩, hwC, rfl⟩
        · intro C hC D hD hCD
          apply Set.ext; intro w
          by_cases hw : w = v
          · subst hw
            exact ⟨fun _ => hD.2.2.1, fun _ => hC.2.2.1⟩
          · constructor
            · intro hwC
              have hmem : (⟨w, hC.1.1 hC.2.2.1 hwC (Ne.symm hw)⟩ : G.neighborSet v)
                  ∈ Subtype.val ⁻¹' D :=
                (Set.ext_iff.mp hCD _).mp hwC
              exact hmem
            · intro hwD
              have hmem : (⟨w, hD.1.1 hD.2.2.1 hwD (Ne.symm hw)⟩ : G.neighborSet v)
                  ∈ Subtype.val ⁻¹' C :=
                (Set.ext_iff.mp hCD _).mpr hwD
              exact hmem
    -- Now choose leaves greedily.  Suppose there are infinitely many
    -- infinite maximal cliques through `v`.
    apply Classical.byContradiction; intro hnotfin
    have hF : {C : Set V | IsMaxClique G C ∧ C.Infinite ∧ v ∈ C}.Infinite :=
      hnotfin
    -- One greedy step: from a finite independent set `L` of neighbours of
    -- `v`, produce a further neighbour of `v` nonadjacent to all of `L`.
    have step : ∀ L : Finset V, (∀ x ∈ L, G.Adj v x) →
        ∃ x : V, G.Adj v x ∧ (∀ y ∈ L, ¬ G.Adj x y) ∧ x ∉ L := by
      intro L hL
      -- Only finitely many of the cliques meet `L`.
      have hbad : (⋃ u ∈ (↑L : Set V),
          {C : Set V | IsMaxClique G C ∧ C.Infinite ∧ v ∈ C ∧ u ∈ C}).Finite := by
        apply Set.Finite.biUnion L.finite_toSet
        intro u hu
        exact key u (hL u (Finset.mem_coe.mp hu))
      obtain ⟨C, hC, hCnotbad⟩ := (hF.sdiff hbad).nonempty
      obtain ⟨hCmax, hCinf, hvC⟩ := hC
      have hLC : ∀ u ∈ L, u ∉ C := by
        intro u hu huC
        exact hCnotbad (Set.mem_biUnion (Finset.mem_coe.mpr hu) ⟨hCmax, hCinf, hvC, huC⟩)
      -- The forbidden points of `C` are finite in number.
      have hforbid : ({v} ∪ ⋃ u ∈ (↑L : Set V), {w ∈ C | G.Adj u w}).Finite := by
        apply Set.Finite.union (Set.finite_singleton v)
        apply Set.Finite.biUnion L.finite_toSet
        intro u hu
        exact finite_neighbors_in_maxClique hG hCmax (hLC u (Finset.mem_coe.mp hu))
      obtain ⟨x, hxC, hxnot⟩ := (hCinf.sdiff hforbid).nonempty
      have hxv : x ≠ v := fun h => hxnot (Or.inl (Set.mem_singleton_iff.mpr h))
      refine ⟨x, hCmax.1 hvC hxC (Ne.symm hxv), ?_, ?_⟩
      · intro y hy hadj
        exact hxnot (Or.inr (Set.mem_biUnion (Finset.mem_coe.mpr hy) ⟨hxC, hadj.symm⟩))
      · intro hxL
        exact hLC x hxL hxC
    -- Iterate the greedy step, maintaining a finite set of neighbours of
    -- `v` that grows by one element at each stage.
    let f : {L : Finset V // ∀ x ∈ L, G.Adj v x} → V :=
      fun L => Classical.choose (step L.1 L.2)
    have hf : ∀ L : {L : Finset V // ∀ x ∈ L, G.Adj v x},
        G.Adj v (f L) ∧ (∀ y ∈ L.1, ¬ G.Adj (f L) y) ∧ f L ∉ L.1 :=
      fun L => Classical.choose_spec (step L.1 L.2)
    let next : {L : Finset V // ∀ x ∈ L, G.Adj v x} →
        {L : Finset V // ∀ x ∈ L, G.Adj v x} :=
      fun L => ⟨insert (f L) L.1, by
        intro x hx
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact (hf L).1
        · exact L.2 x hx⟩
    let st : ℕ → {L : Finset V // ∀ x ∈ L, G.Adj v x} :=
      fun n => Nat.rec ⟨∅, by simp⟩ (fun _ s => next s) n
    let x : ℕ → V := fun n => f (st n)
    have hst_succ : ∀ n, (st (n + 1)).1 = insert (x n) (st n).1 := by
      intro n
      rfl
    have hmono : ∀ m k, (st m).1 ⊆ (st (m + k)).1 := by
      intro m k
      induction k with
      | zero => simp
      | succ k ihk =>
        have h1 : (st (m + k)).1 ⊆ (st (m + k + 1)).1 := by
          rw [hst_succ (m + k)]
          exact Finset.subset_insert _ _
        have h2 : m + (k + 1) = m + k + 1 := by omega
        rw [h2]
        exact Finset.Subset.trans ihk h1
    have hx_mem : ∀ m n, m < n → x m ∈ (st n).1 := by
      intro m n hmn
      obtain ⟨k, rfl⟩ : ∃ k, n = m + 1 + k := ⟨n - (m + 1), by omega⟩
      have h1 : x m ∈ (st (m + 1)).1 := by
        rw [hst_succ m]
        exact Finset.mem_insert_self _ _
      exact hmono (m + 1) k h1
    have hx_not_mem : ∀ n, x n ∉ (st n).1 := fun n => (hf (st n)).2.2
    have hx_inj : Function.Injective x := by
      intro m n h
      apply Classical.byContradiction; intro hmn
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · exact hx_not_mem n (h ▸ hx_mem m n hlt)
      · exact hx_not_mem m (h ▸ hx_mem n m hgt)
    -- The leaves form an infinite independent set in the neighbourhood of
    -- `v`, contradicting the exclusion of `K_{1,ω}`.
    refine hstar v (Set.range x) (Set.infinite_range_of_injective hx_inj) ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact (hf (st n)).1
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
      rcases lt_trichotomy m n with hlt | heq | hgt
      · intro hadj
        exact (hf (st n)).2.1 (x m) (hx_mem m n hlt) hadj.symm
      · exact absurd (by rw [heq]) hne
      · exact (hf (st m)).2.1 (x n) (hx_mem n m hgt)

end BorelLineGraphs
