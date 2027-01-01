module
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-!
# Connected graphs with dominated chromatic number `n - 2`: exact local criterion

Formalization of the "Exact local criterion" section of
`adjacent-math/dominated-coloring/paper/DefectTwoClassification.md`
in Infinilux/xiaoti-kuangzuo, answering Benkaci–Bouchou–Ikhlef
Eschouf, *On the dominated coloring in graphs* (Filomat 39:18
(2025)), Question 5.1, at the level of the finite local criterion.

Definitions follow the paper: in a dominated proper coloring each
class is an independent set contained in the open neighborhood of
some vertex; `H` is the distance-two graph of `G`; a dominated
`k`-set is an independent `k`-set with a common neighbor.

**Theorem.** For a connected graph `G` of order `n ≥ 4`,
`χ_dom(G) = n - 2` if and only if

* (i) `H` contains a matching of size 2, or `G` contains a
  dominated triple; and
* (ii) `H` contains no matching of size 3, `G` contains no
  dominated triple disjoint from an `H`-edge, and `G` contains no
  dominated quadruple.

The proof is the paper's saving argument: a class of size `k`
saves `k - 1` colors against all-singleton coloring; a saving of
at least two is witnessed by two disjoint pairs or a triple, and
a saving of at least three by three disjoint pairs, a triple with
a disjoint pair, or a quadruple.

Not formalized: the structural characterization by a bounded core
and clique types (the second half of the paper), the finite
template classification of the `α₀ = 2` case, and the general
fixed-defect observation.

No `sorry`, no custom axioms.
-/

namespace DominatedColoring

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The distance-two graph `H` of `G`: `u v ∈ E(H)` exactly when
`d_G(u, v) = 2`. -/
def distTwoGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.dist u v = 2
  symm := ⟨fun {u v} h => by rwa [SimpleGraph.dist_comm]⟩
  loopless := ⟨fun u h => by simp at h⟩

/-- A dominated set: an independent set with a common neighbor
(contained in the open neighborhood of that vertex). -/
def DominatedSet (G : SimpleGraph V) (s : Finset V) : Prop :=
  (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y) ∧ ∃ w, ∀ x ∈ s, G.Adj w x

/-- A dominated proper coloring, as a partition of the vertex set
into nonempty dominated classes. -/
def IsDominatedPartition (G : SimpleGraph V) (P : Finset (Finset V)) :
    Prop :=
  (∀ s ∈ P, s.Nonempty ∧ DominatedSet G s) ∧
  (∀ s ∈ P, ∀ t ∈ P, s ≠ t → Disjoint s t) ∧
  P.biUnion id = Finset.univ

/-- The dominated chromatic number: the least number of classes in
a dominated partition. -/
noncomputable def chiDom (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ P, IsDominatedPartition G P ∧ P.card = k}

/-- `H` contains a matching of size `k`: `k` pairwise disjoint
edges of the distance-two graph. -/
def HasMatching (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ M : Finset (Finset V), M.card = k ∧
    (∀ e ∈ M, ∃ a b, e = {a, b} ∧ (distTwoGraph G).Adj a b) ∧
    ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f

omit [Fintype V] [DecidableEq V] in
/-- Adjacency in `H`, unpacked (in a connected graph): distinct,
nonadjacent in `G`, with a common neighbor. -/
theorem distTwoGraph_adj_iff (hconn : G.Connected) {u v : V} :
    (distTwoGraph G).Adj u v ↔
      u ≠ v ∧ ¬ G.Adj u v ∧ ∃ w, G.Adj w u ∧ G.Adj w v := by
  have hreach : G.Reachable u v := hconn.preconnected u v
  have hdist : (G.dist u v : ℕ∞) = G.edist u v :=
    hreach.coe_dist_eq_edist
  constructor
  · intro h
    have hed : G.edist u v = 2 := by
      rw [← hdist]
      exact_mod_cast h
    obtain ⟨hne, hna, ⟨w, hw⟩⟩ := G.edist_eq_two_iff.mp hed
    rw [SimpleGraph.mem_commonNeighbors] at hw
    exact ⟨hne, hna, w, hw.1.symm, hw.2.symm⟩
  · rintro ⟨hne, hna, w, hu, hv⟩
    have hed : G.edist u v = 2 :=
      G.edist_eq_two_iff.mpr ⟨hne, hna, w, by
        rw [SimpleGraph.mem_commonNeighbors]
        exact ⟨hu.symm, hv.symm⟩⟩
    have : (G.dist u v : ℕ∞) = 2 := by rw [hdist, hed]
    exact_mod_cast this

omit [Fintype V] [DecidableEq V] in
theorem dominatedSet_subset {s t : Finset V} (ht : DominatedSet G t)
    (h : s ⊆ t) : DominatedSet G s :=
  ⟨fun x hx y hy hxy => ht.1 x (h hx) y (h hy) hxy,
   ht.2.imp fun _ hw x hx => hw x (h hx)⟩

omit [Fintype V] in
/-- A two-element set is dominated exactly when it is an edge of
`H` (the paper's "a two-element class is exactly an edge of `H`"). -/
theorem dominatedSet_pair_iff (hconn : G.Connected) {a b : V}
    (hab : a ≠ b) :
    DominatedSet G {a, b} ↔ (distTwoGraph G).Adj a b := by
  rw [distTwoGraph_adj_iff hconn]
  constructor
  · rintro ⟨hind, w, hw⟩
    refine ⟨hab, ?_, w, hw a (by simp), hw b (by simp)⟩
    exact hind a (by simp) b (by simp) hab
  · rintro ⟨-, hna, w, hu, hv⟩
    constructor
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hna
      · exact fun h => hna h.symm
      · exact absurd rfl hxy
    · exact ⟨w, fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv⟩

omit [DecidableEq V] in
/-- In a connected graph on at least two vertices every singleton
is a dominated class. -/
theorem dominatedSet_singleton (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) (v : V) : DominatedSet G {v} := by
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hn
  have : Nontrivial V := ⟨a, b, hab⟩
  obtain ⟨w, hw⟩ := hconn.preconnected.exists_adj_of_nontrivial v
  exact ⟨fun x hx y hy hxy => by
      simp only [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hxy,
    w, fun x hx => by
      simp only [Finset.mem_singleton] at hx
      rw [hx]; exact hw.symm⟩

/-- Extending a disjoint family of dominated classes by singletons
gives a dominated partition; the number of classes plus the total
saving `∑ (card - 1)` equals `n`. -/
theorem exists_partition_of_disjoint_family (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) {Q : Finset (Finset V)}
    (hQ : ∀ s ∈ Q, s.Nonempty ∧ DominatedSet G s)
    (hdisj : ∀ s ∈ Q, ∀ t ∈ Q, s ≠ t → Disjoint s t) :
    ∃ P, IsDominatedPartition G P ∧
      P.card + ∑ s ∈ Q, (s.card - 1) = Fintype.card V := by
  classical
  set S := Finset.univ \ Q.biUnion id with hS
  refine ⟨Q ∪ S.image (fun x => {x}), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    rw [Finset.mem_union] at hs
    rcases hs with hs | hs
    · exact hQ s hs
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨Finset.singleton_nonempty x,
        dominatedSet_singleton hconn hn x⟩
  · intro s hs t ht hst
    rw [Finset.mem_union] at hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact hdisj s hs t ht hst
    · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.disjoint_singleton_right]
      intro hxs
      exact (Finset.mem_sdiff.mp hxS).2
        (Finset.mem_biUnion.mpr ⟨s, hs, hxs⟩)
    · obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.disjoint_singleton_left]
      intro hxt
      exact (Finset.mem_sdiff.mp hxS).2
        (Finset.mem_biUnion.mpr ⟨t, ht, hxt⟩)
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht
      rw [Finset.disjoint_singleton]
      intro hxy
      exact hst (by rw [hxy])
  · rw [Finset.union_biUnion]
    have himg : (S.image (fun x => {x})).biUnion id = S := by
      ext x
      simp [Finset.mem_biUnion]
    rw [himg, hS, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
  · have hsum : ∑ s ∈ Q, s.card = (Q.biUnion id).card := by
      rw [Finset.card_biUnion]
      · simp
      · intro s hs t ht hst
        exact hdisj s hs t ht hst
    have hcardS : S.card = Fintype.card V - ∑ s ∈ Q, s.card := by
      rw [hS, Finset.card_sdiff, Finset.card_univ]
      simp [← hsum]
    have hdisjQI : Disjoint Q (S.image (fun x => {x})) := by
      rw [Finset.disjoint_left]
      intro s hs hsI
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hsI
      exact (Finset.mem_sdiff.mp hxS).2
        (Finset.mem_biUnion.mpr ⟨{x}, hs, Finset.mem_singleton_self x⟩)
    have hcardP : (Q ∪ S.image (fun x => {x})).card
        = Q.card + S.card := by
      rw [Finset.card_union_of_disjoint hdisjQI,
        Finset.card_image_of_injective _ (fun x y h => by
          simpa using congrArg (fun s : Finset V => x ∈ s) h)]
    have hsave : ∑ s ∈ Q, (s.card - 1) + Q.card = ∑ s ∈ Q, s.card := by
      have hone : Q.card = ∑ _s ∈ Q, 1 := by simp
      rw [hone, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      have := (hQ s hs).1.card_pos
      omega
    have hle : ∑ s ∈ Q, s.card ≤ Fintype.card V := by
      rw [hsum, ← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega

/-- The saving identity for a dominated partition: number of
classes plus total saving equals `n`. -/
theorem partition_card_add_saving {P : Finset (Finset V)}
    (hP : IsDominatedPartition G P) :
    P.card + ∑ s ∈ P, (s.card - 1) = Fintype.card V := by
  obtain ⟨hclass, hdisj, hunion⟩ := hP
  have hsum : ∑ s ∈ P, s.card = Fintype.card V := by
    have h := Finset.card_biUnion (s := P) (t := id) (by
      intro s hs t ht hst
      exact hdisj s hs t ht hst)
    rw [hunion, Finset.card_univ] at h
    simpa using h.symm
  have hsave : ∑ s ∈ P, (s.card - 1) + P.card = ∑ s ∈ P, s.card := by
    have hone : P.card = ∑ _s ∈ P, 1 := by simp
    rw [hone, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    have := (hclass s hs).1.card_pos
    omega
  omega

/-- A family of two-element classes of a dominated partition is a
matching in `H`. -/
theorem hasMatching_of_pair_classes (hconn : G.Connected)
    {P M : Finset (Finset V)} (hP : IsDominatedPartition G P)
    (hM : M ⊆ P) (hk : M.card = k) (h2 : ∀ e ∈ M, e.card = 2) :
    HasMatching G k := by
  refine ⟨M, hk, ?_, fun e he f hf hef =>
    hP.2.1 e (hM he) f (hM hf) hef⟩
  intro e he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (h2 e he)
  exact ⟨a, b, rfl,
    (dominatedSet_pair_iff hconn hab).mp (hP.1 _ (hM he)).2⟩

/-- If every class has size at most two, the saving equals the
number of two-element classes. -/
theorem saving_eq_card_filter_two {P : Finset (Finset V)}
    (hP : IsDominatedPartition G P)
    (h2 : ∀ s ∈ P, s.card ≤ 2) :
    ∑ s ∈ P, (s.card - 1)
      = (P.filter (fun s => s.card = 2)).card := by
  have h1 : ∑ s ∈ P.filter (fun s => s.card = 2), (s.card - 1)
      = ∑ s ∈ P, (s.card - 1) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s hsP hsF
    simp only [Finset.mem_filter, not_and] at hsF
    have hne : s.card ≠ 2 := hsF hsP
    have hpos := (hP.1 s hsP).1.card_pos
    have := h2 s hsP
    omega
  rw [← h1]
  rw [Finset.sum_congr rfl (g := fun _ => 1) (by
    intro s hs
    simp only [Finset.mem_filter] at hs
    omega)]
  simp

/-- Saving at least two is witnessed by a matching of size 2 in
`H` or a dominated triple. -/
theorem witness_of_saving_ge_two (hconn : G.Connected)
    {P : Finset (Finset V)} (hP : IsDominatedPartition G P)
    (h : 2 ≤ ∑ s ∈ P, (s.card - 1)) :
    HasMatching G 2 ∨ ∃ s, s.card = 3 ∧ DominatedSet G s := by
  by_cases h3 : ∃ s ∈ P, 3 ≤ s.card
  · obtain ⟨s, hsP, hs3⟩ := h3
    obtain ⟨t, hts, ht3⟩ := Finset.exists_subset_card_eq hs3
    exact Or.inr ⟨t, ht3,
      dominatedSet_subset (hP.1 s hsP).2 hts⟩
  · push Not at h3
    have hF : 2 ≤ (P.filter (fun s => s.card = 2)).card := by
      rw [← saving_eq_card_filter_two hP (fun s hs => by have := h3 s hs; omega)]
      exact h
    obtain ⟨s, hsF, t, htF, hst⟩ := Finset.one_lt_card.mp hF
    simp only [Finset.mem_filter] at hsF htF
    exact Or.inl (hasMatching_of_pair_classes hconn hP
      (M := {s, t}) (by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hsF.1
        · exact htF.1)
      (Finset.card_pair hst)
      (by
        intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hsF.2
        · exact htF.2))

/-- Saving at least three is witnessed by a matching of size 3 in
`H`, a dominated triple disjoint from an `H`-edge, or a dominated
quadruple. -/
theorem witness_of_saving_ge_three (hconn : G.Connected)
    {P : Finset (Finset V)} (hP : IsDominatedPartition G P)
    (h : 3 ≤ ∑ s ∈ P, (s.card - 1)) :
    HasMatching G 3 ∨
    (∃ s a b, s.card = 3 ∧ DominatedSet G s ∧
      (distTwoGraph G).Adj a b ∧ a ∉ s ∧ b ∉ s) ∨
    ∃ s, s.card = 4 ∧ DominatedSet G s := by
  by_cases h4 : ∃ s ∈ P, 4 ≤ s.card
  · obtain ⟨s, hsP, hs4⟩ := h4
    obtain ⟨t, hts, ht4⟩ := Finset.exists_subset_card_eq hs4
    exact Or.inr (Or.inr ⟨t, ht4,
      dominatedSet_subset (hP.1 s hsP).2 hts⟩)
  · push Not at h4
    by_cases h3 : ∃ s ∈ P, s.card = 3
    · obtain ⟨s, hsP, hs3⟩ := h3
      by_cases hother : ∃ t ∈ P, t ≠ s ∧ 2 ≤ t.card
      · obtain ⟨t, htP, hts, ht2⟩ := hother
        obtain ⟨p, hpt, hp2⟩ := Finset.exists_subset_card_eq ht2
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hp2
        have hdisj : Disjoint s t := hP.2.1 s hsP t htP (Ne.symm hts)
        have ha : a ∉ s := fun ha =>
          Finset.disjoint_left.mp hdisj ha (hpt (by simp))
        have hb : b ∉ s := fun hb =>
          Finset.disjoint_left.mp hdisj hb (hpt (by simp))
        exact Or.inr (Or.inl ⟨s, a, b, hs3, (hP.1 s hsP).2,
          (dominatedSet_pair_iff hconn hab).mp
            (dominatedSet_subset (hP.1 t htP).2 hpt), ha, hb⟩)
      · push Not at hother
        have hsum : ∑ x ∈ P, (x.card - 1) = 2 := by
          have hsplit := Finset.add_sum_erase P (fun x => x.card - 1) hsP
          have herase : ∑ x ∈ P.erase s, (x.card - 1) = 0 := by
            apply Finset.sum_eq_zero
            intro x hx
            rw [Finset.mem_erase] at hx
            have hlt := hother x hx.2 hx.1
            have hpos := (hP.1 x hx.2).1.card_pos
            omega
          omega
        omega
    · push Not at h3
      have h2 : ∀ s ∈ P, s.card ≤ 2 := by
        intro s hs
        have := h4 s hs
        have := h3 s hs
        omega
      have hF : 3 ≤ (P.filter (fun s => s.card = 2)).card := by
        rw [← saving_eq_card_filter_two hP h2]
        exact h
      obtain ⟨s, hsF, t, htF, u, huF, hst, hsu, htu⟩ :=
        Finset.two_lt_card.mp hF
      simp only [Finset.mem_filter] at hsF htF huF
      refine Or.inl (hasMatching_of_pair_classes hconn hP
        (M := {s, t, u}) ?_ ?_ ?_)
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hsF.1
        · exact htF.1
        · exact huF.1
      · rw [Finset.card_insert_of_notMem, Finset.card_pair htu]
        simp [hst, hsu]
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact hsF.2
        · exact htF.2
        · exact huF.2

/-- A matching in `H` is a disjoint family of dominated pairs,
with total saving equal to its size. -/
theorem exists_partition_of_matching (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (hM : HasMatching G k) :
    ∃ P, IsDominatedPartition G P ∧
      P.card + k = Fintype.card V := by
  obtain ⟨M, hcard, hedge, hdisj⟩ := hM
  have hQ : ∀ e ∈ M, e.Nonempty ∧ DominatedSet G e := by
    intro e he
    obtain ⟨a, b, rfl, hadj⟩ := hedge e he
    have hab : a ≠ b := (distTwoGraph_adj_iff hconn |>.mp hadj).1
    exact ⟨⟨a, Finset.mem_insert_self a {b}⟩,
      (dominatedSet_pair_iff hconn hab).mpr hadj⟩
  obtain ⟨P, hP, hsave⟩ :=
    exists_partition_of_disjoint_family hconn hn hQ hdisj
  refine ⟨P, hP, ?_⟩
  have hsum : ∑ e ∈ M, (e.card - 1) = k := by
    rw [← hcard]
    rw [Finset.sum_congr rfl (g := fun _ => 1) (by
      intro e he
      obtain ⟨a, b, rfl, hadj⟩ := hedge e he
      have hab : a ≠ b := (distTwoGraph_adj_iff hconn |>.mp hadj).1
      rw [Finset.card_pair hab])]
    simp
  omega

/-- **Exact local criterion.** For a connected graph `G` of order
`n ≥ 4`, `χ_dom(G) = n - 2` if and only if (i) `H` contains a
matching of size 2 or `G` contains a dominated triple, and (ii)
`H` contains no matching of size 3, `G` contains no dominated
triple disjoint from an `H`-edge, and `G` contains no dominated
quadruple. -/
theorem chiDom_eq_card_sub_two_iff (hconn : G.Connected)
    (hn : 4 ≤ Fintype.card V) :
    chiDom G = Fintype.card V - 2 ↔
      (HasMatching G 2 ∨ ∃ s, s.card = 3 ∧ DominatedSet G s) ∧
      ¬ HasMatching G 3 ∧
      ¬ (∃ s a b, s.card = 3 ∧ DominatedSet G s ∧
        (distTwoGraph G).Adj a b ∧ a ∉ s ∧ b ∉ s) ∧
      ¬ ∃ s, s.card = 4 ∧ DominatedSet G s := by
  have hn2 : 2 ≤ Fintype.card V := by omega
  -- The all-singleton coloring shows the defining set is nonempty.
  obtain ⟨P₀, hP₀, hcard₀⟩ := exists_partition_of_disjoint_family
    hconn hn2 (Q := ∅) (by simp) (by simp)
  simp only [Finset.sum_empty, add_zero] at hcard₀
  have hne : {k | ∃ P, IsDominatedPartition G P ∧ P.card = k}.Nonempty :=
    ⟨Fintype.card V, P₀, hP₀, hcard₀⟩
  obtain ⟨Pχ, hPχ, hχcard⟩ := Nat.sInf_mem hne
  have hχle : ∀ P, IsDominatedPartition G P → chiDom G ≤ P.card :=
    fun P hP => Nat.sInf_le ⟨P, hP, rfl⟩
  have hχeq : chiDom G = Pχ.card := hχcard.symm
  -- Saving at least two, in both directions.
  have hsave2 : (∃ P, IsDominatedPartition G P ∧
        P.card ≤ Fintype.card V - 2) ↔
      HasMatching G 2 ∨ ∃ s, s.card = 3 ∧ DominatedSet G s := by
    constructor
    · rintro ⟨P, hP, hcard⟩
      have hid := partition_card_add_saving hP
      exact witness_of_saving_ge_two hconn hP (by omega)
    · rintro (hM | ⟨s, hs3, hsdom⟩)
      · obtain ⟨P, hP, hcard⟩ :=
          exists_partition_of_matching hconn hn2 hM
        exact ⟨P, hP, by omega⟩
      · obtain ⟨P, hP, hsave⟩ := exists_partition_of_disjoint_family
          hconn hn2 (Q := {s}) (by
            intro t ht
            simp only [Finset.mem_singleton] at ht
            subst ht
            exact ⟨Finset.card_pos.mp (by omega), hsdom⟩) (by
            intro t ht u hu htu
            simp only [Finset.mem_singleton] at ht hu
            exact absurd (ht.trans hu.symm) htu)
        simp [hs3] at hsave
        exact ⟨P, hP, by omega⟩
  -- Saving at least three, in both directions.
  have hsave3 : (∃ P, IsDominatedPartition G P ∧
        P.card ≤ Fintype.card V - 3) ↔
      HasMatching G 3 ∨
      (∃ s a b, s.card = 3 ∧ DominatedSet G s ∧
        (distTwoGraph G).Adj a b ∧ a ∉ s ∧ b ∉ s) ∨
      ∃ s, s.card = 4 ∧ DominatedSet G s := by
    constructor
    · rintro ⟨P, hP, hcard⟩
      have hid := partition_card_add_saving hP
      exact witness_of_saving_ge_three hconn hP (by omega)
    · rintro (hM | ⟨s, a, b, hs3, hsdom, hadj, ha, hb⟩ |
        ⟨s, hs4, hsdom⟩)
      · obtain ⟨P, hP, hcard⟩ :=
          exists_partition_of_matching hconn hn2 hM
        exact ⟨P, hP, by omega⟩
      · have hab : a ≠ b := (distTwoGraph_adj_iff hconn |>.mp hadj).1
        have hpair : DominatedSet G {a, b} :=
          (dominatedSet_pair_iff hconn hab).mpr hadj
        have hsne : s ≠ {a, b} := by
          intro h
          rw [h, Finset.card_pair hab] at hs3
          omega
        obtain ⟨P, hP, hsave⟩ := exists_partition_of_disjoint_family
          hconn hn2 (Q := {s, {a, b}}) (by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact ⟨Finset.card_pos.mp (by omega), hsdom⟩
            · exact ⟨⟨a, Finset.mem_insert_self a {b}⟩, hpair⟩) (by
            intro t ht u hu htu
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht hu
            rcases ht with rfl | rfl <;> rcases hu with rfl | rfl
            · exact absurd rfl htu
            · rw [Finset.disjoint_left]
              intro x hxs hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ha hxs
              · exact hb hxs
            · rw [Finset.disjoint_left]
              intro x hx hxt
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact ha hxt
              · exact hb hxt
            · exact absurd rfl htu)
        rw [Finset.sum_pair hsne, hs3, Finset.card_pair hab] at hsave
        exact ⟨P, hP, by omega⟩
      · obtain ⟨P, hP, hsave⟩ := exists_partition_of_disjoint_family
          hconn hn2 (Q := {s}) (by
            intro t ht
            simp only [Finset.mem_singleton] at ht
            subst ht
            exact ⟨Finset.card_pos.mp (by omega), hsdom⟩) (by
            intro t ht u hu htu
            simp only [Finset.mem_singleton] at ht hu
            exact absurd (ht.trans hu.symm) htu)
        simp [hs4] at hsave
        exact ⟨P, hP, by omega⟩
  constructor
  · intro hχ
    have hle : Pχ.card ≤ Fintype.card V - 2 := by omega
    have hnot : ¬ ∃ P, IsDominatedPartition G P ∧
        P.card ≤ Fintype.card V - 3 := by
      rintro ⟨P, hP, hcard⟩
      have := hχle P hP
      omega
    rw [hsave3] at hnot
    exact ⟨hsave2.mp ⟨Pχ, hPχ, hle⟩,
      fun h => hnot (Or.inl h),
      fun h => hnot (Or.inr (Or.inl h)),
      fun h => hnot (Or.inr (Or.inr h))⟩
  · rintro ⟨hcond1, hcond2, hcond3, hcond4⟩
    obtain ⟨P, hP, hcard⟩ := hsave2.mpr hcond1
    have hupper : chiDom G ≤ Fintype.card V - 2 :=
      le_trans (hχle P hP) hcard
    have hnot : ¬ ∃ P, IsDominatedPartition G P ∧
        P.card ≤ Fintype.card V - 3 := by
      rw [hsave3]
      rintro (h | h | h)
      · exact hcond2 h
      · exact hcond3 h
      · exact hcond4 h
    have hlower : Fintype.card V - 2 ≤ chiDom G := by
      by_contra hlt
      push Not at hlt
      exact hnot ⟨Pχ, hPχ, by omega⟩
    omega


open Finset

/-- 固定缺陷的有限见证：非单点支配类彼此不交，节省数恰为 t。 -/
def dc_family (G : SimpleGraph V) (Q : Finset (Finset V)) : Prop :=
  (∀ s ∈ Q, 2 ≤ s.card ∧ DominatedSet G s) ∧
  ∀ s ∈ Q, ∀ u ∈ Q, s ≠ u → Disjoint s u

def dc_witness (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ Q, dc_family G Q ∧ ∑ s ∈ Q, (s.card-1) = t

omit [Fintype V] in
/-- 在任意不交类族内截取恰好 t 的节省量，保留原类内的支配性。 -/
theorem dc_trim {Q : Finset (Finset V)} {t : ℕ}
    (hQ : ∀ s ∈ Q, DominatedSet G s)
    (hD : ∀ s ∈ Q, ∀ u ∈ Q, s ≠ u → Disjoint s u)
    (ht : t ≤ ∑ s ∈ Q, (s.card-1)) :
    ∃ R, dc_family G R ∧ (∑ s ∈ R, (s.card-1) = t) ∧
      ∀ u ∈ R, ∃ s ∈ Q, u ⊆ s := by
  classical
  induction Q using Finset.induction_on generalizing t with
  | empty =>
    have h : t = 0 := by simpa using ht
    exact ⟨∅,by simp [dc_family],by simp [h],by simp⟩
  | @insert s Q hs ih =>
    by_cases h0 : t = 0
    · exact ⟨∅,by simp [dc_family],by simp [h0],by simp⟩
    rw [Finset.sum_insert hs] at ht
    by_cases h : t ≤ s.card-1
    · obtain ⟨u,hu,hc⟩ := Finset.exists_subset_card_eq (show t+1 ≤ s.card by omega)
      refine ⟨{u},?_,by simp [hc],?_⟩
      · constructor
        · intro v hv
          rw [Finset.mem_singleton] at hv
          subst v
          exact ⟨by omega,dominatedSet_subset (hQ s (mem_insert_self _ _)) hu⟩
        · simp
      · intro v hv
        rw [mem_singleton] at hv
        exact ⟨s,mem_insert_self _ _,hv ▸ hu⟩
    · have hq : ∀ u ∈ Q, DominatedSet G u := fun u hu => hQ u (mem_insert_of_mem hu)
      have hd : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → Disjoint u v :=
        fun u hu v hv => hD u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
      obtain ⟨R,hR,hc,hsrc⟩ := ih hq hd (t := t-(s.card-1)) (by omega)
      have hsrc' : ∀ u ∈ R, ∃ v ∈ insert s Q, u ⊆ v := fun u hu =>
        (hsrc u hu).imp fun v hv => ⟨mem_insert_of_mem hv.1,hv.2⟩
      by_cases hsmall : s.card ≤ 1
      · exact ⟨R,hR,by omega,hsrc'⟩
      have hSR (u) (hu : u ∈ R) : Disjoint s u := by
        obtain ⟨v,hv,huv⟩ := hsrc u hu
        exact (hD s (mem_insert_self _ _) v (mem_insert_of_mem hv)
          (fun e => hs (e.symm ▸ hv))).mono_right huv
      have hsR : s ∉ R := by
        intro he
        have he' := (Finset.disjoint_self_iff_empty _).mp (hSR s he)
        simp [he'] at hsmall
      refine ⟨insert s R,⟨?_,?_⟩,?_,?_⟩
      · intro u hu
        rcases mem_insert.mp hu with he|hu
        · subst u
          exact ⟨by omega,hQ s (mem_insert_self _ _)⟩
        · exact hR.1 u hu
      · intro u hu v hv huv
        rcases mem_insert.mp hu with he|hu
        · subst u
          rcases mem_insert.mp hv with he|hv
          · exact (huv he.symm).elim
          · exact hSR v hv
        · rcases mem_insert.mp hv with he|hv
          · subst v
            exact (hSR u hu).symm
          · exact hR.2 u hu v hv huv
      · rw [Finset.sum_insert hsR,hc]
        omega
      · intro u hu
        rcases mem_insert.mp hu with he|hu
        · subst u
          exact ⟨s,mem_insert_self _ _,Subset.rfl⟩
        · exact hsrc' u hu

/-- 任意阈值 t 的精确充要条件。 -/
theorem dc_threshold (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (t : ℕ) :
    chiDom G + t ≤ Fintype.card V ↔ dc_witness G t := by
  constructor
  · intro ht
    obtain ⟨P,hP,_⟩ := exists_partition_of_disjoint_family
      hconn hn (Q := ∅) (by simp) (by simp)
    obtain ⟨Q,hQ,hc⟩ := Nat.sInf_mem
      (s := {k | ∃ P, IsDominatedPartition G P ∧ P.card = k}) ⟨P.card,P,hP,rfl⟩
    change Q.card = chiDom G at hc
    have he := partition_card_add_saving hQ
    obtain ⟨R,hR,hs,_⟩ := dc_trim (fun s hs => (hQ.1 s hs).2) hQ.2.1 (t := t) (by omega)
    exact ⟨R,hR,hs⟩
  · rintro ⟨Q,hQ,ht⟩
    obtain ⟨P,hP,hc⟩ := exists_partition_of_disjoint_family hconn hn
      (fun s hs => ⟨Finset.card_pos.mp (by have := (hQ.1 s hs).1; omega),(hQ.1 s hs).2⟩) hQ.2
    have hle : chiDom G ≤ P.card := Nat.sInf_le ⟨P,hP,rfl⟩
    omega

/-- 纸稿末节：任意固定缺陷的完整有限判据。 -/
theorem dc_fixed_defect (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) (t : ℕ) :
    Fintype.card V - chiDom G = t ↔ dc_witness G t ∧ ¬ dc_witness G (t+1) := by
  have hle : chiDom G ≤ Fintype.card V :=
    (add_zero (chiDom G)) ▸ (dc_threshold hconn hn 0).mpr ⟨∅,by simp [dc_family],by simp⟩
  rw [← dc_threshold hconn hn t,← dc_threshold hconn hn (t+1)]
  omega

/-- 直接有限搜索上述见证；不存在额外判定公理。 -/
def dc_localCheck (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) (Q : Finset (Finset V)) : Bool :=
  decide (∀ s ∈ Q, 2 ≤ s.card ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬G.Adj x y) ∧ ∃ w, ∀ x ∈ s, G.Adj w x) &&
    decide (∀ s ∈ Q, ∀ u ∈ Q, s ≠ u → Disjoint s u) &&
    decide (∑ s ∈ Q, (s.card-1) = t)

def dc_check (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) : Bool :=
  decide (∃ Q : Finset (Finset V), dc_localCheck G t Q = true)

theorem dc_check_correct (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ) :
    dc_check G t = true ↔ dc_witness G t := by
  unfold dc_check
  rw [decide_eq_true_eq]
  simp only [dc_localCheck,Bool.and_eq_true,decide_eq_true_eq,dc_witness,dc_family,DominatedSet,and_assoc]

theorem dc_fixed_defect_check [DecidableRel G.Adj] (hconn : G.Connected)
    (hn : 2 ≤ Fintype.card V) (t : ℕ) :
    Fintype.card V - chiDom G = t ↔ dc_check G t = true ∧ dc_check G (t+1) = false := by
  rw [dc_fixed_defect hconn hn t,← dc_check_correct G t,← dc_check_correct G (t+1)]
  simp

end DominatedColoring
