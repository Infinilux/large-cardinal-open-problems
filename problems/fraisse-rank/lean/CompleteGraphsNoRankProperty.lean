import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Finite.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# López-Callejas–Navarro-Castillo Question 7.2 (second question)

Strong amalgamation cannot replace free amalgamation in the Rank Property
theorem.  The class consists of finite complete simple graphs in a single
irreflexive binary relation.  We formalize the actual strong amalgam, the
full prime extension, the uniqueness of a one-point extension type, and the
transfinite rank recursion specialized to this class.
-/

set_option autoImplicit false

namespace CompleteGraphsNoRankProperty

open SimpleGraph
open Ordinal

universe u v

/-- The hereditary class of all finite complete simple graphs. -/
def InClass {V : Type u} (G : SimpleGraph V) : Prop :=
  Finite V ∧ G = completeGraph V

theorem class_complete {V : Type u} [Finite V] : InClass (completeGraph V) :=
  ⟨inferInstance, rfl⟩

theorem class_hereditary {V : Type u} {G : SimpleGraph V}
    (hG : InClass G) (s : Set V) : InClass (G.induce s) := by
  have hfin := hG.1
  rw [hG.2, induce_top]
  exact class_complete

theorem class_iso_closed {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : InClass G) (e : G ≃g H) :
    InClass H := by
  let _ : Finite V := hG.1
  refine ⟨Finite.of_injective e.symm e.symm.injective, ?_⟩
  apply SimpleGraph.ext
  funext x y
  apply propext
  have hc : ∀ a b : V, G.Adj a b ↔ a ≠ b := by intro a b; rw [hG.2]; simp
  calc
    H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := e.symm.map_rel_iff.symm
    _ ↔ e.symm x ≠ e.symm y := hc _ _
    _ ↔ x ≠ y := not_congr e.symm.injective.eq_iff
    _ ↔ (completeGraph W).Adj x y := (SimpleGraph.top_adj x y).symm

/-- One isomorphism type for every natural cardinality: in particular the
class has countably many isomorphism types and arbitrarily large members. -/
theorem class_iso_fin {V : Type u} {G : SimpleGraph V} (hG : InClass G) :
    ∃ n : ℕ, Nonempty (G ≃g completeGraph (Fin n)) := by
  classical
  let _ : Finite V := hG.1
  let _ := Fintype.ofFinite V
  rw [hG.2]
  exact ⟨Fintype.card V, ⟨SimpleGraph.Iso.completeGraph (Fintype.equivFin V)⟩⟩

theorem class_arbitrarily_large (n : ℕ) : InClass (completeGraph (Fin n)) :=
  class_complete

/-- Two finite complete graphs jointly embed in their complete disjoint union. -/
theorem joint_embedding {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : InClass G) (hH : InClass H) :
    ∃ (Z : Type u) (J : SimpleGraph Z), InClass J ∧
      Nonempty (G ↪g J) ∧ Nonempty (H ↪g J) := by
  let _ : Finite V := hG.1
  let _ : Finite W := hH.1
  refine ⟨V ⊕ W, completeGraph _, class_complete, ?_, ?_⟩
  · rw [hG.2]
    exact ⟨SimpleGraph.Embedding.completeGraph ⟨Sum.inl, Sum.inl_injective⟩⟩
  · rw [hH.2]
    exact ⟨SimpleGraph.Embedding.completeGraph ⟨Sum.inr, Sum.inr_injective⟩⟩

/-- Strong amalgamation with the exact intersection condition. -/
def StrongAmalgamation : Prop :=
  ∀ {A B C : Type u} {G : SimpleGraph A} {H : SimpleGraph B} {I : SimpleGraph C},
    InClass G → InClass H → InClass I →
      ∀ (f : G ↪g H) (g : G ↪g I),
        ∃ (D : Type u) (J : SimpleGraph D), InClass J ∧
          ∃ (i : H ↪g J) (j : I ↪g J),
            (∀ a, i (f a) = j (g a)) ∧
            (∀ b c, i b = j c → ∃ a, f a = b ∧ g a = c)

theorem strong_amalgamation : StrongAmalgamation.{u} := by
  classical
  intro A B C G H I hG hH hI f g
  let _ : Finite B := hH.1
  let _ : Finite C := hI.1
  let D := B ⊕ {c : C // c ∉ Set.range g}
  let l : B ↪ D := ⟨Sum.inl, Sum.inl_injective⟩
  let r : C → D := fun c =>
    if h : c ∈ Set.range g then Sum.inl (f (Classical.choose h))
    else Sum.inr ⟨c, h⟩
  have rinj : Function.Injective r := by
    intro c d heq
    by_cases hc : c ∈ Set.range g <;> by_cases hd : d ∈ Set.range g
    · have h : f (Classical.choose hc) = f (Classical.choose hd) := by
        exact Sum.inl.inj (by simpa only [r, dite_eq_left hc, dite_eq_left hd] using heq)
      have hh := congrArg g (f.injective h)
      exact (Classical.choose_spec hc).symm.trans (hh.trans (Classical.choose_spec hd))
    · simp only [r, dite_eq_left hc, dite_eq_right hd] at heq
      cases heq
    · simp only [r, dite_eq_right hc, dite_eq_left hd] at heq
      cases heq
    · have h : (⟨c, hc⟩ : {x : C // x ∉ Set.range g}) = ⟨d, hd⟩ := by
        exact Sum.inr.inj (by simpa only [r, dite_eq_right hc, dite_eq_right hd] using heq)
      exact congrArg Subtype.val h
  have overlap : ∀ a, l (f a) = r (g a) := by
    intro a
    have h : g a ∈ Set.range g := ⟨a, rfl⟩
    have eq : Classical.choose h = a := g.injective (Classical.choose_spec h)
    simp [l, r]
  have exactOverlap : ∀ b c, l b = r c → ∃ a, f a = b ∧ g a = c := by
    intro b c heq
    by_cases hc : c ∈ Set.range g
    · have hh : b = f (Classical.choose hc) := Sum.inl.inj (by
        simpa only [l, Function.Embedding.coeFn_mk, r, dite_eq_left hc] using heq)
      exact ⟨Classical.choose hc, hh.symm, Classical.choose_spec hc⟩
    · simp only [l, Function.Embedding.coeFn_mk, r, dite_eq_right hc] at heq
      cases heq
  refine ⟨D, completeGraph D, class_complete, ?_⟩
  let i : H ↪g completeGraph D :=
    ⟨l, by intro b c; simp [hH.2, l.injective.eq_iff]⟩
  let j : I ↪g completeGraph D :=
    ⟨⟨r, rinj⟩, by intro b c; simp [hI.2, rinj.eq_iff]⟩
  have icoe : ∀ b, i b = l b := by intro b; rfl
  have jcoe : ∀ c, j c = r c := by intro c; rfl
  exact ⟨i, j, fun a => by rw [icoe, jcoe]; exact overlap a,
    fun b c h => exactOverlap b c (by simpa only [icoe, jcoe] using h)⟩

/-- A full one-point extension in the simple graph signature (the new vertex
is adjacent to each old vertex), exactly Definition 4.3 specialized to graphs. -/
def FullExtensionProperty : Prop :=
  ∀ {V : Type u} {G : SimpleGraph V}, InClass G →
    ∃ (W : Type u) (H : SimpleGraph W), InClass H ∧
      ∃ (e : G ↪g H) (x : W), x ∉ Set.range e ∧
        (∀ y, y = x ∨ y ∈ Set.range e) ∧ ∀ a, H.Adj x (e a)

theorem full_extension : FullExtensionProperty.{u} := by
  intro V G hG
  let _ : Finite V := hG.1
  refine ⟨Option V, completeGraph _, class_complete, ?_⟩
  rw [hG.2]
  let e := SimpleGraph.Embedding.completeGraph
    (⟨Option.some, Option.some_injective V⟩ : V ↪ Option V)
  refine ⟨e, none, ?_, ?_, ?_⟩
  · rintro ⟨a, ha⟩
    change some a = none at ha
    contradiction
  · intro y
    cases y with
    | none => exact Or.inl rfl
    | some y => exact Or.inr ⟨y, rfl⟩
  · intro a
    change (completeGraph (Option V)).Adj none (some a)
    simp

/-- A countable structure in the class of unions of ascending chains of
finite complete graphs, up to isomorphism (the original sigma F). -/
def SigmaMember {X : Type u} [DecidableEq X] (G : SimpleGraph X) : Prop :=
  Countable X ∧ ∃ chain : ℕ → Finset X,
    Monotone chain ∧ (∀ x, ∃ n, x ∈ chain n) ∧
      ∀ n, InClass (G.induce (chain n : Set X))

theorem sigma_member_complete {X : Type u} [DecidableEq X] {G : SimpleGraph X}
    (h : SigmaMember G) : G = completeGraph X := by
  obtain ⟨_, cs, hm, hu, hc⟩ := h
  apply SimpleGraph.ext
  funext x y
  apply propext
  constructor
  · intro hxy
    exact (SimpleGraph.top_adj x y).mpr (G.ne_of_adj hxy)
  · intro hxy
    have hne : x ≠ y := (SimpleGraph.top_adj x y).mp hxy
    obtain ⟨i, hi⟩ := hu x
    obtain ⟨j, hj⟩ := hu y
    let n := max i j
    let x' : (cs n : Set X) := ⟨x, hm (le_max_left _ _) hi⟩
    let y' : (cs n : Set X) := ⟨y, hm (le_max_right _ _) hj⟩
    have hh : (G.induce (cs n : Set X)).Adj x' y' := by
      rw [(hc n).2]
      apply (SimpleGraph.top_adj _ _).mpr
      intro he
      exact hne (congrArg Subtype.val he)
    exact hh

/-- Conversely every at most countable complete graph is a union of an
ascending chain from the finite class, so the representation of sigma F is exact. -/
theorem complete_is_sigma_member {X : Type u} [DecidableEq X] [Countable X] :
    SigmaMember (completeGraph X) := by
  classical
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat X
  let cut : ℕ → Set X := fun n => code ⁻¹' Set.Iic n
  have hcut : ∀ n, (cut n).Finite := fun n =>
    (Set.finite_Iic n).preimage_embedding ⟨code, hcode⟩
  let cs : ℕ → Finset X := fun n => (hcut n).toFinset
  refine ⟨inferInstance, cs, ?_, ?_, ?_⟩
  · intro i j hij x hx
    have hm : x ∈ cut i := (hcut i).mem_toFinset.mp hx
    exact (hcut j).mem_toFinset.mpr (show code x ≤ j from (show code x ≤ i from hm).trans hij)
  · intro x
    refine ⟨code x, (hcut (code x)).mem_toFinset.mpr ?_⟩
    change code x ≤ code x
    exact le_rfl
  · intro n
    rw [induce_top]
    exact class_complete

theorem sigma_member_iff {X : Type u} [DecidableEq X] {G : SimpleGraph X} :
    SigmaMember G ↔ Countable X ∧ G = completeGraph X := by
  constructor
  · intro h; exact ⟨h.1, sigma_member_complete h⟩
  · rintro ⟨hc, rfl⟩
    exact complete_is_sigma_member

/-- A prime extension in the complete-graph class adds exactly one vertex
over an embedding of the current finite position. -/
def PrimeExtension {A : Type u} {Y : Type v} (e : A ↪ Y) : Prop :=
  ∃ y, y ∉ Set.range e ∧ ∀ z, z = y ∨ z ∈ Set.range e

/-- Any prime extension of a complete graph is isomorphic over the base to
the canonical Option extension.  This proves uniqueness of the prime type. -/
theorem prime_extension_unique {A Y : Type u} (e : A ↪ Y) (h : PrimeExtension e) :
    ∃ q : Option A ≃ Y, ∀ a, q (some a) = e a := by
  classical
  obtain ⟨y, hy, hall⟩ := h
  let f : Option A → Y := fun o => o.elim y e
  have fi : Function.Injective f := by
    intro p q hp
    cases p <;> cases q
    · rfl
    · exact False.elim (hy ⟨_, hp.symm⟩)
    · exact False.elim (hy ⟨_, hp⟩)
    · congr
      exact e.injective hp
  have fs : Function.Surjective f := by
    intro z
    rcases hall z with hz | ⟨a, ha⟩
    · exact ⟨none, hz.symm⟩
    · exact ⟨some a, ha⟩
  refine ⟨Equiv.ofBijective f ⟨fi, fs⟩, ?_⟩
  intro a; rfl

theorem prime_extension_finite {A Y : Type u} [Finite A] (e : A ↪ Y)
    (h : PrimeExtension e) : Finite Y := by
  obtain ⟨q, _⟩ := prime_extension_unique e h
  exact Finite.of_injective q.symm q.symm.injective

/-- The preceding set isomorphism is a graph isomorphism of the one-point
extensions; it fixes the base in the required sense. -/
theorem prime_graph_extension_unique {A Y : Type u} (e : A ↪ Y)
    (h : PrimeExtension e) :
    ∃ q : completeGraph (Option A) ≃g completeGraph Y, ∀ a, q (some a) = e a := by
  obtain ⟨q, hq⟩ := prime_extension_unique e h
  exact ⟨SimpleGraph.Iso.completeGraph q, hq⟩

/-- Realization of a prime extension over a finite position in the complete
ambient graph, with exactly the indicated new vertex. -/
def Realizes {X : Type u} [DecidableEq X] (A : Finset X)
    {Y : Type u} (e : A ↪ Y) (x : X) : Prop :=
  ∃ g : Y ↪ X, (∀ a : A, g (e a) = a.val) ∧
    (∀ z, z ∈ Set.range g ↔ z ∈ insert x A) ∧ x ∉ A

/-- Every specific prime extension has a realization at exactly any unused
vertex.  Since all graphs are complete, these are graph embeddings. -/
theorem realizes_iff_unused {X : Type u} [DecidableEq X] (A : Finset X)
    {Y : Type u} (e : A ↪ Y) (he : PrimeExtension e) (x : X) :
    Realizes A e x ↔ x ∉ A := by
  constructor
  · rintro ⟨_, _, _, hx⟩; exact hx
  · intro hx
    obtain ⟨q, hq⟩ := prime_extension_unique e he
    let f : Option A → X := fun o => o.elim x Subtype.val
    have fi : Function.Injective f := by
      intro p q hp
      cases p <;> cases q
      · rfl
      · rename_i a
        have hh : x = a.val := hp
        exact False.elim (hx (by rw [hh]; exact a.property))
      · rename_i a
        have hh : a.val = x := hp
        exact False.elim (hx (by rw [← hh]; exact a.property))
      · congr
        exact Subtype.ext hp
    let g : Y ↪ X := ⟨fun y => f (q.symm y), fi.comp q.symm.injective⟩
    refine ⟨g, ?_, ?_, hx⟩
    · intro a
      have h : q.symm (e a) = some a := by rw [← hq, q.symm_apply_apply]
      change f (q.symm (e a)) = a.val
      rw [h]
      rfl
    · intro z
      constructor
      · rintro ⟨y, hy⟩
        change f (q.symm y) = z at hy
        cases ho : q.symm y with
        | none =>
          rw [ho] at hy
          exact Finset.mem_insert.mpr (Or.inl hy.symm)
        | some a =>
          rw [ho] at hy
          exact Finset.mem_insert.mpr (Or.inr (hy ▸ a.property))
      · intro hz
        rcases Finset.mem_insert.mp hz with h | h
        · refine ⟨q none, ?_⟩
          change f (q.symm (q none)) = z
          rw [q.symm_apply_apply]
          exact h.symm
        · refine ⟨q (some ⟨z,h⟩), ?_⟩
          change f (q.symm (q (some ⟨z,h⟩))) = z
          rw [q.symm_apply_apply]
          rfl

/-- Realization expressed literally as a graph embedding fixing the
position, rather than as the equivalent underlying set embedding. -/
theorem realizes_graph_iff {X : Type u} [DecidableEq X] (A : Finset X)
    {Y : Type u} (e : A ↪ Y) (x : X) :
    Realizes A e x ↔
      ∃ g : completeGraph Y ↪g completeGraph X,
        (∀ a : A, g (e a) = a.val) ∧
        (∀ z, z ∈ Set.range g ↔ z ∈ insert x A) ∧ x ∉ A := by
  constructor
  · rintro ⟨g, hg, hran, hx⟩
    exact ⟨SimpleGraph.Embedding.completeGraph g, hg, hran, hx⟩
  · rintro ⟨g, hg, hran, hx⟩
    exact ⟨g.toEmbedding, hg, hran, hx⟩

/-- In the successor clause of Definition 2.3 the universal demand for
every prime extension reduces, in this class, to a single unused point. -/
theorem source_successor_clause {X : Type u} [DecidableEq X]
    (A : Finset X) (R : Finset X → Prop) :
    (∀ (Y : Type u) (e : A ↪ Y), PrimeExtension e →
      ∃ x, Realizes A e x ∧ R (insert x A)) ↔
    ∃ x, x ∉ A ∧ R (insert x A) := by
  constructor
  · intro h
    let e : A ↪ Option A := ⟨Option.some, Option.some_injective A⟩
    have he : PrimeExtension e := by
      refine ⟨none, ?_, ?_⟩
      · rintro ⟨a, ha⟩
        change some a = none at ha
        contradiction
      · intro z
        cases z with
        | none => exact Or.inl rfl
        | some a => exact Or.inr ⟨a,rfl⟩
    obtain ⟨x, hx, hR⟩ := h (Option A) e he
    exact ⟨x, (realizes_iff_unused A e he x).mp hx, hR⟩
  · rintro ⟨x, hx, hR⟩ Y e he
    exact ⟨x, (realizes_iff_unused A e he x).mpr hx, hR⟩

/-- Rank ≥ α, using the equivalent all-smaller-ordinal recursion.  The
successor and limit clauses of the source are proved below. -/
def RankGE {X : Type u} [DecidableEq X] (alpha : Ordinal.{v}) (A : Finset X) : Prop :=
  ∀ beta, beta < alpha → ∃ x, x ∉ A ∧ RankGE beta (insert x A)
termination_by alpha
decreasing_by assumption

theorem rank_zero {X : Type u} [DecidableEq X] (A : Finset X) :
    RankGE (0 : Ordinal.{v}) A := by
  rw [RankGE]
  intro beta h
  exact False.elim (not_lt_zero h)

theorem rank_monotone {X : Type u} [DecidableEq X]
    {alpha beta : Ordinal.{v}} (hab : beta ≤ alpha) {A : Finset X}
    (h : RankGE alpha A) : RankGE beta A := by
  rw [RankGE] at h ⊢
  intro gamma hg
  exact h gamma (lt_of_lt_of_le hg hab)

theorem rank_succ {X : Type u} [DecidableEq X]
    (alpha : Ordinal.{v}) (A : Finset X) :
    RankGE (Order.succ alpha) A ↔ ∃ x, x ∉ A ∧ RankGE alpha (insert x A) := by
  rw [RankGE]
  constructor
  · intro h
    exact h alpha ((Order.lt_succ_iff.mpr le_rfl))
  · rintro ⟨x, hx, hr⟩ beta hb
    exact ⟨x, hx, rank_monotone (Order.le_of_lt_succ hb) hr⟩

/-- The rank recursion literally implements the universal prime-extension
challenge from the source, by the one-point type uniqueness theorem. -/
theorem rank_source_successor {X : Type u} [DecidableEq X]
    (alpha : Ordinal.{v}) (A : Finset X) :
    RankGE (Order.succ alpha) A ↔
      ∀ (Y : Type u) (e : A ↪ Y), PrimeExtension e →
      ∃ x, Realizes A e x ∧ RankGE alpha (insert x A) :=
  (rank_succ alpha A).trans (source_successor_clause A (RankGE alpha)).symm

/-- Source Definition 2.3's exact limit clause, for a nonzero limit ordinal
characterized by closure of its strict predecessors under successor. -/
theorem rank_limit {X : Type u} [DecidableEq X]
    (alpha : Ordinal.{v}) (A : Finset X)
    (hlim : ∀ beta < alpha, Order.succ beta < alpha) :
    RankGE alpha A ↔ ∀ beta < alpha, RankGE beta A := by
  constructor
  · intro h beta hb
    exact rank_monotone hb.le h
  · intro h
    rw [RankGE]
    intro beta hb
    exact (rank_succ beta A).mp (h _ (hlim beta hb))

theorem rank_source_limit {X : Type u} [DecidableEq X]
    (alpha : Ordinal.{v}) (A : Finset X) (hlim : Order.IsSuccLimit alpha) :
    RankGE alpha A ↔ ∀ beta < alpha, RankGE beta A :=
  rank_limit alpha A (fun _ h => hlim.succ_lt h)

/-- Rank equal to an ordinal, as specified by the source recursion.
The alternative infinite rank means all ordinal lower bounds hold. -/
def RankIs {X : Type u} [DecidableEq X] (alpha : Ordinal.{v}) (A : Finset X) : Prop :=
  RankGE alpha A ∧ ¬ RankGE (Order.succ alpha) A

def InfiniteRank {X : Type u} [DecidableEq X] (A : Finset X) : Prop :=
  ∀ alpha : Ordinal.{v}, RankGE alpha A

/-- The successor characterization of exact rank agrees with the maximal
ordinal lower bound, as in the source's supremum convention. -/
theorem rank_is_iff_max {X : Type u} [DecidableEq X]
    (alpha : Ordinal.{v}) (A : Finset X) :
    RankIs alpha A ↔ RankGE alpha A ∧ ∀ beta, RankGE beta A → beta ≤ alpha := by
  constructor
  · rintro ⟨ha, hs⟩
    refine ⟨ha, fun beta hb => ?_⟩
    by_contra hn
    have hlt : alpha < beta := lt_of_not_ge hn
    exact hs (rank_monotone (Order.succ_le_iff.mpr hlt) hb)
  · rintro ⟨ha, hmax⟩
    refine ⟨ha, fun h => ?_⟩
    exact (not_le_of_gt (Order.lt_succ_iff.mpr le_rfl)) (hmax _ h)

/-- For finite X and every finite position, the rank lower bounds at the
finite ordinals are exactly the number of unused vertices. -/
theorem rank_finite_nat {X : Type u} [Fintype X] [DecidableEq X] (n : ℕ)
    (A : Finset X) :
    RankGE (n : Ordinal.{v}) A ↔ n ≤ (Finset.univ \ A).card := by
  induction n generalizing A with
  | zero => exact ⟨fun _ => Nat.zero_le _, fun _ => rank_zero A⟩
  | succ n ih =>
    rw [Nat.cast_add_one, ← Order.succ_eq_add_one, rank_succ]
    constructor
    · rintro ⟨x, hx, h⟩
      have hc := (ih (insert x A)).mp h
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem (by simp [hx])] at hc
      have hp : 0 < (Finset.univ \ A).card :=
        Finset.card_pos.mpr ⟨x, by simp [hx]⟩
      omega
    · intro h
      have hp : 0 < (Finset.univ \ A).card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hp
      have hA : x ∉ A := by simpa using hx
      refine ⟨x, hA, (ih _).mpr ?_⟩
      rw [Finset.sdiff_insert, Finset.card_erase_of_mem hx]
      omega

/-- Exact finite rank: number of vertices of X missing from A. -/
theorem rank_finite_exact {X : Type u} [Fintype X] [DecidableEq X] (A : Finset X) :
    RankIs ((Finset.univ \ A).card : Ordinal.{v}) A := by
  refine ⟨(rank_finite_nat _ A).mpr le_rfl, ?_⟩
  rw [Order.succ_eq_add_one, ← Nat.cast_add_one]
  intro h
  have hh := (rank_finite_nat _ A).mp h
  omega

/-- Every finite position in an infinite ambient complete graph has
infinite rank: transfinite induction always supplies another unused point. -/
theorem rank_infinite {X : Type u} [Infinite X] [DecidableEq X] (A : Finset X) :
    InfiniteRank.{u,v} A := by
  intro alpha
  induction alpha using WellFoundedLT.induction generalizing A with
  | ind alpha ih =>
    rw [RankGE]
    intro beta hb
    obtain ⟨x, _, hx⟩ := Set.infinite_univ.exists_notMem_finset A
    exact ⟨x, hx, ih beta hb (insert x A)⟩

/-- No complete graph, even of arbitrary cardinality, has rank omega. -/
theorem no_omega_rank {X : Type u} [DecidableEq X] (A : Finset X) :
    ¬ RankIs (Ordinal.omega0 : Ordinal.{u}) A := by
  classical
  by_cases hf : Finite X
  · let _ : Finite X := hf
    let _ := Fintype.ofFinite X
    intro h
    have hr := rank_finite_exact.{u,u} A
    have le : Order.succ ((Finset.univ \ A).card : Ordinal.{u}) ≤ Ordinal.omega0 := by
      rw [Order.succ_eq_add_one, ← Nat.cast_add_one]
      exact (Ordinal.natCast_lt_omega0 _).le
    exact hr.2 (rank_monotone le h.1)
  · let _ : Infinite X := not_finite_iff_infinite.mp hf
    intro h
    exact h.2 (rank_infinite.{u,u} A _)

/-- The Rank Property for this finite class: every countable ordinal must be
realized by a countable union of members.  Countability is expressed using the
ordinal's cardinality, and the rank is taken at the empty position. -/
def RankProperty : Prop :=
  ∀ alpha : Ordinal.{u}, alpha.card ≤ Cardinal.aleph0 →
    ∃ (X : Type u) (_ : DecidableEq X) (G : SimpleGraph X),
      SigmaMember G ∧ RankIs alpha (∅ : Finset X)

theorem not_rank_property : ¬ RankProperty.{u} := by
  intro h
  have hc : (Ordinal.omega0 : Ordinal.{u}).card ≤ Cardinal.aleph0 := by
    rw [Ordinal.card_omega0]
  obtain ⟨X, inst, G, hs, hr⟩ := h Ordinal.omega0 hc
  have hG := sigma_member_complete hs
  subst G
  exact no_omega_rank (∅ : Finset X) hr

/-- Explicit Fraïssé-class requirements (hereditary, invariant under
isomorphisms, countably many isomorphism types via finite representatives,
arbitrarily large members and joint embedding). The amalgamation property
is included in the stronger StrongAmalgamation conjunct below. -/
def FraisseClassBasics : Prop :=
  (∀ {V : Type u} {G : SimpleGraph V}, InClass G → ∀ s : Set V, InClass (G.induce s)) ∧
  (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
    InClass G → (G ≃g H) → InClass H) ∧
  (∀ {V : Type u} {G : SimpleGraph V},
    InClass G → ∃ n : ℕ, Nonempty (G ≃g completeGraph (Fin n))) ∧
  (∀ n : ℕ, InClass (completeGraph (Fin n))) ∧
  (∀ {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W},
    InClass G → InClass H → ∃ (D : Type u) (J : SimpleGraph D), InClass J ∧
      Nonempty (G ↪g J) ∧ Nonempty (H ↪g J))

theorem fraisse_class_basics : FraisseClassBasics.{u} :=
  ⟨fun h => class_hereditary h, fun h e => class_iso_closed h e,
    fun h => class_iso_fin h, class_arbitrarily_large, fun h k => joint_embedding h k⟩

/-- The actual counterexample requested by the yes/no second subquestion:
this class has strong amalgamation and the full extension property, but not
the Rank Property.  Its hereditary/JEP/countability facts are established
above, so it is a Fraïssé class. -/
theorem q7_2_counterexample :
    FraisseClassBasics.{u} ∧ StrongAmalgamation.{u} ∧ FullExtensionProperty.{u} ∧ ¬ RankProperty.{u} :=
  ⟨fraisse_class_basics, strong_amalgamation, full_extension, not_rank_property⟩

#print axioms sigma_member_iff
#print axioms rank_source_successor
#print axioms rank_source_limit
#print axioms rank_is_iff_max
#print axioms rank_finite_exact
#print axioms rank_infinite
#print axioms q7_2_counterexample

end CompleteGraphsNoRankProperty
