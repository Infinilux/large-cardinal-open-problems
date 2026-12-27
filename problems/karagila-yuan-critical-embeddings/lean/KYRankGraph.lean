import Mathlib.SetTheory.ZFC.VonNeumann

/-! Rank bounds for the actual local choice sets and the cofinal graphs
in §§4–5. The graph of an unbounded-domain row selection need not have
rank strictly below κ; the following estimate is rank ≤ κ. -/

namespace KYRankGraph
open Set Ordinal
universe u

/-- Finite set codings stay below a limit cutoff. The condition is exactly
the successor closure used below, not an assumption on any graph. -/
def SuccClosed (κ : Ordinal.{u}) : Prop :=
  ∀ {α}, α < κ → Order.succ α < κ

theorem rank_kuratowski_lt {κ : Ordinal.{u}} (hκ : SuccClosed κ)
    {a b : ZFSet.{u}} (ha : a.rank < κ) (hb : b.rank < κ) :
    (ZFSet.pair a b).rank < κ := by
  unfold ZFSet.pair
  rw [ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  exact max_lt (hκ (hκ ha)) (hκ (max_lt (hκ ha) (hκ hb)))

/-- A set whose entries are all coded low-rank graph pairs itself has rank
at most κ, so it belongs to V_(κ+1) even when its graph ranks are cofinal. -/
theorem rank_graph_le {κ : Ordinal.{u}} (hκ : SuccClosed κ)
    (graph : ZFSet.{u})
    (entries : ∀ p ∈ graph, ∃ a b, a.rank < κ ∧ b.rank < κ ∧ p = ZFSet.pair a b) :
    graph.rank ≤ κ := by
  apply ZFSet.rank_le_iff.mpr
  intro p hp
  obtain ⟨a, b, ha, hb, rfl⟩ := entries p hp
  exact rank_kuratowski_lt hκ ha hb

/-- For a graph already coded as a relation on low-rank sets, passing to
any subgraph cannot increase its rank, independent of internal choice. -/
theorem rank_subgraph_le {κ : Ordinal.{u}} (hκ : SuccClosed κ)
    (graph subgraph : ZFSet.{u}) (subset : subgraph ⊆ graph)
    (entries : ∀ p ∈ graph, ∃ a b, a.rank < κ ∧ b.rank < κ ∧ p = ZFSet.pair a b) :
    subgraph.rank ≤ κ :=
  (ZFSet.rank_mono subset).trans (rank_graph_le hκ graph entries)

/-- Use any bound β for the ranks of the coordinate labels and members.
If β and its successors stay below κ, the entire local graph is itself
strictly below κ (not just in V_(κ+1)). -/
theorem rank_localGraph_lt {β κ : Ordinal.{u}} (hκ : SuccClosed κ) (hβ : β < κ)
    (graph : ZFSet.{u})
    (entries : ∀ p ∈ graph, ∃ a b, a.rank ≤ β ∧ b.rank ≤ β ∧ p = ZFSet.pair a b) :
    graph.rank < κ := by
  have h : graph.rank ≤ Order.succ (Order.succ (Order.succ β)) := by
    apply ZFSet.rank_le_iff.mpr
    intro p hp
    obtain ⟨a, b, ha, hb, rfl⟩ := entries p hp
    unfold ZFSet.pair
    rw [ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
    exact lt_of_le_of_lt
      (max_le (Order.succ_le_succ (Order.succ_le_succ ha))
        (Order.succ_le_succ (max_le (Order.succ_le_succ ha) (Order.succ_le_succ hb))))
      (Order.lt_succ _)
  exact h.trans_lt (hκ (hκ (hκ hβ)))

/-- An actual set-coded single-valued choice graph. The family graph has
Kuratowski pairs of input indices and nonempty sets as its own entries. -/
def ChoiceFor (family graph : ZFSet.{u}) : Prop :=
  (∀ p ∈ graph, ∃ i a b, ZFSet.pair i a ∈ family ∧ b ∈ a ∧ p = ZFSet.pair i b) ∧
  (∀ i a, ZFSet.pair i a ∈ family → ∃ b ∈ a, ZFSet.pair i b ∈ graph) ∧
  (∀ i a b, ZFSet.pair i a ∈ graph → ZFSet.pair i b ∈ graph → a = b)

theorem coordinates_rank_lt_of_pair {κ : Ordinal.{u}} {i a : ZFSet.{u}}
    (h : (ZFSet.pair i a).rank < κ) : i.rank < κ ∧ a.rank < κ := by
  have inner : ({i,a} : ZFSet) ∈ ZFSet.pair i a :=
    ZFSet.mem_pair.2 (Or.inr rfl)
  have hinner := (ZFSet.rank_lt_of_mem inner).trans h
  exact ⟨(ZFSet.rank_lt_of_mem (ZFSet.mem_pair.2 (Or.inl rfl) :
    i ∈ ({i,a} : ZFSet))).trans hinner,
    (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.2 (Or.inr rfl) :
    a ∈ ({i,a} : ZFSet))).trans hinner⟩

/-- Any choice graph for a low-rank family has rank at most κ. There is
no new choice principle involved in moving the existing graph into the
restricted domain. -/
theorem rank_choice_le {κ : Ordinal.{u}} (hκ : SuccClosed κ)
    {family graph : ZFSet.{u}} (hf : family.rank ≤ κ) (choice : ChoiceFor family graph) :
    graph.rank ≤ κ := by
  apply rank_graph_le hκ graph
  intro p hp
  obtain ⟨i, a, b, hi, hb, rfl⟩ := choice.1 p hp
  obtain ⟨hir, har⟩ := coordinates_rank_lt_of_pair ((ZFSet.rank_lt_of_mem hi).trans_le hf)
  exact ⟨i, b, hir, (ZFSet.rank_lt_of_mem hb).trans har, rfl⟩

theorem noChoice_iff_rankDomain {κ : Ordinal.{u}} (hκ : SuccClosed κ)
    (W : Set ZFSet.{u}) (family : ZFSet.{u}) (hf : family.rank ≤ κ) :
    (¬ ∃ graph ∈ W, ChoiceFor family graph) ↔
      ¬ ∃ graph ∈ W, graph.rank ≤ κ ∧ ChoiceFor family graph := by
  constructor
  · rintro no ⟨graph, hW, _, hc⟩
    exact no ⟨graph,hW,hc⟩
  · rintro no ⟨graph, hW, hc⟩
    exact no ⟨graph,hW,rank_choice_le hκ hf hc,hc⟩

#print axioms rank_kuratowski_lt
#print axioms rank_graph_le
#print axioms rank_localGraph_lt
#print axioms noChoice_iff_rankDomain

end KYRankGraph
