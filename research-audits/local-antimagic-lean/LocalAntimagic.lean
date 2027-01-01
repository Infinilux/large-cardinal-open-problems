module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open scoped BigOperators
open SimpleGraph

namespace LocalAntimagic

section
variable {V : Type*} [DecidableEq V] [Fintype V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- 以从零开始的有限序数编码边标签，求点权时恢复标签的正整数值。 -/
abbrev ag_Label (G : SimpleGraph V) [DecidableRel G.Adj] :=
  G.edgeSet ≃ Fin (Fintype.card G.edgeSet)

def ag_weight (f : ag_Label G) (v : V) : ℕ :=
  ∑ e : G.edgeSet, if v ∈ (e : Sym2 V) then (f e).val + 1 else 0

def ag_proper (f : ag_Label G) : Prop :=
  ∀ v w, G.Adj v w → ag_weight f v ≠ ag_weight f w

def ag_colorable (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ f : ag_Label G, ag_proper f ∧ (Finset.univ.image (ag_weight f)).card ≤ k

/-- 无可行标号时取无穷，存在可行标号时取最少的不同点权数。 -/
noncomputable def ag_number (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ∞ :=
  ⨅ k : ℕ, ⨅ (_ : ag_colorable G k), (k : ℕ∞)

end

/-- 三个坐标依次为分量、二部侧及侧内编号。每个分量是 `K₂,₂ = C₄`。 -/
abbrev ag_Vertex (n : ℕ) := Fin n × Bool × Bool

def ag_four (n : ℕ) : SimpleGraph (ag_Vertex n) where
  Adj v w := v.1 = w.1 ∧ v.2.1 ≠ w.2.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

instance (n : ℕ) : DecidableRel (ag_four n).Adj := fun v w =>
  inferInstanceAs (Decidable (v.1 = w.1 ∧ v.2.1 ≠ w.2.1))

variable {n : ℕ}

/-- 二元边编号：布尔坐标分别给出两侧端点的侧内编号。 -/
private def ag_edge (e : ag_Vertex n) : (ag_four n).edgeSet :=
  ⟨s((e.1, false, e.2.1), (e.1, true, e.2.2)), ⟨rfl, Bool.false_ne_true⟩⟩

private theorem ag_edge_surjective : Function.Surjective (ag_edge (n := n)) := by
  rintro ⟨e, he⟩
  obtain ⟨⟨⟨i, p, a⟩, ⟨j, q, b⟩⟩, h⟩ := Sym2.mk_surjective e
  change s((i, p, a), (j, q, b)) = e at h
  subst e
  change i = j ∧ p ≠ q at he
  obtain ⟨rfl, h⟩ := he
  cases p <;> cases q
  · exact (h rfl).elim
  · exact ⟨(i, a, b), rfl⟩
  · exact ⟨(i, b, a), Subtype.ext (Sym2.eq_swap)⟩
  · exact (h rfl).elim

/-- 把两端按二部侧排列，取回唯一的边编号。 -/
private def ag_edge_index (n : ℕ) : (ag_four n).EdgeLabeling (ag_Vertex n) :=
  EdgeLabeling.mk
    (fun v w _ => if v.2.1 then (v.1, w.2.2, v.2.2) else (v.1, v.2.2, w.2.2))
    (by
      rintro ⟨i, p, a⟩ ⟨j, q, b⟩ h
      change i = j ∧ p ≠ q at h
      obtain ⟨rfl, h⟩ := h
      cases p <;> cases q <;> simp_all)

private def ag_edge_equiv (n : ℕ) : ag_Vertex n ≃ (ag_four n).edgeSet where
  toFun := ag_edge
  invFun := ag_edge_index n
  left_inv := fun _ => rfl
  right_inv := by
    intro e
    obtain ⟨a, rfl⟩ := ag_edge_surjective e
    rfl

private theorem ag_edge_injective : Function.Injective (ag_edge (n := n)) :=
  (ag_edge_equiv n).injective

private theorem ag_neighbors (i : Fin n) (p a : Bool) :
    (ag_four n).neighborFinset (i, p, a) = {(i, !p, false), (i, !p, true)} := by
  ext ⟨j, q, b⟩
  rw [mem_neighborFinset]
  cases p <;> cases q <;> cases b <;> simp [ag_four, eq_comm]

theorem ag_four_regular (n : ℕ) : (ag_four n).IsRegularOfDegree 2 := by
  rintro ⟨i, p, a⟩
  rw [degree, ag_neighbors]
  simp

private theorem ag_edges_at (i : Fin n) (p a : Bool) :
    (Finset.univ.filter fun e : (ag_four n).edgeSet => (i, p, a) ∈ (e : Sym2 (ag_Vertex n))) =
      if p then {ag_edge (i, false, a), ag_edge (i, true, a)}
      else {ag_edge (i, a, false), ag_edge (i, a, true)} := by
  ext e
  obtain ⟨⟨j, b, c⟩, rfl⟩ := ag_edge_surjective e
  cases p <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, ag_edge_injective.eq_iff] <;>
    simp [ag_edge, Sym2.mem_iff, eq_comm] <;> cases b <;> cases c <;> simp_all

private theorem ag_weight_at (f : ag_Label (ag_four n)) (i : Fin n) (p a : Bool) :
    ag_weight f (i, p, a) =
      if p then (f (ag_edge (i, false, a))).val + 1 + ((f (ag_edge (i, true, a))).val + 1)
      else (f (ag_edge (i, a, false))).val + 1 + ((f (ag_edge (i, a, true))).val + 1) := by
  rw [ag_weight, ← Finset.sum_filter, ag_edges_at]
  cases p <;> simp [ag_edge_injective.eq_iff]

/-- 同一个四环两侧所加的边标签各恰好出现一次。 -/
private theorem ag_side_total (f : ag_Label (ag_four n)) (i : Fin n) :
    ag_weight f (i, false, false) + ag_weight f (i, false, true) =
    ag_weight f (i, true, false) + ag_weight f (i, true, true) := by
  simp only [ag_weight_at, Bool.false_eq_true, ↓reduceIte]
  ac_rfl

private theorem ag_many_weights (i : Fin n) {f : ag_Label (ag_four n)} (h : ag_proper f) :
    2 < (Finset.univ.image (ag_weight f)).card := by
  let a := ag_weight f (i, false, false)
  let b := ag_weight f (i, true, false)
  have hab : a ≠ b := h _ _ ⟨rfl, Bool.false_ne_true⟩
  by_contra! hm
  have hs : ({a, b} : Finset ℕ) ⊆ Finset.univ.image (ag_weight f) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_image.mpr ⟨(i, false, false), Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton] at hx
      exact Finset.mem_image.mpr ⟨(i, true, false), Finset.mem_univ _, hx.symm⟩
  have he := Finset.eq_of_subset_of_card_le hs (by simpa [hab] using hm)
  have hw (v : ag_Vertex n) : ag_weight f v = a ∨ ag_weight f v = b := by
    have hv : ag_weight f v ∈ Finset.univ.image (ag_weight f) :=
      Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
    rwa [← he, Finset.mem_insert, Finset.mem_singleton] at hv
  have h₁ : ag_weight f (i, false, true) = a :=
    (hw _).resolve_right (h _ _ ⟨rfl, Bool.false_ne_true⟩)
  have h₂ : ag_weight f (i, true, true) = b :=
    (hw _).resolve_left (h _ _ ⟨rfl, Bool.false_ne_true.symm⟩)
  have ht := ag_side_total f i
  rw [h₁, h₂] at ht
  change a + a = b + b at ht
  exact hab (by omega)

private def ag_rank (n : ℕ) : ag_Vertex n ≃ Fin (n * 4) :=
  (Equiv.prodCongr (Equiv.refl (Fin n))
    ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv)).trans finProdFinEquiv

private def ag_labelling (n : ℕ) : ag_Label (ag_four n) :=
  (ag_edge_equiv n).symm.trans ((ag_rank n).trans (finCongr (by
    rw [← Fintype.card_congr (ag_edge_equiv n), Fintype.card_congr (ag_rank n), Fintype.card_fin])))

private theorem ag_labelling_val (i : Fin n) (a b : Bool) :
    (ag_labelling n (ag_edge (i, a, b))).val =
      (if b then 1 else 0) + 2 * (if a then 1 else 0) + 4 * i.val := by
  cases a <;> cases b <;> rfl

/-- 在每个分量使用一个连续标签区间，平移不改变两端点权之差。 -/
theorem ag_label_exists (n : ℕ) : ∃ f : ag_Label (ag_four n), ag_proper f := by
  refine ⟨ag_labelling n, ?_⟩
  rintro ⟨i, p, a⟩ ⟨j, q, b⟩ h
  change i = j ∧ p ≠ q at h
  obtain ⟨rfl, h⟩ := h
  cases p <;> cases q <;> cases a <;> cases b <;>
    simp_all [ag_weight_at, ag_labelling_val] <;> omega

private theorem ag_chromatic (i : Fin n) : (ag_four n).chromaticNumber = 2 := by
  change (ag_four n).chromaticNumber = ((1 : ℕ) : ℕ∞) + 1
  rw [chromaticNumber_eq_iff_colorable_not_colorable (n := 1)]
  constructor
  · refine ⟨Coloring.mk (fun v => if v.2.1 then 1 else 0) ?_⟩
    rintro ⟨j, p, a⟩ ⟨k, q, b⟩ h
    change j = k ∧ p ≠ q at h
    cases p <;> cases q <;> simp_all
  · rintro ⟨c⟩
    exact c.valid (v := (i, false, false)) (w := (i, true, false))
      ⟨rfl, Bool.false_ne_true⟩ (Subsingleton.elim _ _)

private theorem ag_reachable_component {v w : ag_Vertex n} (h : (ag_four n).Reachable v w) :
    v.1 = w.1 := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact h.1.trans ih

/-- Lau–Shiu 问题 5.3 的 `k = 2` 分支：任意至少两个四环的不交并。 -/
theorem ag_regular_gap_two (hn : 2 ≤ n) :
    (ag_four n).IsRegularOfDegree 2 ∧ ¬ (ag_four n).Connected ∧
    (ag_four n).chromaticNumber = 2 ∧
    (ag_four n).chromaticNumber < ag_number (ag_four n) ∧ ag_number (ag_four n) < ⊤ := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  refine ⟨ag_four_regular _, ?_, ag_chromatic i, ?_, ?_⟩
  · intro h
    have e := ag_reachable_component (h.preconnected (i, false, false) (j, false, false))
    exact Nat.zero_ne_one (congrArg Fin.val e)
  · rw [ag_chromatic i]
    have h : (3 : ℕ∞) ≤ ag_number (ag_four n) := by
      refine le_iInf fun k => le_iInf fun hk => ?_
      obtain ⟨f, hp, hc⟩ := hk
      have := ag_many_weights i hp
      exact_mod_cast (show 3 ≤ k by omega)
    exact lt_of_lt_of_le (by decide) h
  · obtain ⟨f, hp⟩ := ag_label_exists n
    let k := (Finset.univ.image (ag_weight f)).card
    have h : ag_colorable (ag_four n) k := ⟨f, hp, le_rfl⟩
    exact lt_of_le_of_lt (iInf_le_of_le k (iInf_le _ h)) (ENat.natCast_lt_top _)

/-- 分量数不同时顶点数分别为 `4n`，因而所得见证两两非同构。 -/
theorem ag_four_order_distinguishes {m n : ℕ} (e : ag_four m ≃g ag_four n) : m = n := by
  have h := Fintype.card_congr e.toEquiv
  simp [ag_Vertex, Fintype.card_prod] at h
  omega

end LocalAntimagic
