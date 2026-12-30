/-
Finite-height pure-poset coding of a finite relational structure:
the coding section of `FiniteHeightPosetCoding.md`
(problems/ehrenfeucht-partial-orders).

Scope: only the combinatorial coding is formalized.  Given a finite
relational structure `A` (finitely many relation symbols of positive
arity), we build the three-layer incidence poset

  V  <  P_{i,k}  <  T_i        plus a finite spine c_0 < ... < c_L,

where `V` has a node `v_a` for each `a ∈ A`, `P_{i,k}` has a node
`p_{i,k,a}` for each `a ∈ A`, and `T_i` has a node for each tuple
satisfying relation `i`.  Sorts receive distinct integer labels
(V first, then all P-sorts, then all T-sorts), and the spine node
`c_j` sits below every node of sort `j`.  The order is the reflexive
transitive closure of the incidence/spine edges, as in the paper.

Main results:
* `le_iff` : explicit characterization of the order (no path from a
  non-spine node to a spine node; non-spine comparisons are exactly
  equality, V-to-P and P-to-T incidence, and the transitive V-to-T).
* the node type is a partial order (`partialOrder`);
* `spine_unique_longest_chain` : for `L > s + 3` (`s` = number of
  sorts) the spine is the unique chain with `L + 1` elements, and
  every chain has at most `L + 1` elements;
* `sort_iff` : a non-spine node has label `j` iff `c_j < x` and `x`
  is incomparable with `c_{j+1}` (the paper's order-theoretic sort
  definition), and labels separate the sorts (`label_p_inj`,
  `label_t_inj`, label ranges);
* decoding: `v_to_p_unique` (the V-to-P correspondence is the unique
  strict comparison, a bijection), `t_pred_unique` (each T-node has
  a unique P-predecessor in each slot), and `rel_iff_exists_t`
  (relation `i` holds of a tuple iff a T-node with the prescribed
  slot predecessors exists).

Not formalized: the model theory (elementary equivalence, counting
countable models, Peretyat'kin's theorem) and first-order
definability as such; only the underlying order combinatorics.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

namespace EhrenfeuchtPoset

attribute [instance] Classical.propDecidable

/-- A finite relational structure: finitely many relation symbols of
positive arity on a carrier type `A`. -/
structure RelStructure where
  A : Type
  m : ℕ
  arity : Fin m → ℕ
  arity_pos : ∀ i, 0 < arity i
  rel : (i : Fin m) → (Fin (arity i) → A) → Prop

variable (S : RelStructure) (L : ℕ)

/-- Nodes of the coding poset: spine nodes `c_p`, V-nodes, P-nodes
(one per relation slot and element), T-nodes (one per satisfying
tuple). -/
inductive Node
  | spine : Fin (L + 1) → Node
  | v : S.A → Node
  | p : (i : Fin S.m) → Fin (S.arity i) → S.A → Node
  | t : (i : Fin S.m) → {t : Fin (S.arity i) → S.A // S.rel i t} → Node

/-- Sum of arities, by recursion (keeps imports light). -/
def aritySum : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, f => f ⟨m, by omega⟩ +
      aritySum m (fun i => f ⟨i.val, by omega⟩)

lemma arity_le_aritySum : ∀ (m : ℕ) (f : Fin m → ℕ) (i : Fin m),
    f i ≤ aritySum m f
  | 0, _, i => absurd i.isLt (by simp)
  | m + 1, f, i => by
      by_cases hi : i.val = m
      · have hie : i = ⟨m, by omega⟩ := Fin.ext hi
        rw [hie]
        simp only [aritySum]
        omega
      · have hi' : i.val < m := by omega
        have h : f i ≤ aritySum m (fun j => f ⟨j.val, by omega⟩) :=
          arity_le_aritySum m (fun j => f ⟨j.val, by omega⟩) ⟨i.val, hi'⟩
        simp only [aritySum]
        omega

/-- Bound `B = ∑ i, arity i`; every arity is `≤ B`. -/
def B : ℕ := aritySum S.m S.arity

lemma arity_le_B (i : Fin S.m) : S.arity i ≤ B S :=
  arity_le_aritySum S.m S.arity i

/-- Number of sorts `s`: one V-sort, `m * B` label slots for the
P-sorts (only `∑ i, arity i` of them are used), `m` T-sorts. -/
def sortCount : ℕ := 1 + S.m * B S + S.m

/-- Sort label: V gets `0`, P-sort `(i,k)` gets `1 + i * B + k`,
T-sort `i` gets `1 + m * B + i`.  Distinct sorts get distinct
labels, V-labels below P-labels below T-labels. -/
def label : Node S L → ℕ
  | .v _ => 0
  | .p i k _ => 1 + i.val * B S + k.val
  | .t i _ => 1 + S.m * B S + i.val
  | .spine _ => 0

lemma label_v (a : S.A) : label S L (.v a) = 0 := rfl

lemma label_p (i : Fin S.m) (k : Fin (S.arity i)) (a : S.A) :
    label S L (.p i k a) = 1 + i.val * B S + k.val := rfl

lemma label_t (i : Fin S.m) (t : {t : Fin (S.arity i) → S.A // S.rel i t}) :
    label S L (.t i t) = 1 + S.m * B S + i.val := rfl

lemma label_lt_sortCount {x : Node S L} (hx : ∀ p, x ≠ .spine p) :
    label S L x < sortCount S := by
  cases x with
  | spine p => exact absurd rfl (hx p)
  | v a => show (0 : ℕ) < 1 + S.m * B S + S.m; omega
  | p i k a =>
      have hk : k.val < B S := lt_of_lt_of_le k.isLt (arity_le_B S i)
      have hi : i.val + 1 ≤ S.m := i.isLt
      have h1 : (i.val + 1) * B S ≤ S.m * B S := Nat.mul_le_mul_right _ hi
      have h2 : (i.val + 1) * B S = i.val * B S + B S := by
        rw [Nat.add_mul, Nat.one_mul]
      show 1 + i.val * B S + k.val < 1 + S.m * B S + S.m
      omega
  | t i t =>
      have hi : i.val < S.m := i.isLt
      show 1 + S.m * B S + i.val < 1 + S.m * B S + S.m
      omega

/-- P-sort labels determine the slot. -/
lemma label_p_inj {i i' : Fin S.m} {k : Fin (S.arity i)} {k' : Fin (S.arity i')}
    {a a' : S.A} (h : label S L (.p i k a) = label S L (.p i' k' a')) :
    i = i' ∧ k.val = k'.val := by
  have h0 : 1 + i.val * B S + k.val = 1 + i'.val * B S + k'.val := h
  have hk : k.val < B S := lt_of_lt_of_le k.isLt (arity_le_B S i)
  have hk' : k'.val < B S := lt_of_lt_of_le k'.isLt (arity_le_B S i')
  have hB : 0 < B S := lt_of_lt_of_le (S.arity_pos i) (arity_le_B S i)
  have h' : i.val * B S + k.val = i'.val * B S + k'.val := by omega
  have hdiv : i.val = i'.val := by
    have e1 : (i.val * B S + k.val) / B S = i.val := by
      rw [Nat.mul_comm i.val (B S), Nat.mul_add_div hB,
        Nat.div_eq_of_lt hk, Nat.add_zero]
    have e2 : (i'.val * B S + k'.val) / B S = i'.val := by
      rw [Nat.mul_comm i'.val (B S), Nat.mul_add_div hB,
        Nat.div_eq_of_lt hk', Nat.add_zero]
    rw [h'] at e1
    rw [e2] at e1
    exact e1.symm
  have hii : i = i' := Fin.ext hdiv
  subst hii
  exact ⟨rfl, by omega⟩

/-- T-sort labels determine the relation. -/
lemma label_t_inj {i i' : Fin S.m}
    {t : {t : Fin (S.arity i) → S.A // S.rel i t}}
    {t' : {t : Fin (S.arity i') → S.A // S.rel i' t}}
    (h : label S L (.t i t) = label S L (.t i' t')) : i = i' := by
  have h0 : 1 + S.m * B S + i.val = 1 + S.m * B S + i'.val := h
  exact Fin.ext (by omega)

/-- Generating edges: spine steps, `c_j < x` for `x` of sort `j`,
and the incidence edges `v_a < p_{i,k,a}`, `p_{i,k,t_k} < t_{i,t}`. -/
inductive Edge : Node S L → Node S L → Prop
  | spine_step (p : Fin L) :
      Edge (.spine ⟨p.val, by omega⟩) (.spine ⟨p.val + 1, by omega⟩)
  | spine_to (x : Node S L) (hx : ∀ p, x ≠ .spine p)
      (h : label S L x < L + 1) :
      Edge (.spine ⟨label S L x, h⟩) x
  | v_p (i : Fin S.m) (k : Fin (S.arity i)) (a : S.A) :
      Edge (.v a) (.p i k a)
  | p_t (i : Fin S.m) (t : {t : Fin (S.arity i) → S.A // S.rel i t})
      (k : Fin (S.arity i)) :
      Edge (.p i k (t.1 k)) (.t i t)

/-- Explicit description of the order, as in the paper: spine
comparisons; `c_p ≤ x` iff `p ≤ label x`; no non-spine node below a
spine node; non-spine comparisons are equality, V-to-P incidence,
P-to-T incidence, and transitive V-to-T. -/
def E : Node S L → Node S L → Prop
  | .spine p, .spine q => p.val ≤ q.val
  | .spine p, .v a => p.val ≤ label S L (.v a)
  | .spine p, .p i k a => p.val ≤ label S L (.p i k a)
  | .spine p, .t i t => p.val ≤ label S L (.t i t)
  | .v a, .v a' => a = a'
  | .v a, .p _ _ a' => a = a'
  | .v a, .t _ t => ∃ k, t.1 k = a
  | .p i k a, .p i' k' a' => (Node.p (S := S) (L := L) i k a) = Node.p i' k' a'
  | .p i k a, .t i' t => ∃ h : i' = i, t.1 (h.symm ▸ k) = a
  | .t i t, .t i' t' => (Node.t (S := S) (L := L) i t) = Node.t i' t'
  | _, _ => False

lemma E_spine_spine (p q : Fin (L + 1)) :
    E S L (.spine p) (.spine q) ↔ p.val ≤ q.val := Iff.rfl

lemma E_spine_nonspine {p : Fin (L + 1)} {x : Node S L}
    (hx : ∀ q, x ≠ .spine q) :
    E S L (.spine p) x ↔ p.val ≤ label S L x := by
  cases x with
  | spine q => exact absurd rfl (hx q)
  | v a => exact Iff.rfl
  | p i k a => exact Iff.rfl
  | t i t => exact Iff.rfl

lemma E_nonspine_spine {x : Node S L} (hx : ∀ q, x ≠ .spine q)
    (p : Fin (L + 1)) : ¬ E S L x (.spine p) := by
  cases x with
  | spine q => exact absurd rfl (hx q)
  | v a => exact fun h => h
  | p i k a => exact fun h => h
  | t i t => exact fun h => h

lemma E_refl (x : Node S L) : E S L x x := by
  cases x with
  | spine p => exact Nat.le_refl _
  | v a => rfl
  | p i k a => rfl
  | t i t => rfl

lemma label_p_le (i : Fin S.m) (k : Fin (S.arity i)) (a : S.A) :
    label S L (.p i k a) ≤ S.m * B S := by
  have hk : k.val < B S := lt_of_lt_of_le k.isLt (arity_le_B S i)
  have hi : i.val + 1 ≤ S.m := i.isLt
  have h1 : (i.val + 1) * B S ≤ S.m * B S := Nat.mul_le_mul_right _ hi
  have h2 : (i.val + 1) * B S = i.val * B S + B S := by
    rw [Nat.add_mul, Nat.one_mul]
  show 1 + i.val * B S + k.val ≤ S.m * B S
  omega

lemma E_trans {x y z : Node S L} (hxy : E S L x y) (hyz : E S L y z) :
    E S L x z := by
  cases x with
  | spine p =>
    cases y with
    | spine q =>
      cases z with
      | spine r => exact le_trans hxy hyz
      | v a => exact le_trans hxy hyz
      | p i k a => exact le_trans hxy hyz
      | t i t => exact le_trans hxy hyz
    | v a =>
      cases z with
      | spine r => exact absurd hyz (E_nonspine_spine S L (fun q h => by cases h) r)
      | v a' => subst hyz; exact hxy
      | p i k a' =>
          have : p.val ≤ 1 + i.val * B S + k.val := by
            have h1 : p.val ≤ 0 := hxy
            omega
          exact this
      | t i t =>
          have h1 : p.val ≤ 0 := hxy
          show p.val ≤ 1 + S.m * B S + i.val
          omega
    | p i k a =>
      cases z with
      | spine r => exact absurd hyz (E_nonspine_spine S L (fun q h => by cases h) r)
      | v a' => exact absurd hyz (fun h => h)
      | p i' k' a' => rw [← hyz]; exact hxy
      | t i' t =>
          have hle : 1 + i.val * B S + k.val ≤ S.m * B S :=
            label_p_le S L i k a
          have hxy' : p.val ≤ 1 + i.val * B S + k.val := hxy
          show p.val ≤ 1 + S.m * B S + i'.val
          omega
    | t i t =>
      cases z with
      | spine r => exact absurd hyz (E_nonspine_spine S L (fun q h => by cases h) r)
      | v a => exact absurd hyz (fun h => h)
      | p i' k a => exact absurd hyz (fun h => h)
      | t i' t' => rw [← hyz]; exact hxy
  | v a =>
    cases y with
    | spine q => exact absurd hxy (E_nonspine_spine S L (fun r h => by cases h) q)
    | v a' =>
      subst hxy
      exact hyz
    | p i k a' =>
      cases z with
      | spine r => exact absurd hyz (E_nonspine_spine S L (fun q h => by cases h) r)
      | v a'' => exact absurd hyz (fun h => h)
      | p i' k' a'' => rw [← hyz]; exact hxy
      | t i' t =>
          obtain ⟨h, hh⟩ := hyz
          exact ⟨h.symm ▸ k, by rw [hh, hxy]⟩
    | t i t =>
      cases z with
      | spine r => exact absurd hyz (E_nonspine_spine S L (fun q h => by cases h) r)
      | v a' => exact absurd hyz (fun h => h)
      | p i' k a' => exact absurd hyz (fun h => h)
      | t i' t' => rw [← hyz]; exact hxy
  | p i k a =>
    cases y with
    | spine q => exact absurd hxy (E_nonspine_spine S L (fun r h => by cases h) q)
    | v a' => exact absurd hxy (fun h => h)
    | p i' k' a' => rw [hxy]; exact hyz
    | t i' t =>
      cases z with
      | spine r => exact absurd hyz (E_nonspine_spine S L (fun q h => by cases h) r)
      | v a' => exact absurd hyz (fun h => h)
      | p i'' k'' a' => exact absurd hyz (fun h => h)
      | t i'' t' => rw [← hyz]; exact hxy
  | t i t =>
    cases y with
    | spine q => exact absurd hxy (E_nonspine_spine S L (fun r h => by cases h) q)
    | v a => exact absurd hxy (fun h => h)
    | p i' k a => exact absurd hxy (fun h => h)
    | t i' t' => rw [hxy]; exact hyz

lemma E_antisymm {x y : Node S L} (hxy : E S L x y) (hyx : E S L y x) :
    x = y := by
  cases x with
  | spine p =>
    cases y with
    | spine q => exact congrArg Node.spine (Fin.ext (le_antisymm hxy hyx))
    | v a => exact absurd hyx (fun h => h)
    | p i k a => exact absurd hyx (fun h => h)
    | t i t => exact absurd hyx (fun h => h)
  | v a =>
    cases y with
    | spine q => exact absurd hxy (fun h => h)
    | v a' => exact congrArg Node.v hxy
    | p i k a' => exact absurd hyx (fun h => h)
    | t i t => exact absurd hyx (fun h => h)
  | p i k a =>
    cases y with
    | spine q => exact absurd hxy (fun h => h)
    | v a' => exact absurd hxy (fun h => h)
    | p i' k' a' => exact hxy
    | t i' t => exact absurd hyx (fun h => h)
  | t i t =>
    cases y with
    | spine q => exact absurd hxy (fun h => h)
    | v a => exact absurd hxy (fun h => h)
    | p i' k a => exact absurd hxy (fun h => h)
    | t i' t' => exact hxy

lemma edge_E {x y : Node S L} (h : Edge S L x y) : E S L x y := by
  cases h with
  | spine_step p => exact Nat.le_succ _
  | spine_to x hx hlt =>
      exact (E_spine_nonspine S L hx).mpr (Nat.le_refl _)
  | v_p i k a => rfl
  | p_t i t k => exact ⟨rfl, rfl⟩

lemma spine_le_rtc (p q : ℕ) (hp : p < L + 1) (hq : q < L + 1)
    (h : p ≤ q) :
    Relation.ReflTransGen (Edge S L) (.spine ⟨p, hp⟩) (.spine ⟨q, hq⟩) := by
  induction q with
  | zero =>
      have : p = 0 := by omega
      subst this
      exact Relation.ReflTransGen.refl
  | succ q ih =>
      by_cases hpq : p = q + 1
      · subst hpq
        exact Relation.ReflTransGen.refl
      · have h1 : p ≤ q := by omega
        have h2 := ih (by omega) h1
        have h3 : Edge S L (.spine ⟨q, by omega⟩) (.spine ⟨q + 1, hq⟩) :=
          Edge.spine_step ⟨q, by omega⟩
        exact Relation.ReflTransGen.tail h2 h3

/-- The order (reflexive transitive closure of the edges, as in the
paper) is exactly the explicit relation `E`, provided the spine is
longer than the number of sorts. -/
theorem le_iff (hL : sortCount S + 3 < L) (x y : Node S L) :
    Relation.ReflTransGen (Edge S L) x y ↔ E S L x y := by
  constructor
  · intro h
    induction h with
    | refl => exact E_refl S L _
    | tail _ hedge ih => exact E_trans S L ih (edge_E S L hedge)
  · intro h
    cases x with
    | spine p =>
      cases y with
      | spine q =>
          exact spine_le_rtc S L p.val q.val p.isLt q.isLt h
      | v a =>
          have hlab : label S L (.v a) < L + 1 := by
            have := label_lt_sortCount S L (x := .v a) (fun q hq => by cases hq)
            omega
          exact Relation.ReflTransGen.tail
            (spine_le_rtc S L p.val (label S L (.v a)) p.isLt hlab h)
            (Edge.spine_to (.v a) (fun q hq => by cases hq) hlab)
      | p i k a =>
          have hlab : label S L (.p i k a) < L + 1 := by
            have := label_lt_sortCount S L (x := .p i k a) (fun q hq => by cases hq)
            omega
          exact Relation.ReflTransGen.tail
            (spine_le_rtc S L p.val (label S L (.p i k a)) p.isLt hlab h)
            (Edge.spine_to (.p i k a) (fun q hq => by cases hq) hlab)
      | t i t =>
          have hlab : label S L (.t i t) < L + 1 := by
            have := label_lt_sortCount S L (x := .t i t) (fun q hq => by cases hq)
            omega
          exact Relation.ReflTransGen.tail
            (spine_le_rtc S L p.val (label S L (.t i t)) p.isLt hlab h)
            (Edge.spine_to (.t i t) (fun q hq => by cases hq) hlab)
    | v a =>
      cases y with
      | spine q => exact absurd h (fun hh => hh)
      | v a' => subst h; exact Relation.ReflTransGen.refl
      | p i k a' =>
          subst h
          exact Relation.ReflTransGen.single (Edge.v_p i k a)
      | t i t =>
          obtain ⟨k, hk⟩ := h
          subst hk
          exact Relation.ReflTransGen.tail
            (Relation.ReflTransGen.single (Edge.v_p i k (t.1 k)))
            (Edge.p_t i t k)
    | p i k a =>
      cases y with
      | spine q => exact absurd h (fun hh => hh)
      | v a' => exact absurd h (fun hh => hh)
      | p i' k' a' => cases h; exact Relation.ReflTransGen.refl
      | t i' t =>
          obtain ⟨hh, hkk⟩ := h
          cases hh
          subst hkk
          exact Relation.ReflTransGen.single (Edge.p_t i t k)
    | t i t =>
      cases y with
      | spine q => exact absurd h (fun hh => hh)
      | v a => exact absurd h (fun hh => hh)
      | p i' k a => exact absurd h (fun hh => hh)
      | t i' t' => cases h; exact Relation.ReflTransGen.refl

/-- Hence the coding is a partial order (for a spine longer than the
number of sorts, as in the paper). -/
@[instance_reducible]
def partialOrder (hL : sortCount S + 3 < L) : PartialOrder (Node S L) where
  le := Relation.ReflTransGen (Edge S L)
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm x y hxy hyx :=
    E_antisymm S L ((le_iff S L hL x y).mp hxy) ((le_iff S L hL y x).mp hyx)

/-- Layer of a node: V = 0, P = 1, T = 2, spine = 3.  A chain meets
each non-spine layer at most once. -/
def layer : Node S L → ℕ
  | .v _ => 0
  | .p _ _ _ => 1
  | .t _ _ => 2
  | .spine _ => 3

lemma eq_of_layer_eq_of_comparable {x y : Node S L}
    (hx : ∀ p, x ≠ .spine p) (hy : ∀ p, y ≠ .spine p)
    (hl : layer S L x = layer S L y)
    (hc : E S L x y ∨ E S L y x) : x = y := by
  cases x with
  | spine p => exact absurd rfl (hx p)
  | v a =>
    cases y with
    | spine q => exact absurd rfl (hy q)
    | v a' =>
        rcases hc with h | h
        · have h' : a = a' := h; subst h'; rfl
        · have h' : a' = a := h; subst h'; rfl
    | p i k a' => exact absurd hl (by decide : (0:ℕ) ≠ 1)
    | t i t => exact absurd hl (by decide : (0:ℕ) ≠ 2)
  | p i k a =>
    cases y with
    | spine q => exact absurd rfl (hy q)
    | v a' => exact absurd hl (by decide : (1:ℕ) ≠ 0)
    | p i' k' a' =>
        rcases hc with h | h
        · exact h
        · exact h.symm
    | t i' t => exact absurd hl (by decide : (1:ℕ) ≠ 2)
  | t i t =>
    cases y with
    | spine q => exact absurd rfl (hy q)
    | v a => exact absurd hl (by decide : (2:ℕ) ≠ 0)
    | p i' k a => exact absurd hl (by decide : (2:ℕ) ≠ 1)
    | t i' t' =>
        rcases hc with h | h
        · exact h
        · exact h.symm

/-- The spine is a chain with `L + 1` elements. -/
lemma spine_chain :
    (∀ x ∈ Finset.image (Node.spine (S := S) (L := L)) Finset.univ,
      ∀ y ∈ Finset.image (Node.spine (S := S) (L := L)) Finset.univ,
        E S L x y ∨ E S L y x) ∧
    (Finset.image (Node.spine (S := S) (L := L)) Finset.univ).card = L + 1 := by
  constructor
  · intro x hx y hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    rcases le_total p.val q.val with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rw [Finset.card_image_of_injective _ (fun p q h =>
        congrArg (fun x : Node S L => match x with
          | .spine r => r | _ => p) h)]
    simp

/-- The spine is the unique longest chain: every chain has at most
`L + 1` elements, and a chain with `L + 1` elements is the spine.
Any chain meeting the non-spine part has at most `s + 3 < L + 1`
elements (`s` spine nodes below the sorts, at most three non-spine
nodes, one per layer). -/
theorem spine_unique_longest_chain (hL : sortCount S + 3 < L)
    (C : Finset (Node S L))
    (hC : ∀ x ∈ C, ∀ y ∈ C, E S L x y ∨ E S L y x) :
    C.card ≤ L + 1 ∧
    (C.card = L + 1 →
      C = Finset.image (Node.spine (S := S) (L := L)) Finset.univ) := by
  classical
  set Cs := C.filter (fun x => ∃ p, x = .spine p) with hCs
  set Cn := C.filter (fun x => ¬ ∃ p, x = .spine p) with hCn
  have hcard : C.card = Cs.card + Cn.card := by
    rw [hCs, hCn, Finset.card_filter_add_card_filter_not]
  have hCn_le : Cn.card ≤ 3 := by
    have hmaps : Set.MapsTo (layer S L) ↑Cn ↑({0, 1, 2} : Finset ℕ) := by
      intro x hx
      have hx' : ¬ ∃ p, x = .spine p :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      cases x with
      | spine p => exact absurd ⟨p, rfl⟩ hx'
      | v a => exact Finset.mem_coe.mpr (by decide : (0 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      | p i k a => exact Finset.mem_coe.mpr (by decide : (1 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
      | t i t => exact Finset.mem_coe.mpr (by decide : (2 : ℕ) ∈ ({0, 1, 2} : Finset ℕ))
    have hinj : Set.InjOn (layer S L) ↑Cn := by
      intro x hx y hy hl
      have hxC : x ∈ C := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1
      have hyC : y ∈ C := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).1
      have hx' : ∀ p, x ≠ .spine p :=
        fun p hp => (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2 ⟨p, hp⟩
      have hy' : ∀ p, y ≠ .spine p :=
        fun p hp => (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2 ⟨p, hp⟩
      exact eq_of_layer_eq_of_comparable S L hx' hy' hl (hC x hxC y hyC)
    have h := Finset.card_le_card_of_injOn (layer S L) hmaps hinj
    simpa using h
  by_cases hCn_empty : Cn = ∅
  · have hCsub : C ⊆ Finset.image (Node.spine (S := S) (L := L)) Finset.univ := by
      intro x hx
      by_cases hxsp : ∃ p, x = .spine p
      · obtain ⟨p, rfl⟩ := hxsp
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
      · have : x ∈ Cn := Finset.mem_filter.mpr ⟨hx, hxsp⟩
        rw [hCn_empty] at this
        exact absurd this (Finset.notMem_empty x)
    have hspine_card := (spine_chain S L).2
    constructor
    · calc C.card ≤ (Finset.image (Node.spine (S := S) (L := L))
              Finset.univ).card := Finset.card_le_card hCsub
        _ = L + 1 := hspine_card
    · intro hEq
      exact Finset.eq_of_subset_of_card_le hCsub (by rw [hspine_card, hEq])
  · obtain ⟨x, hxCn⟩ := Finset.nonempty_of_ne_empty hCn_empty
    have hxC : x ∈ C := (Finset.mem_filter.mp hxCn).1
    have hx' : ∀ p, x ≠ .spine p :=
      fun p hp => (Finset.mem_filter.mp hxCn).2 ⟨p, hp⟩
    have hlab : label S L x < sortCount S := label_lt_sortCount S L hx'
    have hCs_le : Cs.card ≤ sortCount S := by
      have hsub : Cs ⊆ Finset.image
          (fun p : Fin (sortCount S) =>
            Node.spine (S := S) (L := L) ⟨p.val, by omega⟩) Finset.univ := by
        intro y hy
        have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
        obtain ⟨p, rfl⟩ := (Finset.mem_filter.mp hy).2
        have hcomp := hC _ hyC x hxC
        have hp_le : p.val ≤ label S L x := by
          rcases hcomp with h | h
          · rwa [E_spine_nonspine S L hx'] at h
          · exact absurd h (E_nonspine_spine S L hx' p)
        exact Finset.mem_image.mpr
          ⟨⟨p.val, by omega⟩, Finset.mem_univ _, rfl⟩
      calc Cs.card ≤ (Finset.image
              (fun p : Fin (sortCount S) =>
                Node.spine (S := S) (L := L) ⟨p.val, by omega⟩)
              Finset.univ).card := Finset.card_le_card hsub
        _ ≤ Finset.univ.card := Finset.card_image_le
        _ = sortCount S := by simp
    constructor
    · omega
    · intro hEq
      omega

/-- Sorts are distinguished by order properties alone: a non-spine
node `x` has label `j` iff `c_j ≤ x`, `c_j ≠ x`, and `x` is
incomparable with `c_{j+1}`. -/
theorem sort_iff {x : Node S L} (hx : ∀ p, x ≠ .spine p)
    {j : ℕ} (hj : j < L) :
    (E S L (.spine ⟨j, by omega⟩) x ∧ (Node.spine ⟨j, by omega⟩ : Node S L) ≠ x ∧
      ¬ E S L x (.spine ⟨j + 1, by omega⟩) ∧
      ¬ E S L (.spine ⟨j + 1, by omega⟩) x) ↔
    label S L x = j := by
  have h1 : E S L (.spine ⟨j, by omega⟩) x ↔ j ≤ label S L x :=
    E_spine_nonspine S L hx
  have h2 : E S L (.spine ⟨j + 1, by omega⟩) x ↔ j + 1 ≤ label S L x :=
    E_spine_nonspine S L hx
  constructor
  · rintro ⟨hle, -, -, hnot⟩
    rw [h1] at hle
    rw [h2] at hnot
    omega
  · intro hlab
    refine ⟨h1.mpr (by omega), fun h => hx _ h.symm,
      E_nonspine_spine S L hx _, ?_⟩
    rw [h2]
    omega

/-- Decoding, V-to-P: the map `a ↦ p_{i,k,a}` is injective, and
`v_a ≤ p_{i,k,a'}` iff `a = a'` (the unique strict comparison
between V and the P-sort `P_{i,k}`). -/
theorem v_to_p_unique (i : Fin S.m) (k : Fin (S.arity i)) :
    Function.Injective (Node.p (S := S) (L := L) i k) ∧
    ∀ a a', E S L (.v a) (.p i k a') ↔ a = a' := by
  constructor
  · intro a a' h
    have h' := congrArg
      (fun x : Node S L => match x with | .p _ _ b => b | _ => a) h
    exact h'
  · intro a a'
    exact Iff.rfl

/-- Decoding, P-to-T: a T-node has a unique P-predecessor in each
slot, namely `p_{i,k,t_k}`. -/
theorem t_pred_unique (i : Fin S.m)
    (t : {t : Fin (S.arity i) → S.A // S.rel i t}) (k : Fin (S.arity i)) :
    ∀ a, E S L (.p i k a) (.t i t) ↔ a = t.1 k := by
  intro a
  constructor
  · rintro ⟨h, hh⟩
    cases h
    exact hh.symm
  · intro h
    exact ⟨rfl, h.symm⟩

/-- Decoding the relations: `R_i` holds of a tuple iff there is a
T-node whose slot predecessors are the prescribed P-nodes.  Distinct
T-nodes encode distinct tuples. -/
theorem rel_iff_exists_t (i : Fin S.m) (tup : Fin (S.arity i) → S.A) :
    S.rel i tup ↔
    ∃ t : {t : Fin (S.arity i) → S.A // S.rel i t},
      ∀ k, E S L (.p i k (tup k)) (.t i t) := by
  constructor
  · intro h
    exact ⟨⟨tup, h⟩, fun k => ⟨rfl, rfl⟩⟩
  · rintro ⟨t, ht⟩
    have : tup = t.1 := by
      funext k
      exact (t_pred_unique S L i t k (tup k)).mp (ht k)
    rw [this]
    exact t.2

theorem t_injective (i : Fin S.m) :
    Function.Injective (Node.t (S := S) (L := L) i) := by
  intro t t' h
  injection h with h'

end EhrenfeuchtPoset
