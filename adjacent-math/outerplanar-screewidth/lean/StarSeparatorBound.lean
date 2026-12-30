/-!
# Star separator bound, §1: the weighted-tree marking lemma

Formalization of §1 ("A small separator with bounded components") of
`adjacent-math/outerplanar-screewidth/paper/StarSeparatorBound.md`
in the xiaoti-kuangzuo repository.

Scope.  Only the marking argument of §1 is formalized, abstracted as
follows.  The rooted decomposition tree is a finite rooted tree
(`WTree`) whose node weights are the numbers of graph vertices assigned
to each node, so `total` is the number `n` of graph vertices.
Processing bottom-up: at a node, `acc` is its own weight plus the
residual weights reported by its children; if `acc` exceeds `t` the
node is marked and reports residual `0`, otherwise it reports `acc`.
`markedCount` counts the marked nodes, and `comps` lists the total
weights of the connected components of the tree after deleting the
marked nodes (the component containing an unmarked node has weight
exactly its `acc`, since marked children report `0` and cut the tree).

Proved, following the paper:
* charging invariant: `residual + (t+1) * markedCount ≤ total`
  (each marked node charges a disjoint set of at least `t+1` assigned
  vertices), hence `markedCount ≤ n / (t+1)`;
* every component weight in `comps` is at most `t`;
* numeric consequences: a separator `S` formed from the bags at the
  marked nodes, each of size at most `k+1`, satisfies
  `|S| ≤ (k+1) * n / (t+1)`, and any vertex set whose size is bounded
  by a component weight has at most `t` vertices.

Not formalized: tree decompositions and the graph-theoretic step that
each component of `G - S` has its assigned nodes inside a single tree
component (so its size is bounded by that component's weight), the
star tree-cut decomposition of §2, the planar sparsity bound of §3,
and screewidth itself.
-/

namespace StarSeparator

/-- A finite rooted tree with a nonnegative integer weight at each node:
the abstract form of the rooted decomposition tree of §1, where the
weight of a node is the number of graph vertices assigned to it. -/
inductive WTree where
  | node (w : Nat) (children : List WTree)

/-- Induction principle for `WTree`: to prove a property of a node, one
may assume it for every child. -/
theorem WTree.inductionOn' {motive : WTree → Prop}
    (node : ∀ (w : Nat) (cs : List WTree), (∀ c ∈ cs, motive c) → motive (.node w cs)) :
    ∀ tr, motive tr
  | .node w cs => node w cs (fun c _ => WTree.inductionOn' node c)
termination_by tr => sizeOf tr
decreasing_by
  rename_i c hc
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
  simp only [WTree.node.sizeOf_spec]
  omega

/-- Total weight of the tree; in §1 this is `n`, the number of graph
vertices. -/
def total : WTree → Nat
  | .node w cs => w + (cs.map total).sum

/-- Residual weight reported to the parent after bottom-up processing
with threshold `t`: if the accumulated weight exceeds `t`, the node is
marked and reports `0`; otherwise it reports the accumulated weight. -/
def residual (t : Nat) : WTree → Nat
  | .node w cs =>
      let a := w + (cs.map (residual t)).sum
      if t < a then 0 else a

/-- Accumulated weight at a node: its own weight plus the residuals
reported by its children.  The node is marked iff `t < acc t tr`. -/
def acc (t : Nat) : WTree → Nat
  | .node w cs => w + (cs.map (residual t)).sum

/-- Number of marked nodes in the tree. -/
def markedCount (t : Nat) : WTree → Nat
  | .node w cs =>
      (if t < acc t (.node w cs) then 1 else 0) + (cs.map (markedCount t)).sum

/-- Total weights of the connected components of the tree after deleting
the marked nodes.  If the root is marked, the components are those of
the children; if not, the root's own component (of weight `acc`, since
marked children are cut off and unmarked children's root components
merge into it) comes first, followed by the components strictly below
the children. -/
def comps (t : Nat) : WTree → List Nat
  | .node w cs =>
      if t < acc t (.node w cs) then cs.flatMap (comps t)
      else acc t (.node w cs) ::
        cs.flatMap (fun c => if t < acc t c then comps t c else (comps t c).tail)

theorem acc_node (t w : Nat) (cs : List WTree) :
    acc t (.node w cs) = w + (cs.map (residual t)).sum := by simp only [acc]

theorem residual_node (t w : Nat) (cs : List WTree) :
    residual t (.node w cs) =
      if t < acc t (.node w cs) then 0 else acc t (.node w cs) := by
  simp only [residual]
  rw [acc_node]

theorem total_node (w : Nat) (cs : List WTree) :
    total (.node w cs) = w + (cs.map total).sum := by simp only [total]

theorem markedCount_node (t w : Nat) (cs : List WTree) :
    markedCount t (.node w cs) =
      (if t < acc t (.node w cs) then 1 else 0) +
        (cs.map (markedCount t)).sum := by simp only [markedCount]

theorem comps_node (t w : Nat) (cs : List WTree) :
    comps t (.node w cs) =
      if t < acc t (.node w cs) then cs.flatMap (comps t)
      else acc t (.node w cs) ::
        cs.flatMap (fun c => if t < acc t c then comps t c else (comps t c).tail) := by
  simp only [comps]

/-- A marked node reports residual `0`. -/
theorem residual_eq_zero_of_marked {t : Nat} {tr : WTree} (h : t < acc t tr) :
    residual t tr = 0 := by
  cases tr with
  | node w cs => rw [residual_node, ite_eq_left h]

/-- An unmarked node reports its accumulated weight, which is at most `t`. -/
theorem residual_eq_acc_of_not_marked {t : Nat} {tr : WTree} (h : ¬ t < acc t tr) :
    residual t tr = acc t tr := by
  cases tr with
  | node w cs => rw [residual_node, ite_eq_right h]

theorem residual_le (t : Nat) (tr : WTree) : residual t tr ≤ t := by
  by_cases h : t < acc t tr
  · rw [residual_eq_zero_of_marked h]; exact Nat.zero_le t
  · rw [residual_eq_acc_of_not_marked h]; omega

/-- Summing the charging invariant over a list of children. -/
theorem sum_residual_add_mul_le (t : Nat) (cs : List WTree)
    (h : ∀ c ∈ cs, residual t c + (t + 1) * markedCount t c ≤ total c) :
    (cs.map (residual t)).sum + (t + 1) * (cs.map (markedCount t)).sum
      ≤ (cs.map total).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (List.mem_cons_self)
    have hcs := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
    simp only [List.map_cons, List.sum_cons]
    have hexpand : (t + 1) * (markedCount t c + (cs.map (markedCount t)).sum)
        = (t + 1) * markedCount t c + (t + 1) * (cs.map (markedCount t)).sum :=
      Nat.mul_add _ _ _
    omega

/-- The charging invariant of §1: the residual weight plus `t+1` per
marked node does not exceed the total weight.  Each marked node charges
a disjoint set of at least `t+1` assigned vertices, and the residual is
what remains uncharged. -/
theorem residual_add_mul_markedCount_le (t : Nat) (tr : WTree) :
    residual t tr + (t + 1) * markedCount t tr ≤ total tr := by
  refine WTree.inductionOn' (motive := fun tr => residual t tr + (t + 1) * markedCount t tr ≤ total tr) ?_ tr
  intro w cs ih
  -- Sum of the children's invariants.
  have hsum := sum_residual_add_mul_le t cs ih
  rw [total_node, markedCount_node]
  by_cases h : t < acc t (.node w cs)
  · -- Marked: residual is `0`, and `acc ≥ t+1` pays for this node.
    rw [residual_eq_zero_of_marked h, ite_eq_left h, acc_node] at *
    have hexpand : (t + 1) * (1 + (cs.map (markedCount t)).sum)
        = (t + 1) + (t + 1) * (cs.map (markedCount t)).sum := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  · -- Unmarked: residual is `acc`, no charge at this node.
    rw [residual_eq_acc_of_not_marked h, ite_eq_right h, acc_node] at *
    simp only [Nat.zero_add]
    omega

/-- At most `n / (t+1)` nodes are marked, where `n = total tr`. -/
theorem markedCount_le_div (t : Nat) (tr : WTree) :
    markedCount t tr ≤ total tr / (t + 1) := by
  have h := residual_add_mul_markedCount_le t tr
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos t)]
  simp only [Nat.succ_eq_add_one]
  rw [Nat.mul_comm]
  omega

/-- Every component of the tree after deleting the marked nodes has
total weight at most `t`: its highest node is unmarked, and its
residual weight is precisely the total weight of the component. -/
theorem comps_le (t : Nat) (tr : WTree) : ∀ c ∈ comps t tr, c ≤ t := by
  refine WTree.inductionOn' (motive := fun tr => ∀ c ∈ comps t tr, c ≤ t) ?_ tr
  intro w cs ih
  intro c hc
  rw [comps_node] at hc
  by_cases h : t < acc t (.node w cs)
  · rw [ite_eq_left h, List.mem_flatMap] at hc
    obtain ⟨child, hchild, hc⟩ := hc
    exact ih child hchild c hc
  · rw [ite_eq_right h] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · omega
    · rw [List.mem_flatMap] at hc
      obtain ⟨child, hchild, hc⟩ := hc
      by_cases hc' : t < acc t child
      · rw [ite_eq_left hc'] at hc
        exact ih child hchild c hc
      · rw [ite_eq_right hc'] at hc
        exact ih child hchild c (List.mem_of_mem_tail hc)

/-- The component containing an unmarked root has weight exactly `acc`. -/
theorem acc_mem_comps_of_not_marked {t : Nat} {tr : WTree} (h : ¬ t < acc t tr) :
    acc t tr ∈ comps t tr := by
  cases tr with
  | node w cs => rw [comps_node, ite_eq_right h]; exact List.mem_cons_self

/-- The marking lemma of §1, bundled: at most `n / (t+1)` marked nodes,
and every component after deleting them has weight at most `t`. -/
theorem marking_lemma (t : Nat) (tr : WTree) :
    markedCount t tr ≤ total tr / (t + 1) ∧ ∀ c ∈ comps t tr, c ≤ t :=
  ⟨markedCount_le_div t tr, comps_le t tr⟩

/-- Separator size bound of §1: if `S` is the union of the bags at the
marked nodes and each bag has at most `k+1` vertices, so that
`|S| ≤ (k+1) * markedCount`, then `|S| ≤ (k+1) * n / (t+1)`. -/
theorem separator_card_le {t k s : Nat} (tr : WTree)
    (hs : s ≤ (k + 1) * markedCount t tr) :
    s ≤ (k + 1) * total tr / (t + 1) := by
  have h := residual_add_mul_markedCount_le t tr
  have hcharge : markedCount t tr * (t + 1) ≤ total tr := by rw [Nat.mul_comm]; omega
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos t)]
  calc s * (t + 1) ≤ ((k + 1) * markedCount t tr) * (t + 1) :=
        Nat.mul_le_mul_right _ hs
    _ = (k + 1) * (markedCount t tr * (t + 1)) := Nat.mul_assoc _ _ _
    _ ≤ (k + 1) * total tr := Nat.mul_le_mul_left _ hcharge

/-- Component size bound of §1: a vertex set whose cardinality is
bounded by the weight of one component (as the paper shows for each
component `C` of `G - S`, whose assigned nodes lie in a single tree
component) has at most `t` vertices. -/
theorem card_le_of_le_comp {t v c : Nat} {tr : WTree}
    (hv : v ≤ c) (hc : c ∈ comps t tr) : v ≤ t :=
  Nat.le_trans hv (comps_le t tr c hc)

end StarSeparator
