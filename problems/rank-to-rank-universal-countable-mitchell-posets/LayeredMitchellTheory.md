# Two critical-point layers and countably coded incidence

This is a consequence of the sparse rank-map construction in
[PaperProof.md](PaperProof.md) and the countable separating-downsets construction
already in the Lean project. It is checked for the canonical finite-support
grouped measure families in [LayeredTheory.lean](lean/Mitchell/LayeredTheory.lean).
It is an extension of the original Q5.1/Q5.2 realization theorem, not a
claim of independently established literature priority.

## The general two-level theorem

Let L and R be sets each admitting an injection into the binary-sequence
space 2^ω. Suppose a relation A ⊆ L × R has the form

    A(x,y) iff ∀ n ∈ ω, P_n(x) → Q_n(y).

Equivalently, its complement is a countable union of rectangles
P_n × (R ∖ Q_n).

Assuming the same one rank-to-rank input as the existing realization
theorem, there is a family of distinct ordinary rank-to-rank extenders
(E_s : s ∈ L ⊔ R), all at the common height, whose critical points
depend exactly on which side s belongs to. Its exact induced Mitchell
relation is

    E_x ◁ E_y iff x ∈ L, y ∈ R, and A(x,y).

In particular there are no comparisons within either layer, no comparisons
from R to L, and exactly two critical points if both layers are nonempty.

**Proof.** Color the left vertices 0 and the right vertices 1. For the
two-level order use the following countable family of downsets:

* all left vertices;
* the left vertices with one prescribed bit in their binary label;
* all left vertices together with right vertices with one prescribed bit;
* for each n, the left vertices satisfying ¬P_n and the right vertices
  satisfying ¬Q_n.

The first three separate noncomparisons within a layer and from right
to left. The last are downsets because P_n(x) implies Q_n(y) along
every edge; they separate every missing left-to-right comparison.
Thus the countably separating-downsets theorem applies.

Conversely, for any countable family (D_n) of downsets separating
every ordered noncomparison of distinct vertices, take P_n(x) :=
x ∉ D_n and Q_n(y) := y ∉ D_n. Downward closure proves the forward
implications, and separation of each missing edge proves their
converse. Hence the rectangle criterion characterizes the countable
downset coding method for two levels, not all possible realizations
by extenders.

## Cantor-closed incidence and inclusion

Every closed relation A ⊆ 2^ω × 2^ω has the rectangle property: each
nonedge has a finite-prefix cylinder rectangle containing it that is
disjoint from A, and there are only countably many pairs of finite
binary strings. Therefore **every closed incidence relation between
two copies of Cantor space** is realized with exactly two critical
points and no additional Mitchell comparisons.

In particular taking A(x,y) iff ∀ n (x(n)=1 → y(n)=1) gives a connected
two-layer order of two continuum-sized antichains, with an entire
subset-incidence relation between them. It is not merely a disjoint
union of countable orders: the zero sequence on the left is below
every vertex on the right and the all-one sequence on the right is
above every vertex on the left.

## Checked statements

* `grouped_from_separating_downsets` — general countable-downset
  realization, including equality of critical points.
* `grouped_all_orders_at_once` — simultaneous realization of all
  strict partial orders on ℕ using the grouped finite-support code.
* `TwoLevel.cuts_iff_constraints` — exact equivalence for the
  countable-downset coding method.
* `TwoLevel.realize` — general two-level theorem.
* `continuum_two_layer` — explicit subset-incidence example.
* `closed_incidence` — cylinder-form closed relations, with
  `CylinderClosed` stating the finite-prefix property directly.

The conclusion uses the same I2 hypothesis as the original project,
the computed transitive ultrapower targets and the indexed family of
variable-domain measures. It does not classify arbitrary uncountable
Mitchell orders, or remove the countable rectangle condition.
