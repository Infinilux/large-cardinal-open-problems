# García §3: regular graphs need not be pseudofinite

Source: Darío García, [*A short note on the pseudofiniteness of regular graphs*,
arXiv:2612.15720v1, §3](https://arxiv.org/html/2612.15720v1#S3).

**Formalized scope.** `GarciaRegular.regular_graph_counterexample` and
`GarciaRegular.bounded_degree_graph_counterexample` negate the two overlapping
sufficiency questions with the same actual infinite degree-five simple graph.
This formalizes the original sufficiency question, not the accompanying paper
proof's stronger cubic and every-higher-degree conclusions. Connectivity and
countability are not asserted by these endpoints.

`GraphFormula` is ordinary finitary first-order syntax for equality and the
single binary graph relation, with falsity, negation, disjunction, and
existential last-variable binding. The other Boolean connectives, universal
quantification, finite blocks, and exact finite cardinality conditions are
constructed within that syntax. All finite arities, including zero, and all
finite common parameter lists are allowed. A common parameter list represents
the union of the parameters of the two definable sets and two correspondences.
Correspondence-unimodularity quantifies over arbitrary such actual formulas,
with nonempty source and each side's positive uniform finite fibers. The
conclusion is the equality of cross-multiplied ratios, not a bound on them.
Pseudofiniteness means that every true parameter-free sentence has a finite
simple graph model; such a finite graph can be presented on some `Fin n`.
This is the usual graph-language form (the symmetry/irreflexivity axioms can
be conjoined to restrict ordinary finite relational models to graphs).

The proof constructs an explicit permutation group with the relation
`t*a^2*t⁻¹=a^3` and the required noncommutation, proves the finite-group
obstruction, and constructs a five-regular graph with finite tags. Its
tagging is used only internally: the actual pure graph formulas recover main
vertices and the two successor relations through triangles, neighbor counts
and bounded paths. All finite graph models of the explicit obstruction sentence
would induce permutations contradicting the finite-group obstruction.

For the correspondence side, quantifier elimination in an infinite regular
action is proved constructively at the syntactic level. A single copy embeds
elementarily into countably many copies. The finiteness of maximal-dimensional
complete types, finite-fiber algebraicity, exact transport of types, and an
actual bijection of projection fibers give the ratio equation. Uniform-finite-
fiber conditions are genuinely first-order and transferred by the proved
elementary embedding. Thus the result does not assume a dimension/counting
invariant, correspondence-unimodularity, or pseudofiniteness of any model.

## Strict replay

Lean 4.36.0 with the matching Mathlib v4.36.0 dependencies. From the Mathlib
checkout set `SRC` to this directory (absolute path), and run:

```sh
OUT="$(mktemp -d)"
export LEAN_PATH="$OUT:${LEAN_PATH:-}"
for mod in GroupObstruction RegularActionLogic ActionTopTypes \
    ActionFiniteTypes TaggedTopTypes CorrespondenceTransport FiniteFibers \
    CorrespondenceCount FiveRegularGadget PureGraphLogic PureGraphFibers \
    GadgetRecognition PureGraphInterpretation PureGraphObstruction \
    UnimodularNonpseudofiniteGraphs; do
  lake env lean --trust=0 -DwarningAsError=true --root="$SRC" \
    -o "$OUT/$mod.olean" "$SRC/$mod.lean" || exit 1
done
```

The final three endpoint axiom checks reported only `propext`,
`Classical.choice`, and `Quot.sound`. There are no admitted theorems or
custom axioms. Finite tag computations use kernel `decide`, not
`native_decide`. This is an independently replayable formal proof candidate,
not a claim of external peer review.
