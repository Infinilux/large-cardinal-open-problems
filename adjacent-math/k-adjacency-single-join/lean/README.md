# Eleven-vertex adjacency-generator counterexample

[Original paper, Remark 7.4](https://arxiv.org/html/2612.29991v1#S7): does an eleven-vertex graph give excess greater than three for 4-adjacency dimension after adjoining one universal vertex?

`ElevenVertex.lean` answers this existence subquestion affirmatively. It defines ordinary finite simple graphs, the three-valued adjacency distance, generator subsets and the minimum-size property. The graph from the accompanying manuscript has exact dimension 8, and its join has exact dimension 12. The lower bound 8 follows from two disjoint separating sets, and the lower bound 12 from four mandatory separating sets covering every vertex. All finite certificates are proved by kernel-reduced `decide`, not native evaluation or an external search.

The endpoint is `SingleVertexJoin.remark_7_4`. It does not formalize the paper's exclusion of smaller orders, nor the separate exact-excess and uniform-linear-bound questions.

With Lean 4.36.0:
```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o ElevenVertex.olean ElevenVertex.lean
LEAN_PATH=. leanchecker --fresh ElevenVertex
```

The endpoint's axiom audit lists only `propext` and `Quot.sound`.

## Uniform linear bounds (both values of k)

`LinearBounds.lean` proves the other linear-constant question of Remark 7.4 for arbitrary finite simple graphs, including disconnected graphs. It reuses the generator and exact-dimension definitions in `ElevenVertex.lean`.

* `repair_four`, `dimension_four`: upper bound d + max(4, 1 + floor(d/2)).
* `repair_five`, `dimension_five`: upper bound d + max(5, 3 + floor((d−2)/3)).
* `remark_7_4_linear_four`: 2e ≤ 3d + 4 (constant d₄ = 2).
* `remark_7_4_linear_five`: 3e ≤ 4d + 9 (constant d₅ = 3).

Here d and e are the actual minimum k-adjacency generator cardinalities of the original graph and of the one-vertex join. The repair theorems work with every generator, not just minimum ones. Proof ingredients include disjoint packing of deficient two-sets for k=4, classification of intersecting deficient triples for k=5, outside-vertex repairs shared by several inside vertices, and a bounded choice-free finite-list repair operation. The linear-bound endpoints assume a nonempty original graph as in the question. No finite graph enumeration or hypothesized bound is used for these universal results.

With Lean 4.36.0:

```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o ElevenVertex.olean ElevenVertex.lean
LEAN_PATH=. lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o LinearBounds.olean LinearBounds.lean
LEAN_PATH=. leanchecker --fresh LinearBounds
```

The separate exact-value question for E₄(s) still requires the lower construction of source Theorem 7.2 and the small-size classification to be verified. The upper bound above covers its universal-inequality side. The four endpoints of LinearBounds use only propext, Classical.choice and Quot.sound.

## Exact excess for all s ≥ 8, and s = 5

`ExactLarge.lean` verifies the original paper's H₄,r construction at every r ≥ 4. An explicit row/column encoding into Fin(3r) and four distinguishing landmarks for every pair establish the generator of size 2r. Each row of the joined graph is mandatory using a distinguishing set of size four. In conjunction with the upper bound, this proves the exact dimensions 2r and 3r+1, not merely a lower-bound estimate. `exact_excess_large` states the exact value 1+floor(s/2) for every s ≥ 8 as a universal upper bound and an attained maximum. `no_small_basis` proves the nonempty family is infeasible for s < 5.

`SmallExcess.lean` verifies all three explicit lower witnesses from the companion small-excess paper, including their exact dimensions 5/6, 6/8, and 7/10. It also proves `Small.exact_excess_five` by a new short double-counting argument: six vertices have fifteen pairs requiring four witnesses each; a single landmark has at most one zero among the six distances, and distinguishes at most eleven pairs (the 3^6 ternary profiles are checked with kernel `decide`). Thus five landmarks cannot generate a graph of order six or larger.

The universal upper bounds at s=6 and 7 were initially left open; the next section resolves s=6 analytically. The finite certificate in the companion C++ proof for size seven is not yet formalized.

Reproduce all files in dependency order (Lean 4.36.0):

```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o ElevenVertex.olean ElevenVertex.lean
for f in LinearBounds ExactLarge SmallExcess; do
  LEAN_PATH=. lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean" || exit 1
done
LEAN_PATH=. leanchecker --fresh SmallExcess
```

The new endpoints have only standard Lean axioms. No custom axioms, native evaluation, or sorry.

## Exact excess for s = 6 (analytic proof)

`SixBound.lean` eliminates two distinct exterior vertices for a six-element generator by an analytic signature argument, without enumerating any graphs. The two exterior signatures must differ in at least four coordinates. In fact they differ in exactly four, leaving exactly two equal coordinates e,f. At each of these two basis rows, the other equal coordinate must be opposite the common signature bit, and graph symmetry forces the common bits to agree. At every differing-coordinate row, both equal coordinates must be opposite that common value. Therefore e,f have identical incidences outside e,f, contradicting their requirement of four distinguishers.

The resulting `Six.order_le_seven` shows every graph with a six-element generator has order at most seven. `Six.exact_excess_six` gives the attained maximum E₄(6)=2. This removes the previous small-graph exhaustive proof at s=6. The single remaining exact-excess case is the upper bound E₄(7)≤3.

Add to the previous build commands:
```sh
LEAN_PATH=. lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o SixBound.olean SixBound.lean
LEAN_PATH=. leanchecker --fresh SixBound
```
The three key endpoints use only propext, Classical.choice, and Quot.sound.

## Seven-landmark certificate reduction (partially verified)

`SevenProfiles.lean` proves that every graph with a seven-element generator and at least eleven vertices yields a sorted profile of seven internal and four exterior masks, with the precise separation and symmetry constraints. Sorting is by exterior column patterns and preserves the basis as a permutation; the bit-popcount correspondence is proved, not assumed.

`SevenSearch.lean` defines a pruned exhaustive search for such profiles and proves `search_complete` (an actual profile forces the search to return true) and `order_bound_of_checked` (a checked false result implies the universal order bound). A diagnostic execution returned false, but **the kernel proof of the false result has not yet been obtained**. The separate order-ten removable-vertex certificate also remains. Thus E₄(7) is not yet a verified endpoint. Both reduction endpoints are strictly compiled using only propext and Quot.sound.

With the preceding files built:
```sh
for f in SevenProfiles SevenSearch; do
  LEAN_PATH=. lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean" || exit 1
done
```

## Order-ten reduction and final conditional endpoint

`TenProfiles.lean` formalizes relabeling every possible order-ten graph with a seven-element generator to a sorted ten-row bitvector profile, the exact safe deletion condition (old or universal vertex), and the passage from a validated safe vertex to a 4-generator of cardinality ten. `ExactSeven.lean` combines the two finite obligations into `Seven.exact_excess_seven_of_checks`, proving the complete numerical conclusion from the explicitly named premises.

The remaining premises are (1) `Seven.bad = false`, and (2) every `Profile10` has a `safeOld` vertex or `safeLast`. Both SAT-encoded conditions and the pruned search passed computational diagnostics, but the SAT proofs use native compiler trust and direct kernel evaluation exhausted available memory. They are not included as verified theorems. The conditional endpoint and both reductions are strictly compiled and require only standard Lean axioms, with no sorry or admitted certificate. This isolates the remaining computational bottleneck rather than counting E₄(7) as solved in Lean.

With the preceding files built:
```sh
for f in TenProfiles ExactSeven; do
  LEAN_PATH=. lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$f.olean" "$f.lean" || exit 1
done
LEAN_PATH=. leanchecker --fresh ExactSeven
```
