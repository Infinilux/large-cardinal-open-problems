# Hu–Shen, Question 5.2: finite division without choice

Source: Xiao Hu and Guozhen Shen, *Boundedly finite-to-one functions*,
Logic Journal of the IGPL 33(3) (2025),
[doi:10.1093/jigpal/jzae130](https://doi.org/10.1093/jigpal/jzae130),
[arXiv:2407.10183v4, Question 5.2, p. 8](https://arxiv.org/pdf/2407.10183v4#page=8).
The authors ask if ZF proves that an at-most-k-to-one map
n×A→n×B entails an at-most-k-to-one map A→B, for positive finite
n,k. This is false with n=2, k=16.

## Formal scope

The formalization verifies the **complete new finite-support
permutation-model construction** at the actual finite cumulative
power-set ranks over the atoms. It uses the standard existence
theorem for the hereditarily symmetric ZFA universe of a normal
permutation system and the known Jech–Sochor First Embedding
Theorem as external literature inputs. These general metatheorems
are not introduced as custom axioms in Lean, and their forcing/model
existence proofs are not claimed as newly formalized here.

Jech, *The Axiom of Choice* (1973), Theorem 6.1,
[Chapter 6](https://doi.org/10.1016/S0049-237X(08)71758-0),
transfers the entire iterated-powerset segment of the atom set for
any specified ordinal rank from a permutation model to a pure ZF
symmetric model. See also Halbeisen, *Combinatorial Set Theory*,
Theorem 17.2; the source Hu–Shen uses these same theorems in its
proof of Theorem 4.2. The applicability to the present assertion is
not merely a conjecture: every possible undoubled function graph
has rank at most 5 in the displayed hierarchy, and every doubled
graph has rank at most 7. Bounds 16 and 17 are finite quantified
point tests; no unbounded choice sequence is needed. All parameters
and all potential graphs are in one finite cumulative rank segment,
whose membership and hereditary symmetry are formally checked below.
Thus the standard transfer applies to the existence of the doubled
map **and** the universal nonexistence of the undoubled bounded map.
This supplies the relative-consistency negative answer, not an
assertion of an unconditional counterexample in ZFC or a Lean-native
proof of the general relative-consistency theorem.

## Modules

* `FinitePacking.lean`: kernel-checked finite packing instance
  (weights 2, 2, 3, 7, 8, 10). No assignment to two bins gives
  capacity ≤16 at both bins. The two labeled copies fit four bins
  exactly 16 each. The optimum for one copy is at most 17.
  The finite cutting-stock example is credited to Ripatti–Kartak,
  Table 1 (2020), as in the paper proof; the computation is
  checked by ordinary `decide`, not `native_decide`.
* `GadgetSupport.lean`: the actual atom type is the disjoint union
  of item and bin atoms indexed by natural-number gadgets. The actual
  subgroup consists of arbitrary gadget permutations together with
  independent symmetric permutations of each internal item block.
  For every finite atom support and every supported map A→B,
  the map is constant on each free item block. If it has fibres
  bounded by 16, every unsupported gadget must map into its own
  two bins: transpositions exclude other free gadgets, and moving
  into a supported gadget produces seventeen distinct preimages.
  The finite packing contradiction follows. The doubled map is
  everywhere equivariant and has actual fibre bijections to Fin 16;
  the 17-bound map is also everywhere equivariant.
* `FiniteRankFM.lean`: the types `Rank n` are the **full ambient
  power-set ranks over the atoms**, not finite terms or a selected
  collection of objects. A set at a successor rank is literally
  a subset of the preceding rank, with atoms separately tagged.
  The extended action is induced by set image on the full power
  sets. The Kuratowski pair is the actual two-element set of a
  singleton and a doubleton; its injectivity and action are proved.
  Pure 0 and 1 tags, atoms and finite pairs are hereditarily
  symmetric by finite supports.
* `FMFunctionGraphs.lean`: all finite families of HS objects are
  HS. The actual domain and codomain sets, and their two tagged
  copies, are HS. Product membership is the Cartesian-product
  relation. Every graph in the full ambient rank satisfying the
  ordinary function-graph conditions decodes to an ambient map,
  not merely graphs constructed in this file. Graph support is
  proved equivalent to equivariance under the pointwise support
  stabilizer. Fibre bounds are finite tests of distinct preimages,
  with the finite tuples themselves hereditarily symmetric.
* `FMTransferScope.lean`: the actual pointwise stabilizers generate
  a normal proper filter (upward and intersection closure,
  conjugation, and atom stabilizers). Symmetry with respect to
  this filter agrees with finite-support symmetry, recursively
  for all the ranks. The cumulative inclusions into the next rank
  are injective, preserve membership, commute with the group
  action, and reflect and preserve HS. This verifies the exact
  finite-rank fragment to which Jech–Sochor applies.
* `FMActualStatement.lean`: reformulates the final conclusion using
  only actual members of the two domain/codomain sets and the
  genuine sets of ordered pairs. The endpoint
  `FiniteDivision.FM.question5_2_actual` states that those sets and
  their products are hereditarily symmetric, there is an HS
  doubled graph with exactly sixteen elements in every fibre,
  **every** HS ordinary total-function graph fails the 16-bound,
  and there is an HS ordinary graph with bound 17.

All finite choices in the construction are made in the ambient
choice universe, never by asserting a choice function is in the FM
model. The formal HS tests ensure precisely the objects needed for
the witness and quantify exhaustively over every candidate graph.

## Reproduction

Lean 4.36.0, Mathlib pinned at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (v4.36.0):

```sh
lake update
lake exe cache get
lake --no-cache build
for f in FinitePacking GadgetSupport FiniteRankFM FMFunctionGraphs FMTransferScope FMActualStatement; do
  lake env lean --trust=0 -DwarningAsError=true "$f.lean"
done
```

All checked endpoints depend only on standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` or a subset.
There are no custom axioms or admitted proofs.
