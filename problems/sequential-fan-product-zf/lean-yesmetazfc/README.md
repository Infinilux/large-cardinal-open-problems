# Keremedis–Wajch, Problem 3.20

Source: K. Keremedis and E. Wajch, *On Loeb and sequential spaces in ZF*,
Topology and its Applications 280 (2020), 107279,
[doi:10.1016/j.topol.2020.107279](https://doi.org/10.1016/j.topol.2020.107279),
[arXiv:1904.06774, Problem 3.20, p. 15](https://arxiv.org/pdf/1904.06774#page=15).
The problem asks for a pure-ZF model with a locally sequentially compact
sequential space and a sequential space whose product is not sequential.

This formalization proves the **complete new construction in arbitrary
actual ZF models**, from the existence of a Russell-set. The known
relative consistency of a Russell-set with ZF, by the second Cohen
model, is the external literature input, not claimed as a new Lean
proof of symmetric forcing. See Tachtsis,
[*On the Existence of Free Ultrafilters on ω and on Russell-sets in ZF*](https://www.impan.pl/shop/en/publication/transaction/download/product/91097)
(2015), Definition 1(a), printed p. 2, and Jech, *The Axiom of Choice*
(1973), §5.4. This known result and the formally proved bridge give the
affirmative relative-consistency answer to P3.20. No answer to the
separate metrizable P3.21 is claimed.

The six modules build the paper proof without any internal choice axiom.

* `FanBasics.lean`: the underlying fan is the actual product of the
  spine set and the model's omega, with the product set itself added
  as apex (Foundation makes it a genuinely new point). Open
  neighborhoods of the apex contain tails of all spines. The topology
  is a set of the model; Hausdorff separation and sequentiality are
  proved with actual internal sequences. Strict tails have the same
  meaning as the usual tails including their first level.
* `RussellRanges.lean`: the Russell-set hypothesis is encoded by the
  internal function sending a point to its pair index. Each fibre has
  exactly two elements; every partial section with domain a subset of
  omega has internally finite domain. A least-index selection from any
  partial sequence and the finite-fibre lemma prove that such a
  sequence has internally finite range, without making arbitrary choices.
* `FanCompact.lean`: the Russell fan is sequentially compact. Infinite
  sets of indices are enumerated in increasing order inside the model.
  An infinite spine is obtained via finite-fibre arguments; either a
  constant point occurs infinitely often or levels eventually escape
  every finite initial segment. The resulting subsequence is a
  composition using an actual increasing index map. Every closed
  subset is sequentially compact relative to the ambient space, and
  each neighborhood contains a clopen neighborhood. The local
  sequential compactness condition uses the genuine closure: the
  chosen closed set contains the open U, and each of its points meets
  U in every neighborhood, as required by Definition 3.7. The separate
  Hausdorff proof in particular supplies the source's T0 requirement.
* `FanProduct.lean`: constructs the actual product topology.
  The second fan has spines indexed by the actual set of all maps
  omega→omega. The diagonal set from the paper includes precisely the
  isolated pairs ((b,g(n)),(g,n)) with pair index n for b.
  A least natural-number level good for both elements of each pair
  defines the diagonal g. Every neighborhood of the pair of apices
  meets the diagonal even though the apices are absent from it.
* `FanConclusion.lean`: every internal sequence from the diagonal
  has only finitely many pair indices. A uniform tail neighborhood in
  the second fan rules out convergence to its apex. Once the second
  limit is isolated, the prescribed level rules out convergence to
  the first apex. If both limits are isolated their singleton
  rectangle meets the sequence, and the limit belongs to the
  diagonal. Thus the diagonal is sequentially closed but not closed.
  `SequentialFan.problem3_20` constructs both spaces, their actual
  topology and product, and proves all properties of the original
  question in each ZF model with a Russell-set.
* `FanSentence.lean`: `SequentialFan.russellToQ320_derives_ZF`
  is a first-order proof in the native ZF proof system of the bridge
  from a Russell-set to the entire desired example. Its antecedent
  precisely encodes the prior Russell-set hypothesis.

All sets, functions, finite ranges, natural numbers, neighborhoods,
and sequences are internal to an arbitrary set-theoretic structure
satisfying ZF. The Lean standard classical axioms are used externally
to reason about satisfaction; they never supply an internal choice
function.

## Reproduction

Pinned Lean 4.36.0 and YesMetaZFC commit
`fdf328e5e071457225cbe981b98f7091b7e341b5`:

```sh
lake update
lake --no-cache build
for f in FanBasics RussellRanges FanCompact FanProduct FanConclusion FanSentence; do
  lake env lean --trust=0 -DwarningAsError=true "$f.lean"
done
```

All major endpoints depend only on the standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound` (or a subset), with no
custom axioms or admitted proofs.
