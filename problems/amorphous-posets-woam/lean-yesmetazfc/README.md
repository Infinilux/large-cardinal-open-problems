# Banerjee–Gopaulsingh Question 6.3 (ZF branch)

The original question in *On the Erdős–Dushnik–Miller theorem without AC*,
Bull. Pol. Acad. Sci. Math. 71 (2023),
[DOI 10.4064/ba221221-6-6](https://doi.org/10.4064/ba221221-6-6),
[arXiv:2211.05665v4, §6.2](https://arxiv.org/html/2211.05665v4#S6),
asks whether WOAM implies CAC^{aleph_0} in ZF or ZFA. This package
formalizes the affirmative implication in **ZF**, not a model of ZFA
with atoms. See the existing paper proof for the latter and for
attribution. The result is literature-derived (Jeřábek's cofinite
antichain lemma and the source's basic implications), not a newly
claimed solution.

* `WOAMAntichain.lean` proves directly the cofinite-antichain lemma
  for an actual partial order on an amorphous set. It proves that
  under WOAM a partial order with countable antichains has a
  well-orderable carrier.
* `WOAMCountableUnion.lean` proves CUT under WOAM. It first shows
  that the power set of a well-orderable set cannot contain an
  amorphous subset, and that the union of a countable family of
  countable sets is well-orderable. WOAM then makes the set of
  candidate injection graphs well-orderable. Choosing the least graph
  for each family member produces an internally coded injection of
  the union into omega times omega.
* `WOAMPoset.lean` proves every finite-chain well-orderable partial
  order has minimal elements in each nonempty subset, else
  deterministic iteration of a least-predecessor map gives an
  internally infinite chain. The countable minimal antichain of an
  uncountable subset covers it by inclusive upper cones, and CUT
  forces one strict upper cone to be uncountable. Iterating this
  operation again yields an internally infinite chain and a
  contradiction. The file includes the equivalent reflexive-order
  formulation and the equivalence between injection into an ordinal
  and actual set-coded well-orderability.

## Endpoints

`BanerjeeGopaulsingh.question6_3` is the implication in an arbitrary
actual model of ZF. `BanerjeeGopaulsingh.question6_3_reflexive` gives
the same conclusion for reflexive partial orders.
`BanerjeeGopaulsingh.q63_derives_ZF : Derives ZF q63Sentence`
is a first-order object-language derivability statement. Here all
sets, functions, ordinal rankings, finite cardinal bounds, omega
iterations, and antichains/chains are internal to the arbitrary
model; neither internal AC nor DC is assumed.

The proof reuses the choice-free finite-set and ordinal lemmas from
the repository's Hu–Mao–Shen Q6.1/Q6.2 formalization, pinned to
[YesMetaZFC](https://github.com/lanxinge/YesMetaZFC) commit
`fdf328e5e071457225cbe981b98f7091b7e341b5`.

## Reproduction

Run from this directory, preserving its sibling repository package.

```sh
lake update
lake --no-cache build
lake env lean --trust=0 -DwarningAsError=true WOAMAntichain.lean
lake env lean --trust=0 -DwarningAsError=true WOAMCountableUnion.lean
lake env lean --trust=0 -DwarningAsError=true WOAMPoset.lean
```

Every endpoint prints only `propext`, `Classical.choice`, and
`Quot.sound` as Lean framework axioms. Host classical reasoning
does not supply any internally chosen function; those functions
are constructed using the ZF model's set existence theorems.
There are no admitted proofs or custom axioms.
