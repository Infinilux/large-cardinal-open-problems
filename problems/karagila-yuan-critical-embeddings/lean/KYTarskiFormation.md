# Internal construction of set-structure satisfaction tables

`KYTarskiFormation.lean` provides the formation theorem missing from
the Tarski-certificate front end. In an actual transitive first-order
ZF ground, its parameters are an exact ground-coded ordinary syntax
book (node codes and five declaration tables), the domain and
environment sets, and their exact lookup/prepend operations.
It does **not** assume a marked satisfaction table.

- For each fixed formula, its row of true environments is obtained by
  internal Separation, using admitted child rows.
- The finitely many subtree nodes and their marked rows are collected only
  by Pairing and Union, giving an actual local Tarski certificate.
  Its pure formula checks that any visited child is also in the local
  node set; ambient structural induction proves soundness for every
  permitted certificate, not just the one constructed.
- `trueAt` is a single pure formula existentially quantifying a local
  certificate. `exists_truth_table` uses that formula for one actual
  internal Separation on the node × environment product, not an
  externally selected family of rows assumed to be in the ground.
  `exists_global_realized_certificate` verifies the resulting complete
  table satisfies the original single Tarski formula and contains
  exactly the normalized true pairs.

This closes formation of the marked table from the ordinary codebook.
Uniform formation and exactness of the syntax/assignment books
themselves remain separate; the checked theorem does not already
internalize nonstandard syntax in an arbitrary ill-founded model or
prove the Q4.2 relative consistency implication.

## Ambient genericity boundary

`KYAmbientGenericBoundary.lean` proves the complement of any actual
filter on an atomless poset is dense. The filter cannot meet that
complement. Thus taking the ground to contain all ambient sets cannot
produce, in that same universe, a generic meeting every ground
dense subset of a nontrivial atomless forcing. Actual-universe
calculations are local proofs of forcing statements, not a way to
supply such a filter. The consistency proof must internalize forcing
in a first-order model, use a genuinely separate ambient model, or
give an equivalent syntactic proof translation. Countable coded
genericity over an appropriate smaller carrier is not ruled out.

