# Presentation independence and concrete quotient completion

Source: Pelayo Gómez, [arXiv:2607.16572v1](https://arxiv.org/pdf/2607.16572v1#page=26), Lemma 2.3, Proposition 2.4, Corollary 2.5, Theorem 3.3, Corollary 8.3, Problem 9.6 and reflection part of Problem 9.7.

* `BackAndForth.lean`: constructs the actual bijective point and node dictionary isomorphism by alternating forward and backward extensions. Each local successor permutation is a single transposition (possibly identity), fixed permanently when its node is visited. All previously matched branches are preserved; every point on either side is eventually matched. Dense dictionaries and injective enumerations are the only presentation assumptions. `presentation_independence` proves the earlier exact input, and `forward_any` gives an injection witnessing the forward hierarchy theorem on **arbitrary** such presentations and all well-founded stages, with no extra back-and-forth hypothesis.
* `HierarchyEndpoints.lean`: upgrades the full-ideal nonreflection counterexample to arbitrary dense injective presentations of the two ideals, and states the full ideal's injective forward reduction. The ordinal derivative core characterization uses the abstract Hartogs condition proved in `TransfiniteBlocking.lean`, not an internal ordinal library.
* `ConcreteTraceCore.lean`: proves that the Laver-tree definition of the full trace ideal is exactly the post-fixed derivative core for Fin (combined with the earlier Hartogs stabilization this gives the original stage characterization). Proves the exact increasing enumeration onto an unbounded subset of omega; the localized cone trace matches the reindexed suffix dictionary. Cone density and injectivity hold.
* `LocalHomogeneity.lean`: actual order isomorphism of every localized trace algebra with the global algebra, using the new back-and-forth (no assumed local homogeneity); exact global homogeneous mod-Fin reduced-product representation.
* `ActualTraceQuotient.lean`: computes the separative quotient of the concrete trace-limit algebra over the projection, in terms of an arbitrary free ultrafilter U. `traceInduced_support` identifies membership with U-large positive first-level sections; `actual_trace_quotient_iso` is an actual bijective order isomorphism to the nonzero homogeneous Boolean ultraproduct (not merely an isomorphism of an assumed reduced-product presentation).
* `ActualSupportProjection.lean`: base cylinders map exactly to one/zero sequences, and the original quotient conditions are precisely those compatible with every embedded base condition in U, proving the intended support-projection interpretation.
* `CountablyClosedReals.lean`: direct diagonal proof that the base forcing P(omega)/Fin is countably closed. For any persistent dense decision interface for bits, a common strengthening decides every bit of a single binary real; a sequence of subsets of omega is coded by one subset of omega using the explicit pair bijection.

This closes the previous substantive algebraic and presentation inputs for the candidate answer to Problem 9.6 and the two-coordinate reflection and forward-functoriality results in Problem 9.7. The Lean development uses the ordinary arbitrary free-ultrafilter formulation of the quotient, a proved countable-closure/decision lemma and an abstract well-order/Hartogs assumption for stabilization. An internal set-theoretic construction of generic extensions, forcing-name semantics, and the specific omega_1 cardinal model are outside this formalization. No statement about general Katětov strictness or separation ranks in P9.7 is claimed.

## Reproduce
Lean 4.36.0, standard library. Build the earlier modules listed in README.md, QUOTIENT.md and HIERARCHY.md. Then, in the same directory, run:

```sh
export LEAN_PATH=.
for module in BackAndForth ConcreteTraceCore LocalHomogeneity ActualTraceQuotient CountablyClosedReals ActualSupportProjection HierarchyEndpoints; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$module.olean" "$module.lean"
done
leanchecker --fresh ActualSupportProjection
leanchecker --fresh CountablyClosedReals
leanchecker --fresh HierarchyEndpoints
```

No sorry, new axioms or native computation axioms; only standard Lean foundations.
