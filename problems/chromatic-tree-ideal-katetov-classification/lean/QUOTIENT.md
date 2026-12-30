# Problem 9.6: exact algebraic quotient forcing

**Follow-up:** [PRESENTATION.md](PRESENTATION.md) supersedes the earlier pending presentation, homogeneity and core-characterization inputs below.

Source: Pelayo Gómez, [arXiv:2607.16572v1](https://arxiv.org/pdf/2607.16572v1#page=26), Problem 9.6, Theorems 3.3 and 8.2–8.6; [repository candidate, §8.3](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ddcd5860574afe4d570b523b7c9ffe5c1d6b10f9/problems/chromatic-tree-ideal-katetov-classification/PaperProof.md).

* `TraceLocalEquation.lean`: actual countable point-set traces on the branch dictionary, full rooted infinitely branching subtrees, their local positivity equation, literal sections, and small-set ideal laws including finite union closure. The proof of union closure explicitly prunes the union witness to avoid all positive subtrees of either part.
* `TraceDecomposition.lean`: local trace quotient by symmetric difference, order by small difference, true localized order isomorphism with the mod-Fin reduced product of the child algebras (including surjectivity by assembling sections), concrete Boolean-lattice operations, nontriviality given every cylinder is infinite, atomlessness, and instantiation of the ultraproduct calculation in the local algebra.
* `QuotientForcing.lean`: for any nontrivial Boolean algebra and free ultrafilter on omega, the support map is the forcing projection of the reduced product modulo Fin. The induced conditions (compatible with every base condition in the ultrafilter) are exactly those with U-large support. Compatibility on these conditions is U-positivity of coordinatewise meets. Separative order is exactly coordinatewise order modulo U, and `quotient_forcing_iso` is an actual bijective order isomorphism between the separative quotient and the nonzero ultraproduct. The proof constructs exact lifts by zeroing outside a large set and incompatible strengthenings via Boolean difference. `ultra_countably_closed`, `ultra_atomless`, and `ultra_continuum_antichain` prove countable closure, atomlessness under the usual base atomlessness, and an injective binary-real-indexed antichain below every nonzero condition. No abstract forcing-equivalence conclusion under CH is assumed or asserted.

**Scope:** This fully verifies the algebraic quotient calculation in the homogeneous reduced-product presentation, and proves the source's localized decomposition via the rooted Laver-tree characterization of H. The source's identification of the transfinite derivative ideal H with the Laver-tree definition (Theorem 3.3), the local presentation homogeneity identifying each child quotient with the same base algebra (Corollary 2.5), and the set-theoretic forcing extension argument that representatives stay in the ground model because P(omega)/Fin adds no reals are not internalized in Lean. Thus this is an explicit audited algebraic solution of P9.6 using the published presentation facts, not yet a formal proof of the entire forcing-extension statement from ZFC. No solution to Problem 9.5 is claimed.

## Reproduce (Lean 4.36.0, standard library)

From the directory with all the earlier chromatic modules:

```sh
export LEAN_PATH=.
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o QuotientForcing.olean QuotientForcing.lean
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o TraceLocalEquation.olean TraceLocalEquation.lean
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o TraceDecomposition.olean TraceDecomposition.lean
leanchecker --fresh TraceDecomposition
```

All endpoints use only the standard Lean axioms. No sorry, new axioms or native computational certificates.
