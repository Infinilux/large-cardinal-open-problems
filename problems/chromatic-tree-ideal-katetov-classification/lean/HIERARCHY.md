# Problem 9.7: functoriality and failure of unrestricted reflection

**Follow-up:** [PRESENTATION.md](PRESENTATION.md) supersedes the earlier pending presentation, homogeneity and core-characterization inputs below.

Source: Pelayo Gómez, [arXiv:2607.16572v1](https://arxiv.org/pdf/2607.16572v1#page=26), Definition 3.1, Theorem 3.3, Problem 9.7; [repository candidate §§8.1–8.2](https://github.com/Infinilux/xiaoti-kuangzuo/blob/f21e544cbdacf62b8a3c5fffc1a63a7defaf836d/problems/chromatic-tree-ideal-katetov-classification/PaperProof.md).

* `IdealDerivative.lean`: actual ideal, Katětov and Fubini product definitions; monotone contractive tree derivative, greatest post-fixed core, direct pair-block core equality for prefix-closed original trees, and forward derivative and core simulation.
* `BlockingReflection.lean`: literal trace on a branch dictionary, pair-coordinate blocking and its trace equality, explicit bijective natural-number code for pairs, and proof that Fin⊗Fin cannot reduce to Fin. For every dense source dictionary the paired dictionary is dense, with the identical full ideal on the same countable point set.
* `DictionaryFunctoriality.lean`: actual construction of two injectively enumerated dense dictionaries from a reduction of arbitrary ideals on natural numbers with finite sets small. Coordinatewise mapping of the source branches injects into the even points of the target dictionary; odd points are constructed by diagonalization against all image branches and all prior odd branches. A single explicit injection witnesses forward reductions of the full ideals and every well-founded derivative stage on these two dictionaries.
* `TransfiniteBlocking.lean`: verifies two successive J-derivatives correspond to one Fubini-square derivative (on regular trees, preserved by all iterates), and actual transfinite blocking on the lexicographic order I×2, representing left multiplication by 2. Initial, successor and limit equations are proved. `core_iff_all_stages` establishes stabilization and the equivalence between core survival and surviving every stage whenever the well-order cannot inject into the node set. This is the abstract Hartogs condition (in the source, omega_1 versus countably many finite nodes); no ordinal library is postulated.
* `FullTraceIdeals.lean`: genuine ideal laws for full trace ideals (including finite-union closure and properness), concrete dense injective dictionaries, and `reflection_fails`, a fully proved counterexample to unrestricted reflection using proper ideals on omega with all finite sets small. It uses the coded Fubini square and Fin and proves the full trace ideals are identical on their respective dense dictionaries while the original reduction fails. `fullIdeal_functoriality` proves forward functoriality on the constructed presentations.
* `PresentationTransport.lean`: verifies finite modifications preserve any ideal containing Fin; proves full and arbitrary-stage invariance under a finite-support node/point isomorphism. `forwarding_any_presentation` transports the forward functoriality theorem to arbitrary dense injective dictionaries with exactly the standard presentation-independence input from source Lemma 2.3. The construction of that back-and-forth isomorphism itself is not yet Lean-proved.

The original reflection counterexample is complete for the core definition (the abstract stabilization theorem connects this to the full transfinite ideal H). The forward theorem is unconditional on the selected dense dictionaries, and the source's presentation theorem handles arbitrary dictionaries; the transport is formalized but that earlier back-and-forth existence and an internal ordinal/cardinality model are not. The all-finite-power paper result is proved here for two-coordinate blocking and its consequences for reflection; general finite powers can iterate or extend the construction. No claim for arbitrary-stage Katětov strictness or full separation-rank computation asked in P9.7.

## Reproduce

Lean 4.36.0, standard library. Build the earlier chromatic modules (see README.md), then in the same directory:

```sh
export LEAN_PATH=.
for module in IdealDerivative BlockingReflection DictionaryFunctoriality TransfiniteBlocking FullTraceIdeals PresentationTransport; do
  lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o "$module.olean" "$module.lean"
done
leanchecker --fresh PresentationTransport
```

Endpoints depend only on standard Lean axioms, no sorry or new axioms.
