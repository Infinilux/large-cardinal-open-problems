# Amorphous sets and dual Dedekind finiteness — Question 6.1

Exact affirmative answer to Hu–Mao–Shen, [*Amorphous sets and dual Dedekind finiteness*, arXiv:2510.13508v1, §3 and Question 6.1](https://arxiv.org/pdf/2510.13508v1#page=9). In every model of ZF, an amorphous set with a dually Dedekind infinite powerset is of projective type, i.e. has a nondegenerate pregeometry in the authors' sense. The theorem is `HuMaoShen.question6_1` in `AmorphousConclusion.lean`; the contrapositive is also proved.

The quantifiers and operations are model-internal, including the model's omega, powerset, finite subsets, ordinal definability, actual surjections and actual finite closure function. No model-internal choice principle, standard omega assumption, transitivity, or externally finite support is imposed. The Lean metatheory uses classical logic. The source's closure, exchange and locally homogeneous extendibility axioms are defined in `AmorphousPregeometry.lean`.

Dependency order:
- AmorphousProjective (OD closure/exchange, local homogeneity, degenerate components and type-compatible swaps)
- AmorphousDynamics (actual model-internal iteration and orbit bound)
- AmorphousOrbitPE (finite support and invariant orbit representatives)
- AmorphousLabels (finite label carrier and orbit-label compression)
- AmorphousLabelConnection (degenerate closure implies surjection is injection)
- AmorphousPregeometry (actual pregeometry and degeneracy predicates)
- AmorphousConclusion (precise endpoint with parameters paired inside the model)
- AmorphousQ61Sentence (literal first-order sentence, derivation from ZF via completeness, finite-or-cofinite equivalence)

Lean 4.36.0; YesMetaZFC revision fdf328e5e071457225cbe981b98f7091b7e341b5. An independent fresh-directory replay compiled all eight modules with `--trust=0 -DwarningAsError=true -t 0`, exit 0. Every printed endpoint uses only Lean standard axioms (propext, Classical.choice, Quot.sound or a subset). No sorry or added axiom. This establishes Question 6.1; no claim is made here to resolve Question 6.2 or reprove all of the source paper.

The final stronger syntactic endpoint `HuMaoShen.q61_derives_ZF : Derives ZF q61Sentence` proves the actual object-language closed sentence in ZF, with no extra premises. The equivalent source definition of amorphousness (every subset is finite or cofinite) is verified in the same module.
