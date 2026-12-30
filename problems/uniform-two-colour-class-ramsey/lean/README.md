# Enayat Question 7.2: uniform two-colour reduction

Source: [Ali Enayat, *Set theory with a proper class of indiscernibles*, arXiv:2008.07706v4, Theorem 4.9 and Question 7.2](https://arxiv.org/pdf/2008.07706v4#page=33).
The repository's mathematical proof is [PaperProof.md](https://github.com/Infinilux/xiaoti-kuangzuo/blob/main/problems/uniform-two-colour-class-ramsey/PaperProof.md).

`UniformRamsey.lean` formalizes the separated-block comparison proof at arbitrary finite arity:
* `Block.join`, `left_join`, `right_join`: actual finite increasing lists split and concatenate with the expected halves.
* `block_above`, `many_blocks`: finite collections of successive blocks in one large predicate.
* `uniform_equivalence`: the ordinary set-level Ramsey principles for all finite color counts and all finite arities are equivalent to the two-color principle, uniformly in arity, with one comparison at twice the arity.
* `hartogs_color_reduction`: a well-founded set-length recursion builds a separated chain from stagewise bounds; if the indexing type cannot inject into the color type, the same comparison proof handles arbitrary set-sized colors.
* `Internal.Blocks.uniform_internal_reduction`: an abstract class-model interface in which the arities form an arbitrary type, not Lean Nat. Given comparison comprehension and the Hartogs/collection sequence supplied by the model, the two-color principle implies the corresponding uniform color principle. No induction on the possibly nonstandard internal arity is used, and admissible maps are distinguished from arbitrary external functions.

**Scope.** The combinatorial reduction and its uniform-in-internal-arity interface are verified. The file does not formalize the syntax, proof relation, axioms or model theory of GBC, nor the source Theorem 4.9. The set-length/Hartogs and comprehension inputs of the abstract class-model interface must still be derived from those axioms in a formal GBC development. Accordingly the full original proof-theoretic unprovability question is not counted as a complete Lean endpoint. The proof-theoretic implication in the paper is then immediate from Theorem 4.9 once the internal reduction has been established in GBC.

Verification (Lean 4.36.0, Std only):
```sh
lean --trust=0 -DwarningAsError=true -DautoImplicit=false -o UniformRamsey.olean UniformRamsey.lean
LEAN_PATH=. leanchecker --fresh UniformRamsey
```

The five audited endpoints depend only on propext, Classical.choice, and Quot.sound; no custom axioms or sorry.
