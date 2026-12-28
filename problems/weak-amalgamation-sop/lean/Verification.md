# Krawczyk–Kruckman–Kubiś–Panagiotopoulos, Question 4.6

This is the Lean counterpart of the existing candidate paper argument,
[`HiddenCliqueColours.md`](../paper/HiddenCliqueColours.md). Source:
Krawczyk, Kruckman, Kubiś and Panagiotopoulos,
*Examples of weak amalgamation classes*, Mathematical Logic Quarterly 68
(2022), 178–188, [DOI](https://doi.org/10.1002/malq.202100037),
[Question 4.6](https://arxiv.org/pdf/1907.09577#page=15).
The question itself explicitly states its equivalent formulation in terms
of a countable uniformly weakly homogeneous, not cofinally homogeneous
structure in a finite relational language and SOP. We refute precisely
that formulation with an actual structure on ℕ and additionally prove
the native categoricity theorem of its actual complete theory.

The endpoint `HiddenClique.question46` is the conjunction of finiteness
of the actual language, countable infinitude of the actual carrier,
uniform weak homogeneity (native finite embeddings and automorphisms),
failure of cofinal homogeneity (native embeddings), actual
`Cardinal.Categorical` at ℵ₀ for `V.completeTheory ℕ`, and absence of SOP.
The language consists of one unary and three binary relation symbols;
it has no function symbols. The hidden clique colours are used for the
construction, not included in this visible language. Each colour can be
recovered by a first-order existential certificate. The SOP result
quantifies over models of the complete visible theory and genuine
first-order formulas, not a preselected relation or quantifier-free
fragment. A compact finite-constraint surrogate is not used for this
endpoint.

Files (in dependency order):
1. WAPData — supported relational data, finite hidden clique colours,
   restricted diagrams and free amalgamation
2. WAPCertificate — certificate and flipping constructions
3. WAPLabels — permutation invariance and extension over a finite base
4. WAPLimit — actual countable expanded generic as union of a chain
5. WAPHomog — genuine automorphisms by back-and-forth
6. WAPGlobalCert — actual certificates and colour invariance under all
   visible automorphisms
7. WAPWeak — uniform weak homogeneity and failure of cofinal homogeneity
8. WAPFormula — actual first-order finite relational language and
   definability of hidden colours
9. WAPNative — native finite embeddings and automorphisms
10. WAPDiagram — finite isolated actual first-order patterns
11. WAPCategorical — countable model isomorphism, native ω-categoricity
12. WAPRamsey — infinite Ramsey thinning and common roots, allowing
    repeated tuple entries
13. WAPFourGlue — square gluing; every clique is supported in one edge
14. WAPSquare — gluing a cyclic sequence of four increasing pair diagrams
    and deriving contradiction from transitivity and irreflexivity
15. WAPFinal — transfer through native downward Löwenheim–Skolem,
    strict part of a preorder, and the complete answer

Toolchain: Lean 4.36.0 against Mathlib revision
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
Compile each dependency in order with `lean --trust=0 -DwarningAsError=true -t 0 -o FILE.olean FILE.lean`
and the lean search path prefixed by this directory, using the mathlib
Lake environment. The endpoint's `#print axioms` contains exactly
`propext`, `Classical.choice`, and `Quot.sound`.

## Independent replay

A second fresh-directory strict replay, under the pinned Mathlib revision, independently compiled all fifteen files and checked the actual source endpoint. The proof is a candidate mathematical answer; machine verification is not a claim of external peer review.
