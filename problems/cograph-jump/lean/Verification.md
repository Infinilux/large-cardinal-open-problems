# Cipriani–Fokina–Harrison-Trainor–Ko–Rossegger, Question 3.10

Source: *Dichotomy results for classes of countable graphs*, arXiv:2512.09832v2,
[§3, Q3.10, PDF p.7](https://arxiv.org/pdf/2512.09832v2#page=7).
The source asks which canonical relations must be added to obtain the jump
of Free(P4); the surrounding text defines the jump by the requirement that
every parameter-free infinitary Π₁ relation become infinitary Σ₁-definable
after adding uniformly Σ₁/Π₁ relations.

This is a formalization of the existing candidate paper proof
[`UnboundedArityNecessity.md`](../paper/UnboundedArityNecessity.md).
The complete positive endpoint is `CographJump.question310` in
`CographCanonical.lean`, with `canonical_pi1_uniform` proving that every
added predicate is genuinely uniformly Π-inf-1 in the original language,
and `canonical_language_countable` proving the final language countable.
The canonical added relation symbols are exactly essential finite rooted
P4-free graph templates, with distinct ordered roots and at least one
unmarked vertex, modulo rooted graph isomorphism. `mutual_iff_iso` proves
that the quotient identifying mutually induced-embeddable finite rooted
templates is precisely rooted graph isomorphism. The interpretation of an
added relation is that the corresponding finite template does NOT embed
over its roots. `Pat.essential_direct` verifies equivalence to the
paper's immediate vertex-deletion / root-forgetting list, and
`Pat.essential_bounded` supplies a concrete bounded finite search
criterion. All quantified objects in this test are finite; a
straightforward finite Boolean graph / root encoding and enumeration of
injections can decide the test. No complexity bound for the executable
implementation is asserted.

The negative endpoint `CographJump.no_bounded_jump` proves the arity
hierarchy for actual countably infinite simple P4-free graphs: for every
r, adding even arbitrarily many new symbols of arity at most r, each
defined uniformly by a genuine infinitary Σ₁ or Π₁ formula, cannot
eliminate the displayed (r+1)-ary Π₁ predicate. This proves no finite
family suffices as well, using `finite_family_bounded`.

The underlying graph language is exactly one binary relation, interpreted
by Mathlib SimpleGraph. The infinitary Σ₁ syntax is the standard
countable disjunction of native finitary existential blocks with native
quantifier-free bounded formulas; both model-theoretic semantics and
language embeddings are actual Mathlib semantics rather than a
surrogate definability relation. The positive statement covers all
P4-free graphs and arbitrary free tuples including repetitions.

In particular the finite rooted-cograph WQO is proved from scratch in
this formalization rather than assumed: a minimal bad sequence argument
proves WQO of binary labeled cotrees, finite P4-free graph decomposition
is proved using native graph connectivity, and labeled induced
embeddings are constructed from cotree embeddings. The finite-basis
property and uniform finite-pattern normal form are then proved.
The paper's Theorems 3.4–3.5 are not introduced as axioms.

Dependency and replay order:
1. CographTreeWQO — minimal bad sequence and actual labeled cotree WQO.
2. CographDecomposition — native P4-free graph decomposition theorem.
3. CographColored — genuine colored graph representation by cotrees.
4. CographPatterns — rooted graph WQO, finite basis, countable codes.
5. CographSyntax — actual first-order language and infinitary Σ₁ syntax.
6. CographDiagrams — each finite pattern is an actual existential formula.
7. CographDegenerations — essential patterns and precise finite test.
8. CographJump — elimination into reduced extension and actual jump.
9. CographUniversal — countably infinite universal cograph, block construction.
10. CographFinal — arity obstruction in every bounded-arity expansion.
11. CographDirect — equivalence of all strict and immediate degenerations.
12. CographCanonical — canonical quotient without duplicate isomorphic
    templates, exact original endpoint and uniformly Π₁ added predicates.

Lean 4.36.0; mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Compile in dependency order using `lean --trust=0 -DwarningAsError=true -t 0 -o FILE.olean FILE.lean` with the directory prefixing the Mathlib Lake LEAN_PATH.
All endpoint axioms are only `propext`, `Classical.choice`, `Quot.sound`.
