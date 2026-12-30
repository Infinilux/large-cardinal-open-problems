# Exact characterization of identities preserved by ultrafilter extensions

**Candidate complete paper result, 28 December 2026.** This resolves the atomic-identity direction explicitly left open in Valentin Goranko, [Filter and Ultrafilter Extensions of Structures: Universal algebraic and Logical Aspects, end of §8.1](https://arxiv.org/html/2612.30836v1#S8.SS1) (2026), and the equational necessity conjecture posed by Denis Saveliev in [Ultrafilter Extensions of Models, Pisa, 25 January 2013, p.29](https://people.dm.unipi.it/dinasso/ultracombinatorics/saveliev.pdf#page=29). The results are for arbitrary nonempty structures of finitary signature. They supply an ultrafilter-free criterion for the identities of each individual extension, and a finite criterion in ordinary atomic logical consequence for identities preserved across any universally atomic axiomatized class. The general first-order preservation problem is not claimed solved.

## 1. Conventions

For a nonempty set A and an ultrafilter u on A, write (u x)P(x) to mean {a∈A:P(a)}∈u. In the canonical extension of an r-ary operation f as in Goranko Definition 13 and (3.4), its value on u_1,...,u_r is the ultrafilter f^U(u_1,...,u_r) specified by
$$B\in f^U(u_1,\ldots,u_r)\iff
(u_1 x_1)\cdots(u_r x_r)\,[f(x_1,\ldots,x_r)\in B].$$
Constants extend to principal ultrafilters. We use the argument order in (3.4); if another canonical permutation is fixed for an operation, change the occurrence order below accordingly.

In Goranko Definition 4, the extension R^U of an m-ary relation R holds on v_1,...,v_m exactly when every product B_1×⋯×B_m with B_j∈v_j meets R. In particular logical equality of ultrafilters agrees with the weak extension of the diagonal relation: if v≠w there exists B∈v with A\B∈w, witnessing a disjoint rectangle; if v=w every two large sets intersect. We use actual logical equality, not the strong Fubini extension of the diagonal.

An identity is the universal closure of a positive atomic formula (an equation or a basic relation applied to terms), as in the source's §8.1.

## 2. Linearized terms and a sequence criterion

Replace each occurrence of a variable in a term T by a fresh variable, even when the original variable recurs. List the variable leaves of the resulting term T^lin from left to right, according to the canonical order of each operation. If the original labels are i_1,...,i_k, induction on the term tree gives
$$B\in T^U(\bar u)\iff
(u_{i_1}z_1)\cdots(u_{i_k}z_k)\,[T^{\rm lin}(z_1,\ldots,z_k)\in B]. \tag{1}$$
For a variable or constant this is immediate; at an operation node, expand its ultrafilter definition and then apply the induction hypothesis to each child, holding the other arguments fixed where required. This concatenates the child leaf orders in the given argument order. Distinct occurrences of the same original variable use separate quantifier bindings with the same ultrafilter.

Given an arbitrary sequence a_i:ω→A for each original variable x_i (constant sequences and repetitions are both allowed), define the ordered range
$$S_T(\bar a)=\{T^{\rm lin}(a_{i_1}(n_1),\ldots,a_{i_k}(n_k)):n_1<\cdots<n_k\}.$$
For k=0, this means the singleton of the value of the constant term. The following criterion uses only elements, operations, relations and countable sequences in the original structure.

**Theorem 1.** U(A) validates R(T_1,...,T_m) as an identity if and only if, for every family of sequences a_i,
$$R\cap\prod_{j=1}^m S_{T_j}(\bar a)\ne\varnothing. \tag{2}$$
For an equation T=S use the diagonal, so the criterion is simply that S_T and S_S intersect for every such family.

### Proof

Suppose the extension validates the identity and fix any sequences. Fix a single free ultrafilter p on ω and let u_i=(a_i)_*p. The subset of ω^k consisting of tuples n_1<⋯<n_k belongs to the iterated product of k copies of p: after any increasing prefix, the next index is required to be larger than its last member, which is a cofinite requirement. Applying (1) and the pushforward identity for iterated quantification shows that S_T(a)∈T^U(u) for each T. Since the extended relation holds, these particular large sets have a product meeting R. This proves (2).

Conversely suppose the identity fails at some assignment (u_i). There are B_j∈T_j^U(u) such that R∩∏B_j=∅. By (1), the nested ultrafilter sentence
$$(u_{i_1}z_1)\cdots(u_{i_k}z_k)[T_j^{\rm lin}(\bar z)\in B_j]$$
holds for each j. Call a prefix of bindings good when the assertion with all remaining nested quantifiers still holds for that prefix. The empty prefix is good, and for any good prefix ending before the last leaf, the set of choices for the next leaf preserving goodness belongs to that leaf's ultrafilter.

Recursively choose the values a_i(n) for every variable i at row n. Maintain that for every term j, every prefix of its variable-leaf list and every strictly increasing choice of indices for that prefix from rows <n, the corresponding bindings are good. This holds at row 0. At row n, for each i there are only finitely many already chosen prefixes to which a_i(n) can be appended as the next leaf carrying original label i: there are finitely many terms and each has finitely many leaves, with only n earlier rows. The sets of values extending these good prefixes are u_i-large, hence their finite intersection is nonempty. Choose a_i(n) in the intersection (arbitrarily if there are no requirements). There is no circular dependency among choices at this row because strictly increasing indices use at most one value from each row in a term. All previously good prefixes remain good, and every prefix using row n is good by its last choice. This completes the induction.

At full length, goodness means actual membership in B_j. Thus S_{T_j}(a)⊆B_j for every j, including constant terms by the empty-prefix condition. Their product misses R, contradicting (2). This proves the theorem. ∎

In particular every failed identity in an arbitrary huge structure has a witness using only finitely many countable sequences and, on the extension side, even pushforwards of one common preassigned free ultrafilter on ω. This is more restrictive than merely having an ultrafilter witness.

## 3. A finite ordinary-logical characterization for atomic theories

For an atom φ=R(T_1,...,T_m) or T=S, an **ordered alignment** is obtained by assigning an integer row to each variable occurrence in each term, strictly increasing down that term's leaf list; then occurrences with the same original label i and same row n are assigned the same fresh variable x_i^n. Other occurrences get distinct variables. Across different terms row ties are allowed; within a term they are forbidden. Row indices may be compressed to a finite consecutive list in their joint order. Consequently there are only finitely many possible ordered alignments up to renaming. Denote that finite list of atoms by L(φ). Every aligned atom is linear in each individual term, and identifying all variables with the same original label recovers φ. When there are two terms, the common variables of the aligned equation appear in the same order on the two sides.

Let Γ be any set (possibly infinite) of universal closures of positive atoms in the same signature. Use ordinary universal logical consequence in the next statement.

**Theorem 2.** The following are equivalent:
1. For every nonempty A satisfying Γ, the canonical ultrafilter extension U(A) validates φ.
2. Γ entails at least one of the finitely many aligned identities ψ∈L(φ).

If (2) holds, fix such a ψ. For any A satisfying Γ and any sequence family, evaluate the fresh variables x_i^n in ψ at a_i(n). The resulting term values are respectively in the ordered ranges in (2) of Theorem 1, and satisfy R (or agree for an equation). Therefore U(A) validates φ by Theorem 1.

For the other direction, use the free term structure F of Γ on the generators x_i^n (for every original variable label and n∈ω, with extra generators if needed). For a purely functional language this is the ordinary free algebra of the identities Γ. More generally, construct the term algebra modulo the equivalence that two terms agree under all evaluations in every Γ-model; this is an operation congruence. Interpret each basic relation on term classes by exactly the corresponding universally valid atomic consequences of Γ. These interpretations are well-defined under the quotient. The structure F satisfies Γ: substitution of any representatives of its elements into a universal atomic axiom gives a universal atomic consequence, which holds in F by construction. This construction has the usual universal mapping property into Γ-models for the positive relations. A nonempty Γ-model always exists (the one-element structure with every relation full), and the free term structure is nonempty.

By (1) of the theorem, U(F) validates φ. Use Theorem 1 with the sequences a_i(n)=[x_i^n]. There are term values at some strictly increasing row lists satisfying the relation or the equation in F. By the construction of F, Γ entails exactly the aligned atomic identity specified by those lists. Compress the finitely many rows; this yields a ψ∈L(φ). This proves (2). ∎

**Corollary 3.** An identity φ is preserved by ultrafilter extensions, meaning for every A that A⊨φ implies U(A)⊨φ, if and only if it is logically equivalent to one of its finitely many ordered alignments.

Apply Theorem 2 with Γ={φ}. If φ entails ψ∈L(φ), then ψ entails φ by identifying the fresh variables with their original labels. Conversely equivalence to such a ψ gives condition (2).

In the equational case this gives the precise class description: the stable equations are exactly those equivalent to an equation in which each side is linear and the shared variables have the same relative order. To see sufficiency of an arbitrary equation in that class, choose compatible row lists realizing its common-variable order, filling any intervening rows with the one-sided variables. Then that equation is, up to renaming, one of its own ordered alignments. Theorem 2 applies. Logical equivalence preserves stability. Necessity is Corollary 3.

It also follows that a class axiomatized by universal atomic identities Γ is closed under canonical ultrafilter extension if and only if it can be axiomatized by ordered-aligned identities: apply Theorem 2 to each axiom, retaining one entailed alignment for each. The resulting theory is equivalent to Γ because identifying variables recovers its original axioms. Conversely any such ordered-aligned axioms are preserved. In particular this is an equation-theoretic analogue of the source's filter-extension Corollaries 34–36, with the essential additional order constraint.

This provides the necessity conjectured by Saveliev in 2013, and an exact sufficient condition. His slides phrase a sufficient condition only in terms of *common* variables occurring once; taken literally without any restriction on repeated one-sided variables that wording is too broad. For example f(x,x)=g(y) on an infinite A with distinct 0,1, where f(a,b)=0 for a=b and 1 otherwise and g is constantly 0, is an identity on A but fails on a free ultrafilter at x (the off-diagonal is in p⊗p). There are no common variables. The characterization above uses linearity of each entire side, not merely of the common variables, and confirms the stated necessity conjecture in the stronger precise form.

## 4. Strong canonical extension of relations

Saveliev also uses the alternative relation extension
$$R^s(v_1,\ldots,v_m)\iff(v_1 y_1)\cdots(v_m y_m)R(y_1,\ldots,y_m).$$
For a nonlogical relation atom R(T_1,...,T_m), concatenate all variable-leaf lists in the given term order and linearize every occurrence separately, even across different terms. Repeated use of (1) gives its evaluation in the strong extension as one nested quantifier over the entire concatenated list. Hence exactly the same increasing-row argument proves a sequence criterion: R^s(T_1,...,T_m) is an identity in the extension if and only if every sequence family admits one *globally* strictly increasing list of row indices for which the original relation holds on the resulting term values. If it fails in an ultrafilter assignment use the fusion proof for the nested complement of this one relation predicate; if the sequence condition fails then pushforward of a common free p makes its complement hold. Constant terms pose no difficulty.

For universal atomic Γ the corresponding free-structure test is therefore even simpler: the strong extension validates this relation identity in every Γ-model if and only if Γ entails its full linearization with all variable occurrences distinct. In one direction evaluate the free generators using the global sequence criterion (the chosen occurrence rows are distinct); in the other direction evaluate the full linearization under all unrestricted assignments, then take the nested quantifiers. For logical equality retain Theorems 1–2, because the strong extension of a diagonal relation on arbitrary ultrafilters is not actual equality. This covers the two canonical relation extensions separately, rather than conflating them.

## 5. Positive quantifier-free and a composition obstruction (supplements)

The individual-structure semantic test extends to universal closures of arbitrary positive quantifier-free formulas (finite conjunctions and disjunctions of atoms). For each sequence family declare an atom true exactly when its rectangle criterion (2) holds, and evaluate the positive Boolean expression with those truth values. The universal positive formula holds in U(A) precisely when this expression is true for every sequence family. For necessity use pushforwards of a common free p: every actually true atom has a meeting rectangle, so monotonicity of the positive expression suffices. For sufficiency, if the formula fails at ultrafilters, take disjoint large rectangles for *every false atom*. Apply the finite-prefix fusion simultaneously to the finite list of all their terms and large target sets. All the originally false atoms have nonmeeting rectangles in the resulting sequences; other atoms are unrestricted. Monotonicity ensures the expression is still false. The strong-relation variant follows using the globally concatenated lists for those atoms. This does not extend automatically to arbitrary negations or to alternating quantification.

### Finite compactness criterion even over arbitrary first-order base theories

The positive formula criterion gives a further exact consequence, without requiring that the base theory be atomic. Let F be any positive quantifier-free formula, Γ an arbitrary first-order theory, and N a natural number at least the largest number of variable occurrences needed in any term (or in the concatenated strong-relation atoms). For each original variable x_i introduce N fresh variables x_i^0,...,x_i^{N-1}. Replace every weak relation atom or logical equation by the finite disjunction of all its alignments obtained by assigning the leaf indices in each term from {0,...,N−1}, strictly increasing within each term. For a strong relation atom use one globally increasing list. Keep the conjunctions and disjunctions of F. Call the resulting positive finite formula Θ_N(F), with universal closure understood in logical consequences.

We claim:
$\left[\text{for every }A\models\Gamma,\quad U(A)\models\forall F\right]
\quad\Longleftrightarrow\quad
\exists N\ [\Gamma\models\forall\Theta_N(F)].$

If the right side holds, take the first N rows of any sequence family in a Γ-model. The corresponding Θ_N(F) is true, so the infinite sequence test is true by monotonicity and Theorem 1 with the positive-formula supplement. This proves the left side.

Conversely, if no N gives the asserted consequence, introduce fresh individual constants a_i^n for all n<ω. The theory Γ together with the sentences ¬Θ_N(F)(a_i^n:n<N) for every sufficiently large N is finitely satisfiable: for a finite list, use a countermodel to the consequence for the largest N, since each smaller finite test entails that larger one under the same row constants. By first-order compactness there is one Γ-model with all finite positive tests false on one family of sequences. But the infinite positive formula test is true by the assumed left side. Since F is a finite positive expression, each atomic success in its sequence evaluation has a finite index witness; choose a common finite bound on these witnesses. At that N the finite test is true, contradiction. This proves the claim.

In particular, putting Γ={∀F}, stability of a universal positive quantifier-free formula is equivalent to its logical entailment of some finite universal aligned-disjunction test. The converse implication from that test to ∀F follows by identifying all the fresh row copies of each original variable. Unlike the atomic free-structure argument, this criterion can involve a finite disjunction and an unspecified finite N, and does not assert preservation for unrestricted first-order formulas.

There is also a concrete obstruction to replacing the canonical function extension by one that preserves every functional composition identity while retaining the standard unary pushforward operations (cf. the concerns at the end of source §3.2). On A=ω choose a pairing bijection P:A²→A with unary inverse coordinates p_1,p_2. Preserving all the identities p_i(P(x_1,x_2))=x_i and P(p_1(z),p_2(z))=z would force the map w↦((p_1)_*w,(p_2)_*w) to be injective on βA. But the pushforwards under P of the diagonal measure Δ_*u and the iterated product u⊗u, for any free ultrafilter u on ω, are different (the diagonal belongs to the former and not to the latter), and their two coordinate pushforwards are both u. No choice of binary P^U can have both identities. This shows impossibility even without a continuity hypothesis. We do not count this additional observation as another original problem.

## Scope and prior attribution

Goranko's Corollaries 34–36 treat linearization and identities in *filter* extensions and explicitly leave *ultrafilter* identities open in §8.1. Saveliev's 2013 slides explicitly pose the equational conjecture. The two canonical extensions of relations are distinguished in Poliakov–Saveliev, [2021](https://doi.org/10.1007/s00153-021-00783-6); see also Gasparro–Luperi Baglini [2025](https://arxiv.org/abs/2506.04692) for nonstandard characterization and specific relation-property preservation. The nested Fubini and rectangle definitions, and ordinary free term constructions, are existing ingredients, not claimed new. The sequential fusion and finite ordered-alignment characterization establish the precise atomic direction. Actual current WRS paper and answer indexes, TR detailed index, source identifiers and title, author searches, and public searches of ordered linearization and stable identity criteria found no direct prior resolution. The 2013 conjecture and the 2026 identity question are the same direction and count once; this does not resolve the substantially broader first-order preservation problem. Candidate proof, pending external peer review and Lean verification.
