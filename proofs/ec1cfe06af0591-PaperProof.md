# Countable Ramsey algebras yield Ramsey spaces, even with infinitely many operations

**Source:** Wen Chean Teh, *Ramsey Algebras*, [arXiv:1403.5831v3](https://arxiv.org/pdf/1403.5831v3#page=13), §6, immediately after Theorem 6.11 (PDF p.13); [journal DOI:10.1142/S0219061316500057](https://doi.org/10.1142/S0219061316500057). The author asks whether a Ramsey algebra can induce a natural reduction space that fails to be a Ramsey space. Theorems 6.9 and 6.11 establish the positive implication from Ramseyness of the algebra for finite families of non-unary operations, including arbitrary added unary operations.

**Scope:** We prove the positive implication whenever the universe is countable **or** the collection of operations is countable, with no finiteness requirement on the number of non-unary operations. In fact we isolate a more general local simultaneous-splitting condition. The question for arbitrary uncountable universes with arbitrary uncountable collections of operations is not settled here. All arguments below are in ZFC.

## 1. Definitions and two reduction facts

Use the definitions of Teh, §§3 and 6. All operations have positive finite arity. An orderly term is built from the identity and the operations by composing along successive, nonoverlapping input blocks. For infinite sequences \(a,b\), write \(b\leq a\) if there are nonempty finite successive subsequences of \(a\), one for each entry of \(b\), such that each entry of \(b\) is the value of an orderly term on its subsequence. Thus gaps may be omitted. The analogous notation \(s\leq_{\mathrm{fin}}t\) for finite sequences means that \(s\) has such a representation using \(t\); the empty sequence is allowed. Write \(\operatorname{FR}(t)\) for the possible single output values from finite nonempty subsequences of \(t\), for \(t\) finite or infinite.

The ordered substitution rule for orderly terms shows that successive reductions compose: to reduce a reduced sequence, replace each of the inputs of its orderly terms by the orderly term and finite block giving that input in the original sequence. The resulting blocks remain successive, and the composed term is orderly. This proves transitivity of both reduction relations and, in particular, \(\operatorname{FR}(b)\subseteq\operatorname{FR}(a)\) when \(b\le a\).

The second useful fact does not depend on any finiteness of the set of operations:

**Lemma 1 (greedy endpoints).** Given arbitrary infinite sequences \(a,b\),
\[
 b\le a\quad\Longleftrightarrow\quad
 (\forall n<\omega)(\exists m<\omega)\ 
 b\upharpoonright n\leq_{\mathrm{fin}}a\upharpoonright m.
\]

**Proof.** The forward implication follows by restricting any witnessing block sequence. For the converse, first choose a representation of \(b(0)\) whose last input has the least possible index in \(a\). This is possible by the assumption with \(n=1\), and it ends no later than the first output block of any representation of a longer prefix of \(b\). Inductively suppose witnessing blocks for the first \(k\) entries have been chosen and the last of them ends no later than the \(k\)-th output block (the block producing \(b(k-1)\)) in every representation of any prefix of length at least \(k\). Use a representation of \(b\upharpoonright(k+1)\) supplied by the assumption. Its block for \(b(k)\) lies strictly after our last chosen block. Among all representations of this one output available after the last chosen block, choose one with the least last input index. By the induction hypothesis, the corresponding block of *any* representation of any prefix of length at least \(k+1\) is an available candidate. Thus the same least-endpoint property holds at the next step. The recursive choices give successive nonempty finite subsequences of \(a\) and orderly terms producing the entire \(b\). No finite set of possible term values or finite branching assumption is needed. \(\square\)

## 2. A simultaneous-splitting refinement

Call a sequence \(b\) locally finite for reductions here if
\[
 (\forall c\le b)(\forall n<\omega)\qquad
 |\operatorname{FR}(c\upharpoonright n)|<\aleph_0.
 \tag{1}
\]

**Lemma 2.** Suppose \((A,\mathcal F)\) is a Ramsey algebra and \(a\in A^\omega\). Suppose there is a subset \(B\subseteq A\) containing all entries of every reduction of \(a\), and a set \(X\subseteq A\) that splits every infinite member of the family
\[
 \{\operatorname{FR}(s):s\in B^{<\omega}\}
 \tag{2}
\]
(i.e. each such infinite member intersects both \(X\) and \(A\setminus X\)). Then \(a\) has a reduction \(b\) satisfying (1).

**Proof.** By the Ramsey-algebra hypothesis, choose \(b\le a\) such that \(\operatorname{FR}(b)\) lies wholly in \(X\) or wholly in \(A\setminus X\). If \(c\le b\), then \(c\le a\), so every entry of \(c\) is in \(B\). For each \(n\), by ordered substitution,
\[
 \operatorname{FR}(c\upharpoonright n)
 \subseteq \operatorname{FR}(c)
 \subseteq \operatorname{FR}(b).
\]
If this first set were infinite, its membership in (2) would contradict the monochromaticity of the rightmost set. This proves (1). \(\square\)

The simultaneous-splitting hypothesis always holds when \(B\) is countable, even if the operation collection is uncountable. Indeed, there are at most countably many finite sequences in \(B\); enumerate those giving infinite sets in (2). At each stage choose two distinct points in the next infinite set that have not occurred among the finitely many earlier choices, and assign one point to \(X\) and the other to its complement. The set of all points assigned to \(X\) has the required property. For a finite or empty family use the corresponding finite or empty recursion.

Thus:
* If \(A\) is countable, take \(B=A\).
* If \(\mathcal F\) is countable but \(A\) need not be, take \(B\) to be the ordinary subalgebra generated by the entries of \(a\). There are at most countably many finitary terms in these generators, so \(B\) is countable. Ordinary generation permits repeated variables and is consequently closed under every orderly term as well. Hence it contains all entries of every reduction of \(a\).

In either case every \(a\) has a locally finite reduction.

## 3. Why the locally finite cone is a Ramsey space

**Lemma 3.** If \((A,\mathcal F)\) is a Ramsey algebra and \(b\) satisfies (1), its cone
\[
 \mathcal R_b=\{c\in A^\omega:c\le b\}
\]
with the reduction preorder and its natural approximation topology is a topological Ramsey space.

**Proof.** We verify the hypotheses of Todorcevic's abstract Ellentuck theorem, [*Introduction to Ramsey Spaces*, Chapter 5, §5.1, Theorem 5.4](https://www.cs.umd.edu/~gasarch/COURSES/752/S26/BOOKS/IntroRamseySpaces.pdf#page=104). Write \(r_n(c)=c\upharpoonright n\), and let \(\mathcal{AR}=\{r_n(c):c\in\mathcal R_b,\ n<\omega\}\). For \(s\in\mathcal{AR}\), \(c\in\mathcal R_b\), write
\[
 [s,c]=\{d\in\mathcal R_b:d\le c,\ r_{|s|}(d)=s\},
 \qquad
 [n,c]=[r_n(c),c].
\]
These are the basic neighborhoods in the theorem. The nonempty sets \([s,c]\) are also open in Teh's natural topology generated by the sets \([n,c]\): for each \(d\in[s,c]\), \([|s|,d]\subseteq[s,c]\) by transitivity. Conversely each \([n,c]\) is already one of the sets \([s,c]\). Thus the topologies coincide exactly.

**Closure.** The map \(c\mapsto (r_n(c))_{n<\omega}\) identifies \(\mathcal R_b\) with a subset of \(\mathcal{AR}^{\omega}\), each factor discrete. If an element of this product lies in the closure, its coordinates are finite sequences of the prescribed lengths, coherent under initial segments, since every finite initial stretch agrees with the coordinates of some member of \(\mathcal R_b\). It therefore determines a unique infinite sequence \(c\). Every prefix of \(c\) is a finite reduction of some prefix of \(b\) by the definition of \(\mathcal{AR}\). Lemma 1 then gives \(c\le b\). This proves the required closure.

**A.1 (sequencing).** The empty approximation is common to all elements, distinct infinite sequences have a distinct finite prefix, and equality of finite prefixes forces equality of their lengths and all earlier prefixes. Thus A.1 holds.

**A.2 (finitization).** Use the finite reduction relation \(\leq_{\mathrm{fin}}\) of Section 1 restricted to \(\mathcal{AR}\). It is reflexive and transitive, by the identity operation and ordered substitution. For each \(t\in\mathcal{AR}\), its finite reduction set of output values \(\operatorname{FR}(t)\) is finite by (1). Any \(s\leq_{\mathrm{fin}}t\) has length at most \(|t|\) (all input blocks are nonempty) and entries in this finite set. There are only finitely many such sequences, proving A.2(1). Lemma 1 gives A.2(2), the characterization of the infinite order by the finite order. For A.2(3), if \(s\) is an initial segment of \(t\) and \(t\leq_{\mathrm{fin}}u\), truncate the witnessing blocks to those computing \(s\). They lie within some initial segment \(v\) of \(u\), and \(s\leq_{\mathrm{fin}}v\). The empty case needs just the empty initial segment. This \(v\) belongs to \(\mathcal{AR}\) as an initial segment of an approximation.

For the remaining axioms, put
\[
 \operatorname{depth}_c(s)=\min\{m:s\leq_{\mathrm{fin}}r_m(c)\}
\]
when there is such an \(m\), and use \(\infty\) otherwise. If \(m=\operatorname{depth}_c(s)<\infty\) and \(u\upharpoonright m=c\upharpoonright m\), a representation of the first \(|s|\) outputs giving \(s\) in \(u\) must consume inputs reaching at least the first \(m\) entries of \(u\). For \(s\ne\varnothing\), if its final block ended before index \(m-1\), it would give \(s\leq_{\mathrm{fin}}r_{m-1}(c)\), contrary to minimality. Consequently every further output block in that representation lies entirely in the tail \(u\setminus m\), where \(u\setminus m\) denotes \(u\) with its first \(m\) entries deleted. For \(s=\varnothing\) we have \(m=0\), and the tail assertion is automatic.

**A.3(1) (amalgamation).** If \(m=\operatorname{depth}_c(s)<\infty\) and \(u\in[m,c]\), the common prefix \(r_m(u)=r_m(c)\) computes \(s\). Append the unchanged tail \(u\setminus m\) after these blocks, using the identity operation on each of its entries. This gives an infinite reduction of \(u\) in \([s,u]\), which is therefore nonempty.

**A.3(2).** Suppose \(d\le c\) and \([s,d]\ne\varnothing\). There is a finite prefix of \(d\) from which \(s\) can be computed, so \(\operatorname{depth}_c(s)=m<\infty\) by transitivity. Choose \(p\) such that \(s\leq_{\mathrm{fin}}r_p(d)\), and fix witnessing successive blocks for \(d\le c\). Choose \(q\ge p\) so far along \(d\) that the blocks for all entries of \(d\setminus q\) lie entirely beyond the first \(m\) entries of \(c\); the block indices increase strictly, so this is possible. Define
\[
 u=r_m(c)^\frown(d\setminus q).
\]
The first \(m\) entries use identity blocks of \(c\), and the remaining entries use the chosen sufficiently far blocks for \(d\); hence \(u\le c\) and \(u\in[m,c]\). A.3(1) gives \([s,u]\ne\varnothing\).

For every \(v\in[s,u]\), take witnessing blocks for \(v\le u\). By the minimal-depth observation, the blocks after its first \(|s|\) outputs use only \(d\setminus q\). The stem \(s\) can instead be produced using \(r_p(d)\), and, since \(p\le q\), these replacement blocks precede the blocks for the remaining outputs in the tail \(d\setminus q\). The result is a witnessing reduction \(v\le d\). Thus \([s,u]\subseteq[s,d]\), exactly the amalgamation conclusion.

**A.4 (pigeonhole).** Suppose \(m=\operatorname{depth}_c(s)<\infty\) and \(O\subseteq\mathcal{AR}_{|s|+1}\) is any family of approximations of length \(|s|+1\). Color \(x\in A\) positively if the concatenation \(s^\frown(x)\) belongs to \(O\), and negatively otherwise (in particular, a sequence not in \(\mathcal{AR}\) gives the negative color). Since the algebra is Ramsey, choose \(e\le c\setminus m\) with \(\operatorname{FR}(e)\) monochromatic for this coloring. Set \(u=r_m(c)^\frown e\). Then \(u\le c\) and \(u\in[m,c]\). For any \(v\in[s,u]\), the block producing its entry \(v(|s|)\) lies wholly in \(e\), by the minimal-depth observation above. Hence \(v(|s|)\in\operatorname{FR}(e)\), so all such one-step extensions \(r_{|s|+1}(v)\) lie in \(O\) or all lie outside it, as required. Nonemptiness follows from A.3(1).

All four axioms and closure are established. The abstract Ellentuck theorem consequently applies to \(\mathcal R_b\) with the same natural topology as in Teh. Every set with the Baire property in that topology is Ramsey, and every meager set is Ramsey null. This proves the lemma. \(\square\)

## 4. Conclusions for the source question

**Theorem.** Suppose \((A,\mathcal F)\) is an algebra with non-nullary finitary operations. Assume that for every \(a\in A^\omega\) there is a subset \(B\subseteq A\) containing the entries of all reductions of \(a\) for which the family (2) of infinite finite-input reduction-value sets is simultaneously splittable. Then \((A,\mathcal F)\) is a Ramsey algebra if and only if its induced natural space \(\mathcal R(A,\mathcal F)\) is a Ramsey space.

**Proof.** The reverse implication is Teh, Remark 6.8. It also follows by applying the Ramsey-space property to the clopen set of sequences whose first entry lies in a prescribed \(X\subseteq A\). Every single finite reduction of a chosen sequence extends to the first entry of some infinite reduction by appending the remaining tail.

For the forward implication, if the algebra is Ramsey, Lemmas 2 and 3 show that for every \(a\in A^\omega\) there is \(b\le a\) for which the cone \(\mathcal R_b\) is a Ramsey space. Teh, Proposition 6.7, applies verbatim and establishes that the full space \(\mathcal R(A,\mathcal F)\) is a Ramsey space in the source's natural topology. \(\square\)

**Corollary.** If \(A\) is countable or \(\mathcal F\) is countable (allowing countably infinitely many non-unary operations), Ramseyness of \((A,\mathcal F)\) and Ramseyness of the entirety of its induced natural space are equivalent.

**Proof.** Section 2 verifies the splitting condition in each case. \(\square\)

The central point is that the given algebra need not have finitely many reductions of every finite sequence. One uses the Ramsey property for a single splitting coloring, obtaining a reduction on whose cone the finite-output condition is true. This is sufficient for the abstract Ellentuck argument and the source's local-to-global proposition.

**Prior-work check:** Teh's arXiv v3 and the definitions and propositions cited above were checked. His 2013 thesis and searches for subsequent generalizations involving infinitely many non-unary operations did not reveal this simultaneous-splitting argument or the countable corollary. No exact match was found in both WRS indexes or publicly indexed Hexagon/aiXiv searches. These are not exhaustive checks, and the theorem is presented as a restricted answer to the explicitly stated general question, not a resolution for all cardinalities.
