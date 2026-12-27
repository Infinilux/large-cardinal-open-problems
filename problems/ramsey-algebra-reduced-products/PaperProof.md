# Exactly which filters preserve the predecessor Ramsey algebra?

**Source:** Zu Yao Teoh, *Structural Considerations of Ramsey Algebras*, J. Symbolic Logic **87** (2022), 1677–1692, [DOI:10.1017/jsl.2021.92](https://doi.org/10.1017/jsl.2021.92); [arXiv:1910.09724v3](https://arxiv.org/pdf/1910.09724v3), §6 (PDF p.17). After discussing the non-Ramsey product and nonprincipal ultrapowers of the predecessor algebra (Proposition 4.2 and Theorem 4.4), the author asks about obtaining Ramsey reduced products and characterizing the filters that accomplish this.

**Scope.** If principal ultrafilters are allowed, the bare existence question is trivially positive for a nonempty family of Ramsey algebras: a reduced product modulo the principal ultrafilter at a coordinate is simply that factor. The nontrivial results below are the exact classification for the predecessor algebra, the resulting obstruction for free filters on a countable index set, the complete filter classification for preservation of all countable-signature unary Ramsey algebras, and the corresponding ultrafilter classification for arbitrary countable finitary signatures. We do not claim the full general filter classification in arbitrary non-unary signatures.

## 1. The classification

Write \(P=(\omega,p)\) for the predecessor algebra, where \(p(0)=0\) and \(p(n+1)=n\). Let \(I\) be a nonempty set and \(\mathcal F\) a proper filter on \(I\). Reduced products use the equivalence
\[
 h\equiv_{\mathcal F}k\iff\{i:h(i)=k(i)\}\in\mathcal F.
\]
All results in this note are in ZFC.

**Theorem 1.** The following conditions are equivalent:
1. \(P^I/\mathcal F\) is a Ramsey algebra.
2. For every \(h:I\to\omega\) there is \(n<\omega\) such that \(\{i:h(i)\le n\}\in\mathcal F\).
3. \(\mathcal F\) is the intersection of finitely many countably complete ultrafilters on \(I\).
4. For every countable purely unary signature and every family \((A_i)_{i\in I}\) of Ramsey algebras in that signature, the reduced product \(\prod_iA_i/\mathcal F\) is Ramsey.

Here the finite intersection in (3) is nonempty: there is at least one ultrafilter in the family.

**Proof of (1) iff (2).** By the unary characterization [Teoh, Theorem 2.10], a unary algebra is Ramsey exactly when every point can be sent, by a finite composition of its operations, to a common fixed point of the operations.

The only fixed point in \(P^I/\mathcal F\) is the equivalence class of the constant-zero function, since \(p(h(i))=h(i)\) exactly when \(h(i)=0\). Its unary terms are the nonnegative finite iterates \(p^n\). For any \(h:I\to\omega\) we have
\[
 p^n([h])=[0]\iff \{i:h(i)\le n\}\in\mathcal F.
\]
The characterization therefore gives the desired equivalence, including both directions.

**Proof of (2) implies (3).** This purely filter-theoretic implication and its converse are already contained in [G. M. Bergman, *Families of ultrafilters, and homomorphisms on infinite direct product algebras*, Lemma 4, conditions (6) and (7)](https://arxiv.org/abs/1301.6383), with completeness parameter \(\kappa=\omega_1\) (see [author's PDF, p.3](https://math.berkeley.edu/~gbergman/papers/cap_ultra.pdf#page=3)). We include a self-contained proof of this special case. Put \(\mathcal J=\{A\subseteq I:I\setminus A\in\mathcal F\}\), the dual ideal. We first show that the quotient Boolean algebra \(\mathcal P(I)/\mathcal J\) is finite.

Suppose otherwise. Every infinite Boolean algebra contains a countably infinite disjoint family of nonzero elements: if there are infinitely many atoms choose distinct atoms; if there are only finitely many, their join does not exhaust the infinite algebra, and the remainder is atomless, so recursively split a nonzero remainder into two nonzero parts, retaining one for the family and splitting the other further.

Choose representatives \(B_0,B_1,\ldots\subseteq I\) for these disjoint nonzero classes. Thus \(B_n\notin\mathcal J\) and \(B_n\cap B_m\in\mathcal J\) whenever \(n\ne m\). For each \(n\) set
\[
 A_n=B_n\setminus\bigcup_{m<n}B_m .
\]
The discarded intersection is in \(\mathcal J\) (a finite union), so every \(A_n\) is positive. The sets \(A_n\) are literally pairwise disjoint. Define \(h(i)=n+1\) for \(i\in A_n\) and \(h(i)=0\) off their union. For any \(k\), choose \(n+1>k\). The complement of \(\{i:h(i)\le k\}\) contains the positive set \(A_n\), so cannot belong to \(\mathcal J\). Thus no such bounded-value set belongs to \(\mathcal F\), contradicting (2).

The quotient Boolean algebra is consequently finite and nontrivial. Let \(e_1,\ldots,e_r\), \(r\ge1\), be its atoms. Define
\[
 U_j=\{A\subseteq I:e_j\le[A]_{\mathcal J}\}.
\]
Each \(U_j\) is an ultrafilter on \(I\), since membership of an atom below an element in a finite Boolean algebra is a homomorphism to the two-element algebra. Moreover,
\[
 A\in\mathcal F\iff [A]_{\mathcal J}=1
 \iff (\forall j\le r)\;e_j\le[A]_{\mathcal J},
\]
so \(\mathcal F=\bigcap_{j\le r}U_j\).

Every \(U_j\) inherits (2), since \(\mathcal F\subseteq U_j\). An ultrafilter with this property is countably complete: if \(U\) is not countably complete, choose a descending sequence \(E_n\in U\) with intersection not in \(U\). Intersect every \(E_n\) with the complement of that intersection, which belongs to \(U\); we obtain descending \(D_n\in U\) with empty intersection. The function \(h(i)=\min\{n:i\notin D_n\}\) is everywhere defined and \(\{i:h(i)\le n\}=I\setminus D_n\notin U\) for all \(n\). Hence non-countably-completeness contradicts (2). This establishes (3).

**Proof of (3) implies (2).** If \(\mathcal F=\bigcap_{j\le r}U_j\) as above, every countable partition has a cell in each \(U_j\), since otherwise countable completeness would give the empty set in \(U_j\). For \(h:I\to\omega\), choose \(n_j\) such that \(h^{-1}(\{n_j\})\in U_j\) and let \(n=\max_j n_j\). Then \(\{i:h(i)\le n\}\in U_j\) for each \(j\), hence is in their intersection.

**Proof of (3) implies (4).** Fix a family of unary Ramsey algebras in a countable common signature, and begin with an arbitrary reduced-product element represented by \(a=(a_i)\). Each factor has the fixed-point property of Theorem 2.10. For each countably complete \(U_j\), and for any current tuple \(c=(c_i)\), define for every finite word \(w\) over the unary function symbols
\[
 S_w=\{i: w^{A_i}(c_i)\text{ is fixed by every unary function of } A_i\}.
\]
There are only countably many words, including the empty word, and their success sets cover \(I\). Therefore one such \(S_w\) belongs to \(U_j\).

Proceed through \(U_1,\ldots,U_r\), starting from \(a\) and applying a chosen such word to the current tuple for each \(U_j\). If an earlier tuple lies in the common fixed-point set on a \(U_\ell\)-large set, subsequent words leave those coordinates unchanged; thus the finished tuple \(c\) is in the common fixed-point set on a \(U_j\)-large set for every \(j\). For every basic unary function symbol \(f\), the equality set \(\{i:f^{A_i}(c_i)=c_i\}\) belongs to every \(U_j\), and hence belongs to \(\mathcal F\). Consequently \([c]_{\mathcal F}\) is a common fixed point of the reduced product. Since it is obtained from \([a]_{\mathcal F}\) by one finite composition, the unary characterization applies and the reduced product is Ramsey. This argument works directly for unary systems and does not rely on claims about finite products of general non-unary Ramsey algebras.

Finally, (4) implies (1) by applying it to the single-function signature and the constant family with factor \(P\). \(\square\)

## 2. Consequences for the source's reduced-product question

**Corollary.** For the infinite Cartesian power of the predecessor algebra indexed by \(\omega\), a filter gives a Ramsey reduced product exactly when it is the principal filter generated by some finite nonempty subset of \(\omega\). In particular, no free filter on \(\omega\) gives a Ramsey reduced product.

Indeed every countably complete ultrafilter on \(\omega\) contains a singleton: if it contained none, it would contain all singleton complements, and hence their empty intersection. Thus a finite intersection of such ultrafilters is exactly the collection of supersets of a nonempty finite set. None of these filters is free. This sharpens the source's Proposition 4.2 and Theorem 4.4 to *all* proper filters on the same index set, rather than just the unquotiented product and the nonprincipal ultrafilters.

For arbitrary index sets, Theorem 1 gives the exact analogous condition in terms of finite intersections of countably complete ultrafilters (which need not be principal on large index sets). Thus if the reduced-product question asks for a free filter on a countable infinite index set, the constant predecessor family is a negative example. If it does not exclude principal coordinate projections, existence itself is immediate as explained above.

## 3. Ultraproducts in arbitrary countable finitary signatures

For completeness we can also classify *ultrafilters* that work universally beyond unary signatures.

**Theorem 2.** For an ultrafilter \(U\) on a nonempty set \(I\), the following are equivalent:
- \(U\) is countably complete.
- Every ultraproduct \(\prod_i A_i/U\) of Ramsey algebras in any countable common finitary signature without nullary functions is a Ramsey algebra.

**Proof.** The implication from universal preservation to countable completeness follows from Theorem 1 applied to the predecessor family (if \(U\) equals a nonempty finite intersection of ultrafilters, each of those ultrafilters is \(U\) itself).

Conversely suppose \(U\) is countably complete and let \(A=\prod_i A_i/U\). Take an arbitrary infinite sequence \((a_n)_{n<\omega}\) of elements of \(A\) and a set \(X\subseteq A\). Let \(A_*\) be the ordinary subalgebra generated by these elements; it consists of all evaluations of formal finitary terms in the countably many variables labeling the \(a_n\), allowing repeated variables for this ordinary subalgebra. There are at most countably many such terms. Choose representatives \(a_n(i)\) in the factors.

For each pair of such terms \(t,s\), the factor equality set
\[
 E_{t,s}=\{i:t^{A_i}((a_n(i))_n)=s^{A_i}((a_n(i))_n)\}
\]
belongs to \(U\) precisely when the two term values in \(A\) coincide. If they differ, its complement belongs to \(U\). There are only countably many pairs, so by countable completeness there is a common \(U\)-large, in particular nonempty, set where all the corresponding equalities and inequalities hold simultaneously. Choose a coordinate \(i\) in this set.

Evaluating the term that represents an element of \(A_*\) at this coordinate defines a well-defined injective homomorphism from \(A_*\) into \(A_i\): the simultaneous equalities give well-definedness and simultaneous inequalities give injectivity; evaluation of composite terms commutes with the operations. Its image is a subalgebra of \(A_i\), so is Ramsey by the subalgebra property (Teoh, Theorem 5.1). The isomorphic algebra \(A_*\) is Ramsey. It follows that the original sequence, viewed in \(A_*\), has a reduction homogeneous for \(X\cap A_*\). The reduction uses precisely the same orderly terms and blocks in the ambient algebra \(A\), so it is homogeneous for \(X\) there too. This proves that \(A\) is Ramsey. \(\square\)

The countability of the signature is used in the countable set of term equalities. We have not extended this argument to arbitrarily large signatures using only countable completeness. Likewise Theorem 2 is a classification for ultrafilters, not all proper filters in non-unary signatures.

**Prior-work check:** searched the source title/identifier/DOI, the predecessor reduced-power and countably complete filter formulations, and later literature; both WRS answer/paper indexes and publicly indexed Hexagon/aiXiv searches produced no exact matching proof. The unary characterization and predecessor examples are explicitly credited to Teoh. The underlying filter-theoretic equivalence (2)–(3) is Bergman's earlier Lemma 4, independently reproved above. The present contribution is its connection to Teoh's Ramsey-algebra question, the universal countable unary-signature classification, and the stated countably complete ultrafilter preservation argument for countable finitary signatures. No novelty is claimed for the basic filter equivalence itself. This note makes no claim of an exhaustive literature search, and only the displayed classes of reduced products are classified.
