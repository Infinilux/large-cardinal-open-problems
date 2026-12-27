# Exactly which filters preserve Ramsey algebras under reduced products?

**Source:** Zu Yao Teoh, *Structural Considerations of Ramsey Algebras*, J. Symbolic Logic **87** (2022), 1677–1692, [DOI:10.1017/jsl.2021.92](https://doi.org/10.1017/jsl.2021.92); [arXiv:1910.09724v3](https://arxiv.org/pdf/1910.09724v3), §6 (PDF p.17). After discussing the non-Ramsey product and nonprincipal ultrapowers of the predecessor algebra (Proposition 4.2 and Theorem 4.4), the author asks about obtaining Ramsey reduced products and characterizing the filters that accomplish this.

**Scope.** If principal ultrafilters are allowed, the bare existence question is trivially positive for a nonempty family of Ramsey algebras: a reduced product modulo the principal ultrafilter at a coordinate is simply that factor. The nontrivial results below are the exact classification for the predecessor algebra, the resulting obstruction for free filters on a countable index set, the complete filter classification for preservation of all countable-signature unary Ramsey algebras, and the full universal filter classification over all finitary signatures without nullary operations, with a cardinal-by-cardinal version. The countable cases are presented first. In these general classifications the universal quantifier ranges over signatures as well as all the Ramsey-algebra factors; it does not assert that the same filter condition is necessary for each individual fixed signature.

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

**Proof of (1) iff (2).** By the unary characterization [Teoh, Theorem 2.10; see also Teh, *Ramsey algebras*, [arXiv:1403.5831](https://arxiv.org/pdf/1403.5831), Theorem 4.4, which applies to arbitrary sets of unary operations], a unary algebra is Ramsey exactly when every point can be sent, by a finite composition of its operations, to a common fixed point of the operations.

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

## 3. Universal preservation in arbitrary countable finitary signatures

As a first step we classify the *ultrafilters* that work universally beyond unary signatures.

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

The countability of the signature is used in the countable set of term equalities. We have not extended this argument to arbitrarily large signatures using only countable completeness. We next finish the universal classification for all proper filters of the index set.

### 3.1 Two infinite Ramsey algebras whose product is not Ramsey

Consider the common signature with two binary operation symbols \(F,G\), and these two infinite algebras on \(\omega\):
\[
\begin{array}{ll}
 F^A(a,b)=a,\quad &G^A(a,b)=b,\\
 F^B(a,b)=b,\quad &G^B(a,b)=a.
\end{array}
\]
Both \(A\) and \(B\) are Ramsey. In either algebra every orderly term is a projection onto one of the input entries, by induction on its formation. Thus an infinite monochromatic subsequence of an arbitrary sequence is a homogeneous reduction for the given coloring, because all finite reductions are among its entries.

In the Cartesian product \(A\times B\), the operations, interpreting these *same* two symbols coordinatewise, are
\[
 F((x,y),(u,v))=(x,v),\qquad
 G((x,y),(u,v))=(u,y).
\]
Use the starting sequence \(((n,n))_{n<\omega}\). Every orderly finite block reduction of this sequence has both of its coordinates among the finitely many integers used in the block: each coordinate of every term in the product is a projection term in its factor. Therefore if \(\vec b\) is any reduction and \(b_0=(x_0,y_0)\), \(b_1=(x_1,y_1)\), the two successive input blocks have strictly separated integer intervals, so \(x_0<v\) for either coordinate \(v\) of \(b_1\), and \(y_0<v\) for either coordinate \(v\) of \(b_1\). It follows that
\[
 F(b_0,b_1)=(x_0,y_1)\quad\hbox{has first coordinate smaller than the second},
\]
whereas
\[
 G(b_0,b_1)=(x_1,y_0)\quad\hbox{has first coordinate larger than the second}.
\]
Both are finite reductions of \(\vec b\). The coloring of the product by \(x<y\) versus \(x\ge y\) consequently excludes every homogeneous reduction. Thus \(A\times B\) is not Ramsey.

In particular this construction uses two binary symbols with fixed coordinate interpretations, not a rule that lets one independently choose symbols in each coordinate. It is distinct from the one-binary-operation groupoid product question. Teoh's Theorem 4.3 already states a negative result on finite-product preservation. The example printed in its proof uses a successor operation with no fixed point, so that its proposed factors' Ramseyness is not established by the unary fixed-point characterization in Theorem 2.10. We make no novelty claim for the finite-product conclusion itself; the two-projection example here is a separate, self-contained justification of the obstruction needed for the universal filter classification below.

### 3.2 The full universal filter theorem

**Theorem 3.** Let \(\mathcal F\) be a proper filter on a nonempty set \(I\). The following are equivalent:
1. \(\mathcal F\) is a countably complete ultrafilter.
2. For every countable finitary signature without nullary symbols, and every family \((A_i)_{i\in I}\) of Ramsey algebras in that signature, the reduced product \(\prod_i A_i/\mathcal F\) is Ramsey.

**Proof.** The positive implication is Theorem 2. For the converse, (2) first implies the predecessor criterion of Theorem 1, so \(\mathcal F\) is an intersection of finitely many countably complete ultrafilters. If it is not an ultrafilter, two distinct ultrafilters \(U_0,U_1\) in this representation extend \(\mathcal F\). Choose a set \(J\subset I\) such that \(J\in U_0\) and \(I\setminus J\in U_1\).

Use the two Ramsey algebras \(A,B\) from Section 3.1, taking \(A_i=A\) for \(i\in J\) and \(A_i=B\) otherwise, all in the same two-symbol signature. For \(a,b\in\omega\), let \(h_{a,b}\) have the constant value \(a\) on \(J\) and the constant value \(b\) on \(I\setminus J\). The map
\[
 A\times B\longrightarrow\prod_{i\in I}A_i/\mathcal F,\qquad
 (a,b)\longmapsto [h_{a,b}]_{\mathcal F}
\]
is a homomorphism by the coordinatewise definitions. It is injective: if \(a\ne a'\) then the equality set of \(h_{a,b}\) and \(h_{a',b'}\) is disjoint from \(J\), hence not in \(U_0\), and therefore not in \(\mathcal F\). If instead \(b\ne b'\), use \(I\setminus J\in U_1\) in the same way. So the reduced product contains a subalgebra isomorphic to the non-Ramsey algebra \(A\times B\). Every subalgebra of a Ramsey algebra is Ramsey, which contradicts (2).

It follows that \(\mathcal F\) is an ultrafilter. Since it satisfies the predecessor criterion, it is countably complete (equivalently, apply Theorem 2). \(\square\)

Thus the universal question about filters that preserve all Ramsey algebras in the countable finitary setting has precisely the countably complete ultrafilters as its answer. In contrast, if the class of allowed signatures is restricted to unary ones, Theorem 1 gives all finite intersections of such ultrafilters. These different answers show why the quantification over signatures in Theorem 3 is essential.



## 4. Cardinal-sensitive universal classifications

Let \(\kappa\) be any infinite cardinal. We use the usual convention that an ultrafilter is \(\kappa^+\)-complete if it is closed under intersections of fewer than \(\kappa^+\) sets, equivalently of at most \(\kappa\) sets. Such an ultrafilter contains a cell of every partition into at most \(\kappa\) pieces.

**Theorem 4.** Let \(\mathcal F\) be a proper filter on \(I\).
- The filter \(\mathcal F\) preserves Ramseyness under reduced products of every family of Ramsey algebras in every unary signature of cardinality at most \(\kappa\) if and only if it is a nonempty finite intersection of \(\kappa^+\)-complete ultrafilters.
- The filter \(\mathcal F\) preserves Ramseyness under reduced products of every family of Ramsey algebras in every finitary signature without nullary operation symbols of cardinality at most \(\kappa\) if and only if \(\mathcal F\) is itself a \(\kappa^+\)-complete ultrafilter.

In particular, a proper filter preserves Ramseyness for **all** signatures and all families of Ramsey algebras if and only if it is a principal ultrafilter. For unary signatures of arbitrary cardinality, the corresponding condition is that it be generated by a finite nonempty subset of \(I\).

**Sufficiency.** The positive arguments of Theorems 1 and 2 generalize directly with the cardinal bounds. For a unary signature of size at most \(\kappa\), the set of all finite words has cardinality at most \(\kappa\). A covering family of their success sets \(S_w\) therefore has a member in every \(\kappa^+\)-complete ultrafilter. If \(\mathcal F\) is the intersection of finitely many such ultrafilters, concatenate the finitely many chosen words just as in Theorem 1. This proves unary universal preservation.

For a \(\kappa^+\)-complete ultrafilter \(U\) and an arbitrary signature of size at most \(\kappa\), a subalgebra generated by the entries of an infinite sequence has at most \(\kappa\) formal finitary terms in its generating variables. The collection of all their pairwise equalities and inequalities has size at most \(\kappa\). Intersect the associated \(U\)-large sets. By \(\kappa^+\)-completeness a single coordinate simultaneously realizes the atomic diagram of these term values, including inequalities, and evaluation embeds the generated subalgebra into the corresponding Ramsey factor. The final Ramsey argument is precisely that of Theorem 2.

**A necessity lemma for ultrafilters.** Suppose an ultrafilter \(U\) on \(I\) fails to be \(\kappa^+\)-complete. Choose a partition \((I_j)_{j\in J}\) of \(I\) into at most \(\kappa\) cells none of which belongs to \(U\). For example, from a family of at most \(\kappa\) members of \(U\) whose intersection is not in \(U\), partition by the least index of a set that omits a point, together with the leftover intersection. These are all \(U\)-small cells. Empty cells can be omitted.

Use the unary signature consisting of a symbol \(g\) and symbols \(f_j\) for \(j\in J\), of cardinality at most \(\kappa\). At every coordinate the universe is \(\{0,1,2\}\), and \(g\) fixes \(0\) and interchanges \(1\) and \(2\). At coordinate \(i\), interpret \(f_j\) as the constant zero function when \(i\in I_j\), and as the identity function otherwise. Each factor is Ramsey by the unary fixed-point characterization: all its elements reach the common fixed point \(0\) by the single function corresponding to its cell.

In the ultraproduct modulo \(U\), each \(f_j\) is the identity, because the exceptional cell \(I_j\) is \(U\)-small; this statement holds for every input class. The universe of this ultraproduct is exactly its three constant classes (every partition into three sets has a cell in an ultrafilter). The interpretation of \(g\) still fixes \([0]\) and interchanges \([1]\), \([2]\). Its only common fixed point is \([0]\), and no finite composition of the unary operations sends \([1]\) to that fixed point. Thus the ultraproduct is not Ramsey.

**Necessity for unary signatures.** By Theorem 1, unary universal preservation already requires \(\mathcal F=\bigcap_{j\le r} U_j\) for a finite nonempty family of countably complete ultrafilters. If one of these \(U_j\) is not \(\kappa^+\)-complete, take the family of unary Ramsey algebras from the necessity lemma. Since \(\mathcal F\subseteq U_j\), the natural map from the reduced product modulo \(\mathcal F\) onto the ultraproduct modulo \(U_j\) is a surjective homomorphism: it sends the class of a representative to the class of that same representative. The image is not Ramsey by the lemma. Homomorphic images of Ramsey algebras are Ramsey, by Teoh's Theorem 3.1 (lift any sequence through the surjection, pull back the target coloring, and map a homogeneous reduction back down). Hence the reduced product modulo \(\mathcal F\) cannot be Ramsey. This proves that every \(U_j\) must be \(\kappa^+\)-complete, as claimed.

**Necessity for arbitrary finitary signatures.** Since the class of allowed signatures includes the countable signatures, Theorem 3 already forces \(\mathcal F\) itself to be a countably complete ultrafilter. If it is not \(\kappa^+\)-complete, the same unary necessity lemma directly gives a counterexample. This proves the second equivalence.

**No bound on signature size.** If a filter preserves all Ramsey algebras over all set-sized signatures, the arbitrary-signature equivalence shows that it is an ultrafilter \(U\) which is \(\kappa^+\)-complete for every infinite \(\kappa\). In particular, choose \(\kappa\ge |I|\). The partition of \(I\) into singleton sets has at most \(\kappa\) cells and must have a cell in \(U\). Thus \(U\) is principal, and conversely a principal ultrafilter simply takes a single Ramsey factor. For unary signatures without any cardinal bound, start with the finite intersection representation from Theorem 1, apply its necessity argument to each of those ultrafilters and take \(\kappa\ge |I|\) with \(\kappa\) infinite. Every one of them is principal. Their intersection is exactly the filter generated by their finitely many principal points. The sufficiency argument for unary signatures in this case requires only finitely many selected words, with no cardinality restriction: each principal coordinate is actually fixed in turn. \(\square\)

The set-theoretic basis of the first classification is also visible in Bergman's Lemma 4 for its more general completeness parameter. The new point in Theorem 4 is the necessity construction within the class of Ramsey algebras, with each factor even a finite unary structure, and the preservation proof exploiting the fixed-point characterization or countably/appropriately generated subalgebra.

**Prior-work check:** searched the source title/identifier/DOI, the predecessor reduced-power and countably complete filter formulations, and later literature; both WRS answer/paper indexes and publicly indexed Hexagon/aiXiv searches produced no exact matching proof. The unary characterization and predecessor examples are explicitly credited to Teh (Theorem 4.4) and Teoh (Theorem 2.10 and subsequent product results). Teoh's Theorem 4.3 already states failure of finite-product preservation; we use our separate two-projection proof solely as a self-contained step in the universal filter classification. The underlying filter-theoretic equivalence (2)–(3) is Bergman's earlier Lemma 4, independently reproved above. The present contribution is its connection to Teoh's Ramsey-algebra question, the universal countable unary-signature classification, and the universal filter classifications for cardinal-bounded and unrestricted finitary signatures using the ultraproduct argument, the two-projection product example and the finite unary necessity construction. No novelty is claimed for the basic filter equivalence itself. This note makes no claim of an exhaustive literature search, and the necessary filter conditions throughout are universal across the corresponding class of signatures, not a per-signature classification.
