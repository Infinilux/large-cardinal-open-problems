# The +Ramsey ideal dichotomy implies the perfect set property

**Status:** candidate paper proof; exact consistency strength of the dichotomies under the paper's standing hypothesis ZF+DC. The question with DC removed is not asserted resolved.

**Source:** Guzmán González and Navarro-Castillo, *Ideals Dichotomies in the Solovay Model*, [arXiv:2612.16133v1](https://arxiv.org/pdf/2612.16133v1), Theorem 4(3), Theorem 19, and Question 33 (PDF p. 14). The question asks whether the dichotomies in §4 can consistently hold for every ideal on \(\omega\) without requiring a large cardinal. The paper states its default base theory ZF+DC in §1.

## Theorem

In ZF+DC, the following single ideal dichotomy implies the perfect set property for every set of reals:
\[
 \forall I\text{ a proper ideal on }\omega,\qquad
 I\text{ is }+\text{-Ramsey}\ \Longleftrightarrow\
 I\text{ is countably generated}. \tag{D}
\]
Consequently (D) implies that \(\omega_1\) is inaccessible in \(L\). Over ZF+DC, the simultaneous dichotomies of Question 33 therefore have exactly the consistency strength of an inaccessible cardinal, since the authors' Solovay-model construction supplies the converse relative consistency.

## Proof of the perfect set property

Let \(A\subseteq2^\omega\) be uncountable. We work on the countably infinite set \(2^{<\omega}\), identified with \(\omega\) by a fixed bijection. For \(r\in2^\omega\), write \(B_r=\{r\upharpoonright n:n\in\omega\}\). Let \(I_A\) consist of all subsets of the finite union of finitely many \(B_r\) with \(r\in A\) and a finite set of nodes. This is a proper ideal containing all finite subsets (a finite union of branches and finite set cannot cover all sufficiently wide levels).

For each \(c\in I_A\), there are only finitely many \(r\in A\) such that \(c\cap B_r\) is infinite. Indeed distinct branches have finite intersection, so such an \(r\) is one of the finitely many branches in any witness to membership \(c\in I_A\). Therefore \(I_A\) is not countably generated: if \(\langle c_n:n<\omega\rangle\) generated it, every \(r\in A\) would belong to one of the finite families \(\{r:|c_n\cap B_r|=\aleph_0\}\). Their union is countable (indeed use the usual lexicographic order on each finite set of reals), contradiction.

By (D), \(I_A\) is not \(+\)-Ramsey. In the terminology of Definition 2(7) of the source, there is an \(I_A^+\)-branching tree \(T\) of finite sequences of nodes of \(2^{<\omega}\) such that the range of every infinite branch of \(T\) lies in \(I_A\).

Restrict \(T\) to the subtree of sequences with distinct entries. This is still positively branching, because removal of finitely many entries preserves positivity. Thus all its infinite branches have infinite range. Define
\[
 P=\{r\in2^\omega:\ \exists b\in[T]\ 
          |\operatorname{ran}(b)\cap B_r|=\aleph_0\}.
\]
Here \(P\) is analytic: \(T\) is a tree on a countable set, its branch space is closed in the corresponding Baire space, and the relation asserting infinitely many entries on \(B_r\) is Borel (equivalently, a countable intersection of open conditions on \((b,r)\) for the distinct-entry tree). Importantly, this analytic definition uses only a real code for \(T\), not the possibly arbitrary set \(A\). Furthermore \(P\subseteq A\), by the finite-branch covering property and finite intersections of distinct binary branches.

We claim \(P\) is uncountable. Otherwise choose a countable enumeration of \(P\) (the empty and finite cases are handled by omitting or repeating entries). Recursively construct a branch \(b\in[T]\): at stage \(n\), choose an immediate successor value outside the union of the first \(n\) listed branches \(B_r\), and outside the previous entries. This is always possible since the forbidden set is in \(I_A\), whereas the successor set is positive. The choice of the next node can be made by its least fixed natural-number code. Then \(\operatorname{ran}(b)\) is infinite and in \(I_A\), so it has infinite intersection with at least one of the finitely many covering branches \(B_r\), \(r\in A\). By definition that \(r\) belongs to \(P\). But the recursion ensures intersection with each listed branch is finite, contradiction.

The analytic perfect set theorem now supplies a nonempty perfect subset of \(P\), hence of \(A\). Since \(A\) was arbitrary, the perfect set property holds for all sets of reals.

## Lower consistency bound

First observe that in a model of ZF+DC with the perfect set property for all sets of reals, \(\mathbb R\) is not well-orderable. If it were, the usual Bernstein-set recursion would be possible using that well-order (the codes for perfect trees are reals, and each perfect set has the cardinality of the reals). The resulting uncountable Bernstein set would violate the perfect set property. It is uncountable since a countable set cannot meet every perfect set. Any well-orderable set of reals is consequently countable: otherwise it would have a perfect subset, whose cardinality is that of all reals, making all reals well-orderable.

For each real \(x\), the set of reals of \(L[x]\) is well-orderable in the ambient universe, by the canonical well-order of that inner model, and hence is countable. The inner model \(L[x]\) has CH, so \(\omega_1^{L[x]}<\omega_1\). For every \(\beta<\omega_1\) choose a real \(x\) coding a well-order of type \(\beta\); then \(\beta<\omega_1^{L[x]}<\omega_1\). Each \(\omega_1^{L[x]}\) is a cardinal in \(L\) (a bijection from a smaller ordinal in \(L\) would belong to \(L[x]\)). Thus \(\omega_1\) is a limit cardinal in \(L\). DC makes \(\omega_1\) regular in the ambient universe, and therefore regular in \(L\); GCH in \(L\) makes it a strong limit there. It is uncountable inaccessible in \(L\).

The converse consistency implication for all the dichotomies is the authors' Theorem 4, using the Solovay model obtained from an inaccessible. Only their \(+\)-Ramsey dichotomy is needed for the lower bound. This is an answer to Question 33 at the standing ZF+DC base, not a claim that the same lower bound follows in bare ZF, where the regularity argument must be addressed separately.

Priority check: exact paper number and Question 33, author names and the branch-ideal perfect-set reduction were searched in the public scholarly and preprint indexes. No prior matching argument was located in that bounded check; exhaustive priority and external review are not claimed.
