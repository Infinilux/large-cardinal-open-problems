# Computably bounded iterated-jump inversion inside positive trees

**Status:** Complete paper proof, pending independent review.
**Source.** Wei Wang, [*Jumps and Iterated Jumps of Perfect Subtrees of Positive Trees*, arXiv:2610.25769v1](https://arxiv.org/abs/2610.25769), [Question 4.1(3)](https://arxiv.org/html/2610.25769v1#S4). Given \(n>0\), a positive \(\Delta^0_{n+1}\) binary tree \(T\), and a \(\Sigma^0_{n+2}\) set \(X\) computing \(\varnothing^{(n+1)}\), the question is whether there is a perfect \(G\subseteq T\) with
\[
 G\leq_T\varnothing^{(n+1)}
 \quad\text{and}\quad G^{(n+1)}\equiv_T X .
\]
Yes; \(G\) can always be chosen null. We also prove that the two positive-measure Questions 4.1(1) and 4.1(2) are equivalent, not that either is true. The unrestricted (possibly null) full jump spectrum without the bound on \(G\) is already part of Wang’s Theorem 3.1 and is not claimed as new.

## 1. Coding a degree into a perfect subtree

**Lemma.** If \(P\subseteq 2^{<\omega}\) is a pruned perfect tree and \(P\leq_T Z\), it has a pruned perfect subtree \(Q\) of measure zero with \(Q\equiv_T Z\).

We build finite initial trees by end-extension. Maintain a finite front whose nodes have some common length \(h\), comprising all leaves of the current finite tree. A **single splitting operation** targets one leaf \(s\). Find in \(P\) a splitting node \(t\supseteq s\) of length at least \(h\) with \(t^\frown 0,t^\frown 1\in P\). Such nodes exist at arbitrarily large lengths since \(P\) is pruned and perfect. Continue the selected leaf along the path from \(s\) to \(t\) and retain both children of \(t\). Continue each other leaf by a single path to length \(|t|+1\), keeping exactly one node at that length above it. Take the downward closure of the resulting front. The new tree agrees with the old tree on levels at most \(h\) and has exactly one new branching node, namely \(t\); every former leaf has a continuation. The search for \(t\) and the other paths is effective in \(P\), for example by length and then lexicographic order. Because the new height is \(|t|+1\), all splitting heights increase strictly.

Start with the root and perform one splitting operation to obtain two leaves. In round \(m\), target the first leaf of the current front in lexicographic order if \(Z(m)=0\), and the last if \(Z(m)=1\). Immediately after this coding operation, take a snapshot of the front. Visit its leaves in lexicographic order and apply one splitting operation in each of these snapshot cones. For a snapshot leaf not yet visited there is a unique current leaf extending it, since earlier operations in this round split only in different cones, so the designated target is well defined. This completes the round.

Let \(Q\) be the union of the finite trees. Each operation strictly increases the height and fixes every preceding level. Thus to decide membership for a string \(\sigma\) it suffices to simulate using \(P\oplus Z\) until the constructed height is at least \(|\sigma|\), and read the decision at that level. In particular \(Q\leq_T Z\). Every node of \(Q\) has a descendant in a snapshot front and that descendant's cone is split during the corresponding round; this proves perfectness, and the construction also proves pruning. There is at most one branching node at each depth, so \(|Q\cap 2^\ell|\leq\ell+1\) by induction and \(\mu([Q])=0\).

For decoding, \(Q\) decides whether a node splits by checking its two children, and can enumerate the splitting nodes in increasing length (breaking ties lexicographically, though there are none). Given any finite initial segment of that enumeration, a front of cone markers is recovered by starting with the root marker and, for each enumerated splitter \(t\), replacing its unique current marker which is a prefix of \(t\) by \(t^\frown 0,t^\frown 1\). At the moment of the next splitter, these cone markers describe the same ordered surviving branches as the actual uniform front, even though their lengths need not agree. The first enumerated split is the initialization. At each new coding round, the next split is in the leftmost or rightmost marker, and there are at least two, so it reads one unambiguous bit. After updating for this split, if the marker count is \(b\), the next \(b\) splitting nodes give precisely the fairness operations on the snapshot front. Process them to update the markers and start the next coding round. This recovers every bit of \(Z\) from \(Q\), proving \(Z\leq_T Q\).

## 2. Bounded jump inversion: Question 4.1(3)

Write \(k=n+1\). Apply [Wang’s Theorem 3.1](https://arxiv.org/html/2610.25769v1#S3) with target \(\varnothing^{(k)}\). It provides a perfect subtree \(P\subseteq T\) such that \(P^{(k)}\equiv_T\varnothing^{(k)}\). Thus the specified \(X\) is c.e. in \(P^{(k)}\) and computes \(P^{(k)}\).

We use [Sacks, *Recursive enumerability and the jump operator*, Trans. Amer. Math. Soc. 108 (1963), Theorem 1](https://doi.org/10.1090/S0002-9947-1963-0155747-3), in its relativized jump-inversion form: if \(D\) is c.e. in \(B'\) and \(B'\leq_T D\), there exists a set \(C\) c.e. in \(B\), with \(B\leq_T C\) and \(C'\equiv_T D\). One can join a c.e.-in-\(B\) representative of the resulting degree with \(B\) without changing its degree or relative enumerability.

Put \(Z_k=X\). For \(j=k-1,\ldots,0\), use Sacks with \(B=P^{(j)}\) and \(D=Z_{j+1}\). Inductively \(Z_{j+1}\) is c.e. in \(P^{(j+1)}=B'\) and computes \(B'\); thus the theorem yields
\[
 Z_j \text{ c.e. in }P^{(j)},\qquad
 P^{(j)}\leq_T Z_j,\qquad
 Z_j'\equiv_T Z_{j+1}.
\]
In particular \(P\leq_T Z_0\leq_T P'\), and \(Z_0^{(k)}\equiv_T X\). Apply the coding lemma to \(P,Z_0\), giving \(G\subseteq P\) null perfect and of degree \(Z_0\). Then
\[
 G^{(k)}\equiv_T X,\qquad
 G\leq_T P'\leq_T P^{(k)}\equiv_T\varnothing^{(k)} .
\]
This is exactly the bound and spectrum requested in Question 4.1(3). The proof also gives a bound by the *first jump of one fixed low\(_k\) perfect base tree*, which depends on \(T\) but not on \(X\). It only uses the low instance of Wang’s theorem and does not presume the bounded conclusion of Question 4.1(3) in advance.

## 3. The two positive-measure questions are equivalent

Fix a tree \(T\) as in the question and suppose it has a positive low\(_k\) perfect subtree \(P\). For any degree \(Z\geq_T P\), we can code into \(P\) while retaining positive measure. Choose a level of \(P\) with at least two nodes, a node at that level with a positive-measure cone, and another node \(s\) at the same level. All cones above nodes of the perfect tree are themselves perfect. Apply the coding lemma to the cone over \(s\), including its predecessors, with target \(Z\); the cone is computable in \(P\) with the finite parameter \(s\). Keep every branch of \(P\) outside \([s]\) and replace its branches inside \([s]\) by this null perfect coding tree. Equivalently take the union of the two prefix-closed component trees. The result is positive and perfect, and its degree is exactly \(Z\): the entire union is computable from \(Z\), since the unchanged part is the finite union of the other \(P\)-cones at the fixed level \(|s|\); restriction to the cone over the fixed finite string \(s\) recovers the coding tree. In fact, \(s\) can be chosen at an arbitrarily deep level with the same conditions, so the measure loss can be made arbitrarily small.

Given arbitrary \(X\geq_T\varnothing^{(k)}\), use the [Friedberg jump inversion theorem](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/criterion-for-completeness-of-degrees-of-unsolvability/BFECDB6FB6FB2AAA39F125E4F5251413) relativized successively to \(P^{(k-1)},\ldots,P\). As above this gives a degree \(Z\geq_T P\) with \(Z^{(k)}\equiv_T X\), this time without any c.e. assumption or claim that \(Z\leq_T P'\). The positive splicing construction then realizes \(X\) as the \(k\)-th jump of a positive perfect subtree of \(T\). This proves the implication from 4.1(1) to 4.1(2), pointwise in \(T\) and \(n\). The reverse implication is the instance \(X=\varnothing^{(k)}\). If \(X\) additionally has the arithmetical complexity in 4.1(3), the Sacks argument supplies \(\varnothing^{(k)}\)-computable positive witnesses **conditional on** the existence of the positive low\(_k\) base \(P\). The existence of that base is not established here.
