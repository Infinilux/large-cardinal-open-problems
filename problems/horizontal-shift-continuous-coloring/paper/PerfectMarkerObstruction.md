# Perfectly regular markers are impossible in Bernoulli measure

## Source and statement

Scott Schneider, *Borel combinatorics of \(\mathbb N^\ell\)-shift actions and hypersmooth equivalence relations*, [arXiv:2611.20267v1](https://arxiv.org/pdf/2611.20267v1), p. 17 immediately after Definition 4.1, states an unnumbered expectation: for every dimension \(\ell\ge1\) and \(p\ge2\), no \((p,p)\)-regular Borel marker exists in an invariant Borel subset of the binary product space of positive Bernoulli measure. The author expressly leaves this expectation unproved. We establish it in the full stated range, with a strict measure upper bound for sparse markers.

Use the original paper's definitions. Let \(Z=2^{\mathbb N^\ell}\) with its fair independent product probability \(\mu_\ell\), and write
\[
T_{\mathbf a}(x)(\mathbf k)=x(\mathbf k+\mathbf a)
\quad(\mathbf a,\mathbf k\in\mathbb N^\ell).
\]
The free part consists of those \(x\) for which \(T_{\mathbf a}x\ne T_{\mathbf b}x\) for every pair of distinct \(\mathbf a,\mathbf b\in\mathbb N^\ell\). The shift-generated equivalence relation \(E_\ell^2\) identifies \(x,y\) when \(T_{\mathbf a}x=T_{\mathbf b}y\) for some nonnegative integer vectors.

On the free part, the source's Definition 2.4.2 uses the extended metric
\[
d_\ell(x,y)=\min\{\max(\|\mathbf a\|_\infty,\|\mathbf b\|_\infty):
             T_{\mathbf a}x=T_{\mathbf b}y\},
\]
with minimum \(+\infty\) for the empty set. In (2.9)–(2.10), \(y\,F^2_{\ell,\dot p}\,y'\) means \(T_{\dot p}y=T_{\dot p}y'\), where \(\dot p=(p,\ldots,p)\). A set \(Y\) in the free part is \(p\)-sparse if \(y,y'\in Y\) with \(d_\ell(y,y')<p\) must satisfy that equivalence. It is \(q\)-dense in \(X\) if for each \(x\in X\) there is \(\mathbf a\in\{0,\ldots,q-1\}^\ell\) with \(T_{\mathbf a}x\in Y\). Both conditions together are \((p,q)\)-regularity.

**Theorem.** For every integer \(\ell\ge1\) and \(p\ge2\):
1. Every measurable \(p\)-sparse set \(Y\) in the free part satisfies the strict bound \(\mu_\ell(Y)<p^{-\ell}\).
2. If \(X\) is an \(E_\ell^2\)-invariant Borel subset of the free part of positive measure, there is no measurable \((p,p)\)-regular marker \(Y\) in \(X\). In particular there is no Borel one.

The proof uses only the exact sparse/dense definitions and mixing of coordinate Bernoulli shifts. It does not require hypersmoothness, countable classes, or periodicity of multidimensional tilings.

## 1. The Bernoulli shift facts used

Write \(S_i=T_{\mathbf e_i}\), where \(\mathbf e_i\) is the \(i\)-th coordinate basis vector. Every \(S_i\) preserves \(\mu_\ell\) and is mixing, as are its positive powers. For finite-coordinate cylinder events, the coordinates supporting one event eventually become disjoint from those supporting the shifted other event along that coordinate direction. Independence gives exact factorization of their measures for sufficiently large shift. Approximating arbitrary measurable events by finite-coordinate events in measure, and using measure preservation, gives mixing for all measurable events. In particular each \(S_i^p\) is ergodic.

For clarity, the free part is conull, as stated in the source's Corollary 10.3 (following Lemma 10.2). This also follows directly: for fixed distinct \(\mathbf a,\mathbf b\), choose a sequence \((\mathbf k_n)\) of nonnegative integer vectors so far apart in the first coordinate that all pairs of coordinates \(\mathbf a+\mathbf k_n,\mathbf b+\mathbf k_n\) are disjoint from one another. Each pair of binary coordinates is independent and agrees with probability \(1/2\), so agreement of all pairs has probability zero. The event \(T_{\mathbf a}x=T_{\mathbf b}x\) is included in that null event. The countable union over such pairs is null.

An \(E_\ell^2\)-invariant subset \(X\) of the free part satisfies \(S_i^{-1}[X]=X\) since every point is equivalent to its shift and the free part itself is invariant. By ergodicity of \(S_i\), if \(X\) is measurable and has positive measure, it is conull.

## 2. Sparse markers pack the forward cube

For any free \(x\in Z\), at most one of the \(p^\ell\) points
\[
\{T_{\mathbf a}x:\mathbf a\in Q\},
\qquad Q=\{0,\ldots,p-1\}^\ell,
\]
can lie in a \(p\)-sparse set \(Y\).

Indeed, suppose \(\mathbf a\ne\mathbf b\) in \(Q\), and let \(\mathbf c\) be their coordinatewise maximum. Both vectors \(\mathbf c-\mathbf a\), \(\mathbf c-\mathbf b\) are nonnegative and of maximum norm at most \(p-1\), and
\[
T_{\mathbf c-\mathbf a}(T_{\mathbf a}x)
 =T_{\mathbf c}x
 =T_{\mathbf c-\mathbf b}(T_{\mathbf b}x).
\]
Thus \(d_\ell(T_{\mathbf a}x,T_{\mathbf b}x)<p\). On the other hand these shifted points are not \(F^2_{\ell,\dot p}\)-equivalent, because their further \(\dot p\)-shifts have distinct shift vectors \(\mathbf a+\dot p\ne\mathbf b+\dot p\) and \(x\) is free. They cannot both belong to \(Y\).

Consequently, for \(h=\mathbf 1_Y\) we have
\[
\sum_{\mathbf a\in Q}h(T_{\mathbf a}x)\le1
\quad\text{for almost every }x.
\]
Integration and measure preservation imply \(p^\ell\mu_\ell(Y)\le1\). If \(\mu_\ell(Y)=p^{-\ell}\), then the bounded nonnegative deficit from 1 has integral zero, so equality holds almost everywhere.

Also, if \(Y\) is \(p\)-dense in a positive-measure invariant \(X\), it is \(p\)-dense on a conull set by Section 1. The defining shifts in \(Q\) therefore give at least one point in \(Y\) almost everywhere. Combined with sparseness this directly gives the same equality
\[
\sum_{\mathbf a\in Q}h(T_{\mathbf a}x)=1
\quad\text{almost everywhere}. \tag{1}
\]

## 3. The equality case is impossible in every dimension

On bounded measurable functions modulo equality almost everywhere, define the commuting operators
\[
U_i g=g\circ S_i,\qquad P_i=I+U_i+\cdots+U_i^{p-1}.
\]
They are well-defined because the shifts preserve measure. Equation (1) is exactly
\[
P_1P_2\cdots P_\ell h=\mathbf 1.
\]

We use the elementary cancellation fact that if \(P_i g=c\) almost everywhere, where \(c\) is a real constant, then \(g=c/p\) almost everywhere. To prove this, apply \(U_i-I\) to the equality. The right-hand side vanishes and
\[
(U_i-I)P_i g=(U_i^p-I)g=0.
\]
Thus \(g\circ S_i^p=g\) almost everywhere. Ergodicity of \(S_i^p\) forces \(g\) to be constant almost everywhere, and substitution gives its value \(c/p\). (Equivalently, each measurable level set \(\{g<t\}\) is invariant modulo null sets and has measure zero or one.)

Apply this cancellation first to \(g=P_2\cdots P_\ell h\) and \(c=1\), obtaining \(P_2\cdots P_\ell h=1/p\) almost everywhere. Repeat for the other coordinates in order. The conclusion is
\[
h=p^{-\ell}\quad\text{almost everywhere}.
\]
But \(h\) is a characteristic function and \(0<p^{-\ell}<1\). This is impossible.

The equality case of the sparse density bound is ruled out, proving Part 1; regularity on a positive-measure invariant domain forced exactly that impossible equality, proving Part 2. \(\square\)

## Scope and source checking

The precise formulation, shift metric, diagonal equivalence, and probability measure are as in arXiv:2611.20267v1 (equations (2.4)–(2.10), Definition 2.4.2, Definition 4.1, and the expectation after it at p. 17). The author's current PDF at [University of Michigan](https://websites.umich.edu/~sschnei/N2hypersmooth.pdf) was also checked when studying this source. The result is a proof of that distinct, explicitly unproved expectation, not a further answer to Q7.4 or Q8.27 nor a resolution of the paper's main hypersmoothness conjectures.

Targeted searches combining the exact source identifier, author's name, regular Borel markers, the Bernoulli measure and the \((p,p)\) formulation, including public Hexagon and aiXiv searches, did not identify an existing proof of this marker obstruction. The latest visible arXiv version was v1. A fresh repository lookup found no prior project solution to this particular expectation. These are limited negative checks. Standard Bernoulli mixing is not claimed as new; the contribution is its application by cancellation of the coordinate finite-sum operators to this precise marker condition.

Direct Hexagon catalog checks on 2026-12-27 for `regular Borel marker`, `Schneider marker`, and `2611.20267` returned zero works. This is an AI-assisted candidate proof awaiting independent human review.
