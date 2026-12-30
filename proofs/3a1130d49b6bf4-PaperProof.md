# The van der Waerden ideal is not Katětov below the Ramsey ideal

**Sources.** R. Filipów, K. Kowitz and A. Kwela, *Katětov order between Hindman, Ramsey and summable ideals*, Archive for Mathematical Logic **63** (2024), 859–876, DOI [10.1007/s00153-024-00924-7](https://doi.org/10.1007/s00153-024-00924-7), [arXiv:2307.06881](https://arxiv.org/abs/2307.06881). Question 1.2 asks whether the van der Waerden ideal is Katětov below any of the Ramsey, Hindman and harmonic summable ideals. This note answers the **Ramsey** question negatively in ZFC.

The same three questions, and a fourth about the differential ideal, occur in the authors' *A unified approach to Hindman, Ramsey, and van der Waerden spaces*, Journal of Symbolic Logic **91** (2026), 420–472, [author manuscript, Question 7.8, p. 18](https://mat.ug.edu.pl/~akwela/papers/A_unified_approach_to_Hindman_Ramsey_and_van_der_Waerden_spaces.pdf#page=18). The differential case also has a negative answer by a short composition with the already-known difference map. Under CH the result additionally gives a negative answer to the Ramsey-space part of their Question 16.6.

## 1. Statement and definitions

Write
\[
\mathcal W=\{A\subseteq\omega:A\text{ contains no arithmetic progressions of arbitrarily large finite length}\}
\]
for the van der Waerden ideal, and
\[
\mathcal R=\{A\subseteq[\omega]^2:\text{there is no infinite }B\subseteq\omega\text{ with }[B]^2\subseteq A\}
\]
for the Ramsey ideal. A progression of length three here means three distinct integers of the form \(a,a+d,a+2d\) with \(d>0\).

Recall that \(\mathcal I\le_K\mathcal J\), for ideals on \(X\) and \(Y\) respectively, means there is \(f:Y\to X\) with \(f^{-1}[A]\in\mathcal J\) whenever \(A\in\mathcal I\).

**Theorem.** For every \(f:[\omega]^2\to\omega\), some infinite \(B\subseteq\omega\) has \(f[[B]^2]\) containing no nontrivial three-term arithmetic progression. Consequently \(\mathcal W\not\le_K\mathcal R\).

## 2. The canonical equality cases

Apply the classical canonical Ramsey theorem of Erdős and Rado for pairs, as recalled in source Theorem 2.4. It gives an infinite \(S\subseteq\omega\) on which the equivalence relation induced by the values of \(f\) takes one of four forms:

1. \(f\) is constant on \([S]^2\);
2. \(f(\{i,j\})=f(\{k,\ell\})\) exactly when \(i=k\), for \(i<j\) and \(k<\ell\) in \(S\);
3. the equality holds exactly when \(j=\ell\);
4. \(f\) is injective on \([S]^2\).

In the first case the assertion is immediate. In the second case define \(g(i)=f(\{i,j\})\) for any \(j\in S\) above \(i\). This is a well-defined injection on \(S\). In the third case similarly obtain an injection \(g\) on \(S\setminus\{\min S\}\) by evaluating any pair with prescribed larger member. Every infinite set of integers contains an infinite three-term-progression-free subset: recursively choose the next value greater than twice all previous values, which is possible for an infinite set of natural numbers. Pull such a subset of the range of \(g\) back along \(g\), obtaining an infinite \(B\subseteq S\). Its pair-image is contained in the chosen progression-free set. This settles the first three cases.

It remains to treat the case of an injection on \([S]^2\).

## 3. Homogenizing all three-edge patterns

Suppose \(f\restriction[S]^2\) is injective. For each \(k\in\{3,4,5,6\}\), consider all ordered patterns of three distinct edges \(e_1,e_2,e_3\in[k]^2\) whose union of vertices is the full \(k\)-element set (here \([k]\) denotes \(\{0,\ldots,k-1\}\)). This is a finite list.

For any increasing tuple \(b_0<\cdots<b_{k-1}\) from \(S\), replace each edge \(e_i\) by its corresponding pair of entries of the tuple and write \(v_i\) for the value of \(f\) on that pair. Color the tuple by the vector of the following marks, one for each pattern: either no three-term progression occurs among \(v_1,v_2,v_3\), or the mark records which \(v_i\) is the middle value. The marks are unambiguous because \(f\) is injective.

Apply the ordinary infinite Ramsey theorem successively for \(k=3,4,5,6\) to these finite colorings, refining to an infinite \(B\subseteq S\) on which every one of the marks is constant on \(k\)-tuples of its corresponding arity.

We claim that none of the patterns can have a constant mark indicating a progression. If one did, then there would be fixed coefficients \(\alpha_1,\alpha_2,\alpha_3\) forming a permutation of \((1,1,-2)\) such that, for every increasing \(k\)-tuple in \(B\),
\[
\alpha_1v_1+\alpha_2v_2+\alpha_3v_3=0. \tag{1}
\]
We exclude every possible graph pattern below.

## 4. Nontriangle patterns

A simple graph with three distinct edges and no unused vertices is either a triangle or has a vertex of degree one. Indeed if all its vertices had degree at least two, the sum of degrees \(6\) would force at most three vertices; three distinct edges then force exactly a triangle.

Consider a nontriangle pattern and fix all tuple entries except a vertex of degree one. Since \(B\) is infinite, the fixed entries can be chosen with gaps so that this one entry has at least two different possible values in \(B\) at the required position in the increasing tuple. Explicitly, choose \(k+1\) increasing elements of \(B\), reserve two consecutive elements for that position, and use one element for each other position. Both insertions give increasing \(k\)-tuples with the same fixed entries.

In the two instances of (1), the values on the two edges not incident with the varying vertex remain identical. Subtract the equations. The coefficient on the edge incident with the varying vertex is nonzero, so its two \(f\)-values must be identical. But these are distinct edges of \([B]^2\), contradicting injectivity.

## 5. The triangle pattern

Write \(f_{ab}=f(\{a,b\})\) for \(a<b\) in \(B\). If the triangle pattern were a progression for every increasing triple, there would be a fixed permutation \((\alpha,\beta,\gamma)\) of \((1,1,-2)\) with
\[
\alpha f_{ab}+\beta f_{ac}+\gamma f_{bc}=0
       \qquad (a<b<c,\ a,b,c\in B).
\tag{2}
\]

Take \(a<b<c<d\) in \(B\) and put \(x=f_{ab}\), \(y=f_{ac}\), and \(z=f_{ad}\). The equations on \((a,b,c),(a,b,d),(a,c,d)\) give
\[
f_{bc}=-\frac{\alpha x+\beta y}{\gamma},\qquad
f_{bd}=-\frac{\alpha x+\beta z}{\gamma},\qquad
f_{cd}=-\frac{\alpha y+\beta z}{\gamma}.
\]
Substitute these into (2) for the triple \((b,c,d)\). This yields
\[
-\frac{\alpha(\alpha+\beta)}{\gamma}x
-\alpha\left(\frac{\beta}{\gamma}+1\right)y
-\beta\left(\frac{\beta}{\gamma}+1\right)z=0.
\]
Since \(\alpha+\beta+\gamma=0\), this simplifies to
\[
\alpha x+\frac{\alpha^2}{\gamma}y
        +\frac{\alpha\beta}{\gamma}z=0.
\]
In particular the coefficient of \(z\) is nonzero. Keeping \(a<b<c\) fixed, every \(d\in B\) above \(c\) therefore gives the same value
\[
f_{ad}=z=-\frac{\gamma x+\alpha y}{\beta}.
\]
Taking two distinct choices of \(d\) contradicts injectivity. Thus the triangle pattern cannot have a constant progression mark either.

## 6. Conclusion

Any three distinct values of \(f[[B]^2]\) come from three different edges. Their union has between three and six vertices, and hence corresponds to one of the patterns homogenized in Section 3. Sections 4 and 5 excluded every progression mark. It follows that the image \(A=f[[B]^2]\) is three-term-progression-free.

In particular \(A\in\mathcal W\), whereas \(f^{-1}[A]\) contains \([B]^2\) and so does not belong to \(\mathcal R\). Thus the arbitrary function \(f\) cannot witness \(\mathcal W\le_K\mathcal R\). This proves
\[
\boxed{\mathcal W\not\le_K\mathcal R}
\]
in ZFC. \(\square\)

## 7. Two consequences of existing theorems

First define the differential ideal \(\mathcal D\) on \(\omega\) to consist of sets containing no set \(\{b-a:a,b\in B,\ a<b\}\) for infinite \(B\subseteq\omega\). The difference map \(\{a,b\}\mapsto b-a\) for \(a<b\) witnesses \(\mathcal D\le_K\mathcal R\), as already observed in *A unified approach*, Theorem 7.7(4). Indeed, if the preimage of \(A\subseteq\omega\) contains all pairs from infinite \(B\), then \(A\) contains all positive differences from \(B\).

By transitivity, \(\mathcal W\le_K\mathcal D\) would imply \(\mathcal W\le_K\mathcal R\). Hence the new theorem also settles another branch of that paper's Question 7.8:
\[
\boxed{\mathcal W\not\le_K\mathcal D}.
\]

Second, Corollary 14.10(1) of *A unified approach* proves under CH that if an ideal \(\mathcal I\) is not Katětov below \(\mathcal R\) (respectively \(\mathcal D\)), there exists a Hausdorff compact separable Ramsey space (respectively differentially compact space) outside the class \(\operatorname{FinBW}(\mathcal I)\). A space in \(\operatorname{FinBW}(\mathcal W)\) is exactly a van der Waerden space, by that paper's Proposition 10.2(4) and the following remark on the terminology. Taking \(\mathcal I=\mathcal W\) therefore gives, under CH, a Hausdorff compact separable Ramsey space which is not van der Waerden, and likewise a differentially compact space which is not van der Waerden. The first answers negatively the Ramsey-space subquestion of their Question 16.6. The topological construction itself is credited to that corollary; the new input is the ZFC Katětov nonreducibility proved above.

## Scope and priority

The original 2024 Question 1.2 and the re-stated Question 7.8 were checked against the published/author versions. The authors' *A unified approach* still explicitly asks the same Katětov comparison, and the May 2026 *The Gamified Katětov order is not linear (in fact, very much not so)*, [arXiv:2605.21473](https://arxiv.org/abs/2605.21473), studies other comparisons and does not give this van der Waerden result. Public indexed searches of author/title/problem number and the comparison (including Hexagon, aiXiv and Transoperability site queries), WRS indexes and repository backlog found no exact prior resolution. This remains a provisional novelty check.

This note solves the Ramsey-ideal branch and, by the stated known reduction, the differential-ideal branch. It does not claim an answer to the Hindman or summable branches. The topological consequence is explicitly conditional on CH, whereas the main ideal theorem is unconditional. The classical canonical and ordinary Ramsey theorems and the quoted source topological theorem are established dependencies. Paper proof only; not a formalization or a refereed result.
