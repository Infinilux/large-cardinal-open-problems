# Dense proximal relations for the endograph metric: a Baire-space reduction

Partial answer to Alvarez–López-Martínez, [Problem 6.1(c)](https://arxiv.org/pdf/2510.20240#page=33). The original question allows every metric space; the theorem below settles complete metric spaces and more generally the stated Baire hypothesis. It is not a solution of the unrestricted question.

**Proposition.** Let \(f:X\to X\) be continuous on a metric space. If its Zadeh fuzzy extension has a dense proximal relation for \(d_E\), then for every \(\epsilon>0\) and \(N\in\mathbb N\) the following subset is open and dense in \(\mathcal K(X)^2\):
\[
U_{\epsilon,N}=\bigcup_{n\ge N}
\{(A,B):d_H(f^n A,f^n B)<\epsilon\}.
\]
Consequently \((\mathcal K(X),\bar f)\) has dense proximal relation whenever \(\mathcal K(X)^2\) is Baire, in particular whenever \(X\) is complete.

**Proof.** Openness follows from continuity of the induced map on compact subsets for the Hausdorff metric. To see that continuity, given a compact \(A\) and tolerance, continuity on its points gives a finite open cover of \(A\) and hence a uniform neighborhood scale for matching every point of \(A\) to nearby points of another compact set, and conversely, with images within that tolerance. Apply this to \(f^n\).

For density, take nonempty compact sets \(K,L\) and arbitrary radius \(r>0\), and choose \(0<\delta<\min(r/4,1/8)\). From the dense proximal relation in the fuzzy system, there are normal fuzzy sets \(u,v\), with respectively
\[
d_E(u,\chi_K)<\delta,\quad d_E(v,\chi_L)<\delta,
\quad \liminf_n d_E(\widehat f^n u,\widehat f^n v)=0.
\]
Because the point \((k,1)\) of the crisp endograph for \(K\) must have a matching point in \(E(u)\), each \(k\in K\) is within \(\delta\) of a point of \(u_{1-\delta}\). Conversely every point of \(u\) whose grade exceeds \(\delta\) is within \(\delta\) of \(K\), since its matching point of \(E(\chi_K)\) cannot lie at height zero. The two analogous facts hold for \(v,L\).

Take finite \(\delta\)-nets of \(K,L\), and for each of their points choose one such matching point in \(u_{1-\delta},v_{1-\delta}\), respectively. Call the resulting finite subsets \(P,Q\). In particular each point of \(K\) is within \(2\delta\) of \(P\) and each point of \(L\) within \(2\delta\) of \(Q\).

Choose \(0<\gamma<\min(\epsilon,\delta)\) and \(n\ge N\) such that \(d_E(\widehat f^n u,\widehat f^n v)<\gamma\). For every \(p\in P\), the point \((f^n p,1-\delta)\) belongs to \(E(\widehat f^n u)\). Its match in \(E(\widehat f^n v)\) has positive height greater than \(1-\delta-\gamma\) and base within \(\gamma\). By the positive-cut identity for the Zadeh extension, this base equals \(f^n q_p\) for some \(q_p\in v_{1-\delta-\gamma}\). Similarly choose \(p_q\in u_{1-\delta-\gamma}\) for each \(q\in Q\) with \(d(f^n p_q,f^n q)<\gamma\).

Put
\[
K'=P\cup\{p_q:q\in Q\},\qquad L'=Q\cup\{q_p:p\in P\}.
\]
They are nonempty finite compact subsets. All of their points have initial membership grade at least \(1-\delta-\gamma>\delta\), so all their points lie within \(\delta\) of the corresponding original compact set. Their subsets \(P,Q\) already form \(2\delta\)-approximations of \(K,L\). Hence \(d_H(K',K)<r\), \(d_H(L',L)<r\). Every member of \(f^n K'\) has a specified partner in \(f^n L'\) at distance \(<\gamma\) and vice versa. Thus \(d_H(f^n K',f^n L')<\epsilon\), proving density of \(U_{\epsilon,N}\).

The proximal relation is exactly
\[
\bigcap_{k=1}^{\infty}\bigcap_{N=1}^{\infty} U_{1/k,N}.
\]
If the product hyperspace is Baire, this countable intersection of open dense sets is dense. When \(X\) is complete, \(\mathcal K(X)\) is complete for the Hausdorff metric, and so is its finite product. Therefore the proposition applies.

This approach does not prove that the displayed intersection is dense in an arbitrary non-Baire metric space. In particular the finite matching constructions at different times need not produce the same pair of compact sets; the Baire step (or an alternative simultaneous construction) is substantive. Paper proof; general Problem 6.1(c) remains open here.
