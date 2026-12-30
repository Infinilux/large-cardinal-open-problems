# A counterexample to endograph sensitivity transfer

**Answer to Problem 6.1(b): negative** under the hypotheses stated. The metric space below is not claimed to be complete. It has sensitive compact-set hyperspace dynamics, but its Zadeh fuzzy extension is not sensitive in the endograph metric.

Source: Alvarez–López-Martínez, *Li-Yorke chaos on fuzzy dynamical systems*, [Problem 6.1(b), arXiv:2510.20240](https://arxiv.org/pdf/2510.20240#page=33).

## 1. The space and dynamics

Partition the nonnegative integers into infinite sets \(A_1,A_2,\ldots\), and write \(r(t)=i\) when \(t\in A_i\). For \(i\ge1\), \(b\in\{0,1\}\), and integer \(t\ge0\), the row
\[
R_{i,b,t}=\{(i,b,t,x):x\in\{0,1\}^{A_i}\}
\]
is a copy of a Cantor space. Let \(X\) be their disjoint union. On the Cantor space associated to \(A_i\), use a metric \(D_i\le1\) inducing the product topology, for example the weighted sum of coordinate differences with weights \(2^{-k-1}\) for the increasing enumeration of \(A_i\).

Define a symbol \(s(p)\in\mathbb N_0\) for \(p=(i,b,t,x)\) by
\[
s(p)=
\begin{cases}
0 & r(t)>i,\\
b\,r(t)& r(t)<i,\\
x(t)\,i & r(t)=i .
\end{cases}
\]
Let \(a_t=2^{-t-2}\). For two points in the same row put \(\rho(p,q)=a_tD_i(x,y)\). For points in distinct rows, with time coordinates \(t,u\), put \(\rho(p,q)=a_t+a_u\). These formulas give a metric: triangles all in one row reduce to the Cantor metric; if a triangle leaves a row, its within-row distance is at most \(a_t\), while leaving and returning costs at least \(2a_t\). For cross-row distances the formula is additive in row radii and yields the remaining triangle inequalities. Set
\[
d(p,q)=\mathbf 1_{s(p)\ne s(q)}+\rho(p,q).
\]
This is a metric. Each row is open, since leaving a row at time \(t\) costs at least \(a_t\). Its induced topology is the Cantor topology since the symbol is locally constant on each row.

The map is
\[
f(i,b,t,x)=(i,b,t+1,x).
\]
It is continuous on each open row (at both source and target the symbol is locally constant in the Cantor coordinates), hence continuous on \(X\).

## 2. Sensitivity of the compact-set system

Let \(K\subseteq X\) be nonempty compact and \(\delta>0\). Take a nonempty finite subset \(H\subseteq K\) with \(d_H(H,K)<\delta/3\). Let \(M\) be the largest type \(i\) of a point in \(H\), and pick one type-\(M\) point with time coordinate \(t_*\).

There are arbitrarily large times \(n\ge1\) such that \(n+t_*\in A_M\). For each point of type \(M\) in \(H\) with time coordinate \(t_j\) such that \(n+t_j\in A_M\), its bit at \(n+t_j\) can be changed to either value by an arbitrarily small perturbation as \(n\to\infty\). This follows from the product metric and since this coordinate is different from the initial symbol's coordinate \(t_j\). The other points need not change. There are only finitely many points, so choose one such \(n\) large enough for every required change to have distance \(<\delta/3\).

Construct \(H_0\) by setting all these active type-\(M\) bits to zero. Construct \(H_1\) in the same way except set the selected point's active bit to one. Both are nonempty finite sets within \(2\delta/3\) of \(K\) in Hausdorff metric. No point of \(f^n H_0\) has symbol \(M\): lower types cannot have this symbol, and type \(M\) can have it only on an active coordinate set to one. But \(f^n H_1\) contains a point of symbol \(M\). Consequently
\[
d_H(f^n H_0,f^n H_1)\ge1.
\]
At least one of these two sets has iterated distance at least \(1/2\) from \(f^nK\). In particular \(1/4\) is a sensitivity constant of \((\mathcal K(X),\bar f)\).

## 3. Lack of endograph sensitivity

Fix any proposed positive sensitivity constant \(\varepsilon\). We construct a fuzzy set \(u\) and an open \(d_E\)-ball around it whose points remain within \(\varepsilon\) of its orbit for all nonnegative times. Shrink \(\varepsilon\), if needed, so \(0<\varepsilon\le1\).

Take \(m\ge2\) with \(1/m<\varepsilon/4\). For each \(1\le i\le m\), use both rows \(R_{i,0,0}\) and \(R_{i,1,0}\), choosing one arbitrary point in each. Denote the \(2m\)-point set by \(H\), and assign both points of type \(i\) grade
\[
h_i=1-(i-1)/m.
\]
The fuzzy set \(u\) has these grades and is zero elsewhere. It is normal with finite support, hence belongs to the paper's fuzzy space.

Let \(v\) satisfy \(d_E(v,u)<\delta\), with \(0<\delta<\min(a_0,1/(2m),\varepsilon/8)\), to be decreased further below. The definition of endograph distance gives:

* Each positive-height point \((q,h)\) of \(E(v)\) with \(h>\delta\) has a point of \(H\) within \(\delta\) in the base metric, with grade at least \(h-\delta\). In particular \(q\) belongs to the same row and its height is no more than that row's grade plus \(\delta\).
* Each \(p\in H\), of grade \(h_i\), has a point \(q\) in its row within \(\delta\) of it with \(v(q)>h_i-\delta\).

These assertions use strict distance \(<\delta\): the matching point cannot have height zero. For the first, \(h>\delta\); for the second, \(h_i>\delta\). All high points of \(v\) are therefore in the chosen rows at time zero, and each row still has a representative of approximately its original grade.

Choose \(N\) with \(2a_n<\varepsilon/2\) for all \(n\ge N\). At time \(n\ge N\), every iterated chosen row has time coordinate \(n\). The distance of any two such points with equal symbols is at most \(2a_n\). Only the symbols \(0\) and \(r=r(n)\) occur at positive heights greater than \(\delta\) in either iterated endograph. Indeed the high part of \(v\) originates in the chosen rows, since the Zadeh iteration sends positive cuts to their images. All other heights of \(F^n v\), if present, are at most \(\delta\); this also follows from the compact-support condition giving attainment of positive suprema on fibers.

We show that for each high point of either endograph there is a point of the other of the same symbol with height within \(1/m+2\delta\), or the original height is itself at most \(1/m+2\delta\) and can be matched to the common zero plane.

* If \(r<m\), the two chosen rows of type \(r+1\) have deterministic symbols \(0,r\), respectively, at time \(n\). In both fuzzy sets they supply those symbols at grades at least \(h_{r+1}-\delta\). Any point of symbol \(r\) originates in a row of type at least \(r\) (and thus has grade at most \(h_r+\delta\)), so its grade can be matched with loss at most \(1/m+2\delta\). For symbol zero when \(r=1\), the same argument works because the maximum grade is \(1=h_1\). When \(r>1\), the two type-1 rows have deterministic symbol zero, at grades at least \(1-\delta\), giving an even smaller loss.
* If \(r=m\), only type-\(m\) rows may produce symbol \(m\), at grade at most \(h_m+\delta=1/m+\delta\). Their points can be matched to the zero plane. Symbol zero is supplied at grade at least \(1-\delta\) by type-1 rows.
* If \(r>m\), all chosen rows have symbol zero. Type-1 rows again supply it at grade at least \(1-\delta\).

In this matching, one can always choose the height of a point beneath its grade to minimize the vertical difference. Thus under the max-product metric,
\[
d_E(F^n u,F^n v)\le
\max(2a_n,1/m+2\delta)<\varepsilon
\qquad(n\ge N).
\]
Points at height at most \(\delta\) in either direction are matched directly onto the zero plane at the same coordinate.

Finally, choose \(\delta\) smaller so that for every \(p\in H\) and every integer \(0\le n<N\), \(d(q,p)<\delta\) implies \(d(f^n q,f^n p)<\varepsilon/2\). This uses only continuity at finitely many points and times. The initial two matching properties then give \(d_E(F^n u,F^n v)\le\max(\varepsilon/2,\delta)<\varepsilon\) for all these remaining times, matching low points directly to the zero plane and high points to their corresponding iterated source row. The same \(\delta\) works for every \(v\) in the ball about \(u\).

This disproves endograph sensitivity. In conjunction with the hyperspace sensitivity in Section 2 it answers 6.1(b) negatively. All fuzzy sets used as witnesses satisfy the original normality and compact-support hypotheses. We make no claim for a strengthened version in which the metric space must be complete.

Paper proof; independent mathematical derivation and review, external refereeing and Lean formalization pending.
