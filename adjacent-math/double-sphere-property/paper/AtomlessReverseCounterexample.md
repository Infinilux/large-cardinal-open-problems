# An atomless Bochner L-infinity space with DSP whose range fails DSP (Problem 10.8)

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=62), Problem 10.8. The answer is **negative**, even for a separable real range \(X\) and completed Lebesgue measure on \([0,1]\).

For a Banach space \(E\), an extreme point \(e\in B_E\), and \(\eta>0\), put \(A_\eta(e)=\{v\in B_E:\|e-v\|>2-\eta\}\). Say \(e\) has the approximate separation property if for every \(a\in B_E\setminus\{e\}\) there are \(v_n\in B_E\) and \(\delta>0\) with \(\|e-v_n\|\to2\), \(\|a-v_n\|\le2-\delta\). Ordinary DSP tests exact antipodes instead.

## 1. Approximate separation implies DSP for atomless Bochner L-infinity

Suppose \(E\) is separable and every extreme point of \(B_E\) has approximate separation. We show \(L^\infty([0,1],E)\) has DSP. The standard pointwise characterization of extreme points of Bochner \(L^\infty\) with separable range (Johnson, cited in source Proposition 3.25 and Remark 3.27) says an extreme \(f\) takes extreme values a.e.

Let \(a\in B_{L^\infty}\), \(a\ne f\). Choose a point \((e,b)\) in the essential range of the pair \((f,a)\) with \(e\) extreme and \(b\ne e\). Here every neighborhood of such a pair has preimage of positive measure. Existence follows from separability: the complement of the essential range is a countable union of open sets with null preimage, hence the pair belongs to the essential range a.e.; choose a point of the positive-measure set where the functions differ and \(f\) is extreme. Using approximate separation take \(v_n\in B_E\), \(\|e-v_n\|\to2\), \(\|b-v_n\|\le2-\delta\).

We need disjoint positive-measure sets with \((f(t),a(t))\) approaching \((e,b)\) uniformly on the respective sets. If the fiber of this pair has positive measure, divide it into countably many positive-measure sets by atomlessness. Otherwise, the positive-measure preimages of nested balls with radii tending to zero have measures decreasing to zero. Pass to a strictly decreasing sequence of their measures, with radii tending to zero and all radii less than \(\delta/2\); take successive differences. In both cases obtain disjoint \(E_n\) of positive measure on which both distances to \(e,b\) have upper bound \(\varepsilon_n\to0\), \(\varepsilon_n<\delta/2\). Define \(g(t)=v_n\) on \(E_n\) and \(g(t)=a(t)\) elsewhere. It is strongly measurable (countably valued on the union and strongly measurable on its complement) and has essential norm at most 1. On \(E_n\), the norm \(\|f(t)-g(t)\|\ge\|e-v_n\|-\varepsilon_n\) tends uniformly to 2, so \(\|f-g\|_\infty=2\), forcing \(\|g\|_\infty=1\). But \(\|a-g\|_\infty\le2-\delta/2<2\). This proves DSP.

Conversely, an extreme \(e\) of \(B_E\) defines an extreme constant function (the pointwise direction of the same characterization needs no separability). If some \(a\ne e\) lacks approximate separation, then for every sequence \(v_n\in B_E\) with \(\|e-v_n\|\to2\), necessarily \(\|a-v_n\|\to2\); otherwise a subsequence would witness approximate separation. For any \(g\in B_{L^\infty}\) with distance 2 from the constant \(e\), choose actual values \(v_n=g(t_n)\in B_E\) approaching antipodal distance, outside the null set where either ball bound or the essential distance bound fails. The constant \(a\) has essential distance 2 from every such \(g\), contradicting DSP. Thus approximate separation is exactly the range condition for DSP of this atomless space when the range is separable.

## 2. A separable range with approximate separation but not DSP

Fix \(0<c<1\) and let \(Y=\mathbb R^2\) with
\[
 \|y\|_Y=\max\{|y|_2,|y_1|/c\}.
\]
Its ball is the Euclidean disk truncated by the vertical strip \(|y_1|\le c\). Every extreme point is on the unit circle: a point strictly inside the disk is either interior or on the relative interior of a vertical segment, hence not extreme. Every point of the circular arcs within the strip is extreme and Euclidean exposed. Write
\[
 e_0=(c,\sqrt{1-c^2}),\qquad b=(c,0).
\]
Then \(e_0\) is extreme, \(b\in S_Y\setminus\{e_0\}\); any \(v\in B_Y\) with \(\|e_0-v\|_Y=2\) either is \(-e_0\) (Euclidean equality) or has \(v_1=-c\) (strip equality), so \(\|b-v\|_Y=2\).

Let \(C>1\), \(0<\theta_n<1\) with \(\theta_n\to1\), and let the \(u_n\) be unit Euclidean vectors such that every tail of the sequence is dense in \(S^1\). On \(X=Y\oplus c_0\) define
\[
 \|(y,z)\|_X
 =\max\left\{\|y\|_Y+\|z\|_\infty,\
 \sup_n|\theta_n\langle u_n,y\rangle+Cz_n|\right\}.
 \tag{4}
\]
This is a norm equivalent to the usual sum norm (the first term is that norm, and the second is bounded by \(\|y\|_Y+C\|z\|_\infty\)). Thus \(X\) is a separable real Banach space.

The extreme points of \(B_X\) are exactly \((e,0)\) with \(e\) extreme in \(B_Y\). If \(\|y\|_Y<1\) and \((y,z)\in B_X\), sufficiently high \(n\) have strict slack in the \(n\)-th coordinate constraint: \(|\theta_n\langle u_n,y\rangle+Cz_n|\le\|y\|_Y+C|z_n|<1\). If \(z\ne0\), additionally \(|z_n|<\|z\|_\infty\), so a small two-sided perturbation of \(z_n\) keeps the first term unchanged; if \(z=0\) the first term already has slack. In either case not extreme. If \(\|y\|_Y=1\), then \(z=0\). The ball projection onto \(Y\) and the embedding \(y\mapsto(y,0)\) show exactly that the extremality of \((y,0)\) is that of \(y\). In the forward implication a decomposition of \(y\) in \(B_Y\) lifts to \(X\); in the reverse a lifted midpoint decomposition forces both \(Y\)-coordinates equal \(y\), and both tails zero.

**Failure of exact DSP.** Put \(E_0=(e_0,0)\), \(B=(b,0)\). Both are unit and different. Let \(v=(w,z)\in B_X\) satisfy \(\|E_0-v\|_X=2\). If the first term of (4) is 2, put \(s=\|w\|_Y\). Then \(s+\|z\|_\infty=1\) and \(\|e_0-w\|_Y=1+s\). If \(s>0\), convexity
\[
 \|e_0-w\|_Y\le1-s+s\|e_0-w/s\|_Y
\]
forces \(w/s\) to be an exact antipode in \(Y\), hence \(\|b-w/s\|_Y=2\). The triangle inequality gives \(\|b-w\|_Y\ge2-(1-s)=1+s\). If \(s=0\), the same lower bound holds directly. In either case \(\|B-v\|_X=2\).

If the coordinate supremum in (4) is 2, each individual coordinate has modulus strictly less than 2 by \(|\theta_n\langle u_n,e_0\rangle|\le\theta_n<1\) and the unit-ball bound for \(v\). Therefore the supremum is approached along indices tending to infinity. Since \(z_n\to0\), this implies \(|e_0-w|_2\ge2\), so \(w=-e_0\) by the Euclidean ball bound. Then \(z=0\) and \(\|B-v\|_X=2\) again. Thus \(B\) belongs to the exact double sphere of the distinct extreme point \(E_0\), proving failure of DSP.

**Approximate separation at every extreme point.** Let \(E=(e,0)\) be extreme in \(B_X\); then \(|e|_2=1\). For \(a=(a_y,a_z)\in B_X\setminus\{E\}\), necessarily \(a_y\ne e\) (otherwise the first norm term forces \(a_z=0\)). Thus \(\langle e,a_y\rangle<1\), by strict Euclidean exposure. Choose increasing indices \(n_j\) with \(u_{n_j}\to e\); let
\[
 v_j=(0,-\mathbf e_{n_j}/C),
\]
where \(\mathbf e_n\) is the \(n\)-th coordinate vector of \(c_0\). By (4) \(v_j\) is a unit vector and \(\|E-v_j\|_X\to2\) by its \(n_j\)-th coordinate. For \(a-v_j\), the coordinate constraints with \(m\ne n_j\) are unchanged and bounded by 1. The absolute value of the exceptional coordinate tends to
\[
 |1+\langle e,a_y\rangle|<2
\]
because \(a_{z,n_j}\to0\); the scalar product lies in \([-1,1)\). Its first norm term satisfies
\[
 \|a_y\|_Y+\|a_z+\mathbf e_{n_j}/C\|_\infty
 \le\max\{1,\|a_y\|_Y+1/C+|a_{z,n_j}|\}
 \le\max\{1,1+1/C+o(1)\}<2
\]
eventually with a uniform positive gap from 2. Hence \(\|a-v_j\|_X\le2-\delta\) eventually for some \(\delta>0\). Discard finitely many indices. This proves approximate separation at every extreme point.

For completeness the needed pointwise extreme characterization for this particular range can also be proved directly, without any measurable-selection theorem. If \(f=(y(\cdot),z(\cdot))\) is extreme in the \(L^\infty\) ball but \(\|y(t)\|_Y\le1-\varepsilon\) on a positive-measure set, choose one index \(n\) with \(|z_n(t)|\le\varepsilon/(4C)\) on a positive-measure subset; such sets for the countably many \(n\) cover the original set since each tail tends to zero. Adding or subtracting \(\varepsilon/(4C)\) to that coordinate on that subset yields two distinct strongly measurable ball functions with midpoint \(f\). The new coordinate modulus is at most \(\varepsilon/(2C)\le1-\|y(t)\|_Y\), and its constraint in (4) is at most \(1-\varepsilon+\varepsilon/2<1\); all other constraints hold. Thus \(\|y(t)\|_Y=1\) and \(z(t)=0\) a.e. If \(y(t)\) were not extreme on a positive-measure set, it would lie on one of the vertical faces, strictly between its endpoints. Restrict to a positive-measure subset with uniform positive vertical slack, and add and subtract a small vertical constant there. Both new values remain in \(B_Y\) and their zero-tail lifts remain in \(B_X\), again contradicting extremality. This proves the characterization directly in our application.

By Section 1, \(L^\infty([0,1],X)\) has DSP while \(X\) does not. All the hypotheses of Problem 10.8 hold. The I/O structure of the space is explicit; the distinction is precisely exact versus approximate antipodality. Independently checked mathematically; external review and formalization pending.
