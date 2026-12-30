# A universal linear bound for alternating Tverberg partitions

Source: Edgardo Roldán-Pensado, [Alternating Tverberg partitions with tolerance](https://arxiv.org/abs/2612.40327), Question 3 (December 2026): is there a universal constant $C$ such that $c_0(d,r)\le Cdr$? We prove **yes**, with $C=128$. This also gives $c_t(d,r)\le rt+128dr$ by the paper's inequality (1). The proof is for arbitrary order-type homogeneous sets, not just the moment curve.

Let $d\ge1,r\ge2$, and suppose that $N$ order-type homogeneous points $x_1,\ldots,x_N$ cyclically colored $1,\ldots,r$ have no common point of the convex hulls of the color classes. We will show $N<128dr$. As in Section 2 of the source, separation gives affine functions $f_1,\ldots,f_r$ with $\sum_j f_j=0$ and $f_j(x_i)>0$ at each point of color $j$. For completeness, separate the product of the compact convex hulls from the diagonal in $(\mathbb R^d)^r$; the separating normal has component sum zero, and by strict separation one can choose the affine constants summing to zero so every component function is strictly positive on its corresponding hull.

Normalize each vector of evaluations $u^{(i)}=(f_1(x_i),\ldots,f_r(x_i))$ to have $\ell_1$ norm 1 by a positive pointwise scaling; this does not change any signs of linear combinations. Each vector is nonzero, sums to zero, has its own color coordinate positive, and has total absolute mass $1/2$ on its negative coordinates.

Choose independent standard Cauchy random variables $X_1,\ldots,X_r$ and form the random affine function $H(x)=\sum_j X_jf_j(x)$. At every specified point its value is nonzero almost surely: the Cauchy scale of its unnormalized evaluation is positive. The zero hyperplane of any such nonzero affine function crosses the polygonal path through an order-type homogeneous set in at most $d$ sign changes (source §2; constant functions also satisfy the bound). Here is a direct proof: if there were at least $d+1$ sign changes, choose $d+2$ points in their original order with alternating signs. The $(d+1)\times(d+2)$ matrix of their homogenized columns $(1,x_i)$ has all maximal minors of the same nonzero sign by order-type homogeneity. Its alternating cofactor vector is a nonzero kernel vector with alternating nonzero signs. Applying the affine functional to this relation gives a sum of nonzero terms all of the same sign, a contradiction. Thus almost surely the total number of sign changes of $H$ along the entire path is at most $d$.

We show that each disjoint complete block of $r$ consecutive points has probability strictly greater than $1/128$ of containing a sign change **within the block**, independently of its geometry. (Probabilities need not be independent.)

Let $u$ be the normalized vector of its first point. For each negative coordinate $u_j<0$ select the point of color $j$ in the same block, whose normalized vector $v$ satisfies $v_j>0$. This point is not the first. Set $L=16/\pi$. Consider the event
$$
|u_jX_j|>L,\quad |u_kX_k|\le L\ (k\ne j),\quad
\left|\sum_{k\ne j}u_kX_k\right|<L,\quad
\operatorname{sign}(v\cdot X)=\operatorname{sign}X_j.
$$
Condition on $X_j=t$ with $|u_jt|>L$. The remaining variables are independent standard Cauchy. Since $v_j>0$ and the remaining sum with coefficients $v_k$ is symmetric, the last sign condition has conditional probability at least $1/2$. For the other two conditions, the union bound and the Cauchy tail bound $\Pr(|X|>a)\le2/(\pi a)$ give
$$
\Pr(\exists k\ne j:|u_kX_k|>L)\le\frac{2}{\pi L}\sum_{k\ne j}|u_k|\le\frac{2}{\pi L}.
$$
The sum with coefficients $u_k$ for $k\ne j$ has Cauchy scale $\sum_{k\ne j}|u_k|\le1$ (by the characteristic function $\mathbb E e^{itX}=e^{-|t|}$), hence the probability that its magnitude is at least $L$ is at most $2/(\pi L)$ as well. If all these coefficients vanish the probability is zero. The conditional probability of the intersection is therefore at least $1/2-4/(\pi L)\ge1/4$. Finally
$$
\Pr(|u_jX_j|>L)=\frac{2}{\pi}\arctan(|u_j|/L) >\frac{|u_j|}{\pi L},
$$
using $|u_j|/L\le1$ and $\arctan a>a/2$ on $(0,1]$. The event has probability strictly greater than $|u_j|/(4\pi L)$.

The events indexed by distinct negative $j$ are disjoint, because each requires that only its own coordinate exceeds the threshold $L$. On each event, $u\cdot X$ has the sign of $u_jX_j$, opposite to $X_j$, whereas $v\cdot X$ has the sign of $X_j$. Thus some internal adjacent pair in the block has a sign change. Summing the disjoint probabilities and using total negative mass $1/2$ gives
$$\Pr(\text{internal sign change}) >\frac{1}{8\pi L}=\frac1{128}.$$

Divide the path into $\lfloor N/r\rfloor$ disjoint complete blocks of $r$ vertices (and possibly a remainder). Count blocks with an internal sign change; each such block consumes a distinct adjacent-edge sign change of $H$. Almost surely the count is at most $d$, so by linearity of expectation
$$
d>\frac{\lfloor N/r\rfloor}{128}\quad(N\ge r).
$$
With $N=128dr$ this is a contradiction. Consequently the alternating convex hulls of such a set must meet, proving
$$\boxed{c_0(d,r)\le128dr.}$$
The tolerant bound follows from the source's block-deletion argument. This gives an affirmative universal linear upper bound requested by Question 3; the exact constants and Questions 1 and 2 remain separate. The argument uses the source crossing and separation facts, and standard Cauchy stability and elementary probability, not finite enumeration. Independently checked mathematically; external review and formalization pending.


## Improved constant: 24, and arbitrary ordered rainbow blocks (2026-12-27)

In fact the constant 128 can be replaced by 24. The argument works more generally for 24d pairwise disjoint ordered rainbow blocks, with arbitrary color order inside each block and additional points between blocks, on an order-type homogeneous sequence. Only the event estimate above changes.

As before let u be the normalized evaluation vector of the first point in a rainbow block. For each negative coordinate j write w=−u_j>0, and choose the point of color j in the block with normalized evaluation v_j>0. Let X_i be independent standard Cauchy variables and L=6/π. Impose |u_jX_j|>L and the event E_j on all other variables defined by

    |u_kX_k|≤L for all k≠j with u_k<0,
    |Σ_{k≠j} u_kX_k|<L.

The union bound and Cauchy stability give

    Pr(E_j) ≥ 1 − [2/(π L)] [(1/2−w)+(1−w)]
             = 1/2 + 2w/3.

Unlike the original estimate, only other *negative* coordinates have an individual threshold restriction. This is sufficient for disjointness of the events for different negative j. Also E_j is independent of X_j and invariant under simultaneous negation of all the other X variables. Conditional on X_j=t with |u_jt|>L, at least half of E_j has sign(v·X)=sign(t): the remaining linear combination Σ_{k≠j}v_kX_k is symmetric on E_j, while the shift v_jt has the sign of t. On E_j with |u_jX_j|>L, u·X has the sign of u_jX_j, the opposite of t. Thus under this additional sign event the block contains an internal sign change.

Using Pr(|u_jX_j|>L)=(2/π)arctan(w/L) and arctan z>z/(1+z²) for z>0, the probability of this event is strictly greater than

    (w/12)(1+4w/3)/(1+π²w²/36) > w/12,

where the last inequality follows for 0<w≤1/2. Different negative-coordinate events are disjoint by the individual threshold restrictions; summing them and using Σ_{j:u_j<0}(−u_j)=1/2 gives probability strictly greater than 1/24 of an internal sign change in each rainbow block. The sole requirements on the block were that its first point has a positive own-color component and that each negative coordinate has its color represented by a later point. Different orders of colors are immaterial. For a block that is a consecutive group within a chosen ordered subsequence, differing signs at two of its points still imply a change somewhere between them in the original path.

The original affine-separation and cofactor argument bounds the total number of internal changes across disjoint ordered blocks by d. Linearity of expectation over 24d blocks contradicts that bound; independence across blocks is not needed. In particular the alternating instance has

    c₀(d,r) ≤ 24dr,       c_t(d,r) ≤ rt+24dr.

This is a quantitative strengthening of the same Question 3 answer, not an additional counted open question. It retains the source's order-type-homogeneous hypothesis and block-deletion implication for the tolerant bound. The original constant-128 proof remains above for comparison. Neither priority nor external peer review has been established.
