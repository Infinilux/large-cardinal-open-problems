# Counterexamples to the proposed maximum variance of probabilistic metric dimension

**Source and precise scope.** Jesse Geneson, Haojun Lu and Kyle Worley, [*Probabilistic metric dimension of graphs*, arXiv:2612.35538v1, Question 8.6, p. 30](https://arxiv.org/pdf/2612.35538v1#page=30), seek extremizers of the variance of the resolving-time random variable. For standard vertex resolution, the authors display the shared complete-graph and star variance and write that “small cases suggest that they are the maximizers.” We disprove that proposed maximum with an explicit infinite family of connected graphs. We do not claim to characterize the actual maximizers or minimizers in all three notions.

For a finite connected graph $G$ of order $n$, let $M(G)$ be the number of independent uniform vertex draws with replacement until the marked vertices distinguish every pair of vertices by shortest-path distances, as in the source.

**Theorem.** There is an explicit sequence of connected graphs $G_d$ of orders
\[
 n_d=2^{d+1}-1\qquad(d\ge4)
\]
such that
\[
 \lim_{d\to\infty}\frac{\operatorname{Var}(M(G_d))}{n_d^2}=1.
 \tag{1}
\]
For every $d\ge16$ we have in particular
\[
 \operatorname{Var}(M(G_d))
 >\operatorname{Var}(M(K_{n_d}))
 =\operatorname{Var}(M(K_{1,n_d-1})).
 \tag{2}
\]
Thus the source's proposed standard-resolution variance maximizers are not maximizers for these orders. The proof is analytic, with an explicit size bound and no large-order computer search.

## 1. Construction

Let $F_d$ have as vertices the $m=2^d-1$ nonzero binary vectors $x\in\mathbb F_2^d$, with adjacency for distinct $x,y$ defined by $x\cdot y=1$ in $\mathbb F_2$, using the usual coordinate dot product. It is a finite simple undirected graph. Any two distinct nonzero vectors $x,y$ are linearly independent over $\mathbb F_2$. The equations $x\cdot z=y\cdot z=1$ therefore have $2^{d-2}$ solutions, none of which is zero. After discarding possibly $x$ and $y$, there is at least one remaining solution for $d\ge4$. Thus every distinct pair has a common neighbor (not one of the pair), and $F_d$ is connected with diameter at most two. In particular every vertex has a neighbor.

Build $G_d$ by replacing each vertex $x$ of $F_d$ with two vertices $u_x,w_x$ not adjacent to each other. For each edge $xy$ of $F_d$ join the two fibers completely, so all four edges between the two pairs are present. Finally add one extra vertex $v$, adjacent precisely to every $u_x$ and to no $w_x$. Then $n=2m+1=n_d$, and the graph is connected and has diameter at most two.

For pairs of vertices in distinct fibers at $x,y$, the distance is 1 when $xy$ is an edge of $F_d$ and 2 otherwise (the latter pair has a common neighboring fiber). Within a fiber the two vertices are at distance 2 via a neighboring fiber. The distances from $v$ to $u_x,w_x$ are respectively 1 and 2, the latter again because $x$ has a neighbor. The definition of shortest-path distance ensures these statements remain true after adjoining $v$, since a length-two distance cannot decrease without adding the relevant direct edge.

For distinct vertices $a,b$ of $G_d$, put
\[
 D(a,b)=\{z:d(z,a)\ne d(z,b)\}.
\]
The marked set resolves the graph exactly when it meets every $D(a,b)$. We distinguish two types of such pairs.

* For each fiber pair $u_x,w_x$, exactly the three vertices $u_x,w_x,v$ distinguish that pair. Equivalently
  \[
  D(u_x,w_x)=\{u_x,w_x,v\}.
  \tag{3}
  \]
  All other vertices belong to another fiber and have equal distances to the pair.
* Every other pair has at least $m-1$ distinguishers. To verify this for distinct underlying fibers $x,y$, the nonzero linear functional $(x+y)\cdot z$ takes the value 1 on exactly $2^{d-1}$ vectors, none zero. Discarding $x,y$ leaves at least $2^{d-1}-2$ fibers adjacent to precisely one of $x,y$ in $F_d$. Both members of each such fiber distinguish any selected endpoints in the fibers at $x,y$ by distances 1 and 2. This gives at least $2^d-4=m-3$ distinguishers apart from the endpoints, and the two endpoints themselves always distinguish the pair, giving at least $m-1$ in total. For a pair consisting of $v$ and a member of the fiber at $x$, every other fiber $y\ne x$ contributes exactly one distinguisher: its members have distances 1 and 2 to $v$ respectively, but they have a common distance (either 1 or 2) to the member of fiber $x$. There are $m-1$ such fibers.

This construction isolates a large number of three-element distinguishing sets with a shared member $v$, while every remaining distinguishing condition is supported by at least $m-1$ vertices.

## 2. Independent vertex clocks

Put a rate-one Poisson clock on every vertex of a graph with $n$ vertices, independently, marking the vertex upon its first ring. The superposed clock is rate $n$, with independent uniform vertex labels; its i.i.d. exponentially distributed interarrival gaps are independent of the labels. This follows from the standard exponential-race and memorylessness properties of independent Poisson clocks; equivalently one can construct the rate-$n$ clock and independently label its rings uniformly, giving the independent rate-one thinned processes.

Let $\tau$ be the wall time at which the marked vertices first resolve the graph in this clock model. The label stopping count is exactly distributed as the discrete variable $M(G)$ from the question. Conditional on the label stopping count, $\tau$ is the sum of that many independent rate-$n$ exponential waiting times. In particular
\[
 \mathbb E\tau=\frac{\mathbb EM}{n},\qquad
 \operatorname{Var}(\tau)=\frac{\mathbb EM+\operatorname{Var}(M)}{n^2},
\]
so
\[
 \frac{\operatorname{Var}(M)}{n^2}
 =\operatorname{Var}(\tau)-\frac{\mathbb E\tau}{n}.
 \tag{4}
\]
All moments in these calculations are finite: $M$ is bounded above by the coupon-collection time to mark every vertex, and $\tau$ is bounded above by the maximum of the finitely many first-ring times.

Apply this to $G_d$. Let $T_z$ denote the first-ring time of vertex $z$, so the $T_z$ are independent rate-one exponentials. Let
\[
 X=T_v,\qquad A=\max_{x\in V(F_d)}\min(T_{u_x},T_{w_x}),\qquad
 Y=\min(X,A).
\]
By (3), $Y$ is exactly the time at which every fiber-pair distinguishing condition has succeeded. The variable $A$ is the maximum of $m$ independent rate-two exponentials, independent of $X$. Thus $Y\le X$, and since $A$ tends to infinity in probability as $m\to\infty$, one expects that this first part of the task converges to the waiting time of the single vertex $v$. We establish a precise second-moment comparison below.

Let $Z$ be the time when every other pair is distinguished. For each such pair its own completion time is its first distinguishing ring, and $Z$ is the maximum of those first distinguishing ring times. Each corresponding distinguishing set has size at least $m-1$. The exact total stopping time is
\[
 \tau=\max(Y,Z).
 \tag{5}
\]

## 3. Quantitative approximation

Conditioning on $A=a$ gives
\[
 \mathbb E[(X-Y)^2\mid A=a]
 =\mathbb E[(X-a)_+^2]=2e^{-a}.
\]
For each independent rate-two exponential $E_x=\min(T_{u_x},T_{w_x})$, the random variable $e^{-2E_x}$ is uniform on $(0,1)$, by direct evaluation of its distribution. Hence $e^{-2A}$ is the minimum of $m$ independent uniforms, whose mean is $1/(m+1)$ (integrate its survival probability $(1-t)^m$ over $0\le t\le1$). By Cauchy–Schwarz,
\[
 \mathbb E e^{-A}\le\sqrt{\mathbb E e^{-2A}}=(m+1)^{-1/2}.
\]
We have proved
\[
 \|X-Y\|_2\le \frac{\sqrt2}{(m+1)^{1/4}} .
 \tag{6}
\]

The union bound over fewer than $n^2$ pairs of the second type and the exponential waiting time to hit any fixed distinguishing set give
\[
 \mathbb P(Z>t)\le n^2 e^{-(m-1)t}\qquad(t\ge0).
\]
Put $L=m-1>0$ and $a=2\log(n)/L$ (natural logarithm), and use the bound 1 for $0\le t\le a$. By the tail integral for a nonnegative variable,
\[
\begin{aligned}
 \mathbb E Z^2
 &=\int_0^\infty 2t\mathbb P(Z>t)\,dt\\
 &\le a^2+\int_a^\infty 2t n^2 e^{-Lt}\,dt
 =a^2+\frac{2a}{L}+\frac2{L^2}
 \le (a+2/L)^2.
\end{aligned}
\]
We conclude
\[
 \|Z\|_2\le\frac{2\log n+2}{m-1}.
 \tag{7}
\]
In (5), because $Y\le X$, the pointwise estimate $|\tau-X|\le (X-Y)+Z$ holds. Combining (6) and (7),
\[
 \boxed{\displaystyle
 \|\tau-X\|_2\le \varepsilon_d:=
 \frac{\sqrt2}{(m+1)^{1/4}}+\frac{2\log n+2}{m-1}.}
 \tag{8}
\]
Both terms tend to zero. Since $X$ has mean and standard deviation equal to 1, the elementary inequalities
\[
 |\mathbb E\tau-1|\le\varepsilon_d,\qquad
 |\operatorname{sd}(\tau)-1|\le\varepsilon_d
\]
follow by Cauchy–Schwarz and the reverse triangle inequality on centered variables in $L^2$ (centering cannot increase the $L^2$ norm of their difference). It follows from (4) that $\operatorname{Var}(M(G_d))/n_d^2\to1$, proving (1).

## 4. Comparison with the proposed maximizers

A resolving set of $K_n$ contains all but at most one vertex. A resolving set of $K_{1,n-1}$ contains all but at most one of its $n-1$ leaves for $n\ge3$. Consequently either waiting time, omitting the deterministic initial draw in the complete-graph case, is a sum of independent geometric waiting times with success probabilities $j/n$ for $j=n-1,n-2,\ldots,2$. Their variances are therefore equal:
\[
 \frac{\operatorname{Var}(M(K_n))}{n^2}
 =\frac{\operatorname{Var}(M(K_{1,n-1}))}{n^2}
 =\sum_{j=2}^{n-1}\left(\frac1{j^2}-\frac1{nj}\right)
 <\sum_{j=2}^\infty\frac1{j^2}
 <\frac14+\int_2^\infty\frac{dx}{x^2}=\frac34.
 \tag{9}
\]
These normalized variances tend to $\pi^2/6-1$, also showing the strict asymptotic gap.

For an explicit order threshold, take $d\ge16$. Then $(m+1)^{1/4}=2^{d/4}\ge16$, and $\log n<(d+1)\log2<d+1$. The quantity $(2d+4)/(2^d-2)$ decreases with $d\ge16$: multiplying the numerator-denominator ratios at consecutive integers gives the strict comparison immediately from $2^{d+1}-2>2(2^d-2)$ and $2d+6<2(2d+4)$. Thus
\[
 \varepsilon_d<\frac{\sqrt2}{16}+\frac{36}{65534}<\frac1{10}.
\]
Here $2d+4=36$ at $d=16$. By (4) and (8), using $n\ge131071$, we get
\[
 \frac{\operatorname{Var}(M(G_d))}{n^2}
 \ge(1-\varepsilon_d)^2-\frac{1+\varepsilon_d}{n}
 >\frac{81}{100}-\frac{11}{10\cdot131071}>\frac34.
\]
Together with (9) this proves (2), including an explicit finite order and infinitely many larger orders.

## 5. Provenance and limitations

The source's variance formula for its proposed extremizers is consistent with (9); we supplied the direct waiting-time comparison for completeness. The proof supplies a new deterministic graph construction and quantitative asymptotic counterexamples, not just a failure of a numerical heuristic. The relevant source and public literature (including searches of World Research State, aiXiv and Hexagon) did not show an existing answer to this specific suggested variance maximum. The source's other Questions 8.4 and 8.5 have separate literature that is not being re-solved here. Question 8.6 in its entirety, which includes identifying the actual extrema for all three resolution notions, remains open in this note. No Lean verification or independent human peer review is claimed.
