# Forced zeros of a convex body: an exact finite-depth distance criterion

Source: Nguyen Nhat Huy and Doan Quang Tien, [Degree theory and its applications: zeros of continuous maps under a boundary sign condition](https://arxiv.org/abs/2612.41146), Question 2, pp. 37–38 (December 2026). For a convex body $C\subset\mathbb R^n$ with $0\in C$, a map is admissible if it is a continuous self-map $f:C\to C$ satisfying $\langle y,f(y)\rangle\le0$ on $\partial C$. Let $Z(C)$ be the common zero set of all such maps. Question 2 asks to determine it for a nonpolytope convex body in dimension at least three with a singular origin. The authors point out the connection with continuous selections of a compact convex-valued mapping and suggest Brown's derived mappings without pursuing the criterion.

Here is a uniform exact criterion, involving at most $2n+1$ purely geometric distance refinements. It applies without a polytope or smoothness assumption and in fact determines every attainable boundary value, not just the forced zeros.

## 1. Formula

On the compact metric space $E=\partial C$ set
$$
F_0(y)=C\cap\{v\in\mathbb R^n:\langle y,v\rangle\le0\}.
$$
Define recursively, for $j=0,1,\ldots,2n$,
$$
F_{j+1}(y)=\left\{v\in F_j(y):
\lim_{\delta\downarrow0}\ \sup_{\substack{z\in E\\|z-y|<\delta}}
\operatorname{dist}(v,F_j(z))=0\right\}.
$$
All these sets are computed from $C$ alone. Write $F_*=F_{2n+1}$. The answer is
$$
\boxed{Z(C)=\{y\in\partial C:F_*(y)=\{0\}\}.}
$$
Equivalently, a boundary point is not a forced zero iff after these finitely many local distance tests a nonzero vector remains. More strongly,
$$
F_*(y)=\{f(y):f:C\to C\text{ continuous and satisfying the boundary sign condition}\}.
$$
The formula is a finite-depth necessary-and-sufficient criterion in terms of the original body, not a quantification over unknown continuous selections; it does not attempt to replace it by a shorter formula involving only the two tangent cones at a point.

## 2. Closed convex fibers, stabilization, and the lower-semicontinuous limit

Each initial fiber is nonempty compact and convex, containing 0. If this holds at a stage, each refined fiber is a closed convex subset of the old fiber: it contains 0 because all the old fibers do; the distance to a nonempty closed convex set is convex and 1-Lipschitz as a function of its argument. Convexity passes to the supremum over each neighborhood and its decreasing limit, and the uniform Lipschitz bound implies that the vanishing-limit condition is closed in $v$. Thus all stages have nonempty closed convex compact fibers.

We use the published stabilization lemma of F. Jiang, G. K. Luli and K. O'Neill, [Smooth Selection for Infinite Sets](https://arxiv.org/abs/2109.04905), Adv. Math. 407 (2022), 108566, Lemma 3.1. It states that Glaeser refinement of a convex bundle of vector-valued polynomial jets stabilizes after at most twice the jet-space dimension plus one iterations. Only its convex-bundle stabilization lemma is needed, not the additional shape-field hypotheses of the paper's extension theorems.

To match the lemma exactly, specialize to order $m=0$ and range $\mathbb R^n$; the jets are just constant vectors, of dimension $n$. For order zero the Glaeser condition at $y$ requires that for every $\epsilon>0$ there is a neighborhood of $y$ in which every fixed-size finite collection $y_1,\dots,y_{k^\#}$ admits values $v_i\in F_j(y_i)$ mutually close and close to the designated $v_0=v$ at $y$. This is equivalent to the displayed distance test: one-point closeness follows by including an arbitrary $z$ in the collection, and conversely choose each $v_i$ within $\epsilon/2$ of $v$, which by the triangle inequality makes all pairwise distances less than $\epsilon$. The vector norm convention in the jet statement is immaterial in finite dimension. Consequently $F_{2n+1}=F_{2n+2}$ by Lemma 3.1.

At a stable fiber map, the defining distance test is just lower semicontinuity: for each $v\in F_*(y)$ and neighborhood of $v$, every sufficiently near $z$ has some member of $F_*(z)$ in that neighborhood. Thus $F_*$ is lower semicontinuous, with nonempty closed convex values.

## 3. Necessity and sufficiency for each specified value

Let $f$ be any admissible map and $g=f|_E$. Initially $g(y)\in F_0(y)$ for all $y$. If $g$ stays in $F_j$, then
$$
\operatorname{dist}(g(y),F_j(z))\le |g(y)-g(z)|\longrightarrow0\quad(z\to y),
$$
so $g(y)\in F_{j+1}(y)$. Induction gives $g(y)\in F_*(y)$.

Conversely fix $y_0\in E$ and $v\in F_*(y_0)$. Replace the fiber there by the singleton $\{v\}$ and leave all other fibers unchanged. The new map is still lower semicontinuous: at $y_0$, the original lower semicontinuity applies to $v$; at any other point one can use a neighborhood avoiding $y_0$. All fibers are nonempty closed convex. By Michael's continuous selection theorem ([Continuous selections I](https://doi.org/10.2307/1969615), Ann. Math. 63 (1956), compact metric domain is paracompact and $\mathbb R^n$ is a Banach space), there is a continuous $g:E\to C$ in the new fibers. In particular $g(y_0)=v$ and $\langle y,g(y)\rangle\le0$ on $E$ because $F_*\subseteq F_0$.

Extend each coordinate of $g$ from the closed subset $E$ to $C$ by the Tietze theorem. The resulting continuous $C\to\mathbb R^n$ need not lie in $C$, but composition with the continuous nearest-point projection onto the nonempty closed convex body $C$ gives a continuous self-map agreeing with $g$ on $E$. It is admissible, and takes the requested value $v$ at $y_0$.

For an elementary alternative to the selection theorem in this compact case, let $G$ be the modified fiber map. Choose a vector from $G(y)$ at each $y$; lower semicontinuity gives a neighborhood on which its distance to $G$ is below 1. A finite subcover and continuous partition of unity give a continuous approximate selection $g_0$ of distance below 1, by convexity of each fiber. Inductively if $\operatorname{dist}(g_j(y),G(y))<2^{-j}$ everywhere, choose a point of each fiber within $2^{-j}$ of $g_j(y)$ and shrink its neighborhood so that the point has distance below $2^{-j-1}$ from nearby fibers and distance below $2^{-j}+2^{-j-1}$ from the nearby values of $g_j$. A finite weighted average using a partition of unity gives $g_{j+1}$ satisfying both estimates because distance to a convex set is convex. The telescoping changes are uniformly summable, so the continuous uniform limit takes values in the closed fibers, including the prescribed singleton. This proves the selection step without any stronger selection theorem.

Finally no interior point $y_0$ of a convex body in positive ambient dimension is forced: fix $q\in C\setminus\{0\}$ and a continuous scalar bump $\chi:C\to[0,1]$ equal to 1 at $y_0$ and zero on $E$. The self-map $\chi q$ is admissible by convexity and $0\in C$, and is nonzero at $y_0$. Combining with the boundary characterization proves the boxed formula.

## 4. Scope

This gives the finite nested-distance criterion requested by Question 2, including smooth points surrounded by singular boundary points or points outside the negative normal cone of the origin. It applies to arbitrary convex bodies containing the origin, including all the cases already covered by the authors' geometric formulas. The use of convex-valued derived mappings was suggested in the original question (Brown, *Set valued mappings, continuous selections, and metric projections*, J. Approx. Theory 57 (1989), 48–68); the finite bound here follows from the later general Glaeser stabilization theorem, and the exact set of pointwise attainable values follows by the prescribed-value argument above. These standard selection results are cited, not claimed as new. Initial searches did not indicate a direct public solution applying them to the original forced-zero question. Independently mathematically checked; external review and formalization pending.
