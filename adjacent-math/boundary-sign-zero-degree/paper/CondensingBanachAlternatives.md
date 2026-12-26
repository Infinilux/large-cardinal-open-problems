# Condensing-map version of the Banach and Hilbert boundary alternatives

Source: Nguyen Nhat Huy and Doan Quang Tien, [Degree theory and its applications: zeros of continuous maps under a boundary sign condition](https://arxiv.org/abs/2612.41146), Question 6(a), Theorems 8.37 and 8.43 (December 2026). The authors predict an affirmative answer using a degree for condensing maps. We prove both extensions, with the same alternatives and no additional restrictions, using an elementary compact reduction instead of a new degree theory.

Use the Kuratowski measure of noncompactness $\alpha$ and its standard properties: monotonicity, invariance under closure and closed convex hull, invariance under adjoining a point, and vanishing exactly on relatively compact bounded sets. A continuous map $K$ is condensing if for each bounded $B$ in its domain with $\alpha(B)>0$, $\alpha(K(B))<\alpha(B)$.

## 1. Compact reduction for affine homotopies

Let $X$ be a real Banach space, $\Omega\subset X$ a nonempty bounded open set, $p\in\Omega$, and $K:\overline\Omega\to X$ continuous, condensing and with bounded image. Suppose $K$ has no fixed point on $\overline\Omega$. We claim that some $x\in\partial\Omega$ and $0<t<1$ satisfy
$$x=tK(x)+(1-t)p.$$

Construct $T$ as the intersection of all closed convex subsets of $X$ containing $p$ and satisfying $K(T_i\cap\overline\Omega)\subseteq T_i$. The family is nonempty and has a bounded member, the closed convex hull of $\{p\}\cup K(\overline\Omega)$. The intersection $T$ is again invariant in the indicated sense, is closed, convex, bounded, and contains $p$.

Put $B=T\cap\overline\Omega$, a nonempty closed bounded set. Then
$$T=\overline{\operatorname{conv}}(\{p\}\cup K(B)).$$
Indeed the right side $T'$ is contained in $T$ by invariance, and it belongs to the original family because $K(T'\cap\overline\Omega)\subseteq K(B)\subseteq T'$. Minimality gives equality. If $\alpha(B)>0$, this equality, condensingness, and $B\subset T$ give
$$\alpha(T)=\alpha(K(B))<\alpha(B)\le\alpha(T),$$
impossible. If $\alpha(B)=0$ then $B$ is compact because closed in a Banach space, so continuity gives compact $K(B)$ and the equality yields $\alpha(T)=0$. Therefore $T$ is compact.

The restriction $K|_B$ is continuous with values in $T$. The Dugundji extension theorem ([An extension of Tietze's theorem](https://msp.org/pjm/1951/1-3/pjm-v1-n3-p04-s.pdf), Theorem 4.1; metric domain, closed subset $B$, convex target in a locally convex vector space) extends it to a continuous map $\widetilde K:\overline\Omega\to X$ with values in $T$. This extension is compact. Any solution of
$$x=t\widetilde K(x)+(1-t)p,\quad x\in\overline\Omega,\quad t\in[0,1],$$
lies in $T$ by convexity, hence lies in $B$ and is an actual solution for $K$. The compact Leray–Schauder continuation argument now applies to the affine homotopy of $\widetilde K$ with the constant $p$: in absence of boundary fixed points the degree of $\operatorname{id}-\widetilde K$ would equal the degree of $\operatorname{id}-p$, namely 1, giving a fixed point of $K$, a contradiction. The boundary solution cannot have $t=0$ since $p\in\Omega$, nor $t=1$ by the fixed-point-free hypothesis. This proves the claim.

This argument explicitly verifies all compactness needed for the degree step and works for nonconvex $\Omega$.

## 2. Extension of Theorem 8.37

Let $C$ be closed convex in a real Banach space with $0\in C$, and $K:C\to X$ continuous, bounded and condensing. Require exactly the source's duality-map boundary sign condition (8.4): for each $x\in\partial C$ there exists $x^*\in J(x)$ with $x^*(K(x)-x)\le0$, where $J(x)=\{x^*\in X^*:x^*(x)=\|x\|^2,\ \|x^*\|=\|x\|\}$. The exceptional cone $N_C^J(0)$ is the set of $v$ such that for every $y\in C$ there exists $y^*\in J(y)$ with $y^*(v)\le0$.

Assume there is no fixed point; $K(0)\ne0$. For each nonzero $y\in C$ consider $p_j=y/j\in C$ by convexity. If infinitely many lie on the boundary, condition (8.4) and homogeneity of $J$ give $y_j^*\in J(y)$ with $y_j^*(K(p_j))\le\|y\|^2/j$. The weak-star compactness of $J(y)$ and norm continuity of $K$ as $p_j\to0$ give some $y^*\in J(y)$ with $y^*(K(0))\le0$. More explicitly, choose a weak-star cluster subnet and bound the error $|y_j^*(K(p_j)-K(0))|\le\|y\|\|K(p_j)-K(0)\|$.

Otherwise $p_j\in\operatorname{int}C$ for all sufficiently large $j$. Choose $R>\sup_C\|K\|+\|y\|$ and $\Omega=\operatorname{int}C\cap B(0,R)$. Its closure lies in $C$. Apply Section 1 to $K|_{\overline\Omega}$ and $p_j$, obtaining $z_j\in\partial\Omega$ and
$$K(z_j)-z_j=\lambda_j(z_j-p_j),\qquad\lambda_j>0.$$
The affine representation bounds $\|z_j\|<R$, hence $z_j\in\partial C$. Choose $z_j^*\in J(z_j)$ as in (8.4). Then $z_j^*(z_j-p_j)\le0$, so $\|z_j\|^2\le\|z_j\|\|p_j\|$ and $\|z_j\|\le\|p_j\|=\|y\|/j$. For any $y^*\in J(y)$,
$$
y^*(K(z_j)-z_j)=\lambda_j[y^*(z_j)-\|y\|^2/j]\le0.
$$
Thus $y^*(K(z_j))\le\|y\|\|z_j\|\to0$, and norm continuity at zero gives $y^*(K(0))\le0$.

The two cases prove $K(0)\in N_C^J(0)\setminus\{0\}$ in the absence of a fixed point. If the interior is empty, the original first case alone suffices and does not require condensingness or bounded image. This is Theorem 8.37 with precisely the stated replacement of relative compactness.

## 3. Extension of Theorem 8.43

Let $C\subset H$ be closed bounded, not necessarily convex, in a real Hilbert space, $0\in C$, with $K:C\to H$ continuous, bounded and condensing, and $\langle x,K(x)\rangle\le\|x\|^2$ on $\partial C$. The weak contingent cone $T_C^w(0)$ consists of all weak limits $u$ of $p_j/t_j$ with $p_j\in C$, $t_j\downarrow0$.

Assume there is no fixed point and put $v=K(0)\ne0$. For any such sequence the weakly convergent vectors $p_j/t_j$ are norm bounded, hence $p_j\to0$ in norm. Pass to a subsequence lying entirely in the boundary or entirely in the interior; the weak limit remains $u$. In the boundary case the sign inequality divided by $t_j$ gives $\langle p_j/t_j,K(p_j)\rangle\le \|p_j\|\|p_j/t_j\|\to0$, so $\langle u,v\rangle\le0$.

For the interior case use $\Omega=\operatorname{int}C$, a nonempty bounded open set with closure contained in $C$ and $\partial\Omega\subseteq\partial C$ (this holds for every closed $C$). Section 1 produces $z_j\in\partial C$ and $\lambda_j>0$ with $K(z_j)-z_j=\lambda_j(z_j-p_j)$. Taking inner product with $z_j$ and applying the boundary condition gives $\|z_j\|^2\le\langle z_j,p_j\rangle\le\|z_j\|\|p_j\|$, hence $\|z_j\|\le\|p_j\|\to0$. Then
$$\langle K(z_j)-z_j,p_j\rangle=\lambda_j(\langle z_j,p_j\rangle-\|p_j\|^2)\le0.$$
Dividing by $t_j$ and using norm convergence of $K(z_j)-z_j$ to $v$ and weak convergence of $p_j/t_j$ to $u$ proves $\langle v,u\rangle\le0$. Thus the complete alternative of Theorem 8.43 survives the replacement.

Both assertions in Question 6(a) are therefore affirmative. The compact reduction is independent of smoothness, reflexivity, or a special degree theory for condensing maps. This proof uses standard Kuratowski and Dugundji facts and compact Leray–Schauder degree; the two particular boundary applications were independently checked. ## 4. Partial observations for Question 6(b)

The universal validity of Proposition 8.48(c) necessarily implies that the closed unit ball of the Banach space has the fixed-point property for nonexpansive self-maps. Any such self-map satisfies (8.4), by $|K(x)|\le1$ on the unit sphere and the norming functional estimate. The exceptional cone of the ball at 0 is trivial (given $v\ne0$, choose $y=v/|v|$ and every norming functional of $y$ is strictly positive on $v$). Consequently any fixed-point-free nonexpansive self-map of the ball refutes the desired universal alternative. In particular, if the unit ball has a nonexpansive retraction onto an isometric copy of the unit ball of $c_0$, the composition with the right shift $T(z)=(1,z_1,z_2,\ldots)$ and inclusion into the original ball is a nonexpansive fixed-point-free self-map; any fixed point would have to lie in that copy and be fixed by the shift, which is impossible. This covers spaces with a 1-complemented isometric $c_0$ summand, not only $c_0$ itself.

The property is inherited by $\ell_\infty$-direct summands: if $X=Y\oplus_\infty Z$ and $G:D\to Y$ is a nonexpansive candidate on a bounded closed convex $D\subset Y$ containing 0, put $C=D\times \overline B_Z(0,R)$ for $R\ge\sup_D\|y\|$ and positive $R$, and $\widetilde G(y,z)=(G(y),0)$. This is nonexpansive and satisfies (8.4): at a boundary point with $\|z\|\ge\|y\|$ take a norming functional supported on $Z$ (if both are zero the inequality is automatic), whereas for $\|z\|<\|y\|\le R$ the $Y$ coordinate must lie in the boundary of $D$, and a norming functional supported on $Y$ supplied by (8.4) works. A fixed point gives one of $G$. An exceptional value for $\widetilde G$ yields one for $G$ by testing all $(y,0)$ with $y\ne0$: a norming functional there necessarily has its entire dual norm in the $Y^*$ component. Thus a counterexample in the summand propagates.

These necessary conditions complement the sufficient classes already noted by the authors (reflexive Opial spaces and spaces with the fixed-point property for nonexpansive self-maps on all bounded closed convex sets). They do not constitute a complete classification of Banach spaces for (b).

### A nonreflexive example with broad domain-specific positive alternatives

There are nevertheless settings beyond the sufficient weak-compactness criterion already in the paper. Equip $\ell_1$ with the strictly convex equivalent norm
$$N(x)=\|x\|_1+\Big(\sum_{i\ge1}2^{-i}|x_i|^2\Big)^{1/2}.$$
If $(x_j)$ is bounded and tends coordinatewise to $u$, then $u\in\ell_1$ by Fatou and for every fixed $z\in\ell_1$
$$N(x_j-z)=N(x_j-u)+N(u-z)+o(1).$$
For the $\ell_1$ part split a sufficiently large finite initial segment from the tail of $u-z$ and use the triangle inequality on the tail; for the weighted Hilbert part use convergence of $x_j-u$ to zero by dominated convergence of the weighted squares (bounded $\ell_1$ norms bound all coordinates). The weighted Hilbert norm is strictly convex, hence so is $N$.

Let $C$ be bounded closed convex with 0 in $C$, and let $G:C\to\ell_1$ be nonexpansive in $N$ and satisfy (8.4). By the source Proposition 8.48(b), either the exceptional alternative holds or there is a bounded approximate fixed-point sequence $(x_j)\subset C$. By extraction of a diagonal subsequence let its coordinatewise limit be $u$. Nonexpansiveness and $N(x_j-G(x_j))\to0$, together with the displayed additivity for every fixed $z\in C$ and for $G(z)$, imply
$$N(G(z)-u)\le N(z-u)\quad(z\in C).$$
If $u\in C$, it is therefore fixed. Otherwise, if the ray from 0 through $u$ has a positive portion in $C$ (in particular when 0 is interior), take its last point $p=\delta u\in\partial C$, $0<\delta<1$. Choose $p^*\in J_N(p)$ as in the sign condition. The distance inequality gives
$$p^*(G(p))\ge p^*(u)-N(p)N(G(p)-u)\ge N(p)^2.$$
The sign imposes the reverse inequality. Equality forces $u-G(p)$ to be the uniquely norm-maximizing direction of the functional $p^*/N(p)$ among vectors of norm $(1-\delta)N(u)$; strict convexity makes that direction the same as $u$. Thus $G(p)=p$.

This also covers the case where the tangent cone $T_C(0)=\overline{\operatorname{cone}(C)}$ is closed in the coordinatewise topology on bounded sets. Then $u\in T_C(0)$; if the ray exits immediately at 0 and $u\notin C$, choose unit $v_j\to u/N(u)$ in directions positively scaled into $C$. The last ray points $z_j=r_jv_j$ belong to $\partial C$, with $r_j\to0$ by closedness of $C$ and the immediate exit assumption. Normalize the norming functionals in (8.4) for $z_j$ by $N(z_j)$ and take a weak-star cluster point $\varphi$ in the dual unit ball. One gets $\varphi(u)=N(u)$ and $\varphi(G(0))\le0$ by continuity, while the distance inequality at 0 gives $N(u-G(0))\le N(u)$. Thus equality again forces $u-G(0)=u$ by strict convexity, and 0 is fixed. So these domain conditions yield the complete alternative for this renormed, nonreflexive space.

The space in this example does not have the ordinary FPP on all bounded closed convex sets: on the positive simplex $\{x_i\ge0,\sum_i x_i=1\}$ the right shift $S(x)=(0,x_1,x_2,\ldots)$ is nonexpansive (preserves the first norm and decreases the weighted Hilbert term) and has no fixed point. The positive alternatives above are therefore not just applications of that ordinary FPP condition. General norm-closed convex $C$ meeting 0 only on the boundary, with a coordinatewise limit outside its norm tangent cone, remains beyond this argument.
