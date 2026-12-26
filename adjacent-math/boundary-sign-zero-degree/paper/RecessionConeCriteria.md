# Recession-cone criteria excluding the exceptional radial alternative at infinity

Source: Nguyen Nhat Huy and Doan Quang Tien, [Degree theory and its applications: zeros of continuous maps under a boundary sign condition](https://arxiv.org/abs/2612.41146), Proposition 8.50 and Question 7 (December 2026). Suppose $C\subset\mathbb R^n$ is unbounded closed convex, $0\in C$, and $f:C\to\mathbb R^n$ is continuous with $\langle x,f(x)\rangle\le0$ on its boundary. Proposition 8.50 gives for each radius $R>0$ either a zero in $C\cap\overline B(0,R)$, the origin normal-cone alternative $f(0)\in N_C(0)\setminus\{0\}$, or an interior point $|x|=R$ and $\mu>0$ with $f(x)=\mu x$. Question 7 asks for conditions at infinity excluding the last possibility. We give several recession-cone conditions, with nontrivial examples satisfying the original sign hypothesis, and a variational-inequality criterion. They are sufficient conditions as requested, not a claim of necessary conditions for exclusion.

If $C$ has no interior the exceptional alternative is already impossible. Hence assume $\operatorname{int}C\ne\varnothing$. Write $K=\operatorname{rec}(C)$, $D=K\cap\mathbb S^{n-1}$.

## 1. Normalized directions at infinity

For any sequence $x_j\in C$ with $|x_j|\to\infty$, extract a subsequence such that $x_j/|x_j|\to v$ on the unit sphere. For each fixed $s\ge0$, convexity and $0\in C$ imply $s x_j/|x_j|\in C$ eventually; closure gives $sv\in C$. For any $y\in C$, $y+sv$ is also in $C$ by taking the limit of $(1-s/T)y+(s/T)(Tv)$ as $T\to\infty$. Hence $v\in D$. In particular $D$ is nonempty compact and
$$
\operatorname{dist}(x/|x|,D)\to0\quad (x\in C,\ |x|\to\infty).
$$
Conversely if $v\in D$ and $y\in\operatorname{int}C$, then $y+sv\in\operatorname{int}C$ for all $s\ge0$ (translate an interior ball by $sv$). Every recession direction is therefore approached by directions of interior points going to infinity.

## 2. Uniform asymptotic profiles

Suppose $\rho:(0,\infty)\to(0,\infty)$, $F:\mathbb S^{n-1}\to\mathbb R^n$ is continuous, and
$$
\left|\frac{f(x)}{\rho(|x|)}-F(x/|x|)\right|\to0\quad(x\in\operatorname{int}C,\ |x|\to\infty).
$$
It is enough to have the profile on a neighborhood of $D$. If
$$
F(v)\notin[0,\infty)v\quad\forall v\in D,
$$
then the exceptional alternative is excluded for all sufficiently large radii.

Proof: otherwise take $x_j$, $\mu_j>0$ at radii tending to infinity, with $f(x_j)=\mu_j x_j$ and $x_j/|x_j|\to v\in D$. Then the normalized vectors $\frac{f(x_j)}{\rho(|x_j|)}=\lambda_j x_j/|x_j|$, where $\lambda_j=\mu_j|x_j|/\rho(|x_j|)>0$, converge to $F(v)$. Their norms give $\lambda_j\to|F(v)|$, so $F(v)$ is on the closed nonnegative ray, contradiction. In fact compactness gives
$$
\delta=\min_{v\in D}\operatorname{dist}(F(v),[0,\infty)v)>0.
$$
Since the normalized directions approach $D$, continuity and the profile imply for all sufficiently large interior $x$ that
$$
\inf_{\mu\ge0}|f(x)-\mu x|\ge(\delta/2)\rho(|x|).
$$

A simple case of practical interest is $f(x)=Ax+o(|x|)$ for a real matrix $A$: no unit recession direction may be an eigenvector of $A$ with a **nonnegative** real eigenvalue. The zero eigenvalue must also be excluded absent further asymptotic information: $C=[0,\infty)$, $f\equiv1$ has $A=0$ and satisfies the boundary sign condition, but $f(x)=(1/x)x$ for every positive $x$. This criterion also applies to leading homogeneous polynomial asymptotics or other positive scales.

Example with nonnegative radial component inside the domain: take $C=\{(x_1,x_2):x_1\ge0\}$, $A=\begin{pmatrix}1&-2\\2&-1\end{pmatrix}$, and $f(x)=Ax+(1,0)$. On the boundary, $\langle x,f(x)\rangle=-x_2^2\le0$; on the positive $x_1$ axis, $\langle x,f(x)\rangle=x_1^2+x_1>0$. Yet $A$ has eigenvalues $\pm i\sqrt3$, so the recession criterion excludes positive radial solutions at infinity, and the origin vector $(1,0)$ is not in the outward normal cone. Proposition 8.50 gives an interior zero (explicitly $(1/3,2/3)$). Thus the criterion is genuinely more permissive than requiring the boundary sign condition on large spherical caps.

An equivalent uniform angular-separation criterion uses the compact cluster set $\mathcal L$ of pairs
$$
(x/|x|,f(x)/|f(x)|),\qquad x\in\operatorname{int}C,\quad |x|\to\infty,\quad f(x)\ne0.
$$
If $\mathcal L$ is disjoint from the sphere diagonal, the alternative is excluded; by compactness this is equivalent to a uniform positive lower bound for the directional difference at sufficiently large nonzero values. It need not be necessary: on $C=\mathbb R^2$ take $f(x)=x+Jx/(1+|x|)$ where $J$ rotates by $\pi/2$. It is never parallel to nonzero $x$, although its normalized directions approach the diagonal.

## 3. Sharper criteria exploiting the original boundary sign

Suppose the asymptotic profile in Section 2 holds on all of $C$ (including its boundary). For every $v\in D\cap\partial K$, one automatically has $\langle v,F(v)\rangle\le0$. Indeed choose unit directions $v_j\notin K$ tending to $v$. The ray $\mathbb R_+v_j$ meets $C$ in a bounded interval (otherwise the normalization lemma, or closedness and convexity directly, would give $v_j\in K$). Choose $T_j\to\infty$ with $T_jv_j\notin C$. The segment between $T_jv\in C$ and $T_jv_j\notin C$ contains a point $y_j\in\partial C$. Then $y_j/T_j\to v$, so its normalized direction tends to $v$ and its length tends to infinity. Divide the boundary sign inequality at $y_j$ by $|y_j|\rho(|y_j|)$ and pass to the limit. Consequently for the profile criterion one may impose $F(v)\ne0$ on $D$ and rule out positive radial profiles only for $v\in D\cap\operatorname{int}K$. In particular if the recession cone has empty interior, a nonvanishing uniform scaled profile on all of $C$ is enough, regardless of its angular behavior.

There is also a non-profile version for thin recession cones. If $\operatorname{int}K=\varnothing$, then $\operatorname{dist}(x,\partial C)/|x|\to0$ along $x\in C$ at infinity. To prove it for any sequence with lengths $r_j\to\infty$, pass to a subsequence of normalized directions converging to $v\in D$. Choose unit $u_m\notin K$ with $u_m\to v$. For each fixed $m$ the corresponding ray leaves $C$ beyond a finite radius. Choose indices $m(j)\to\infty$ slowly enough that $r_j u_{m(j)}\notin C$. The segment from $x_j$ to that outside point then contains $y_j\in\partial C$ with $|y_j-x_j|/r_j\to0$. This disproves any sequence with boundary distance bounded away from zero after scaling, and hence proves the uniform assertion.

If in addition $f$ is globally Lipschitz on $C$ and $\liminf_{|x|\to\infty,x\in C}|f(x)|/|x|>0$, no radial sequence exists: $f(x_j)=\mu_jx_j$ would satisfy $|f(x_j)|\ge cr_j$ and $\langle x_j,f(x_j)\rangle\ge cr_j^2$. The boundary points above have $|y_j-x_j|=o(r_j)$; Lipschitz continuity gives $|f(y_j)-f(x_j)|=o(r_j)$ and $|f(x_j)|=O(r_j)$. Thus $\langle y_j,f(y_j)\rangle=\langle x_j,f(x_j)\rangle+o(r_j^2)>0$, a contradiction. More generally it suffices to assume relative asymptotic continuity $|f(y_j)-f(x_j)|/|f(x_j)|\to0$ for all such relatively nearby points with $f(x_j)\ne0$; dividing by $r_j|f(x_j)|$ gives the same contradiction. No limiting profile is needed for these versions. For example take the cylinder $C=[0,\infty)\times\{(y,z):y^2+z^2\le1\}$. Write $a(x)=\cos(\log(1+x))$ and $b(x)=\sin(\log(1+x))$, and let
$
f(x,y,z)=(1-y^2-z^2-a(x)y-b(x)z,\;xa(x),\;xb(x)).
$
It is globally Lipschitz on $C$ (the derivatives of $a,b$ are bounded by $(1+x)^{-1}$, and $y,z$ are bounded), and $|f(x,y,z)|\ge x\sim|(x,y,z)|$ at infinity. The boundary sign is satisfied with equality, since the radial inner product is $x(1-y^2-z^2)$, which is positive on the cylinder interior and vanishes on both the circular side and the end cap. Its normalized profile on the recession ray oscillates rather than converging. Thus the thin-cone Lipschitz criterion applies when both the radial sign on spherical caps and a fixed asymptotic directional profile fail.

A quantitative variant dispenses even with a prescribed rate of growth. For $x\in\operatorname{int}C$ put $r=|x|$ and $d=\operatorname{dist}(x,\partial C)<r$, and let $y$ be a nearest boundary point. If $f(x)=\mu x$ with $\mu>0$, then $\langle y,f(x)\rangle\ge(r-d)|f(x)|$ and $|y|\le r+d$. By the sign condition at $y$,
$
|f(y)-f(x)|\ge |f(x)|\frac{r-d}{r+d}.
$
Therefore any local Lipschitz bound $L_x$ on the segment $[x,y]$ satisfying $L_xd<|f(x)|(r-d)/(r+d)$ excludes the radial alternative at $x$. If this holds eventually, it is an asymptotic exclusion condition. For an unbounded strip with bounded boundary distance, global Lipschitz continuity plus $|f(x)|\to\infty$ suffices, even for sublinear growth.

## 4. A recession separator without a growth profile

Suppose there exists a vector $u$ such that $u\cdot v>0$ for every $v\in D$ and
$$
u\cdot f(x)\le0\quad\text{for all sufficiently large }x\in\operatorname{int}C.
$$
Compactness of $D$ and Section 1 give $u\cdot x\ge c|x|>0$ for sufficiently large $x\in C$, for some $c>0$. Hence $f(x)=\mu x$ with $\mu>0$ would contradict the displayed inequality. It is not necessary to choose one global $u$: it suffices, for each $v\in D$, to choose $u_v$ with $u_v\cdot v>0$ and a directional neighborhood of $v$ in which the second inequality holds eventually. Shrink the neighborhood for positivity, and use compactness of $D$ to extract finitely many neighborhoods and one common threshold radius. Either version excludes the exceptional alternative.

For instance for $C=\mathbb R_+^2$, let $f(x,y)=(10y,-10y)$. It satisfies the original boundary sign condition on both axes; $u=(1,1)$ is positive on unit recession directions and $u\cdot f=0$. Although $\langle (x,y),f(x,y)\rangle=10y(x-y)$ is positive on a large part of the interior, the radial alternative cannot occur.

## 5. Shifted dissipativity and a pseudomonotone variational-inequality criterion

Suppose that for every sufficiently large interior $x$ there exists $b(x)$ with $|b(x)|\le\theta|x|$ for some fixed $\theta<1$ such that
$$
\langle x-b(x),f(x)\rangle\le0.
$$
In fact $|b(x)|<|x|$ suffices pointwise, by strict Cauchy–Schwarz in the radial calculation. The points $b(x)$ need not be continuous, and any bounded choices are sufficient at large radii. If $f(x)=\mu x$ then the left side is at least $\mu(1-\theta)|x|^2>0$, impossible.

Here is how to deduce this hypothesis from a variational-inequality condition using the recession cone. Set $G=-f$. Suppose $G$ is pseudomonotone in the usual two-point sense on $C$:
$$
\langle G(a),b-a\rangle\ge0\quad\Longrightarrow\quad
\langle G(b),b-a\rangle\ge0
\quad(a,b\in C).
$$
Assume there is a fixed $b_0\in C$ with $\langle G(b_0),v\rangle>0$ for every $v\in D$. By the normalized-direction lemma, $\langle G(b_0),x-b_0\rangle>0$ for all sufficiently large $x\in C$. Pseudomonotonicity then gives $\langle G(x),x-b_0\rangle\ge0$, or the preceding shifted dissipativity with $b(x)=b_0$. Thus the radial alternative is excluded. Monotonicity of $G$ implies the stated pseudomonotonicity and is a special case. This explicitly links the exceptional-ray argument to the coercive criterion for variational inequalities suggested in the original question. Such smaller-norm tests and homogeneous recession conditions are established techniques for exceptional families in variational inequalities; see Y. Zhao, Operations Research Letters 25 (1999), 231–239 ([paper](https://web.mat.bham.ac.uk/Y.Zhao/My%20publication/oper.pdf)), and G. Isac and M. Cojocaru ([condition $(\theta)$](https://www.math.ubbcluj.ro/~nodeacj/download.php?f=020Isac.pdf)). The contribution here is their explicit adaptation to the radial alternative, plus the thin-recession boundary geometry.

## 6. Consequence for zeros

Under any of Sections 2–5, Proposition 8.50 yields a zero in $C$ unless its origin normal-cone alternative holds. For instance if $0\in\operatorname{int}C$, the normal cone there is $\{0\}$ so that alternative is impossible. More generally it suffices that $f(0)\notin N_C(0)\setminus\{0\}$ (including $f(0)=0$, which is already a zero).

These are concrete sufficient conditions addressing Question 7's requested recession/asymptotic alternatives, including one with no imposed radial sign at infinity and a pseudomonotone variant. They do not assert that such hypotheses are necessary for exclusion. The recession geometry and variational-inequality ingredients are standard; the application is to this specific exceptional alternative. Independently checked, with the usual caveat that searches do not establish priority.
