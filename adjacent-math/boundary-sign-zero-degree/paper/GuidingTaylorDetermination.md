# Local ray degrees and finite Taylor determination of guiding-function exceptional cones

Source: Nguyen Nhat Huy and Doan Quang Tien, [Degree theory and its applications: zeros of continuous maps under a boundary sign condition](https://arxiv.org/abs/2612.41146), Propositions 8.31–8.32 and Question 4, pp. 47–48 (December 2026). Let $C\subset\mathbb R^n$ be a convex body, $0\in\partial C$, and let $V$ be real analytic on a neighborhood of $C$ whose only critical point in $C$ is 0. Write $g=\nabla V$. The cited propositions define $S=\overline{g(\partial C)\cup D_g\cup\{0\}}$, with $D_g=\{p\notin g(\partial C):\deg(g,\operatorname{int}C,p)\ne0\}$, and identify the exceptional cone as the polar of the limiting directions of $S$ at zero. The question asks for a local Taylor/shape description, in particular whether the tangent cone and finitely many Taylor coefficients suffice for a polytope. It also predicts that the leading nondegenerate homogeneous term suffices for arbitrary convex bodies.

We prove the finite Taylor assertion for polytopes (and semianalytic germs), the stated homogeneous assertion for all convex bodies, and a local stability principle explaining exactly why these reductions work.

## 1. Local ray-degree formula and comparison principle

For any continuous $g:C\to\mathbb R^n$ with $g^{-1}(0)=\{0\}$, write
$$
B_g=\left\{\lim_j\frac{g(x_j)}{|g(x_j)|}: x_j\in\partial C\setminus\{0\},\ x_j\to0\right\}\subseteq\mathbb S^{n-1}.
$$
This is compact (possibly empty). Fix a small $r>0$ and let $C_r=C\cap\overline B(0,r)$. For each $v\in\mathbb S^{n-1}\setminus B_g$ let
$$
d_g(v)=\deg(g,\operatorname{int}C_r,\epsilon v)
$$
where $\epsilon>0$ is sufficiently small. This value is well defined and stable for all such $\epsilon$: no boundary images near zero have directions sufficiently close to $v$ by the definition of $B_g$ and compactness, and $|g|$ on the spherical truncating face is bounded away from zero. In fact there is a connected small open angular neighborhood of $v$ and a small positive radius on whose punctured radial sector the degree is constant, because that sector misses the boundary image. Also all preimages of sufficiently small nonzero targets must lie near 0 by compactness and uniqueness of the zero, so the truncated degree agrees with the original one by excision.

The exact unit limiting directions of $S$ are therefore
$$
\mathcal D_g=B_g\cup\{v\notin B_g:d_g(v)\ne0\},\qquad
\widehat N_S(0)=\{w:w\cdot v\le0\quad\forall v\in\mathcal D_g\}.
$$
In fact the first set $B_g$ is automatically contributed by the boundary image. Outside it, the neighborhood sector just described either lies wholly in the nonzero-degree set or wholly outside it, according to $d_g(v)$. Taking closure of the union does not create additional limiting directions: one may approximate each nonzero element of the closure with error little-o of its distance to zero, preserving its normalized direction. This proves the formula.

**Relative asymptotic stability.** Suppose $g,h$ are continuous on the same local convex-body germ, both vanish at 0, with $g$ nonzero off 0, and
$$
|h(x)-g(x)|=o(|g(x)|)\quad(x\in C\setminus\{0\},\ x\to0).
$$
Then $h$ has no other zero sufficiently near 0, and the boundary unit directions for $h$ coincide with $B_g$. For each $v$ outside this closed set the ray degrees of $h$ and $g$ coincide. Indeed the straight-line homotopy $g_s=g+s(h-g)$ is uniformly relatively close to $g$, so it is nonzero at all sufficiently small nonzero domain points and its unit direction differs uniformly by $o(1)$ from that of $g$. On the local boundary near 0 all these directions stay away from a sufficiently small angular neighborhood of $v$. Away from 0 on the boundary of a fixed sufficiently small truncation, the estimate $|g_s|\ge|g|/2$ and compactness bound the homotopy uniformly away from zero. Thus a sufficiently small target on the ray through $v$ is avoided by the whole boundary homotopy, and degree invariance gives equality. The conclusion is equality of $\mathcal D_g$ and $\mathcal D_h$ and hence equality of their exceptional cones. It is a local result and requires no global zero assumption on $h$ beyond the truncation.

## 2. Polytope: affirmative finite-jet determination (with an effective exponent criterion)

If $C$ is a polytope and $T=T_C(0)$ its closed tangent cone, then in a neighborhood of 0, $C$ agrees with $T$: the finitely many inequalities whose supporting hyperplanes do not pass through 0 are inactive in a small ball. In particular the germ is semianalytic. More generally the argument below works whenever the germ of $C$ is closed semianalytic (also with the usual subanalytic Łojasiewicz inequality).

The analytic map $g=\nabla V$ has no nonzero zero on that germ. The Łojasiewicz inequality on the closed semianalytic germ gives constants $c>0$, $M>0$ and $r>0$ such that
$$|g(x)|\ge c|x|^M\quad(x\in C_r).$$
This is the standard relative isolated-zero form of the inequality, applied for example to the subanalytic norm functions $|g(x)|$ and $|x|$ whose zero sets agree on the germ. Equivalently restrict to the compact local semianalytic set and apply the Łojasiewicz comparison inequality.

Take an integer $N>M$ and let $P_N$ be the Taylor polynomial of $V$ through degree $N$. Analyticity gives $|\nabla P_N(x)-g(x)|=O(|x|^N)=o(|g(x)|)$, uniformly on the local body. Section 1 applies, proving
$$
\mathcal D_{\nabla V}(C)=\mathcal D_{\nabla P_N}(C),\qquad
\widehat N_{S_{\nabla V}}(0)=\widehat N_{S_{\nabla P_N}}(0).
$$
For a polytope, replace the local body in the right-hand side by the truncated tangent cone $T\cap\overline B(0,r)$, which is exactly the same germ. Hence **the tangent cone and finitely many Taylor coefficients determine the exceptional normal cone**, answering the explicit finite-jet question affirmatively. No uniform exponent independent of the analytic germ is asserted. The criterion is to retain terms through any $N$ exceeding an isolated-zero Łojasiewicz exponent on the germ.

## 3. When the leading homogeneous term suffices for arbitrary convex bodies

Suppose $V=V_d+O(|x|^{d+1})$ (constant term irrelevant), with $V_d$ homogeneous of degree $d\ge2$, and $h=\nabla V_d$ has no zero in $T\setminus\{0\}$ for the tangent cone $T=T_C(0)$. Put $m=d-1$. Compactness of $T\cap\mathbb S^{n-1}$ and homogeneity give
$$|h(x)|\ge c|x|^m\quad(x\in T),$$
so $g-h=O(|x|^{m+1})=o(|h(x)|)$ on $C\subseteq T$. The stability principle reduces the problem to $h$ on the original convex body. We now prove that the latter depends only on $T$, not on the curvature or other higher-order features of $C$.

### Boundary directions of the body

The unit limiting directions of points $x\in\partial C\setminus\{0\}$ tending to 0 are exactly $\partial T\cap\mathbb S^{n-1}$. Here $T=\overline{\bigcup_{r>0}r^{-1}C}$, and $\operatorname{int}T=\bigcup_{r>0}\operatorname{int}(r^{-1}C)$ (these interiors increase as $r$ decreases). The latter equality is the standard tangent-cone interior fact for a convex body containing 0, also given by the source Lemma 3.5(b): convexity and the existence of interior balls show every interior cone direction is interior to a suitably dilated body. If a boundary direction limit were interior to $T$, a whole small angular neighborhood would be interior to some dilate, hence its sufficiently short positive rays would lie in the interior of $C$ by convexity, a contradiction. Conversely for a unit vector $u\in\partial T$ take unit vectors $v_j\in\operatorname{int}T$ and $w_j\notin T$ both tending to $u$. Choose $r_j\downarrow0$ sufficiently small so $r_jv_j\in\operatorname{int}C$, while $r_jw_j\notin C$. A boundary point on the connecting segment then has normalized direction tending to $u$. The construction also includes cones with lineality. In dimension one with a boundary origin both sets of nonzero boundary directions are empty.

By homogeneity, continuity and the nonvanishing bound for $h$ it follows that
$$ B_h(C)=\{h(u)/|h(u)|:u\in\partial T\cap\mathbb S^{n-1}\}=B_h(T\cap\overline B(0,R))$$
for any $R>0$.

### Ray degrees

Take $v\notin B_h(C)$, and a compact angular neighborhood $U$ of $v$ on the sphere disjoint from $B_h(C)$. The set
$$P=\{x\in T:h(x)\in U\}$$
is compact: $h$ is continuous, $U$ compact and the lower bound on $|h(x)|$ bounds $|x|$. It lies strictly in $\operatorname{int}T$, since $U$ avoids boundary directions and $h(0)=0$. Thus for all sufficiently small $s>0$, $P\subset\operatorname{int}(C/s)$, using the increasing interiors and compactness. Choose $R$ with $P\subset\operatorname{int}(T\cap\overline B(0,R))$. For every $q\in U$, all preimages in $T$ of $q$ lie in both open domains, so excision gives
$$
\deg(h,\operatorname{int}(C/s),q)
=\deg(h,\operatorname{int}(T\cap\overline B(0,R)),q).
$$
If $P$ is empty, both degrees are zero instead. Homogeneity and positive scaling of source and target give
$$
\deg(h,\operatorname{int}C,s^m q)=\deg(h,\operatorname{int}(C/s),q).
$$
These equalities establish identical local ray degrees for the body and its truncated cone at every direction outside the common boundary set. Section 1 then proves $\mathcal D_h(C)=\mathcal D_h(T\cap\overline B(0,R))$. Combined with stability, this proves the predicted homogeneous assertion.

For instance, to obtain the exact exceptional cone in this case, compute the normalized image of the boundary sphere of $T$ under $\nabla V_d$ and compute degrees on the complement by the bounded preimage test above; take the polar of their union with the nonzero-degree directions. Only the leading homogeneous term and $T$ enter.

## 4. Scope

We have proved the explicit polytope finite-determinacy question and the leading-term prediction, including a precise local direction-and-degree formula and a general relative-error stability theorem. For arbitrary nonsemianalytic convex bodies with analytic gradient degenerate along directions of the tangent cone, higher-order geometry can affect the relative bound, as the example in the original paper already shows. No uniform finite-jet statement for that completely general class is asserted. The full Taylor germ and actual local body always enter the local ray formula, without any dependence on distant parts of $C$. These results use the classical Łojasiewicz inequality, ordinary degree stability/excision, and the source's local tangent-cone fact; independent mathematical checks were obtained. External review and formalization pending.
