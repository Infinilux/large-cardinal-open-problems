# A sharp local-degree alternative for a guiding function on a manifold with boundary

Source: Nguyen Nhat Huy and Doan Quang Tien, [Degree theory and its applications: zeros of continuous maps under a boundary sign condition](https://arxiv.org/abs/2612.41146), Question 9 (p. 64). Let $M$ be a compact smooth $n$-manifold with boundary, $n\ge1$. Let $\Phi:M\to\mathbb R$ be smooth with its only critical point $o\in\partial M$. Let $X$ be any continuous tangent vector field on $M$ with $d\Phi(X)\le0$ on $\partial M$. The question asks for a Theorem B type alternative and a replacement for the index $(-1)^n$.

We give an exact local replacement, and prove its sharpness for every possible value of $X(o)$. No global convexity, orientability or nondegeneracy of the critical point is needed.

## 1. Local data and the exceptional set

Choose a smooth Riemannian metric, a boundary coordinate chart around $o$ with coordinates $x\in\mathbb R^n_+=\{x_n\ge0\}$ centered at $0$, and a smooth orthonormal frame $E$ for $TM$ there. Identify vectors in $T_oM$ with their frame components $v$. Write $g(x)$ for the components of $\nabla\Phi$ in that frame. Use a sufficiently small closed coordinate half-ball $D_\delta$ about $0$, including its flat boundary and its hemispherical part. Its Euclidean interior is denoted $D_\delta^\circ$.

Let
$$
L=\{\lim_{j\to\infty}g(x_j)/|g(x_j)|: x_j\in\partial M\setminus\{o\},\ x_j\to o\},
\qquad
A=\{v:\langle v,u\rangle\le0\ \forall u\in L\}.
$$
The condition defining $A$ is vacuous if the limiting-direction set is empty (e.g. a discrete boundary in dimension one).

For $v\in A\setminus\{0\}$ define
$$
\kappa_\Phi(v)=(-1)^n\deg(g,D_\delta^\circ,\epsilon v)
$$
using the oriented coordinates and an orientation-compatible frame, for sufficiently small $\epsilon>0$. This ordinary Brouwer degree is well defined and independent of further small changes of $\delta,\epsilon$. On the spherical boundary $g$ is bounded away from zero. On the flat boundary there cannot be a sequence of points tending to $o$ with $g(x_j)=\epsilon_jv$, $\epsilon_j\downarrow0$: its limiting direction would be $v/|v|\in L$, contradicting $v\in A$. Compactness excludes any other sequence of such solutions. Thus the specified target remains off the boundary image for all sufficiently small positive $\epsilon$, proving stability in $\epsilon$. Zeros with that target must approach $o$ as $\epsilon\downarrow0$, so changing the small half-ball does not affect the degree by excision.

We will show:

* Every admissible $X$ either has a zero in $M$, or its value $v=X(o)$ satisfies $v\in A\setminus\{0\}$ and $\kappa_\Phi(v)=0$.
* Conversely **each** $v\in A\setminus\{0\}$ with $\kappa_\Phi(v)=0$ is attained at $o$ by an admissible field with no zeros anywhere in $M$.
* For any admissible field nonzero on the boundary, the total interior index is $\kappa_\Phi(X(o))$. Here total index means the relative index of the section of $TM$ on the compact manifold with nonvanishing boundary values; for isolated zeros it is the sum of the usual local Brouwer indices.

This is an exact exceptional set $\{v\in A\setminus\{0\}:\kappa_\Phi(v)=0\}$ determined by the local germ of the guiding gradient on the half-space chart. The index formula below also shows invariance under changes of frame/coordinates, and independence of the auxiliary metric when interpreted intrinsically for admissible fields with a specified nonzero value.

## 2. The total index only depends on the local gradient and origin value

If $X(o)=0$, the existence alternative already holds. Otherwise denote it by $v$ in the chosen frame. Necessarily $v\in A$ by the sign condition at nearby boundary points, dividing by $|g|$ and using continuity.

Assume first that $X$ is nonzero on $\partial M$. Choose $\delta$ small enough that $\langle X(x),E(x)v\rangle>0$ throughout the half-ball in the Riemannian metric, and a continuous cutoff $\rho$ equal to 1 in a smaller half-ball and zero outside the interior chart neighborhood. Let
$$Y_\epsilon=-\nabla\Phi+\epsilon\rho Ev.$$
The expression involving $E$ is defined only on the chart where the cutoff is supported and set to zero elsewhere. For $\epsilon>0$ consider the section homotopy $H_s=(1-s)X+sY_\epsilon$. It has no zeros on $\partial M$. At $o$ this follows since the values are positive multiples of $v$. Away from $o$, for $s<1$ a zero with $s>0$ would give after taking the inner product with $X$:
$$
s\langle\nabla\Phi,X\rangle=(1-s)|X|^2+s\epsilon\rho\langle Ev,X\rangle>0,
$$
contradicting the boundary sign. The case $s=0$ uses the assumed nonvanishing. For $s=1$, if $\rho=0$ then $Y_\epsilon=-\nabla\Phi\ne0$ away from $o$; if $\rho>0$, the right-hand expression is again strictly positive, yielding the same contradiction. Hence the index of $X$ equals that of $Y_\epsilon$, by homotopy invariance of the index of a section with no boundary zeros.

For small enough $\epsilon$, all zeros of $Y_\epsilon$ lie in the region where $\rho=1$: on its compact complement, the gradient has a strictly positive minimum length, while the perturbation is bounded by $\epsilon|v|$. All index is therefore contained in the local half-ball, where its component map is $-g(x)+\epsilon v$ near all zeros. Excision and the degree transformation under negation give
$$I(X)=I(Y_\epsilon)=\deg(-g+\epsilon v,D_\delta^\circ,0)=(-1)^n\deg(g,D_\delta^\circ,\epsilon v)=\kappa_\Phi(v).$$
A nonzero field has zero total index (empty zero set). This gives the asserted necessary condition. Local signs and the total index are meaningful also for nonorientable $M$: the tangent bundle's orientation local system is the manifold orientation local system, so local indices defined using coordinates for both domain and tangent vectors agree on overlaps. Equivalently use the usual index theory for sections with compact zero set in the interior; this argument only computes index in one coordinate chart.

If $X$ has a boundary zero other than $o$ but $v\ne0$, the perturbation $X-\eta\nabla\Phi$ for $\eta>0$ has strictly negative $d\Phi$ on the boundary away from $o$ and is nonzero at $o$. It still takes value $v$ there, so its total interior index is the same $\kappa_\Phi(v)$; this is an origin-sensitive perturbation analog of the index formula in the source.

## 3. Realizability and sharpness

Fix $v\in A\setminus\{0\}$. On the flat part of the chart near $o$ define a local vector-valued function
$$
K(x)=v-\max\{\langle v,u(x)\rangle,0\}u(x),\qquad
u(x)=g(x)/|g(x)|,\quad x\ne0,
$$
and set $K(0)=v$. The positive part tends to zero as $x\to0$ along the flat boundary: otherwise extract a limiting unit gradient direction violating $v\in A$. Thus $K$ is continuous, $g\cdot K\le0$ there, and in a sufficiently small neighborhood $K$ is nonzero with $K\cdot v>0$. Extend it continuously into the local half-ball (e.g. keep its boundary-coordinate values constant in the normal coordinate; shrink the half-ball as needed). Denote the resulting local field by $EK$.

With the same cutoff construction, set $Z=\chi EK+(1-\chi)(-\nabla\Phi)$, where $\chi=1$ near $o$ and vanishes beyond the local half-ball. On the flat boundary where $\chi=1$, it equals the nonzero $EK$ with nonpositive directional derivative. Where $\chi<1$ and $x\ne o$, the derivative is strictly negative because of the negative-gradient term. Thus $Z$ is admissible, nonzero on the boundary, equals $v$ at $o$ and equals the nonzero negative gradient outside the local half-ball. The index formula in Section 2 gives $I(Z)=\kappa_\Phi(v)$. All zeros are in the half-ball.

If $\kappa_\Phi(v)=0$, the normalized component map of $Z$ on the entire boundary of that half-ball (flat and spherical parts) has degree zero. The closed half-ball is homeomorphic to a closed $n$-ball. For $n\ge2$, a degree-zero map $S^{n-1}\to S^{n-1}$ is nullhomotopic, hence extends to an $S^{n-1}$-valued map on the ball. For $n=1$, degree zero means its two endpoint values have the same sign, giving the same extension conclusion. Extend also the positive length of the boundary components to a positive continuous function (extend its logarithm and exponentiate). Multiplying gives a zero-free component field on the half-ball agreeing exactly with $Z$ on its whole boundary. Replace $Z$ inside by this field, and keep $Z$ elsewhere. The result is globally continuous, zero-free, has the original boundary values (thus retains the sign condition), and takes value $v$ at $o$. This proves sharpness.

The same construction of $Z$ also shows that every admissible $v\ne0$ is realized by a field nonzero on the boundary, even when its total index is nonzero. Its intrinsic index therefore identifies $\kappa_\Phi(v)$ independently of the choice of chart and metric.

## 4. Interpretation

In the standard smooth convex Euclidean case $\Phi(x)=|x|^2/2$, the local gradient is $g(x)=x$; its degree at $\epsilon v$ is 1 for inward directions and 0 for outward directions. The boundary limiting directions force $v$ to be normal to the smooth boundary; thus the formula reduces precisely to the $(-1)^n$-or-zero alternatives in the source. For arbitrary guiding functions the local ray degree, rather than a universal Euler number, is the correct replacement. In fact $\kappa_\Phi$ is locally constant on $A\setminus\{0\}$: a neighborhood of a fixed direction $v/|v|$ misses the compact set of limiting gradient directions $L$, so one small half-ball and target length work simultaneously for nearby directions. Degree is then locally constant. It is also invariant under positive rescaling. Since $A$ is a closed convex cone, its nonzero part is path connected unless $A$ is a one-dimensional linear subspace (or is trivial); thus this criterion takes at most two index values.

If $\Phi$ has a nondegenerate critical point at $o$ on the smooth boundary, choose coordinates whose differential at $o$ is orthonormal and write $H$ for the invertible symmetric Hessian matrix. Let $\nu_{\mathrm{in}}$ be the inward unit normal. Then $L$ consists of unit vectors in $H(T_o\partial M)$ (by the first-order expansion along the smooth boundary), so $A=\{aH^{-1}\nu_{\mathrm{in}}:a\in\mathbb R\}$. For $v=aH^{-1}\nu_{\mathrm{in}}\ne0$, the inverse function theorem gives the unique local solution $g^{-1}(\epsilon v)=\epsilon H^{-1}v+o(\epsilon)$, whose inward coordinate has the sign of $a$ because $\langle\nu_{\mathrm{in}},H^{-1}v\rangle=a\langle\nu_{\mathrm{in}},H^{-2}\nu_{\mathrm{in}}\rangle$. Thus $\kappa_\Phi(v)=(-1)^n\operatorname{sgn}\det H$ if $a>0$ and $0$ if $a<0$. This recovers the source's smooth convex quadratic case and allows a negative or positive nondegenerate Hessian index in general.

The proof uses only standard section-index homotopy/excision, local Brouwer degree and the degree classification of sphere maps. It gives a sharp alternative for the general smooth manifold stated in Question 9, including degenerate boundary critical points. Independently checked; no new assertion of priority for the standard topological ingredients. External review and formalization pending.
