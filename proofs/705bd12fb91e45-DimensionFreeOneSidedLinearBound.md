# A dimension-free optimal-order one-sided comparison of DWC and CNJ

Source: Li–Zhao–Li, [A circular Dunkl-Williams constant in complex Banach spaces](https://arxiv.org/pdf/2612.38658#page=55), §7 second question. We obtain one sharp asymptotic direction:
\[
 \boxed{DWC(X)-2\le144(C_{NJ}(X)-1)}
\]
for all nonzero complex Banach spaces. The linear power cannot be improved to little-o on this side. A dimension-independent explicit bound in the converse direction is not established here.

Write δ=C_{NJ}(X)−1. The definition of the von Neumann–Jordan constant, and the same parallelogram estimate with x+y,x−y in place of x,y, imply
\[
 \big|\|x+y\|^2+\|x-y\|^2-2(\|x\|^2+\|y\|^2)\big|
 \le 2\delta(\|x\|^2+\|y\|^2).
\]
Indeed the lower ratio is at least 1/(1+δ)≥1−δ. Both constants are determined by at most two-dimensional complex spans, so it suffices to compare norms in complex dimension two, with dimension one already Hilbert.

## Approximation by a Hermitian quadratic form

Choose a complex Auerbach basis of a plane and the Euclidean norm |z| on its two coordinates. Put P(z)=||z||². The Auerbach inequalities give |z|²/2≤P(z)≤2|z|². Let F be the restriction of P to the Euclidean unit sphere S³, with average A, and let
    KF(x)=average over y∈S³ of P(x+y)
for |x|=1. By symmetry and the preceding near-parallelogram identity,
    ||KF−F−A||∞≤4δ.

We compute this spherical integral. Fix x and parameterize w=(x+y)/|x+y| on the hemisphere with Re⟨x,w⟩≥0. If α is the angle of w from x in the real sphere, y has angle 2α; the real S³ area Jacobian is 8cos²α, and |x+y|²=4cos²α. Thus, because F is even, the expression equals its full-sphere integral against kernel 16(Re⟨x,w⟩)⁴. F is invariant under multiplication by a complex unit scalar. Averaging the phase of w replaces the kernel by 6|⟨x,w⟩|⁴, since the average of cos⁴ of a uniform angle is 3/8.

Under the standard Bloch-sphere map, the phase quotient of the Euclidean complex unit sphere carries the uniform measure on S² and \(|\langle x,w\rangle|^2=(1+n\cdot m)/2\) for the respective sphere points n,m. Thus the kernel on S² is
\[
 \tfrac32(1+n\cdot m)^2=2+3(n\cdot m)+P_2(n\cdot m),
\]
where P₂(t)=(3t²−1)/2. With normalized Haar measure on S², the integral operators with kernels 1, 3(n·m), 5P₂(n·m) are the orthogonal projections Π₀,Π₁,Π₂ onto the degrees zero, one and two spherical harmonics respectively, by the elementary spherical addition formula (or directly the second and fourth sphere moments). Hence
    KF=2A+Π₁F+(1/5)Π₂F.
Write h=F+A−KF, ||h||∞≤4δ. Then Π₂h=(4/5)Π₂F and
    F−A−Π₁F=h+(1/4)Π₂h.
Since |P₂(t)|≤1 on [−1,1], ||Π₂||_{∞→∞}≤5, so ||F−A−Π₁F||∞≤9δ. The function A+Π₁F on the Bloch sphere is an affine linear function of n, which is exactly the restriction of some Hermitian quadratic form Q(z) to the complex Euclidean unit sphere (the Bloch coordinate functions correspond to the three traceless Hermitian Pauli matrices). Homogeneity now gives
    |P(z)−Q(z)|≤9δ|z|²≤18δP(z).
For δ≤1/36, Q is positive definite. The squared norms P,Q are within factors 1±18δ, and after rescaling one of the norms the norm-comparison estimate preceding the source's §5 gives
\[
 DWC(X)\le 2\,\frac{1+18\delta}{1-18\delta}.
\]
Thus DWC(X)−2≤144δ for δ≤1/36. For larger δ the global bound DWC≤9/4 is already stronger than the claimed estimate. Since every complex plane in X satisfies it with the original δ and every ratio involves only its two generating vectors, it holds on all of X.

## Linear order cannot be improved

For small ε>0 on C² use
\[
 N_\varepsilon(z)=\max(|z|_2,(1+\varepsilon)|z_1|).
\]
The norm lies between |z|₂ and (1+ε)|z|₂, giving δ=C_{NJ}(N_ε)−1≤(1+ε)^2−1=O(ε). Take fixed positive τ=σ=1/2 and set θ=π/4+τ√ε, r=1−σ√ε. The Euclidean unit vectors u=(cosθ,sinθ), v=(sinθ,−cosθ) are orthogonal and are N_ε-unit vectors for all sufficiently small ε. With a=cosθ,b=sinθ, their circular maximum for radius s is
\[
 M_s=\max\{\sqrt{1+s^2},(1+\varepsilon)(a+sb)\}.
\]
At s=1 and s=r the second branch is strictly larger for sufficiently small ε. For r this follows by expansion:
\[
 (1+\varepsilon)(a+rb)-\sqrt{1+r^2}
 =\sqrt2\,\varepsilon\,[1-\tau^2/2-\sigma\tau/2-\sigma^2/8+o(1)]>0;
\]
the bracket tends to 23/32. At s=1 the analogous bracket is 1−τ²/2>0. The ratio therefore yields
\[
 DWC(N_\varepsilon)-2\ge
 \frac{(1-r)(b-a)}{a+rb}
 =\tau\sigma\,\varepsilon+o(\varepsilon).
\]
Together with δ≤O(ε) and the proven uniform upper bound, this gives δ comparable to ε and DWC−2 bounded below by a positive multiple of δ along this family. Thus no universal o(C_{NJ}−1) bound for DWC−2 is possible. This proves the optimal asymptotic order on this direction of the explicit comparison question.

Status: one direction proved with optimal order, the opposite-direction quantitative bound is not supplied. External review pending.
