# The intermediate Hölder–Zygmund regime of Fréchet stability

Source: J. M. Almira, [On Hyers–Ulam–Rassias stability of Fréchet's functional equation](https://arxiv.org/pdf/2612.39565#page=11), Remark 5.2. We solve both questions for the natural homogeneous finite-difference Hölder–Zygmund definition, with the distinction from inhomogeneous global boundedness stated explicitly.

Let I⊂R be an open interval, m=n+1≥2, 0<p<1, s=mp, and let f:I→R be arbitrary, without measurability or local boundedness assumptions. Assume
\[
 |\Delta_h^m f(x)|\le \varepsilon h^s
\]
for h>0 and x,x+mh∈I. Then:
1. There are a generalized polynomial P on R of degree at most m−1 and a continuous g:I→R with f=P|_I+g and |\Delta_h^m g(x)|≤εh^s.
2. For all h_i>0 with x,x+Σ h_i∈I,
\[
 |\Delta_{h_1}\cdots\Delta_{h_m} f(x)|
 \le C_{m,p}\varepsilon\prod_{i=1}^m h_i^p .
\]
In particular g is in the homogeneous Hölder–Zygmund class of order s under its m-th-difference characterization (m>s), and is locally in the usual inhomogeneous class. On finite-length intervals g is also globally bounded; no such bound can be demanded on R.

## 1. Continuous functions on dense cosets

Put D=Z[1/2], the additive group of dyadic rationals. For each coset c∈R/D, we first construct a continuous extension g_c on I of the restriction f to c∩I.

Choose a representative b for c, use grids b+2^{-k}Z, and on each elementary grid interval interpolate f by the polynomial of degree <m at the first m successive grid nodes starting at its left endpoint. On any fixed compact subinterval of I, all interpolation nodes remain within I for sufficiently large k. Pieces agree at their shared grid endpoints because m≥2, so the interpolant S_k is continuous there.

The interpolants are locally uniformly Cauchy. On a coarse cell with mesh 2^{-k}, consider the array of fine-grid values (mesh h=2^{-k-1}) indexed 0,…,2m−1 starting at the coarse left endpoint, enlarging the compact subinterval slightly inside I if necessary. Subtract the coarse polynomial. The differences at the m even indices vanish, and each consecutive m-th difference on the fine array has bound εh^s because such differences of the polynomial are zero. The linear map from arrays to their m even-index values and all consecutive m-th differences is injective: an array with zero m-th differences is the restriction of a polynomial of degree <m on integer indices, and m distinct zeros force that polynomial to be zero. Finite-dimensional equivalence of norms then bounds all fine-array errors by C_m ε h^s. On each of the two fine cells inside the coarse cell the interpolating polynomial of the fine errors therefore has sup norm at most a further fixed factor C_m εh^s (ordinary interpolation on m fixed unit-spaced nodes). The relevant fine nodes lie in this array. Thus
\[
 \|S_{k+1}-S_k\|_{\infty,J}\le C_m\varepsilon 2^{-ks}
\]
on each fixed compact J inside I, for all sufficiently large k. Summability gives a continuous local uniform limit. Every point of c∩I belongs to some grid and all finer grids, so the limit matches f there. Uniqueness on the dense coset ensures the local limits combine consistently into g_c.

## 2. A single continuous remainder, with exactly the same unmixed differences

Fix y∈I and cosets c,d. Choose x_i∈c with x_i→y and h_i>0 in d with h_i→0; for large i all x_i+jh_i lie in I. Continuity of the individual g_{c+jd} and the hypothesis give
\[
 \sum_{j=0}^m(-1)^{m-j}\binom mj g_{c+jd}(y)=0 .
\]
Thus for each y the function c↦g_c(y) on the quotient group has vanishing m-th pure differences in every direction.

Now fix actual x,h>0 with x,x+mh∈I, where x denotes the initial real point (it need not be positive), and write c=x+D,d=h+D. For each integer N choose x_i∈Nc tending to x and positive h_i∈Nd tending to h. Passing to the limit in the original inequality proves
\[
 \left|\sum_{j=0}^m(-1)^{m-j}\binom mj
 g_{N(c+jd)}(x+jh)\right|\le\varepsilon h^s.
\]
The expression in absolute value, as a function of N∈Z, is a polynomial sequence of degree <m: each summand has zero m-th differences in N by the quotient-group property just proved. A polynomial bounded on all integers is constant. Compare N=1 and N=0. At N=1 each evaluated point belongs to the relevant coset c+jd, so the value equals Δ_h^m f(x). At N=0 it equals Δ_h^m g_0(x), where 0 is the coset D. Thus the two differences agree exactly. Set g=g_0 and P_I=f−g. Then Δ_h^m P_I(x)=0 for all admissible increments. The same holds for negative increments by reversal.

For completeness, this local generalized polynomial extends to R without a regularity assumption. Fix x₀∈I. For any z∈R the restriction t↦P_I(x₀+t(z−x₀)) on the rational t in a neighborhood of zero agrees with a unique ordinary polynomial of degree <m: on every sufficiently fine rational grid its m-th differences vanish, so the values are polynomial, and the grid polynomials agree by taking common denominator refinements. Concretely choose m distinct rational anchors in the interval of admissible t; any other admissible rational point and the anchors belong to a common grid and determine the same polynomial. Define P(z) as that polynomial's evaluation at t=1. If z∈I the same argument includes t=1 and gives P(z)=P_I(z). For any z,h∈R, the sum of the m-th difference of these ordinary polynomials for z+jh, evaluated at t, is identically zero: for sufficiently small positive rational t all arguments x₀+t(z+jh−x₀) lie in I and their increment is th, where the local equation holds. Since the sum is a polynomial in t vanishing at infinitely many rational t, it vanishes at t=1. Hence Δ_h^m P(z)=0 on R, and P is a generalized polynomial of degree ≤m−1. Its mixed m-th differences vanish by the equivalence of Fréchet's pure and mixed difference equations (the Djoković identity, also used in the source).

This proves the decomposition with the exact original bound for g.

## 3. Mixed bound for the continuous remainder

Fix any proposed mixed difference; rescale its whole interval [x,x+H] to [0,1], where H=Σ h_i, and put a_i=h_i/H, E=εH^s. Write g now for the rescaled continuous function. Its pure m-th difference modulus on intervals of length O(δ) is at most C_m Eδ^s. We derive a dyadic smoothing decomposition using Whitney's polynomial approximation theorem (the same theorem used in the source).

For δ=2^{-k} and each center jδ in [0,1], take an ordinary polynomial p_{k,j} of degree <m approximating g on
    J_{k,j}=[jδ−3δ,jδ+3δ]∩[0,1]
with uniform error ≤C_m Eδ^s, by Whitney's theorem. Choose a smooth partition of unity ψ_{k,j} subordinate to mesh neighborhoods of radius δ, for instance a fixed nonnegative bump positive on [−1/2,1/2] and supported in (−1,1), translated and scaled, divided by the sum. On [0,1] the denominator is bounded below and boundedly many terms overlap, so derivatives of order ℓ≤m are bounded by C_mδ^{-ℓ}. Set S_k=Σ_j ψ_{k,j}p_{k,j}; then ||S_k−g||∞≤C_mEδ^s.

Whenever the corresponding two neighboring-level partition factors or their derivatives are nonzero at x, the supporting enlarged intervals of both p_{k,j} and p_{k+1,l} contain [x−δ/2,x+δ/2]∩[0,1], of length ≥δ/2. On that common interval the polynomial difference is bounded by C_mEδ^s; rescaling polynomials of degree <m to a fixed-size interval (finite-dimensional norm equivalence, or Markov's inequality) gives derivative bounds of order ℓ at x of C_mEδ^{s−ℓ}. Using
\[
 S_{k+1}-S_k=\sum_{j,l}\psi_{k,j}\psi_{k+1,l}(p_{k+1,l}-p_{k,j})
\]
and the product rule, we get sup derivative bounds C_mEδ^{s−ℓ} for ℓ≤m on [0,1]. Take S_{−1} to be a single Whitney polynomial on [0,1]; S_0−S_{−1} satisfies the same bounds at scale 1 by the same argument. The uniform convergence gives g=S_{−1}+Σ_{k≥−1}(S_{k+1}−S_k).

The polynomial S_{−1} has zero mixed m-th difference. For a smooth increment V at scale δ the bound
\[
 |\Delta_{a_1}\cdots\Delta_{a_m} V(0)|\le C_m E\delta^s\prod_i\min(1,a_i/\delta)
\]
follows by representing each difference whose step is ≤δ as an integral of the corresponding derivative, bounding each other difference by twice the sup norm, and applying the derivative bound at the order of the small-step set. Every evaluation stays in [0,1] because Σ a_i=1. Divide by ∏a_i^p and use s=mp: each scale factor is
\[
 \prod_i\frac{\min(1,a_i/\delta)}{(a_i/\delta)^p}.
\]
All factors ≤1, so keep just the factor of any fixed index i. As δ runs over dyadic scales, the sum of this factor is uniformly bounded using the two geometric tails, (a_i/δ)^{1−p} for a_i≤δ, and (a_i/δ)^{−p} for a_i≥δ. The sum is bounded by a constant depending only on p (and the one initial increment at scale 1). Hence the mixed difference of g is bounded by C_{m,p}E∏a_i^p. Returning to original steps gives the claimed product bound, since H^s(∏a_i^p)=∏h_i^p. The polynomial P has zero mixed m-th difference, so f obeys the same bound.

## 4. Global Hölder–Zygmund terminology

The continuous g just constructed satisfies the exact homogeneous finite-difference estimate on I, which is the natural class for this stability question. On finite-length I, g is bounded too: take increasing compact intervals exhausting I and containing m fixed distinct anchors. Whitney produces degree-<m approximating polynomials with uniform error bounded by C_mε|I|^s. Their values at the anchors are uniformly bounded, so their coefficients are uniformly bounded by finite-dimensional interpolation, and hence g is bounded on I. On all compact subintervals the ordinary inhomogeneous Hölder–Zygmund norms are finite.

If the phrase “Hölder–Zygmund space” instead requires the global inhomogeneous bounded norm on an unbounded interval, the decomposition with globally bounded g is in general false: the source's Proposition 5.1(iv) already gives f(x)=x_+^s on R satisfying the mixed bound but at unbounded uniform distance from every generalized polynomial. This distinguishes the intended intermediate smoothness characterization from an incompatible global bounded-distance interpretation.

Status: the two explicit questions are addressed, with interval and function-class conventions fully specified. Source and related-keyword searches in WRS, IIS, Luminary, TruReTuring, aiXiv and Transoperability did not find a matching prior answer; external review pending.
