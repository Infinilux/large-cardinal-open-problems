# Exact near-zero connection formula for the q-extended gamma companion

Source: S. Ahmad Ali, [A symmetric q-extended beta function and its gamma companion](https://arxiv.org/html/2612.28506v2#S5), Section 5. The formal analytic solution in (4.11) does not specify the additional solution necessary for the actual integral. We determine it for all real parameters (including integer resonances), and show that the connection coefficient for a noninteger parameter is genuinely log periodic.

Fix 0<q<1, set a=q^x, z=(1−q)^2p, C_x=c_q/(1−q)^x and K(v)=1/(-v;q)_∞. Write
\[
F_x(z)=\Gamma_q(x;z/(1-q)^2)
=C_x\int_0^\infty w_{x,\infty}(t)K(z/t)\frac{dt}{t}.
\]
Equation (4.7) gives w_{x,∞}(qt)=(t+a)w_{x,∞}(t). Set
\[
H_x(t)=t^{-x}w_{x,\infty}(t)(-t/a;q)_\infty
=t^{-x}\frac{\theta(-t/a;q)}{\theta(-t;q)},\qquad
\theta(v;q)=(v;q)_\infty(q/v;q)_\infty.
\]
Then H_x(qt)=H_x(t). For real x this is a strictly positive continuous bounded function on t>0, as follows by restricting it to one compact multiplicative period [q,1]. It is also analytic in x and locally uniformly bounded on that fundamental period for complex parameters.

## Nonresonant formula

If x is real and nonintegral, define the two convergent series for 0<z<a:
\[
A_x(z)=\sum_{n=0}^\infty\frac{(z/a)^n}{(q;q)_n(q/a;q)_n},\qquad
U_x(z)=z^x\sum_{n=0}^\infty\frac{(z/a)^n}{(q;q)_n(aq;q)_n}.
\]
For x>0 put m=floor(x), and for x<0 put m=−1. Write k_j=(-1)^j/(q;q)_j and R_m(v)=K(v)−Σ_{j=0}^m k_jv^j, with an empty sum when m=−1. The connection coefficient
\[
B_x(z)=C_x\int_0^\infty u^{x-1}H_x(zu)R_m(1/u)\,du             \tag{1}
\]
is well defined, continuous for z>0, and B_x(qz)=B_x(z). Indeed as u→∞ the Taylor remainder is O(u^{-m-1}), for m≥0, and for m=−1 it is O(1); near u=0 the remainder is O(u^{-m}) for m≥0, and K(1/u) decays faster than every power when m=−1. Together with boundedness of H_x these supply an absolutely integrable majorant, since m<x<m+1 for positive x and x<0 otherwise. Periodicity follows from that of H_x.

**Connection formula.** For 0<z<a,
\[
 F_x(z)=\Gamma_q(x)A_x(z)+B_x(z)U_x(z).                          \tag{2}
\]

The recurrence operator in (4.5) is Lf=(a−z)f(z)−(1+a)f(qz)+f(q²z). Substitution of each series proves LA_x=LU_x=0: the coefficient denominator for the analytic exponent is (1−q^n)(a−q^n), while for exponent x it is a(1−q^n)(1−a q^n). Their Casoratian W(z)=A_x(z)U_x(qz)−A_x(qz)U_x(z) satisfies W(qz)=(a−z)W(z) and W(z)~(a−1)z^x as z↓0. It is nonzero throughout 0<z<a, since any zero would propagate down its q-orbit. Thus every solution can be expressed at z and qz in this basis, and comparison at qz and q²z shows both coefficients are constant along each q-orbit. In particular the integral F_x has such coefficients.

For x>0, F_x(z)→Γ_q(x) by dominated convergence in the defining integral. Since A_x→1 and U_x→0 as z approaches zero on each q-orbit, the first coefficient must be Γ_q(x). To determine the second coefficient, subtract the Taylor polynomial P_m(z) obtained by integrating Σ_{j≤m}k_j(z/t)^j. Its moments converge since x>m, by the expression for H_x. The remainder equals
\[
\frac{F_x(z)-P_m(z)}{z^x}
=C_x\int_0^\infty
 \frac{u^{x-1}H_x(zu)R_m(1/u)}{(-zu/a;q)_\infty}\,du.          \tag{3}
\]
This is the substitution t=zu. The remainder is O(z^x) by the preceding majorant; therefore comparing the coefficients through degree m in LF_x=0 proves P_m is exactly the first m+1 terms of Γ_q(x)A_x. Along z=q^k z₀ the H factor in (3) is H_x(z₀u), and the extra reciprocal product tends to one and is bounded by one. Dominated convergence shows the limit of (3) equals B_x(z₀). On the other hand the analytic basis tail after m terms is O(z^{m+1}), and U_x(z)/z^x→1. Consequently the second coefficient is B_x(z₀). This proves (2) for x>0.

For real x<0 use the same substitution without Taylor subtraction; F_x(q^k z₀)/(q^k z₀)^x tends to B_x(z₀) by dominated convergence. This determines the second coefficient, because the analytic basis divided by z^x tends to zero. To identify the first coefficient, fix 0<z<1. In the connected complex domain Re x<log_q z and |Im x|<π/log(1/q), with integral x removed, the identity
\[
 F_x(z)U_x(qz)-F_x(qz)U_x(z)=\Gamma_q(x)W(z)
\]
is holomorphic in x. Here the integral has locally uniform convergence by boundedness of H_x on its fundamental period, reciprocal products at both tails, and the bound |t^x|=t^{Re x}; in the indicated strip one may use a smaller closed substrip around the real axis if needed to stay uniformly away from zeros of the product (-t/a;q)_∞. Explicitly it suffices to take |Im x|<π/(2log(1/q)), where each factor 1+tq^j/a has modulus at least 1 and supplies polynomial decay at large t. The series denominators have no zeros outside the excluded integers in this strip, and converge locally uniformly since z<|a|. The identity holds on the nonempty positive real subinterval, hence extends to the whole connected punctured strip. It identifies the first coefficient for negative noninteger x as Γ_q(x). For z≥1 still below a, use a sufficiently small point on its q-orbit and the coefficient recurrence to reach z. This completes the proof.

## Integer resonance by explicit finite parts

For any integer x=M, formula (2) has a finite-part limit specified without an unknown solution. For M≥0 use the meromorphic continuation of (1) to a neighborhood of M:
\[
\begin{split}
B_x(z)=C_x\Big\{&
 \int_0^1 u^{x-1}H_x(zu)R_{M-1}(1/u)\,du\\
&+\int_1^\infty u^{x-1}H_x(zu)
 [R_{M-1}(1/u)-k_M u^{-M}]\,du\\
&+k_M \frac{\int_1^{1/q}u^{x-M-1}H_x(zu)\,du}
 {1-q^{M-x}}\Big\}.                                           \tag{4}
\end{split}
\]
The first two integrals are locally holomorphic near M by the same small- and large-u bounds for |Re x−M|<1 (when M=0 the first integrand has superpower decay). In the last term the geometric series is obtained by splitting [1,∞) into multiplicative periods [q^{-j},q^{-j-1}] and using H_x(qt)=H_x(t). Hence (4) agrees with (1) for M−1<x<M (also for −1<x<0 when M=0), and extends it meromorphically, with at most a simple pole. On the other side of M, the same formula is consistent with subtracting one more Taylor term: its contribution on (0,1) equals the negative continuation of the corresponding integral on (1,∞) by the same periodic geometric-series identity. For M<0, the original unsubtracted integral (1) is already holomorphic in x near M.

For sufficiently small fixed 0<z<q^M, the basis series are meromorphic in x near M, with at most simple poles from the single possible vanishing factor of their denominators; this follows by multiplying out that factor and using uniform convergence for |z/a|<1 locally. The ordinary Γ_q is also meromorphic by its product. Thus the exact value at the integer is
\[
F_M(z)=\operatorname{FP}_{x=M}
 \bigl[\Gamma_q(x)A_x(z)+B_x(z)U_x(z)\bigr],                  \tag{5}
\]
where FP denotes the constant term in the Laurent expansion. The apparent poles cancel because the original integral is holomorphic there and agrees on noninteger parameters. All ingredients in (5) are explicit convergent series, convergent integrals, or their indicated finite parts; no unknown F is needed.

For M≥1 the periodic function H_M is the constant q^{-M(M+1)/2}, by the theta shift identity. The residue R_B of (4) at M is −C_M k_M H_M, nonzero: the derivative of the denominator at M is log q, whereas the numerator's logarithmic-length factor is log(1/q). The corresponding pole in Γ_q(x)A_x(z) cancels the R_B U_M(z) pole. In particular (5) includes the derivative term R_B ∂_x U_x(z)|_{x=M}, whose logarithmic contribution is R_B U_M(z) log z. This identifies the resonant log term, not merely a formal series. The finite-part expression also covers M=0 (H₀=1) and negative integers.

## The periodic coefficient is genuinely nonconstant

For noninteger real x, H_x cannot be constant: the theta quotient above has, on approaching t=−1 from the upper half plane in the slit domain, a pole in its denominator and a nonzero numerator (since q^{-x} is not an integral power of q). A constant H_x would give a quotient proportional to t^x, bounded near that point, contradiction by analytic continuation.

Let L=log(1/q), ω_j=2πj/L, and h_j be the Fourier coefficients of the continuous L-periodic function H_x(e^t). The corresponding coefficients b_j of B_x(e^t) obtained by Fubini in (1) are
\[
 b_j=C_x h_j K^*(-x-i\omega_j),\qquad
 K^*(s)=(1-q)^s\frac{\Gamma(s)\Gamma(1-s)}{\Gamma_q(1-s)}.
\]
To see this, shifting the logarithmic argument by log u contributes u^{iω_j}; substitute v=1/u in the integral. For x<0 this is the original Mellin integral of K. For positive noninteger x, subtracting its Taylor polynomial at zero and integrating over the full half-line in the strip −m−1<Re s<−m gives precisely its meromorphic continuation. Indeed split at v=1: the integration of each subtracted monomial on [1,∞) gives the analytic continuation of its integral on [0,1) with the opposite sign. Formula (1) of the companion [Mellin note](ExtensionParameterMellinTransforms.md) proves the displayed K^*. For s=−x−iω_j this expression never vanishes: the classical gamma factors have no zeros or poles at these nonintegral real parts, and Γ_q(1+x+iω_j) has no pole nor zero for noninteger x. Therefore a nonzero coefficient h_j with j≠0 (which exists by continuity and nonconstancy) gives a nonzero b_j. Thus B_x is genuinely log periodic, and replacing it by a constant would not represent the integral.

This supplies the actual connection formula, additional solution, and resonant prescription near zero for every real x. The independent question of comparison with other q-Macdonald normalizations is not claimed settled. External review and priority remain pending.


## Relation to the standard first-kind q-Macdonald function

For a nonintegral real x write a=q^x, s₀=2√(z/a), and d_ν=(q^{ν+1};q)_∞/(q;q)_∞. The modified first-kind q-Bessel notation of Rogov, [Integral representations of the q-Bessel-Macdonald functions](https://arxiv.org/abs/math/0010170), Definition 2.1 with δ=2 and the unscaled argument s₀, uses
\[
 I_\nu^{(1)}(s_0;q)=d_\nu(s_0/2)^\nu
 \sum_{n\ge0}\frac{(s_0^2/4)^n}{(q;q)_n(q^{\nu+1};q)_n}.
\]
Thus (2) yields the precise comparison
\[
 z^{-x/2}F_x(z)=
 \frac{\Gamma_q(x)a^{-x/2}}{d_{-x}}I_{-x}^{(1)}(s_0;q)
 +\frac{a^{x/2}B_x(z)}{d_x}I_x^{(1)}(s_0;q).
\]
Here 0<z<a, and at integer x the explicit finite-part prescription above supplies the resonant version. All factors relating the powers and the basic-hypergeometric arguments are included.

In Rogov's Definition 2.3 (2.13), using the base change in its notation (replace that author's q² by our q and use the corresponding unscaled Bessel argument), the first-kind q-Macdonald function is a constant-in-argument combination k_- I_{-x}^{(1)}+k_+ I_x^{(1)}, with the prescribed nonzero coefficient k_- at nonresonant parameters. Our comparison coefficient of I_{-x}^{(1)} is a nonzero constant, whereas the coefficient of I_x^{(1)} is provably nonconstant and q-periodic in z. The nonzero Casoratian on each q-orbit proves that this integral is not a constant multiple of that standard q-Macdonald function. Indeed even allowing a q-periodic multiplier would force it to be constant by comparing the first coefficients. Equivalently, subtract the fixed multiple \(\Gamma_q(x)a^{-x/2}/(d_{-x}k_-)\) of that q-Macdonald function; the remainder is an explicitly given q-periodic multiple of I_x^{(1)}. This comparison is with the named standard normalization and is not a claim about every other possible nonstandard q-Macdonald analogue.

## Minimal order of the gamma companion

As a further consequence, its own published equation (4.5) has minimal order two for every real x over rational coefficients in z. Use the indicial argument and endpoint expansion in [MinimalExtensionDifferenceOrder.md](MinimalExtensionDifferenceOrder.md), now with a single tail and analytic factor \(1/(-t/q^x;q)_\infty\). For noninteger x, the nonzero constant Γ_q(x) and the nonzero z^x branch force distinct roots 1,q^x. For positive integral x the constant and z^x log z do likewise. At x=0 the leading log term forces a double root 1. At negative integral x the first z^x power is nonzero, and the first logarithm at exponent zero is nonzero because the t^{-x} coefficient of the displayed reciprocal product is nonzero (its q-binomial Taylor coefficients are (-q^{-x})^j/(q;q)_j). These two terms force distinct roots q^x,1. Thus the order is never one and the published order-two equation is minimal.
