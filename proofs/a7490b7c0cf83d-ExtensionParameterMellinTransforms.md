# Mellin transforms of the symmetric q-extended beta and gamma functions

Source: S. Ahmad Ali, [A symmetric q-extended beta function and its gamma companion](https://arxiv.org/html/2612.28506v2#S5), Section 5, the open direction of transforms in the extension parameter. We give exact Mellin transforms of the gamma companion, the auxiliary two-parameter beta integral, and the symmetric one-parameter beta integral.

Fix 0<q<1, c_q=(1−q)/log(1/q), and use the source's ordinary q-Gamma Γ_q and its weight w_{x,y}. Write K(u)=1/(-u;q)_∞, so e_q(-w)=K((1−q)w). Let Γ without subscript be the ordinary gamma.

## Kernel transform

For Re s>0 define J(s)=Γ(s)Γ(1−s)/Γ_q(1−s), taking removable values at positive integers. Then
    ∫₀∞ u^{s−1}K(u)du = (1−q)^s J(s).                (1)

For real s>0 this follows by sending the second parameter y→∞ in the source's Ramanujan integral (1.3): its numerator (-q^{s+y}u;q)_∞ decreases to one. For any fixed y₀>0 the corresponding integrand at y₀ is integrable and dominates all later ones, so dominated convergence applies. The product definition gives Γ_q(y)/Γ_q(s+y)→(1−q)^s. The same equality for complex s follows by analyticity on Re s>0; K decays faster than all powers at infinity by its product and is bounded near zero. In particular the apparent poles at real positive integers in the expression are removable.

## Gamma companion

For any real x and Re s>max(0,−x),
\[
\int_0^\infty p^{s-1}\Gamma_q(x;p)\,dp
=c_q\,\frac{[\Gamma(s)\Gamma(1-s)]^2\Gamma_q(x+s)}
{\Gamma_q(s)\Gamma_q(1-s)^2}.                      \tag{2}
\]

Indeed the defining equation (4.2) is
\[
\Gamma_q(x;p)=\frac{c_q}{(1-q)^x}\int_0^\infty
 w_{x,\infty}(t) K((1-q)^2p/t)\,\frac{dt}{t}.
\]
For real s>max(0,−x), Tonelli and u=(1−q)^2p/t give an inner factor (1−q)^{-2s}t^s times (1). Next, in the source's Askey–Roy integral (1.4) take its parameters c=s, b=x+s>0, a→∞. The same dominated convergence argument applies, since t^{s−1} times the weight with any fixed a>0 is integrable. We obtain
\[
\int_0^\infty t^{s-1}w_{x,\infty}(t)\,dt
=(1-q)^{x+s}
 \frac{\Gamma(s)\Gamma(1-s)\Gamma_q(x+s)}
 {\Gamma_q(s)\Gamma_q(1-s)} .
\]
Combining the factors proves (2), the powers of (1−q) cancelling. Absolute integrability throughout the stated half-plane follows by the real positive calculation at Re s; the complex formula follows by analyticity. At fixed positive s, the limit q→1 of the right expression where the ordinary meromorphic factors are finite is Γ(s)Γ(x+s), the classical Mellin transform, extended at the removable values.

## Two extension parameters

For x,y>0 define, on −x<Re c<y,
\[
R(c;x,y)=\frac{\Gamma(c)\Gamma(1-c)\Gamma_q(y-c)\Gamma_q(x+c)}
{\Gamma_q(c)\Gamma_q(1-c)\Gamma_q(x+y)} .
\]
This equals ∫₀∞ t^{c-1}w_{x,y}(t)dt by (1.4) with a=y−c,b=x+c, first for real c, then by analytic continuation on the strip. At integral c use removable values; the representation in the strip is regular.

With u,v complex, Re u>0, Re v>0 and −x<Re(v−u)<y, the auxiliary beta B_q(x,y;r,s) from (4.10) satisfies
\[
 \int_0^\infty\int_0^\infty
 r^{u-1}s^{v-1} B_q(x,y;r,s)\,dr\,ds
 = c_q q^{-v}J(u)J(v)R(v-u;x,y).                 \tag{3}
\]
The kernel is K((1−q)rt)K((1−q)sq/t). For real u,v in the strip, use Tonelli and (1) separately in r and s. The first transform equals t^{-u}J(u), the second (t/q)^v J(v). Integrating the remaining weight proves (3); the complex argument is justified by absolute integrability at the real parts.

## Symmetric beta: Mellin–Barnes transform

For x,y>0 and Re h>0,
\[
\int_0^\infty p^{h-1}B_q(x,y;p)\,dp
=\frac{c_q}{2\pi i}\int_{\Re u=\Re h/2}
q^{u-h}J(u)J(h-u)R(h-2u;x,y)\,du.              \tag{4}
\]
Use Mellin inversion of the first K kernel at c=Re h/2>0 and integrate the other one by (1); at fixed t the two factors are t^{-u}J(u) and (t/q)^{h-u}J(h-u). Their product integrates against the weight to the indicated R.

For detail on inversion and exchanges: at a fixed vertical line with Re u>0, J(u) decays exponentially as |Im u|→∞ by Γ(u)Γ(1−u)=π/sin(πu) and the boundedness of 1/Γ_q(1−u) there (from its convergent infinite product). Thus inversion for K is absolutely convergent. The absolute majorant for exchanging the p and t integrals with inversion is a constant times |J(u)| times the real (Re h−c)-moment of the second K, which contributes t^{Re h-c}; the first factor contributes t^{-c}, so the remaining t power is zero. The weight is integrable by x,y>0. Also |R(h−2u;x,y)|≤R(0;x,y) on the proposed line, and J(h-u) has exponential decay there. This proves absolute convergence of (4) and validates the formula for complex h.

These are exact transform formulas with explicit domains, not a general claim about every possible integral transform or the paper's independent minimal-order and Macdonald-function questions. Status: complete Mellin-transform direction as formulated; external review and priority not established. Source and related-keyword checks in WRS, IIS, aiXiv and Transoperability found no matching solution.
