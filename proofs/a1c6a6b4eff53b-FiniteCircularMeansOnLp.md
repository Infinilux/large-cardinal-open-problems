# Circular finite-mean constant equal to two on complex Lp spaces

Source: Li–Zhao–Li, [A circular Dunkl–Williams constant in complex Banach spaces](https://arxiv.org/pdf/2612.38658#page=55), §7 third question. This supplies a complete classification on the classical complex L_p subclass, not all complex Banach spaces.

For 1≤q<∞ use the paper's circular mean \(M_q(u,v)=(\int_{\mathbb T}\|u+\zeta v\|^q\,dm(\zeta))^{1/q}\) and DWC,q defined using the same normalized ratio (1+r)M_q(u,v)/M_q(u,rv) for unit u,v and 0≤r≤1.

**Theorem.** If a complex L_p space, 1≤p≤∞, contains two disjointly supported unit vectors, then DWC,q(L_p)=2 iff p=2 (any finite q), or p=q=4. In one complex dimension the constant is two for all finite q.

The sufficiency at p=q=4 is the source's Corollary 6.2. In Hilbert space the means M_q(u,rv) and M_q(ru,v) are equal for unit u,v by the inner-product expression for the squared norm and Haar invariance; the triangle inequality applied to \((1+r)(u+\zeta v)=(u+r\zeta v)+(ru+\zeta v)\) proves the ratio ≤2, with equality at r=1. One complex dimension is Hilbert.

For necessity it suffices to work in the isometric disjoint-support plane ℓ_p², because DWC,q on a subspace cannot exceed the ambient constant. If DWC,q=2, the normalized function \(\int\|e^tu+\zeta e^{-t}v\|^q dm/(2\cosh t)^q\) attains its minimum at t=0 for every unit u,v; the cases t≥0 and t≤0 correspond to the ratio bound and its version exchanging u,v. Consequently the derivative at zero of the numerator must vanish whenever it exists.

For p=∞ take u=(1,0), v=(1,1). The numerator is the integral of max(|e^t+ζe^{-t}|,e^{-t})^q. At t=0 the derivative from the first branch is zero by its squared modulus e^{2t}+e^{-2t}+2Reζ; the second has derivative −q. The latter branch is strictly larger on the positive-measure arc |1+ζ|<1. The tie has measure zero, and the derivatives are bounded locally, so dominated convergence gives a strictly negative derivative, contradiction.

For finite p take u=(1,0), v=(a,(1−a^p)^{1/p}), 0<a<1. With ζ=e^{iθ} put
\[
 W=1+a^2+2a\cos\theta,\quad S=W^{p/2}+1-a^p,\quad
 \alpha=(p-2)/2,\quad\beta=q/p-1 .
\]
For fixed a in (0,1), the integrand is differentiable with uniformly bounded derivatives near t=0. Differentiating the numerator gives the necessary identity
\[
 (1-a^2)\int S^\beta W^\alpha\,dm=(1-a^p)\int S^\beta\,dm.         \tag{1}
\]
Indeed the derivative of the first coordinate's squared modulus is 2(1−a²), and the derivative of the second coordinate's p-th power is −p(1−a^p).

As a↓0, the weighted mean of W^α on the left after dividing by ∫S^β is 1+O(a²), since its linear cosine term has zero Haar mean and the nonconstant part of the weight S^β is O(a). The right-hand ratio is (1−a^p)/(1−a²). For p<2 this differs from 1 by −a^p+o(a^p), impossible. Thus either p=2 or p>2.

For p>2 expand to second order (write C=cosθ):
\[
\begin{split}
W^\alpha&=1+2\alpha a C+\alpha a^2+
2\alpha(\alpha-1)a^2C^2+O(a^3),\\
S^\beta&=2^\beta[1+(\beta p/2)aC+O(a^2)].
\end{split}
\]
Upon normalizing by the weight's integral, its second-order term alone cancels; the extra cosine cross term contributes βpα/2, and the other quadratic terms have mean α². Thus the weighted mean is \(1+(p-2)(q-2)a^2/4+o(a^2)\). Since the right ratio in (1) is 1+a²+o(a²), necessity gives
\[
 (p-2)(q-2)=4.                                                     \tag{2}
\]
In particular q>2.

Next take a↑1. The identity W=(1−a)^2+a|1+ζ|² and (2) justify the following convergence. We must have q−p>−1: otherwise β<0 and by Fatou the denominator ∫S^β diverges, whereas the numerator ∫S^βW^α is bounded by ∫W^{(q−2)/2}, which stays bounded. This would make the weighted average in (1) tend to zero, while the right ratio tends to p/2. With q−p>−1, dominated convergence applies: a≥1/2 supplies a fixed integrable power of |1+ζ| for negative exponents, and positive exponents are bounded. Write
\[
 I_s=\int_{\mathbb T}|1+\zeta|^s\,dm(\zeta)\quad(s>-1).
\]
Equation (1) at the limit gives \(I_{q-2}/I_{q-p}=p/2\).

Put t=p−2, u=q−2=4/t, and h=t/2, so u=2/h. The last identity is
\[
 \log I_u-\log I_{u-2h}=\log(1+h).                              \tag{3}
\]
The function L(s)=log I_s is strictly convex by strict Hölder, and by the elementary beta integral \(I_s/I_{s-2}=4(s-1)/s\) for s>1 (use |1+ζ|=2|cos(θ/2)| and integrate by parts). If h<1, u>2 and the monotonicity of convex secant slopes gives
\[
 L(u)-L(u-2h)\ge h[L(u)-L(u-2)]=h\log(4-2h)>\log(1+h).
\]
If h>1, the domain condition u−2h>−1 implies h<2 and u>1. The opposite secant comparison gives
\[
 L(u)-L(u-2h)\le h\log(4-2h)<\log(1+h).
\]
For the strict inequalities just used, set φ(h)=h log(4−2h)−log(1+h). It vanishes at 0 (by the limit) and 1, and
\[
 \phi''(h)=-1/(2-h)-2/(2-h)^2+1/(1+h)^2<0
\]
on (0,2). Therefore it is positive for 0<h<1 and negative for 1<h<2. Both inequalities contradict (3), forcing h=1, hence p=q=4 by (2). This completes the classification for the stated class.

This resolves the natural classical L_p subfamily of the question exactly; the general complex Banach classification is still open. External review pending.
