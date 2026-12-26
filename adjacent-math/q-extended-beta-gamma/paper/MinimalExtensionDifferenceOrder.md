# Minimal order of the extension-parameter q-difference equation

Source: S. Ahmad Ali, [A symmetric q-extended beta function and its gamma companion](https://arxiv.org/html/2612.28506v1#S5), the question of minimal order of (3.22) in the extension parameter. For fixed 0<q<1 and real x,y, consider f(p)=B_q(x,y;p) on p>0. Here an annihilating operator of order r is a nonzero sum Σ_{j=0}^r c_j(p)f(q^jp), with real rational coefficients c_j(p), identically zero (clear denominators for polynomial coefficients). We determine its least order.

**Theorem.** For x,y>0 the order is two exactly when x−y∈Z, and three otherwise. More generally for all real x,y:
* If x,y are both nonintegral and x+y is a nonpositive integer, the order is one for x−y∈Z and two otherwise.
* In all remaining cases the order is two for x−y∈Z and three otherwise.

The case x−y∈Z with both nonintegral and nonpositive integral sum consists of pairs of nonintegral half-integers. We do not here address the separate equation in the first argument x.

## Upper bounds

Put z=(1−q)p, K(u)=1/(-u;q)_∞ and use the source's moment notation. Its Theorem 3.12 already gives the upper bound three for all real x,y. If y=x+m for integer m≥0, the weight is
\[
 w_{x,y}(t)=w_{y,y}(t)\prod_{j=0}^{m-1}(1+q^{x+j+1}/t).
\]
Thus the function is a linear combination of finitely many negative moments of the diagonal (y,y). In the diagonal case the moment symmetry m_k=q^k m_{−k} and (3.18) successively express m₂ in terms of m₀,m₁, then m_{k+2} for k≥1 in terms of lower moments. Since the coefficient of m_{k+2} is q^k z≠0, every integer moment lies in the rational-function span of m₀,m₁. The source's diagonal moment system shows this span is stable under p↦qp. Three iterates of f must be dependent, proving order ≤2 (swap x and y if necessary).

Now assume x+y=−n with integer n≥0. Write
\[
 H_x(t)=t^{-x}\frac{\theta(-t/q^x;q)}{\theta(-t;q)},\qquad
 w_{x,y}(t)=t^x H_x(t)\prod_{j=1}^{n}(1+q^{-x-j}t).
\]
The H function is positive, bounded continuous, and q-periodic multiplicatively (see [connection note](ExactConnectionFormulaAtZero.md)). Put
\[
 J_\lambda(z)=\int_0^\infty t^{\lambda-1}H_x(t)K(zt)K(zq/t)\,dt .
\]
Then f is a linear combination of J_λ for λ∈x+Z. Changing t to qt, and using K(qv)=(1+v)K(v), gives
\[
 q^\lambda(J_\lambda+zJ_{\lambda+1})=J_\lambda+qzJ_{\lambda-1}.
\]
For instance apply the substitution to J_\lambda+qzJ_{\lambda-1}; the factor 1+z/t cancels the transformed denominator in K(z/t). The extension shift itself gives
\[
 J_\lambda(qz)=(1+qz^2)J_\lambda(z)+z(J_{\lambda+1}(z)+qJ_{\lambda-1}(z)).
\]
These express all moments with λ∈x+Z in terms of two adjacent ones and show that the span is stable under the extension shift. If x is a nonintegral half-integer, the theta shift identity gives H_{-x}=q^x H_x and H_x(q/t)=q^{-x}H_{-x}(t)=H_x(t). Hence J_{1/2}=q^{1/2}J_{-1/2}, and the moment span over rational functions of z collapses to one dimension (since ±1/2 are adjacent members of x+Z). This proves the stated exceptional upper bounds.

## Endpoint expansion lemma

Let H>0 be continuous and q-periodic multiplicatively, c,δ>0, and define
\[
 I_\lambda(z)=\int_0^\delta t^{\lambda-1}H(t)K(cz/t)\,dt .
\]
Write k_j=(-1)^j/(q;q)_j and, for s≠0, define
\[
 M_s(b)=\frac{\int_{qb}^{b}t^{s-1}H(t)\,dt}{1-q^s}.
\]
For s>0 this is the integral from 0 to b (sum multiplicative periods); for s<0 it is minus the integral from b to infinity. It has scaling M_s(qb)=q^s M_s(b).

If λ is not a nonnegative integer, let m=floor λ for λ>0, and m=−1 for λ<0. Subtract the Taylor terms through m (if any) and substitute t=czu. Extending the resulting remainder integral to infinity and expanding the tail on t>δ gives the exact formula for cz<δ:
\[
 I_\lambda(z)=\sum_{j\ge0}k_j(cz)^j M_{\lambda-j}(\delta)
 +(cz)^\lambda \int_0^\infty
 u^{\lambda-1}H(czu)\Big[K(1/u)-\sum_{j=0}^m k_j u^{-j}\Big]\,du.      \tag{1}
\]
The correction from the removed tail is precisely M_{\lambda-j}(δ) for j>m, by its negative-integral description. The series converges for cz<δ; the integral converges by the same tail estimates as in the connection formula. The coefficient of z^λ is q-periodic, bounded, and strictly nonzero: it is positive for λ<0, and for positive noninteger λ its strict sign is that of the Taylor remainder of K, namely (−1)^{m+1}. To verify that sign, K is the product of Laplace transforms of independent positive scaled exponential random variables with summable means, hence the Laplace transform of a finite positive random variable that is almost surely nonzero. Its successive derivatives have strict alternating signs for positive argument and the Taylor remainder does too.

For λ=m≥0 an integer, split at t=2cz. The portion below 2cz is (cz)^m times a bounded periodic function. On the upper portion expand K in its Taylor series; for j≠m the integrals are M_{m-j}(δ)−M_{m-j}(2cz), with the second term contributing z^m times a periodic coefficient. The sum of these lower terms converges uniformly on a multiplicative period: for j>m, the bound |M_{m-j}(2cz)|≤||H||∞(2cz)^{m-j}/(j−m) gives geometric decay after multiplication by (cz)^j. The j=m integral gives
\[
 k_m(cz)^m\left[-\bar H\log z+\text{bounded periodic function}\right],\qquad
 \bar H=\frac{\int_q^1H(t)\,dt/t}{\log(1/q)}>0 .
\]
Indeed in logarithmic coordinates H has a constant mean plus a zero-mean periodic function with bounded periodic primitive. We obtain an analytic power-series part, a q-periodic z^m part, and a log term of nonzero coefficient −k_m c^m \bar H.

## Applying the lemma to the beta endpoints

Write the left endpoint weight as
\[
 w_{x,y}(t)=t^x H_x(t)P_{x,y}(t),\qquad
 P_{x,y}(t)=\frac{(-q^yt;q)_\infty}{(-t/q^x;q)_\infty},
\]
where P is analytic at zero and P(0)=1. Choose δ>0 sufficiently small for its expansion and δ<√q; decompose the integral into the left tail t<δ, the symmetric right tail t>q/δ, and the compact middle. The right tail is the left one with x,y exchanged by t↦q/t. The middle is analytic in z near zero. In the left tail expand P_{x,y}(t)K(zt) through t^L, say with coefficients a_l(z) analytic in z and a₀=1, and use the preceding lemma with c=q, λ=x+l. The remainder has t^{L+1} times an analytic bounded factor and, for any desired N, its integral has N+1 continuous derivatives in z≥0 near zero when L is large enough. Indeed differentiating K(qz/t) j times costs at most a constant times t^{-j}; its derivatives of any fixed order are bounded on v≥0 by its finite moments at zero, and taking x+L>N makes the resulting t power integrable. The remaining factor and its finite derivatives are bounded on the small rectangle. Taylor's theorem therefore bounds the integrated remainder by its ordinary degree-N polynomial plus O(z^{N+1}).

Consequently, along a fixed q-orbit z=q^k z₀, we have to every finite order expansions consisting only of ordinary nonnegative integer powers, the two tail power families z^{x+l},z^{y+l}, and resonant log terms at nonnegative integer tail exponents, with the q-periodic coefficients constant on the orbit. The smallest exponent of a noninteger tail is nonzero with the strict coefficient of (1). A negative integer tail has a nonzero leading pure-power coefficient and its first possible log term comes from the first λ≥0. An integral nonnegative tail's leading log coefficient is nonzero. Equal endpoints have the same leading coefficient and add, rather than cancel. The ordinary constant term for noninteger endpoints (or for one positive integral endpoint and one noninteger endpoint) is the finite-part beta integral
\[
 c_q\operatorname{FP}\int_0^\infty w_{x,y}(t)\,\frac{dt}{t}
 =\frac{\Gamma_q(x)\Gamma_q(y)}{\Gamma_q(x+y)}.                        \tag{2}
\]
Here the finite part at endpoints is defined by subtracting the finitely many nonintegrable local powers and replacing their integrals by M_{x+l}(δ) (and the symmetric counterpart). In the stated cases no λ=0 occurs, so this is regular. To justify (2), the resulting integrals and M terms give a local meromorphic continuation of the positive-parameter beta integral in both parameters; on overlapping subtraction domains the definitions agree by the M identities. They coincide with the displayed beta quotient when x,y>0 by the source's Lemma 2.2 and hence throughout their common regular parameter domain by meromorphic continuation. This is also exactly the ordinary constant term of the just-derived expansions: the j=0 coefficients recover that finite part, while only noninteger powers or positive integer log/power tails occur separately.

## Indicial lower bound

Suppose a nonzero annihilator of order r has polynomial coefficients. Divide all its coefficients by their common smallest power of z, so its indicial polynomial Q(T)=Σ_{j=0}^r c_j(0)T^j is nonzero. Along any q-orbit a first exponent β in a power family distinct modulo integers from all other families, with nonzero coefficient, forces Q(q^β)=0 by comparing that exponent. The same holds for the first log term at an integral exponent β, even in the ordinary-power family, because lower power terms produce no log. If the first term in its family is A log z+B at exponent zero (A≠0), comparing log and then constant forces both Q(1)=0 and Q'(1)=0: the shift log(q^jz) introduces j log q. These comparisons are legitimate in the expansions to arbitrary finite order, since distinct powers and logarithms form independent asymptotic scales along each orbit.

### Both noninteger

The two tail families give roots q^x,q^y when their exponents differ modulo integers; if they coincide, at least the strictly nonzero smallest tail coefficient gives one root. At x=y, the two equal tails reinforce, so the leading coefficient remains nonzero. By (2), the ordinary constant term is nonzero precisely unless x+y∈Z_{\le0}; when nonzero it adds the distinct root 1. This proves three or two lower bounds in the usual cases, two in the nonpositive integral sum case with nonintegral difference, and at least one (by positivity of f) in its half-integer exception. Together with the upper bounds this proves all both-noninteger cases.

### One integer, one noninteger

Write x for the integer. The y-tail forces root q^y, separate from the integer family. If x>0, its leading log term forces q^x and (2) supplies root 1, since Γ_q(x+y) has no real pole and the numerator is finite nonzero. If x<0, the most negative integer exponent x gives root q^x. The first log at exponent zero comes from a_{−x}(0); this is nonzero, because the q-binomial formula gives
\[
 a_l(0)=(q^{x+y};q)_l(-q^{-x})^l/(q;q)_l
\]
and q^{x+y} is not an integral power of q. Thus 1 is a further root. If x=0, the integer family begins A log z+B with A nonzero, giving a double root at 1 as above, and q^y is distinct. In all three cases r≥3.

### Both integers

The upper bound two holds by the integer difference. Let m=min(x,y). For m>0, the ordinary constant term is positive and the first tail log is nonzero (equal tails add), giving roots 1 and q^m. For m=0 the first log forces a double root at 1. For m<0 the smallest endpoint power is nonzero and forces q^m. If x+y>0, just one endpoint is negative and the coefficient at its first log (exponent zero) is a_{−m}(0)≠0 since q^{x+y}∈(0,1). This forces 1 as well.

If x+y≤0, the weight is a Laurent polynomial with positive coefficients supported on λ=x,x+1,…,−y, by the exceptional-sum product above and the constant H_x for integral x. We may use H=1 in the J_λ integrals, absorbing its positive constant into coefficients. For integer λ≥0, the two ends give their earliest log at exponent λ, with respective coefficients −k_λ q^λ and −q^λ k_λ: the left follows immediately from the λ tail, and at the right substitute t↦q/t so the power is −λ, then the first log arises from the coefficient k_λ z^λ of K(zt). Their signs agree and are nonzero. For negative λ the symmetry J_λ=q^λ J_{−λ} gives the same conclusion at |λ|. Hence the smallest log exponent r₀=min{|λ|:x≤λ≤−y} is nonnegative; all contributors with this exponent have the same sign and positive weights, so this log cannot cancel. It forces the additional root q^{r₀}, distinct from q^m for m<0. This proves r≥2 in the final case and completes the theorem.

Status: complete extension-parameter order classification, based on the source's proved moment identities and endpoint asymptotics; external review pending. The argument-parameter order (3.23) remains a separate question.
