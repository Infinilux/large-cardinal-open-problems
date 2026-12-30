# Locally uniform classical limit of the extended Heine function

Source: S. Ahmad Ali, [An Extended Heine Function](https://arxiv.org/html/2612.34270v1#S5), Section 5, the question of a rigorous locally uniform limit as q→1. We prove the stronger limit throughout the complex slit plane Ω=C\[1,∞), not only the open unit disk.

Fix a>0, c>b>0, y=c−b, and p≥0 as in the source. Let g_q(p)=e_q(−p)e_q(−qp) and \(\widetilde B_q=g_q B_q\). Write
\[
\Phi_q(z)=\sum_{n\ge0}\frac{(q^a;q)_n}{(q;q)_n}
\frac{\widetilde B_q(b+n,y;p)}{B_q(b,y;0)}z^n
\]
initially in the unit disk, and use the source's meromorphic continuation from its positive q-binomial expansion. We prove
\[
 \Phi_q(z)\longrightarrow
 \frac{1}{B(b,y)}\int_0^1
  \frac{u^{b-1}(1-u)^{y-1}\exp[-p/(u(1-u))]}
       {(1-uz)^a}\,du
\]
uniformly on every compact subset of Ω, with the principal power. The right-hand function is the classical extended Gauss hypergeometric function in Euler-integral normalization.

## Beta convergence with a uniform dominator

For fixed t>0 and q∈(0,1) write f(s)=log(1+tq^s). Then −f'(s)>0 decreases in s. For 0≤θ<1, the product definition and the average over an initial portion of each interval give
\[
\log(-t;q)_\theta
=\sum_{j\ge0}\int_j^{j+\theta}(-f'(s))ds
\ge\theta\sum_{j\ge0}\int_j^{j+1}(-f'(s))ds
=\theta\log(1+t).
\]
Decompose a positive x=m+θ with integer m≥0. The integer factors obey 1+tq^j≥q^j(1+t), and the fractional part at t q^m is at least (1+tq^m)^θ≥q^{mθ}(1+t)^θ. Therefore
\[
 (-t;q)_x\ge q^{m(m-1)/2+m\theta}(1+t)^x .
\]
Applying this to both factors of the symmetric beta weight gives, for q≥q₀>0, a uniform constant bounds w_{x,y}(t)/t by \(C t^{x-1}/(1+t)^{x+y}\), for each fixed positive x,y. Here the factor at q/t obeys 1+q/t≥q(1+1/t), and the two q-exponential factors are at most one. This is an integrable dominator. Standard pointwise limits of q-exponentials and q-shifted factorials give
\[
 B_q(x,y;p)\to\int_0^\infty \frac{t^{x-1}}{(1+t)^{x+y}}e^{-p(t+1/t)}dt
 =e^{2p}B(x,y;p).
\]
The last identity is the ordinary change of variable u=t/(1+t), and c_q→1 is understood. Multiplying by g_q(p)→e^{-2p} proves the normalized beta limit, also for p=0.

## Weak convergence of the positive q-binomial mixing laws

The source's (P2) gives positive coefficients κ_k(y;p) with B_q(x,y;p)=Σ_k κ_k(y;p)q^{kx}; this also holds for p=0 with x,y>0. Use the finite positive measure on [0,1]
\[
 \mu_q=\sum_{k\ge0}\frac{g_q(p)\kappa_k(y;p)q^{kb}}
                              {B_q(b,y;0)}\,\delta_{q^k}.
\]
Its moments of order n≥0 are exactly \(\widetilde B_q(b+n,y;p)/ B_q(b,y;0)\), and converge by the preceding step to B(b+n,y;p)/B(b,y). These are the moments of the finite positive measure
\[
 d\mu(u)=\frac{u^{b-1}(1-u)^{y-1}\exp[-p/(u(1-u))]}{B(b,y)}\,du .
\]
The zeroth moment bounds the total masses uniformly. Polynomial approximation of every continuous function on [0,1] now shows μ_q converges weakly to μ.

The q-binomial theorem and this measure give
\[
 \Phi_q(z)=\int_{[0,1]} H_q(uz)\,d\mu_q(u),\qquad
 H_q(w)=\frac{(q^a w;q)_\infty}{(w;q)_\infty}.
\]
The identity holds by summing absolutely convergent series in the disk, and on Ω by the source's continuation or analytic continuation of the displayed integral. For q fixed, each H_q is holomorphic on Ω and uniformly bounded on each compact subset, which also gives holomorphy of the integral.

## Uniform kernel limit on complex compact sets

For any compact K⊂Ω, the set W={uz:u∈[0,1],z∈K} is compact in Ω. Uniformly for w∈W and s≥0 there is δ>0 with |1−we^{-s}|≥δ, as follows by compactness after allowing e^{-s}=0. Define h_w(s)=we^{-s}/(1−we^{-s}), whose modulus and derivative are bounded by C e^{-s} uniformly. For L=log(1/q), using logarithms continued from zero with the principal branch, the product formula gives
\[
 \log H_q(w)=\sum_{j\ge0}\int_{jL}^{(j+a)L} h_w(s)\,ds.
\]
Replacing each interval integral by aL h_w(jL) has total error O(L) uniformly: the derivative bound gives O(L² e^{-jL}) per interval and the geometric sum is O(1/L). The Riemann sum LΣ_j h_w(jL) converges uniformly to the integral by the same derivative estimate, and ∫₀∞h_w(s)ds=−log(1−w). Exponentiation therefore gives H_q(w)→(1−w)^{-a} uniformly for w∈W.

Now split the desired difference into the uniform kernel error integrated against μ_q (bounded mass), and the difference between μ_q and μ integrated against the limit kernel. The continuous function (u,z)↦(1−uz)^{-a} is uniformly continuous on [0,1]×K. A finite net of z's in K and weak convergence prove that the latter difference tends uniformly to zero, since the masses are uniformly bounded. This establishes the locally uniform limit on Ω claimed above.

Status: full answer to the classical limit direction with a larger complex domain. Source and related-keyword checks in WRS, IIS, aiXiv, Transoperability and other sources found no matching prior solution. The separate Heine transformation and minimal-order questions require their own arguments.
