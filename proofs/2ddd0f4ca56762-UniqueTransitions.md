# A unique reflected-curvature transition for every fixed Chebyshev index

Candidate answer to the persistence/uniqueness clause of Alexander Eydelzon, *Concavity, Inflection Points, and Asymptotic Geometry of Chebyshev Lebesgue Functions*, [arXiv:2612.40222v1, §12.1](https://arxiv.org/html/2612.40222v1#S12.SS1). The source proves persistence for sufficiently large indices and computer-certifies a finite range. We prove the unique transition for **every index** by elementary monotonicity. The other explicit open question, the exact ceiling formula for the location of the transition, remains unresolved.

Use the source's h=π/(2n), θ_k=(2k−1)h, x_k=cos θ_k, and p_k equal to the Lebesgue function on [x_{k+1},x_k]. Let D(k)=sin³θ_k p_k''(x_k), P_r=Σ_{m=1}^r cot(mh), Q_r=Σ_{m=1}^r cot²(mh), with empty sums zero.

**Theorem.** For each integer j≥1, among the admissible integers n≥2j+1, there is exactly one threshold n_j such that D(n−j)>0 if and only if n≥n_j. More precisely for n>2j+1 the normalized quantity
    (h D(n−j))/cos((2j+1)h)
is strictly increasing in n.

## 1. Exact normalized curvature

Write q=2j+1. At n=q, the central-index formula of the source's §3.2 gives D(n−j)=−(n²−1)/3<0. For n>q we have qh<π/2. By source Proposition 3.1,
    D(n−j)=cos(qh) U−sin(qh)(V+(n²−1)/3),
    U=P_j+P_{n−j−1}−P_{2j},
    V=Q_{2j}−Q_j−Q_{n−1}+Q_{n−j−1}.
Use cot((n−l)h)=tan(lh). Define, for h∈(0,π/(2q)),
    u_m=h cot(mh),   v_l=h tan(lh),   A=tan(qh)/h,
    B=π²/12−h²/3+Σ_{m=j+1}^{2j}u_m²−Σ_{l=1}^j v_l²,
    R(h)=Σ_{m=j+1}^{2j}u_m+Σ_{l=1}^j v_l+A B.
Since nh=π/2, the exact identity becomes
    F_n:=hD(n−j)/cos(qh) = hP_{n−1}−R(h).

The term hP_{n−1} strictly increases through the integers n: for fixed m the derivative of h cot(mh) is (sin t cos t−t)/sin²t<0 where t=mh∈(0,π/2), so decreasing h increases each previously present term, and the new term is positive. Consequently it is enough to prove R'(h)>0 in the range in question (for j=1 it suffices to take h≤π/8 corresponding to n≥4).

## 2. Uniform derivative estimates

For t=mh∈(0,π/2), tan t≥t gives
    0≤u_m≤1/m,    u'_m≥−mh.
Indeed the last inequality is equivalent to t cos²t≤sin t cos t. Also lh<π/4 for l≤j, hence convexity of tangent on [0,π/4] yields tan(lh)≤(4/π)lh and sec²(lh)≤2. In particular
    0≤v_l≤(4/π)lh²,   0≤v'_l≤(4/π+2)lh,
    2v_l v'_l≤9 l² h³,
using π>3 for the last inequality. For each m=j+r (1≤r≤j), pair with l=j+1−r; then (m+l)h=qh<π/2, so cot(mh)>tan(lh). This proves the squared-sum difference in B is positive. As h≤π/(2q),
    B≥(π²/12)(1−1/q²)>0.
Using u_m u'_m≥−h from the separate bounds above, differentiation gives
    −B'≤h C,  C=2/3+2j+9h²Σ_{l=1}^j l².

For the A term, A≥q and
    A'/A=(1/h)(2qh/sin(2qh)−1)≥(2/3)q²h.
Here Euler's product sin y/y=∏_{k≥1}(1−y²/(kπ)²), valid for 0<y<π, gives y/sin y≥1+y²/6 by multiplying the positive inverse factors (use Σk^{-2}=π²/6). Apply this with y=2qh. Alternatively this is the standard elementary sharpened sinc inequality.

## 3. Strict increase of R and hence persistence

If j≥2, use Σ l²=j(j+1)q/6, h²≤π²/(4q²) and π²<10 to obtain
    C≤2/3+2j+(15/4)j(j+1)/q≤2/3+17j/4,
where (j+1)/q≤3/5. And π²>9 yields
    (2/3)q²B ≥ π²(q²−1)/18 > (q²−1)/2 = 2j(j+1).
Thus (2/3)q²B−C > 2j²−9j/4−2/3 > j when j≥2. Using Σ u'_m≥−h j(3j+1)/2 and Σ v'_l≥0, we conclude
    R'≥−h j(3j+1)/2 + A h[(2/3)q²B−C]
       > h[−j(3j+1)/2+qj]=h j(j+1)/2>0.

For j=1, q=3, h≤π/8. The trigonometric bounds yield u₂'+v₁'≥−2h+2h=0, since v₁'=tan h+h sec²h≥2h. The squared-sum difference remains nonnegative, so B≥5π²/64. Also C≤8/3+9π²/64. Therefore
    (2/3)q²B−C ≥ 21π²/64−8/3 > 0,
and again R'(h)>0.

As n increases through its admissible integers above q, h decreases, so both increasing hP_{n−1} and decreasing R(h) make F_n strictly increasing. For fixed j, the source's Theorem 4.1 gives hD(n−j)=log n−K_j+o(1)→+∞ and cos(qh)→1. Together with the negative central value at n=q, this proves existence of a unique transition from nonpositive to positive and persistence at every subsequent integer n.

## Scope and provenance

The exact reflected curvature identity, center sign and limiting positive behavior are cited from the 2026 paper. The derivative inequalities remove its dependence on a sufficiently-large-j condition or finite numerical certification. No estimate separating its E_j=e^{K_j} from integers is claimed, so the exact ceiling identity is still separate. The cited Białas-Cież–De Marchi–Suder arXiv:2605.23299v2 numerical thresholds and optimal-node question do not provide this monotonicity proof. Source-specific live WRS research and answer indexes, TruReTuring, Transoperability, Omega, ordinary searches and the public arXiv version were checked without locating an identical proof; some ancillary checks are ongoing. Candidate proof pending external review.
