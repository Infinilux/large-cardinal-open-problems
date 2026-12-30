# Cubic compositions versus general matrix multiplication programs

**Status:** rigorous asymptotic separation and linear comparison bounds in the fixed-gap regime, independently mathematically checked. This is a partial answer to Problems 6.3 and 6.5; the exact optimal unrestricted asymptotic rate and smallest overhead constant remain open.

Source: Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3, §6.3, Problems 6.3, 6.5, https://arxiv.org/pdf/2602.05394v3#page=46. Use the notation E_m for the optimal uniform sign-approximation error on I=[−1,−δ]∪[δ,1] achievable with at most m matrix products, and C_{2T} for the corresponding optimal error over compositions of T odd cubics. Fix δ∈(0,1) throughout.

## The results

For constants positive and dependent only on δ, as m,T→∞,

* log(1/C_{2T}) = Θ_δ(2^T);
* c_δ·5^{floor(m/4)} ≤ log(1/E_m) ≤ C_δ·2^m;
* consequently log(1/E_{2T}) / log(1/C_{2T}) → ∞ and C_{2T}/E_{2T} → ∞;
* writing T_min(m,δ) for the smallest T for which C_{2T}≤E_m, we have

  (log₂ 5)m/4 − O_δ(1) ≤ T_min(m,δ) ≤ m+O_δ(1).

In particular T_min(m,δ)=Θ_δ(m) and the cubic composition requires strictly more matrix products asymptotically than the unrestricted budget (liminf 2T_min/m≥log₂(5)/2>1). These estimates do not claim the exact leading coefficient or uniform δ-dependence.

## 1. Lower bound for cubic composition

Consider a composition of T odd cubics with final uniform error ε<1. On the positive interval [δ,1] every intermediate continuous image is an interval that cannot contain zero, since all subsequent maps are odd and fix zero. No nonzero odd cubic is constant on a nondegenerate interval, so all intervals are nondegenerate. Reflect each interval if necessary, and normalize its positive midpoint to 1; its normalized form is [1−r,1+r], where r=(b−a)/(b+a)∈(0,1). Reflection and scaling of input and output convert the stage polynomial to q(x)=A x+B x³ that maps this interval into [1−r',1+r'], where r' is the relative halfwidth of the next interval.

At x=1−r,1,1+r, each residual q(x)−1 has absolute value ≤r'. The second finite difference yields |6Br²|≤4r'. The difference at the endpoints yields |A+(3+r²)B|≤r'/r, and the central value gives |A+B−1|≤r'. Combining these,

1 ≤ r'+r'/r+(2+r²)|B| ≤ r'(1+1/r+2/r²) ≤ 4r'/r².

Thus r'≥r²/4. With r_0=(1−δ)/(1+δ), induction gives r_T≥4(r_0/4)^{2^T}. Taking final approximation error ε gives r_T≤ε, since its final positive image lies in [1−ε,1+ε]. This lower bound on ε also holds trivially when ε≥1. Therefore

C_{2T} ≥ 4(r_0/4)^{2^T}.

## 2. Upper bound for cubic composition

The cubic Newton map N(x)=(3x−x³)/2 sends [δ,1] into itself monotonically and strictly increases every x∈(0,1). Its iterates converge to 1, and

1−N(1−e)=(3e²−e³)/2 ≤ (3/2)e².

After a finite number of steps depending on δ, the largest residual e is less than 1/3. The quantity (3/2)e then contracts by squaring, which gives C_{2T}≤exp(−c_δ2^T) for all sufficiently large T. Together with §1 this gives the claimed log-scale cubic rate. We do not claim this standard Newton iteration is a novel sign approximation algorithm.

## 3. A faster unrestricted multiplication program

Let H(x)=x(15−10x²+3x⁴)/8. This odd quintic has derivative (15/8)(1−x²)^2 on [0,1]; it maps [δ,1] monotonically into itself and increases each x∈(0,1) (H(x)−x=x(1−x²)(7−3x²)/8). It is computed by three matrix products A², (A²)²=A⁴, and A times the indicated quadratic in A². Moreover,

1−H(1−e) = ∫_{1−e}^1 (15/8)(1−u²)^2 du ≤ (5/2)e³.

After a δ-dependent finite burn-in the scaled residual sqrt(5/2)e is strictly below 1 and contracts by cubing at each stage. With floor(m/3) repeated quintics this yields E_m≤exp(−c_δ3^{floor(m/3)}) for sufficiently large m.

An even faster construction uses the ninth-degree endpoint-flat polynomial H_5(x)=a∫_0^x(1−u²)^4 du, with a chosen so H_5(1)=1. On [0,1] it is strictly increasing and strictly concave in the interior, hence H_5(x)>x for 0<x<1. Its error satisfies 1−H_5(1−e)≤(16a/5)e^5, giving fifth-order contraction after a fixed burn-in. Write H_5(A)=A·P(A²) with quartic P(B)=p_4B^4+p_3B^3+p_2B²+p_1 B+p_0 I. Four products suffice: B=A², C=B², D=C(p_4 C+p_3 B), then A(D+p_2 C+p_1 B+p_0 I). Iteration now gives the stronger E_m≤exp(−c_δ5^{floor(m/4)}).

At m=2T the base 3^{2/3} exceeds 2. Consequently log(1/E_{2T}) grows at least as fast as a constant times (3^{2/3})^T while log(1/C_{2T}) is at most a constant times 2^T; their ratio tends to infinity. The ratio of errors C_{2T}/E_{2T} likewise tends to infinity. This establishes a genuine same-budget separation for every fixed gap.

## 4. Lower bound for unrestricted methods and overhead

A polynomial obtained with m matrix products has degree at most 2^m, by induction on the products. If p approximates the sign on I with error ε, its odd part p_o(x)=(p(x)−p(−x))/2 also approximates the sign with error at most ε, regardless of whether p_o itself has the same multiplication budget. For q(x)=1−p_o(x), we have q(0)=1 and |q(x)|≤ε on [δ,1]. The elementary Chebyshev extremal inequality for polynomials of degree D=2^m gives

1 ≤ ε |T_D(−(1+δ)/(1−δ))| ≤ ε ρ_δ^D,

where ρ_δ=(1+sqrt(δ))/(1−sqrt(δ))>1. Thus E_m≥exp(−(logρ_δ)2^m).

Combine the cubic lower bound and unrestricted upper bound: to have C_{2T}≤E_m, it is necessary that C'_δ2^T≥c_δ3^{floor(m/3)} even with just the quintic map. Using the strengthened construction below, the necessary inequality is C'_δ2^T≥c_δ5^{floor(m/4)}; taking base-2 logs gives the stated lower bound for T_min. Conversely the cubic upper bound beats the unrestricted lower bound once c'_δ2^T≥(logρ_δ)2^m, which holds with T=m+O_δ(1). This proves the linear-scale comparison.

Finally for T=1, equality C_2=E_2 holds for every δ: all two-product polynomials have degree≤4, a degree≤4 best uniform approximant can be made odd by averaging with its reflected negative without increasing error, and every odd cubic is computable with two products and is an admissible one-stage composition. This edge case does not contradict the asymptotic separation.

The higher-order sign iterations used here are classical in matrix function computation. In particular Amsel et al., *The Polar Express*, arXiv:2505.16932, https://arxiv.org/abs/2505.16932, Theorems 3.1 and 3.3 and Appendix B, already establish globally optimal fixed-odd-degree compositions and discuss the classical higher-order Newton–Schulz maps. The paper's Appendix F gives the cubic optimum; our bounds concern comparison with the unrestricted multiplication-budget class. No claim is made that the cubic contraction or fixed-degree compositional minimax algorithm itself is new. The comparison proof is the combination of their explicitly bounded rates with the universal cubic-stage width lower bound; we claim no novelty for the individual iteration maps.
