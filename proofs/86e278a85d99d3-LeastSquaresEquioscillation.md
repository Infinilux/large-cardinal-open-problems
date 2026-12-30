# Least-squares matrix-sign polynomials need not equioscillate

**Status:** negative answer to Problem 6.4, with explicit exact-arithmetic counterexamples for both natural L² interpretations. Independent mathematical review passed; outside review and Lean formalization pending.

Source: N. Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop*, arXiv:2602.05394v3, §6.3, Problem 6.4, https://arxiv.org/pdf/2602.05394v3#page=46. The question asks whether the minimizer of the sign approximation problem with a given matrix-multiplication budget exhibits the same maximum-error equioscillation when the objective is changed from the supremum norm to the two-norm.

## 1. The continuous least-squares interpretation

Fix δ=1/2, two matrix-matrix multiplications, and I=[−1,−1/2]∪[1/2,1]. Consider minimizing

∫_I |p(x)−sign(x)|² dx

over polynomials evaluable with at most two matrix-matrix multiplications and arbitrary additions/scalings, starting with the identity and the input matrix.

Every such polynomial has degree at most four: initially degrees are at most one, each multiplication at most doubles the maximum degree, and additions/scalings cannot increase it. We will show that the unique least-squares minimizer over all polynomials of degree at most four belongs to the multiplication-budget class. This certifies global optimality over that class, rather than just stationary optimality in some parameterization.

By symmetry, the unique degree-at-most-four least-squares projection of the odd sign function onto this polynomial space is odd (its even part is orthogonal to the target and only increases squared error). Write p(x)=a x+b x³. The normal equations, using the positive interval [1/2,1], are

(7/24)a+(31/160)b=3/8,
(31/160)a+(127/896)b=15/64.

The coefficients come from the integrals of x²,x⁴,x⁶ and x,x³ respectively. The Gram matrix is positive definite, since x and x³ are linearly independent on the interval. Solving gives

p(x)=(8325x−4620x³)/4088.

The polynomial is evaluable using A² and A³=A²A, with two matrix products; hence it is the unique minimizer under the required budget as well.

Its positive-side residual R(x)=p(x)−1 has
R(1/2)=−503/4088 and R(1)=−383/4088.
The derivative p'(x)=(8325−13860x²)/4088 has the unique positive zero x_0=sqrt(8325/13860), inside (1/2,1), and x_0<4/5. The polynomial increases strictly to x_0 and decreases strictly thereafter, and its maximum satisfies

p(x_0)=(2/3)(8325/4088)x_0 < 4440/4088.

Therefore R(x_0)<352/4088<503/4088. Since the smallest residual on [1/2,1] occurs uniquely at x=1/2, the largest absolute error on that interval occurs uniquely at x=1/2. By odd symmetry the only extremal points on the entire domain are −1/2 and 1/2.

In particular there are only two maximum-absolute-error points, not the five alternating points required for ordinary degree-three Chebyshev equioscillation, nor the six points in the workshop's stated 2n formulation. Thus the least-squares minimizer does not satisfy that property.

## 2. Equal-weight discrete two-norm interpretation

If “ℓ²” is intended as the vector norm of residuals on a finite equal-weight sample instead, take the six sample points S={±1/2,±3/4,±1}. The degree-at-most-four least-squares fit is unique, because evaluation on six distinct points is injective on that space. Symmetry again makes it odd cubic.

The three positive-point residuals are orthogonal to (2,3,4) and (8,27,64), precisely the positive-point evaluation vectors of x and x³ up to scalars. The common orthogonal complement is spanned by u=(14,−16,5). Since e=p−1, and p evaluations are in the span of the two vectors, its residual is minus the orthogonal projection of (1,1,1) onto u:

e=−(u·(1,1,1))/(u·u)·u=−u/159.

The corresponding polynomial is

p(x)=(1006x−544x³)/477.

It is again feasible using two matrix multiplications and globally optimal. Its positive sampled residual vector is (−14,16,−5)/159, so absolute maximum on the sample occurs exactly at ±3/4. It cannot equioscillate.

This discrete example also fails equioscillation if one evaluates the error over the full domain I after minimizing the discrete objective. The cubic has a unique positive-side maximum at sqrt(503/816)∈(1/2,1). The residual there is at least that at 3/4, namely 16/159, while the two endpoint residuals are negative with absolute values at most 14/159. Strict monotonicity on either side of the critical point means there is exactly one maximum-absolute-error point on the positive interval and, by odd symmetry, one on the negative interval.

This answers the open question in the negative under either interpretation of the two-norm. The counterexamples retain the matrix multiplication constraint itself; they are not just comparisons to an unrestricted least-squares problem with an infeasible minimizer.
