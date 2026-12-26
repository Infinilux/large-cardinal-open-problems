# Vector Matkowski contractions on C(K): exact almost-P-space classification

Source: Çevik, [Vector metrics with values in pre-Riesz spaces II: operator and nonlinear contractions, and the limits of scalarisation](https://arxiv.org/abs/2612.38010), Problem 7.1. We give a complete classification for real C(K), plus sufficient conditions and negative examples outside that subclass. The arbitrary Archimedean pre-Riesz case remains open.

The problem asks for ordered vector spaces E such that, in every complete E-valued vector metric space, every contractive map T satisfying d(Tx,Ty)≤φ(d(x,y)) for a monotone φ:E_+→E_+ with φ^n(w)↓0 for all w∈E_+ has a fixed point. As usual the decreasing iterate sequence begins at n=0, so φ≤id. Completeness and convergence refer to the decreasing-order-bound definitions of the source.

**Theorem.** For a nonempty compact Hausdorff space K, this universal fixed-point property holds for E=C(K) with pointwise order iff K is an almost P-space, meaning each nonempty Gδ subset of K has nonempty interior.

## Sufficiency from order-to-gauge convergence

Suppose first that for each principal ideal E_u, every decreasing sequence to zero (with infimum zero in E) in E_u tends to zero in its order-unit gauge. This holds in particular for finite-dimensional ordered spaces with closed pointed cone, and for coordinate direct sums R^(I), since each principal ideal is finite dimensional. In C(K) it is enough to have the analogous condition for the global unit 1.

Take x_n=T^n x₀ and w=d(x₀,Tx₀). If w=0 we already have a fixed point. Otherwise d(x_n,x_{n+1})≤φ^n(w), by induction. We show that the orbit is relatively-uniform Cauchy in the gauge of w (or of the unit in C(K)). Fix ε>0 and, writing u=w or 1 as appropriate, choose an integer N such that φ^N(2εu)≤εu by the decreasing-iterate hypothesis and gauge convergence. Since each of the finitely many consecutive step distances far enough along the orbit is at most εu/N, for all sufficiently large n,

    d(x_n,x_{n+j})≤εu for 0≤j≤N.

Induct on k to obtain d(x_n,x_{n+kN})≤2εu: the induction step uses
    d(x_n,x_{n+(k+1)N})
    ≤d(x_n,x_{n+N})+d(T^N x_n,T^N x_{n+kN})
    ≤εu+φ^N(2εu)≤2εu.
Adding at most N residual steps gives a bound 3εu for arbitrary later indices. Since ε was arbitrary, the sequence is relatively-uniform Cauchy with a single regulator u and hence order-Cauchy (choose a decreasing sequence of scalar multiples of u). Completeness gives an order-limit x*. The inequality φ≤id implies nonexpansiveness in the ordered distance, so T x_n→Tx*. Since x_{n+1} also tends to x*, uniqueness of order-metric limits (Archimedeanness and the triangle inequality) gives Tx*=x*. This proves sufficiency.

If K is an almost P-space, every nonnegative decreasing-to-zero sequence f_n in C(K) converges in sup norm. Otherwise, for some ε>0 the compact nested sets {f_n≥ε} are all nonempty; their intersection F is nonempty and is a Gδ, since each is a zero set of a continuous function. By the almost-P property F has nonempty interior. Compact Hausdorff normality supplies a nonzero continuous function g≥0 supported in that interior with g≤ε. Then g≤f_n for every n, contradicting infimum zero in C(K). Sup norm is the order-unit gauge at 1, so the preceding result applies.

## Necessity: counterexample for every compact K which is not almost P

When K is not almost P, fix a nonempty Gδ subset with empty interior, which can be taken closed if necessary: a nonempty Gδ contains a nonempty closed zero set, by choosing a point and continuous functions vanishing there and positive off its successive open neighborhoods, summing with small positive coefficients. This closed zero set has empty interior. Write it F={a=0} for a nonnegative continuous a, so the positive set of a is dense. Since F is nonempty and has empty interior, a takes arbitrarily small positive values. Choose strictly decreasing positive attained values r_n→0 and put
    v_n=(1−a/r_n)_+.
Then v_n are continuous nonnegative, v_n↓0 in the order of C(K): off F they eventually vanish, and any continuous nonnegative common lower bound vanishing off the nowhere dense F is zero. They are all equal to one on F. Also v_n is not bounded above by any finite multiple of v_{n+1}, by evaluating at a point with a=r_{n+1}.

On X=N put d(n,m)=Σ_{i=min(n,m)}^{max(n,m)−1}v_i. This is a C(K)-valued vector metric by the additive path-distance formula, positivity (v_i=1 on F), symmetry and the triangle inequality. T(n)=n+1 has no fixed point.

For x∈C(K)_+ define the integer P(x)=floor(min_{t∈F}x(t)) and N(x)=min{i:v_i≤x}, or infinity if no such i. Put

    φ(x)=x∧(P(x)v_{N(x)+1})

where the second factor is zero when N(x)=∞. This is monotone: as x increases, P increases and N decreases (so v_{N+1} increases), and the pointwise minimum preserves order. It satisfies φ(x)≤x. If d(n,m)≤x with n<m, evaluation on F implies P(x)≥m−n and v_n≤x implies N(x)≤n. Every term of the shifted distance d(n+1,m+1) is at most v_{N(x)+1}; hence shifted distance≤P(x)v_{N(x)+1}. It is also ≤d(n,m) because the v's decrease. Therefore d(Tn,Tm)≤φ(d(n,m)) for all n,m.

For finite N=N(x), φ(x)≤P(x)v_{N+1}, which cannot dominate v_N, by the strict support witness just described. Thus N(φ(x))≥N+1 or is infinite; P(φ(x))≤P(x). By induction φ^j(x)≤P(x)v_{N+j}, with subsequent values zero if N becomes infinite. Since v_n↓0 in the order, and φ≤id, the iterates decrease to zero in C(K) for every x≥0. The infinite initial N case is immediate.

Finally X is complete in the stated order sense: an unbounded sequence of naturals cannot be order-Cauchy because for a fixed sufficiently late index the distance to unbounded later indices, evaluated at any point of F, is unbounded, whereas its Cauchy-bound function is finite there. A bounded sequence which is not eventually constant has two distinct values occurring infinitely often. Their nonzero fixed distance would be a lower bound of every tail Cauchy bound, contrary to those bounds decreasing to zero. Thus any order-Cauchy sequence is eventually constant, hence convergent. This constructs an order-complete counterexample with a monotone globally order-null-iterating contraction and no fixed point.

The equivalence is thereby proved for all real C(K) spaces, and the positive principal-ideal criterion applies more widely. It does not by itself classify all pre-Riesz spaces in the original question.
