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


## Extension: every Archimedean vector lattice with an order unit

**Theorem.** Suppose E is an Archimedean vector lattice with order unit e. The universal Matkowski fixed-point property holds iff every sequence w_n↓0 in E converges to zero in the order-unit gauge of e. Uniform completeness is not needed.

The forward construction proving sufficiency from gauge convergence was given above, with u=e. For necessity, use the standard Yosida representation of an Archimedean unital vector lattice: E embeds as a unital uniformly dense vector sublattice of C(K) for a compact Hausdorff K, with e represented by 1 and norm equal to its gauge. Suppose w_n↓0 in E but ||w_n||∞≥δ>0 for each n. Then F=∩_n{w_n≥δ} is a nonempty compact set. Write c=δ/2 and F_c=∩_n{w_n≥c}. The set F_c has empty interior: otherwise choose a continuous positive bump h of norm c/2 supported in the interior, uniformly approximate it by g∈E with error less than c/8, and take (g−c e/8)_+. This nonzero member of E is zero off F_c and bounded by c on it, hence would be a positive common lower bound of all w_n.

Choose a strictly increasing subsequence n_j as follows. For every chosen n_j, the open set {w_{n_j}>c} contains F and thus contains some t outside F_c. For sufficiently large n_{j+1}>n_j, w_{n_{j+1}}(t)<c. Set v_j=(w_{n_j}−c e)_+/c, a member of E. Then v_j≥1 on F, v_j↓0 in E since v_j≤w_{n_j}/c, and v_j is not dominated by any finite multiple of v_{j+1} at the witness t. (Here ↓0 means order infimum in E, not necessarily in the completion.)

Apply the preceding path-metric construction using these v_j and this F. Positivity/completeness of the path metric use only v_j≥1 on F and order-nullness; for P(x)=floor(min_F x) and N(x)=min{j:v_j≤x}, the formula φ(x)=x∧P(x)v_{N(x)+1} remains inside E because E is a vector sublattice, with the same zero convention. In the proof of order-null iteration, non-domination of v_j by finite multiples of v_{j+1} plays exactly the role of the original support witness. Thus the no-fixed-point complete example works inside E itself. Contraposition gives the necessity.

This answers the question on every order-unit Archimedean vector lattice, including incomplete ones. The original problem asks for arbitrary Archimedean pre-Riesz spaces, so this is not a complete general answer.


## Exact classification for Banach lattices with order-continuous norm

**Theorem.** A real Banach lattice with order-continuous norm has the universal property iff it is finite-dimensional.

The positive direction follows from the finite-dimensional cone argument above. For the negative direction, use the standard Banach lattice facts (e.g. Schaefer, *Banach Lattices and Positive Operators*, the order-continuous norm theorem; or Meyer-Nieberg, *Banach Lattices*, §2.4): an order-continuous Banach lattice is Dedekind complete, every band admits a projection, and every order-bounded disjoint sequence converges to zero in norm. In an infinite-dimensional vector lattice there is a countably infinite disjoint family of nonzero positive vectors; normalize these to ||e_n||=1 (n≥1).

Let P_n be the band projection of e_n. Their bands are mutually disjoint; let P be the band projection onto the band they generate together. Define the positive linear operator A by
```
Ax = sup_N Σ_{n=1}^N (1−2^{−n})P_n x   (x≥0)
```
and extend linearly by positive and negative parts. The sums increase and are bounded by x, so the supremum exists; additivity and homogeneity follow by the order-supremum identities for increasing sequences. A≤id. On each band, P_n A=(1−2^{−n})P_n, while (I−P)A=0. Thus A^k x↓0: for a nonnegative common lower bound v, all P_n v=0 and (I−P)v=0, which forces v=0 by the definition of the generated band.

The E-valued metric d(x,y)=|x−y| on X=E is complete in the required sequential order sense: order-Cauchy bounds b_j↓0 yield norm-Cauchy by order continuity of the norm; for its norm limit x, the bounds |x_n−x|≤b_j for all sufficiently large n follow by norm-closedness of the positive cone. Set b=Σ_{n≥1}2^{−n}e_n, a norm-convergent series, and T(x)=Ax+b. Positivity gives |Tx−Ty|≤A|x−y|, and φ=A satisfies the required order-null iterate condition. If x=Tx, then applying P_n gives P_n x=e_n for every n; in particular |x|≥e_n for all n. This contradicts order-continuous norm since the e_n are disjoint and have norm one. Therefore T has no fixed point.

This includes the usual infinite-dimensional ℓ^p (1≤p<∞), c₀, and order-continuous L^p spaces. It is a complete subclass result, not the remaining general pre-Riesz classification.


## Banach lattices without sequentially order-continuous norm

If a Banach lattice E has a sequence w_n↓0 with ||w_n||≥δ>0, the universal property fails even without a global order unit. Put u=w_1. The principal ideal E_u is complete in its order-unit gauge: a gauge-Cauchy sequence is norm-Cauchy in E and its limiting order bounds follow from the norm-closed cone. Represent this ideal as C(K) with u=1. Take c=δ/(2||u||). The same support-gap subsequence construction as above gives v_j=(w_{n_j}−cu)_+↓0 in E, with v_j not dominated by any multiple of v_{j+1}. To see the support-gap step, the compact intersection ∩{w_n≥2c} is nonempty because ||w_n||≥δ implies ||w_n||_u≥2c; ∩{w_n≥c} has empty interior, since a positive bump therein would contradict w_n↓0. Also ||v_j||≥δ/2, since w_{n_j}≤v_j+cu.

Use X=N and d(n,m)=Σ_{i=min(n,m)}^{max(n,m)−1}v_i as above, but now for all x∈E_+ define P(x)=floor(2||x||/δ) and the same N(x)=min{j:v_j≤x}. This new P is finite and monotone on the whole E, even if x is not in E_u. Set φ(x)=x∧P(x)v_{N(x)+1} with the usual zero convention. If n<m and d(n,m)≤x, then d(n,m)≥(m−n)v_{m−1}, so P(x)≥m−n. Hence the same monotonicity, shifted-distance inequality, and order-null iteration proofs work. An unbounded sequence of integers is not order-Cauchy because its distances have norm at least δ/2 times the absolute index difference, whereas each fixed order-Cauchy bound has finite norm. Bounded Cauchy sequences are eventually constant as before. The shift has no fixed point.

Consequently a necessary condition for any Banach lattice to have the universal property is sequential order continuity of its norm. This does not say that every infinite-dimensional Banach lattice fails: the almost-P C(K) cases illustrate the distinction.

## Corollary: all σ-Dedekind complete Banach lattices

Among σ-Dedekind complete Banach lattices the universal property holds exactly in finite dimension. Indeed, in infinite dimension take any normalized sequence e_n of mutually disjoint positive vectors. If it is order bounded, v_n=sup_{k≥n}e_k exists and decreases to zero by disjointness (a positive lower bound is below the generated band and disjoint from each e_k). Its norm is at least one, so apply the preceding negative result. If it is not order bounded, the affine band-operator counterexample above works using only countably many suprema and principal band projections. Its space X=E is order-Cauchy complete even without norm order continuity: for order-Cauchy x_n, its tails are order bounded; write s_n=sup_{k≥n}x_k and t_n=inf_{k≥n}x_k. For sufficiently large n, s_n−t_n≤2b_j for each tail Cauchy bound b_j. Thus inf_n s_n=sup_n t_n=x and the difference s_n−t_n decreases to zero and bounds |x_n−x|. The proposed fixed point would order-bound all e_n, impossible. In this affine argument the complement of the union of the countably many bands can be handled by their generated band projection, obtained as the increasing supremum of finite sums on each positive element. No uncountable order supremum is used.


## Locally compact σ-compact spaces

For a nonempty locally compact σ-compact Hausdorff space L, the universal property for C₀(L) holds iff L is compact and almost P. The compact case is the first theorem. For noncompact L, choose a strictly positive a∈C₀(L) with a≤1/2, using a countable compact exhaustion and a uniformly convergent sum of compactly supported nonnegative continuous bumps positive on that exhaustion. The operator A(x)=(1−a)x is positive, A≤id, and A^k(w)↓0 for every w≥0 by pointwise convergence to zero. Put u_n=1−(1−a)^n∈C₀(L), n≥0 (including u₀=0). These are all distinct. Define X={u_n:n≥0}, d(u_n,u_m)=|u_n−u_m|, and T(u_n)=u_{n+1}. Then d(Tu_n,Tu_m)=A d(u_n,u_m), with no fixed point. This X is sequentially order-complete: if an order-Cauchy sequence has unbounded indices, fix one sufficiently late term u_n and a common Cauchy bound b∈C₀ for its tail. Along a subsequence with indices tending to infinity, pointwise limits give b≥(1−a)^n. The latter tends to one at infinity, impossible on noncompact L. Bounded indices that are not eventually constant give two distinct values repeated infinitely often, contradicting an order-null Cauchy bound. Thus every order-Cauchy sequence is eventually constant.

For general locally compact L another sufficient condition is that L is almost P (every nonempty Gδ has interior) and each countable collection of C₀ functions has all its supports contained together in one compact set K. Every sequence decreasing to zero in C₀ then has norm tending to zero: the nonempty nested positive-level sets are compact, their intersection is a nonempty zero-set/Gδ relative to L under a positive threshold, and the almost-P property would yield a nonzero compactly supported common lower bound. More explicitly each {f_n≥δ} is Gδ, so their countable intersection is Gδ. For a given orbit take K containing the supports of all its countably many distances and choose u∈C₀(L) with u≥1 on K, by local compactness and a finite bump-function cover. The iterate norm convergence allows the block proof above with this regulator: whenever an actual orbit distance has norm ≤ε it is ≤εu since supported on K; smallness of φ^N(2εu) in norm gives the same bound on the actual shifted distance, also supported on K. This yields relatively uniform Cauchyness and a fixed point.

## Another sufficient criterion without a global order unit

Let E be a Banach lattice whose norm is sequentially order continuous and assume every norm-bounded countable subset of E_+ has an order upper bound in E. Then the universal property holds. Start a Picard orbit x_n; successive distances are bounded by φ^n(w) and hence their norms tend to zero. For ε>0, all orbit distances with norm ≤2ε form a countable norm-bounded set and have some upper bound u_ε. Choose N with ||φ^N(u_ε)||≤ε/2. All sufficiently late blocks of N consecutive steps have distance norm ≤ε/2. Induct over blocks: if ||d(x_n,x_{n+kN})||≤ε then this distance is ≤u_ε; the shifted distance after N applications of T has norm ≤ε/2. Adding the first N steps gives ||d(x_n,x_{n+(k+1)N})||≤ε. Adding at most N remaining steps gives ≤3ε/2. Thus the orbit is norm-Cauchy in its distance.

Choose positive ε_n↓0 with ||d(x_n,x_m)||≤ε_n for all m≥n after discarding an initial finite segment. Such bounds exist by norm-Cauchyness and the triangle inequality. The countable collection d(x_n,x_m)/ε_n, m≥n, is norm-bounded and thus has a common order upper bound v. Hence d(x_n,x_m)≤ε_n v, giving order-Cauchyness. Completeness and φ≤id conclude as before. This supplies a sufficient criterion; the general pre-Riesz necessity and sufficiency are still unresolved.
