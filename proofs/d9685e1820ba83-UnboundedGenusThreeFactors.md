# Arbitrarily many holes in the product numerical range of three normal tensor factors

**Candidate negative answer to Puchała–Gawron–Miszczak–Skowronek–Choi–Życzkowski, *Product numerical range in a space with tensor product structure*, Linear Algebra and its Applications 434 (2011), 327–342, [Question 4, §IV](https://arxiv.org/pdf/1008.3482#page=14), [published version](https://iitis.pl/~miszczak/files/papers/puchala11product.pdf#page=13).** They conjecture that for k tensor factors the genus of a product numerical range is at most k−2, and ask whether the bound might at least hold for pure tensor products. We disprove even that restricted assertion: for every m≥1, there are three diagonal finite matrices A,B,C with at least m holes in the product numerical range of A⊗B⊗C. Moreover B and C can be the same fixed two-by-two matrix. Here a hole means a bounded connected component of the planar complement.

It suffices to construct a convex polygon P and two fixed line segments S such that the pointwise complex product PSS has m holes. Indeed the ordinary numerical range of a diagonal matrix is the convex hull of its diagonal entries; expectation against a product unit vector factors, so product numerical ranges of pure tensors are precisely products of the ordinary numerical ranges.

## 1. A supporting arc with adjustable oscillations

We display angles using degree notation; differentiations are with their radian values throughout. Set a=75°, c=60°, t_−=−70°, t_+=−66°, J=[t_−,t_+], L=t_+−t_−, and s(t)=t/2+105° (so s ranges from 70° to 72°). Let
    S={1+iy: |y|≤tan a}.
Its point at angle θ∈[−a,a] has radius sec θ. For N=m+1 and small ε>0 put
    u₀(t)=log(cos²a)−2log cos s(t),
    u(t)=u₀(t)+ε sin(2πN(t−t_−)/L),
    r(t)=exp u(t),    γ(t)=r(t)e^{it}.
We can and do choose ε sufficiently small, depending on m, so that throughout J
    u'>0,    1+u'^2−u''>0,
    φ(t)=t−arctan u'(t)∈(−150°,−130°),
    r(t)cos(t+c)>1/2.
All inequalities hold strictly and uniformly at ε=0: u₀'=tan s, u₀''=(1/2)sec²s, and φ₀=t−s lies in [−140°,−138°]. For the last one, elementary bounds cos²75°>1/15, cos70°<7/20, cos10°>49/50 give r₀(t)cos(t+c)>8/15. Continuity of the functions and their first two derivatives on compact J permits the choice.

Let K be the convex hull of {1} together with the whole arc γ(J). We claim that for each t∈J its outer radius on the ray of angle t is precisely r(t). To prove this, φ'(t)=(1+u'^2−u'')/(1+u'^2)>0. Fix t and project the arc onto normal direction φ(t). The projection at v is f(v)=r(v)cos(v−φ(t)), with derivative
    f'(v)=r(v) sqrt(1+u'(v)^2) sin(φ(t)−φ(v)).
Because φ increases within an interval of width less than π, this derivative is positive for v<t and negative for v>t. Thus γ(t) maximizes this linear projection over the arc. Its projection is positive, whereas that of 1 is cos φ(t)<0, so the supporting line also supports K there. On the ray at angle t, the projection is strictly increasing with radius, proving the outer-radius assertion. Also r is strictly increasing by u'>0. Every point of K has angle in [t_−,0] and lies in the half-plane Re(e^{ic}z)≥cos c=1/2: these are convex constraints and hold on the defining points. In particular K avoids zero.

Choose the following finite polygon instead of the entire K. For j=0,…,m put
    p_j=t_−+L(j+1/4)/N,
the positive sine peaks; and for j=0,…,m−1 put
    n_j=t_−+L(j+3/4)/N,
the intervening negative peaks. Let P be the convex hull of 1, γ(t_−), and all γ(p_j). Thus P⊆K, with the same extremal ray angles t_− and 0, and its outer radius at p_j is r(p_j).

## 2. Exactly two possible angular lifts

Set M=PSS. It is compact and avoids 0. The sum of the three arguments before reduction modulo 360° is in [−220°,150°]. For each t∈J take the physical polar angle θ=t+210° ranging from 140° to 144°. There are exactly two possible lifts in that range of sums: the high lift θ, and the low lift θ−360°=t−150°.

**High lift.** Write w for the argument of the P factor; since the other two arguments are at most a each, w≥θ−2a≥−10°, and w≤0. The half-plane constraint gives its radius at least cos c/cos(c+w). Convexity of log sec on (−90°,90°) gives the product of radii of the two S factors at least sec²((θ−w)/2). The logarithm of this joint lower bound is
    f_θ(w)=log cos c−log cos(c+w)−2log cos((θ−w)/2).
It has derivative tan(c+w)−tan((θ−w)/2)<0 on the feasible range (the latter angle is at least 70°, the former at most 60°). Hence the high-lift radius is at least
    H(t)=exp f_θ(0)=sec²(s(t)),
and this is attained by using the point 1 of P and two S points with arguments s(t).

**Low lift.** The P factor's argument v belongs to [t_−,t], since the two S arguments are at least −a each. Each S factor's radius is at most sec a, and the outer radius of K at v is r(v)≤r(t). Therefore the maximum attained radius Q(t) for the low lift satisfies
    Q(t)≤r(t)sec² a=H(t) exp(ε sin(2πN(t−t_−)/L)).
At every positive peak p_j equality holds by taking the point γ(p_j)∈P and both S arguments equal to −a. At every negative peak n_j the inequality implies Q(n_j)<H(n_j). Thus alternately Q(p_j)>H(p_j) and Q(n_j)<H(n_j).

We need continuity of Q. Write R_P(v) for the maximum radius of P on angle v∈[t_−,0]. It is continuous: compactness gives upper semicontinuity; to approximate a maximizer at v from neighboring feasible angles, take convex combinations with a point of P on the appropriate side, with coefficient tending to zero. Along the extreme rays only the one-sided argument is needed. All feasible rays exist since P is convex, contains the extremal points and avoids zero. Then Q(t) is the maximum of the continuous function R_P(v)sec θ₂ sec θ₃ on the compact slice
    v∈[t_−,0], θ₂,θ₃∈[−a,a], v+θ₂+θ₃=t−2a.
Such slices vary continuously on the feasible sum interval: besides upper semicontinuity from compactness, any point of a slice can be approached on neighboring slices by convex interpolation toward the all-minimal or all-maximal angle vector. Hence Q is continuous, as claimed.

## 3. Each intervening gap is a separate hole

For each j=0,…,m−1 let I_j be the connected component of the open set {t:Q(t)<H(t)} containing n_j, within (p_j,p_{j+1}). Its endpoints are strictly within that interval (since Q>H at the peaks), and Q=H at both endpoints by continuity. Consider
    G_j={ρ exp(i(t+210°)) : t∈I_j, Q(t)<ρ<H(t)}.
It is a nonempty connected bounded open set: it is parametrized by t in an interval and a parameter strictly between 0 and 1 interpolating the two continuous radial bounds. It is disjoint from M, because there are only the two angular lifts above, and any low-lift point has radius at most Q, while any high-lift point has radius at least H. Its entire boundary is in M: at interior angles the two radial endpoints are attained maxima or minima, and at the endpoints of I_j the gap closes with Q=H. Hence G_j is a connected component of the complement (it is relatively closed and open there). The distinct peak intervals give distinct bounded components. This proves that M has at least m holes.

Take A diagonal with the vertices of P as diagonal entries, and B=C=diag(1+i tan75°,1−i tan75°). The factorization observation now proves the desired conclusion for three fixed-factor pure tensors, ruling out **any finite uniform bound depending only on k** once k≥3 (additional scalar identity factors leave the product set unchanged).

## 4. A simpler polygon and an exact global classification by factor count

There is an even shorter choice if pinched radial boundaries are allowed. Set ε=0 throughout and take the polygon generated by 1 and the m+1 equally spaced arc points at t_j=t_−+jL/m, j=0,…,m. The supporting-line proof in §1 is strict away from its supporting point; therefore the radius of this polygon at t is strictly less than r₀(t) whenever t lies strictly between consecutive t_j. For a low-lift product with first angle v<t, strict increase of r₀ already gives a radius less than H(t); for v=t∉{t_j}, strictness follows from the supporting line. By compactness the maximum Q(t) is strictly less than H(t) throughout each interval, whereas Q(t_j)=H(t_j) via both S arguments −a and the chosen polygon point. Thus the same complement-component proof works on all the intervals (t_j,t_{j+1}). This explicit version requires at most m+2 vertices for A (and two-by-two B,C); the oscillatory version above additionally allows positive overlap at successive separator angles.

In fact the entire fixed-factor-count upper-bound question has a simple exact answer: for k=1 or 2 there are no holes, and for k≥3 the number of holes has no finite upper bound. The k=1 assertion is ordinary numerical-range convexity. Here is the argument for k=2, even for operators which are not pure tensors. For any z₀ outside the product numerical range of X, define F on the compact simply connected space CP^{d₁−1}×CP^{d₂−1} by F(x,y)=⟨x⊗y,X(x⊗y)⟩ (using unit representatives, the value is independent of their phases). The nonvanishing continuous map F−z₀ has a continuous real-valued argument lift α by the covering map of the circle. For a fixed x, the range over all y is the numerical range of a finite-dimensional compression, hence convex compact. It avoids z₀; strict separation places its translate by −z₀ in an open half-plane through 0. The connected slice therefore has α-range of diameter strictly less than π (the lift differs by a constant multiple of 2π from the argument in that half-plane). The same holds with y fixed. Comparing any two points via an intermediate point sharing one coordinate with each gives a difference of α strictly less than 2π. Since maximum and minimum are attained on the compact product, the entire α-range has diameter strictly less than 2π. There is therefore a direction absent from the image of F−z₀, and the ray from z₀ in that direction lies entirely outside the product numerical range. Every point of the complement is connected to infinity, so there is no bounded complement component. This verifies the k=2 statement for arbitrary operators. For larger k append identity tensor factors to the three-factor examples. 

## Provenance

The open problem is explicitly stated in the 2011 paper. The known 2010/2011 examples of genus two and the established numerical-range/Minkowski-product fact are credited. Li–Pelejo–Poon–Wang arXiv:1505.05382 answers the separate star-shapedness question, which is not counted here. Searches of actual WRS research/answers, IIS, Hexagon, Transoperability and aiXiv records and targeted mathematical literature found no existing fixed-three-factor arbitrarily-many-holes construction. This is a complete candidate proof, not a guarantee of priority, and is subject to specialist review.
