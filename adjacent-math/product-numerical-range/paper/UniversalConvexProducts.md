# Universal convex complex products: disks centered at zero and radial segments

Candidate answer to the **convexity branch** of Li–Pelejo–Poon–Wang, *Minkowski product of convex sets and product numerical range*, Operators and Matrices 10 (2016), [Problem P4, p.964](https://files.ele-math.com/articles/oam-10-53.pdf#page=20), [preprint arXiv:1505.05382, §6](https://arxiv.org/pdf/1505.05382#page=18). The more general star-shapedness branch, where convexity of the product is not required, remains open in this argument.

**Theorem.** A nonempty compact convex K⊆C has a convex pointwise product KL with every nonempty compact convex set L⊆C if and only if K is either a closed disk centered at zero or a closed line segment contained in a ray emanating from zero. Degenerate disks and singleton segments are allowed. Testing all line segments L already suffices.

## Sufficiency

A centered disk of radius r times L is the disk of radius r max_{z∈L}|z|, since multiplying a centered disk by a scalar gives a centered disk. If K is radial, rotate it to a real interval [a,b] with 0≤a≤b. Given x,y∈L, a₁,a₂∈[a,b] and λ∈[0,1], write
    λ a₁ x+(1−λ)a₂y = t z,   t=λa₁+(1−λ)a₂.
When t>0, z is a convex combination of x and y with coefficients λa₁/t and (1−λ)a₂/t, so it is in L. When t=0 the expression is zero, which belongs to the product since 0∈K. This proves convexity. The positive-ray sufficient direction is already Proposition 4.2(2) of the source; the endpoint argument includes intervals touching zero.

## Necessity from segment tests

Let h(θ)=max_{z∈K} Re(e^{−iθ}z) be the support function. It is periodic, Lipschitz, and hence differentiable almost everywhere. At a differentiability direction its supported point p_θ is unique and satisfies
    e^{−iθ}p_θ=h(θ)+i h'(θ).
For completeness, for every supporting point p, differentiating the lower bound h(θ+t)≥Re(e^{−i(θ+t)}p), which is equality at t=0, shows Im(e^{−iθ}p)=h'(θ). Together with its fixed real part this implies uniqueness.

Let θ₁,θ₂ be differentiability directions where h_i=h(θ_i)>0 and p_i=p_{θ_i} are distinct. Define α_i=e^{−iθ_i}/h_i and test the compact convex segment L=[α₁,α₂]. For every z∈K, Re(α_i z)≤1, so for every element of KL the real part is at most 1. The exposed face at real part 1 contains α₁p₁ and α₂p₂. On the other hand a product using an interior point λ α₁+(1−λ)α₂, 0<λ<1, could attain real part 1 only if z simultaneously attains both endpoint support maxima, impossible by uniqueness and p₁≠p₂. At an endpoint the only possibilities are the two displayed values. Thus
    KL∩{Re z=1}={α₁p₁,α₂p₂}.
By convexity this set cannot consist of two distinct points. Therefore α₁p₁=α₂p₂. Taking imaginary parts gives h'(θ₁)/h₁=h'(θ₂)/h₂.

Suppose positive differentiability directions realize at least two distinct support points. For any pair of positive differentiability directions with distinct supports we have just proved equality of their logarithmic derivatives. If a pair has the same support, compare them both with a direction realizing a different support point. Thus there is a common real c such that h'=ch at every differentiability direction where h>0. On any connected interval of {h>0}, the Lipschitz function h is absolutely continuous and locally satisfies this ODE almost everywhere, so h(θ)=A e^{cθ} there. A finite endpoint where h=0 is impossible by continuity and A>0. On the real line, periodicity then forces h>0 everywhere and c=0. Thus h is a positive constant and the compact convex set with that support function is exactly the centered disk of radius h.

If positive differentiability directions realize exactly one support point p, we claim that K is contained in the segment [0,p]. Otherwise take q∈K outside that segment. Strict separation of q from the compact convex segment gives a direction u of unit modulus such that Re(uq)>max(0,Re(up)). The strict inequality persists on a neighborhood of the direction. Choose a differentiability direction there; its support function is positive and its unique support point cannot be p, contradiction. Consequently K is a closed subinterval of the ray. Finally, if there are no positive differentiability directions, continuity and almost-everywhere differentiability imply h≤0 everywhere. Every nonzero z∈K would give h(arg z)≥|z|>0, so K={0}. All cases of the theorem follow.

## Provenance and scope

The ray-segment sufficiency is known as noted above, and the argument uses standard planar support-function differentiability, absolute continuity, and convex separation. The necessary classification for arbitrary compact convex sets is the candidate contribution. Actual WRS research/answer indexes, IIS, TruReTuring, Hexagon, Transoperability, aiXiv and precise literature keyword searches did not reveal this necessity result; the paper's separately discussed star-shaped sufficient cases do not settle it. This is only the convexity branch of P4 and no worldwide priority claim is made.
