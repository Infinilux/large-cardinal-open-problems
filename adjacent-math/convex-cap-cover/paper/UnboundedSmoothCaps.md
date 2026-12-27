# No uniform bound on the number of convex caps for a smooth convex surface

**Source.** Joseph O'Rourke, with attribution to Dmitri Burago, [CCCG 2023 Open Problems, Problem 1](https://wadscccg2023.encs.concordia.ca/assets/pdf/cccg_open_problems.pdf#page=1), asks for the largest number of convex caps needed to cover the surface of a smooth convex body in R³. We show that no finite bound exists. We use the usual orthogonal convex-cap definition: a surface portion cut off by a plane and lying on one side of it, with injective orthogonal projection along its normal onto the plane. This is the directional cap concept used in O'Rourke's earlier treatment of convex caps ([arXiv:2002.06418](https://arxiv.org/abs/2002.06418)). Our bodies have C∞ smooth boundary but are not asserted to be strictly convex or of positive curvature; the text of Problem 1 asks for smoothness only.

## 1. A projection obstruction

For a smooth compact convex body K, denote its outward unit normal at x∈∂K by n(x). For a unit direction u, set

    m(u)=max{u·x : x∈∂K, n(x)·u=0}.

A cap ∂K∩{u·x≥c} whose projection along u is injective necessarily satisfies c≥m(u). Indeed suppose some x in this normal-perpendicular silhouette has u·x>c. The line through x parallel to u lies in a supporting plane of K. If its intersection with K is a segment of positive length, all its points are on the surface, including two distinct sufficiently close to x which lie above c. If it is a singleton, approach x with interior points of K and take the endpoints of their parallel line sections. Both endpoints converge to x, by compactness and uniqueness of the limiting section, and are distinct surface points above c. In either case injectivity fails.

## 2. A polytope with many concentrated support directions

Fix an arbitrary integer N≥5. Let s_1,…,s_N be the equally spaced unit vectors on the circle in R². Set

    g0=cos(π/N)−cos(2π/N)>0,
    Δ=min_{i≠j}(1−s_i·s_j)>0.

Choose 0<η<min(g0,Δ)/100, ε=η/10, and λ=2ε/η=1/5. Choose generic f_i∈(−1/4,1/4) so that no four points p_i=(s_i,ε f_i) are coplanar. Such a choice exists: any four of the projected distinct vertices have three noncollinear points, so the four-point coplanarity equation is a nontrivial affine polynomial in the heights, and there are just finitely many such equations.

Define a full-dimensional polytope P as the convex hull of all p_i and

    q_i^±=((1−η)s_i, ±ε).

Its top and bottom facets are regular N-gons at heights ±ε, and the origin is interior. For every i and every s∈[−1,1], the direction n_i(s)=(λ s_i,s) supports P uniquely at p_i. Against any other p_j the horizontal advantage is at least λΔ, larger than the possible vertical disadvantage ε/2. Against all q_j^± the horizontal advantage is at least λη=2ε, larger than the possible vertical disadvantage 5ε/4. These inequalities are strictly uniform in s.

Normalize each of P's finitely many facet inequalities l_j(x)≤0 to have unit normal. Let φ(t)=0 for t≤0 and φ(t)=∫_0^t exp(−1/a) da for t>0. This is convex, C∞ and strictly increasing for t>0. For δ>0 let

    K_δ = {x : F(x)=Σ_j φ(l_j(x))≤φ(δ)}.

This is compact and convex: it contains P and lies in the polytope defined by l_j≤δ for all j, hence is bounded and converges to P in Hausdorff distance. The positive level F=φ(δ) is regular, since a zero gradient of a differentiable convex F gives a global minimum, which is zero on P. Thus K_δ has C∞ boundary. For sufficiently small δ it also contains the translated top and bottom flat facet interior points ((1−2η)s_i,±(ε+δ)) on its boundary with normals ±e_z: the untranslated point is in the relative interior of the corresponding facet and satisfies all other inequalities strictly; after translating by ±δ only the top/bottom inequality is positive, equal to δ. 

By the uniform uniqueness of the supporting points of P on the compact family of directions n_i(s), every corresponding supporting point of K_δ converges uniformly to p_i as δ decreases. This follows also directly by contradiction using Hausdorff convergence, subsequences of the finite family of compact direction intervals, and uniqueness of the limiting maximizer. Choose distinguished marks x_i on ∂K_δ supported by n_i(0). We take δ so small that all these marks and all the above families of supporting points are as close to p_i as needed in the two estimates below. The height of every point of K_δ is at most ε+δ in absolute value because its top and bottom inequalities are among those defining F.

## 3. Every cap contains at most three marks

Write u=(v,u_z) with v∈R². We divide the unit normals u into two cases.

**Case I: |u_z|≥λ||v||.** Since u is a unit vector, u_z≠0. For each i choose s=−λ s_i·v/u_z∈[−1,1]. Then n_i(s) is perpendicular to u. A supporting point y_i of K_δ with this direction has outward normal perpendicular to u, so m(u)≥u·y_i.

For every unit u the largest and fourth-largest values of u·p_i are different, since equality would make four marks coplanar. Their gap is a continuous positive function of u, so its minimum g on the unit sphere is strictly positive. Choose δ so small that every x_i and y_i is within g/8 of p_i, uniformly in the directions. If the cap contains x_i, then by §1,

    u·p_i ≥ m(u)−g/8 ≥ max_j u·p_j−g/4.

Only the three largest marks can meet this inequality. Hence any cap of this type contains at most three marks.

**Case II: |u_z|<λ||v||.** Here e=v/||v|| is a unit vector. Choose j with e·s_j≥cos(π/N). Let x* be a supporting point of K_δ in direction u. Since p_j∈P⊂K_δ, its planar coordinates x*_xy satisfy

    e·x*_xy ≥ cos(π/N)−λ(ε/4+ε+δ) ≥ cos(π/N)−η

for small δ. Its outward normal is u. Select the flat patch point q=((1−2η)s_j, ±(ε+δ)) with sign opposite u_z (either sign if u_z=0). Then e·q_xy≥cos(π/N)−2η, and its normal has nonpositive inner product with u.

There is a continuous boundary path from x* to q staying in the horizontal slab e·x_xy≥cos(π/N)−3η. Indeed the segment between them lies in K_δ and in this halfspace, with positive lower bound, since K_δ is convex. Project every point on it radially outward from the interior origin onto ∂K_δ; the scaling factor is at least one and depends continuously on the point, preserving the halfspace inequality. At one endpoint the normal inner product with u is positive, at the other nonpositive. Continuity of the boundary normal gives a point y on this path with n(y)·u=0. Therefore

    m(u)/||v|| ≥ e·y_xy − λ(ε+δ) ≥ cos(π/N)−4η.

For a cap containing x_i, use the projection obstruction and choose δ sufficiently small that the marks x_i are within η of p_i. Then

    e·s_i ≥ m(u)/||v|| − λ ε/4 − (1+λ)η
           ≥ cos(π/N)−6η > cos(2π/N).

The last strict inequality is by η<g0/100. At most two equally spaced unit-circle points have angular distance strictly less than 2π/N from e: the open arc in question has length 4π/N, twice the spacing. Therefore this type of cap contains at most two marks.

Combining the cases, every permissible cap contains at most three of N marks. Any cap cover of ∂K_δ therefore needs at least ceil(N/3) caps. As N is arbitrary, there is no uniform finite upper bound. ∎

## Source, interpretation and priority

The CCCG source's short statement describes a convex cap as projecting one-to-one to a planar base. The theorem above uses the standard halfspace-cut surface cap with orthogonal projection, made explicit to avoid the source's abbreviated wording. The proof does not assert the stronger strictly convex or everywhere positively curved version; although the boundary is smooth, planar facet patches are intentionally retained. The actual WRS paper and answer catalogs, TruReTuring, Transoperability, Omega, AIxIV, Hexagon, IIS, Luminary and ordinary searches for CCCG 2023, Burago/O'Rourke and convex-cap cover found no directly matching answer in this bounded review. External review pending.
