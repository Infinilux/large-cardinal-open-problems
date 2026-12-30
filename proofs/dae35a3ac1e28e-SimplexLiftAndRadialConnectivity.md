# Smaller isolated partitions and the dimension threshold for radial connectivity

**Source.** Gómez-Galicia, Maldonado, Oliveros and Torres, *On k-Crossing-Free Partition Graphs*, [arXiv:2612.34065v1, §6](https://arxiv.org/html/2612.34065v1#S6), asks (i) whether the point count k·2^{d−2} for immovable partitions can be improved for d>3, and (ii) in which dimensions d<15 radial partition graphs are universally connected. We answer both explicit questions. We retain the original k≥6 for the immovable constructions. The radial threshold means connectivity for every finite S and k with a nonempty radial graph.

## 1. A smaller general-position construction

**Theorem.** For every d≥3 and k≥6 there are k·ceil((d+1)/2) points in general position in R^d with a crossing-free partition into k equal parts, all immovable. The number per part is optimal among equal-size isolated partitions with at least two points per part. For d>3 the count is strictly smaller than the source's bound.

Use the pairwise skew surrounded lines of source Lemmas 4.3–4.4, written ℓ_i=c_i+R u_i with unit direction u_i. Put p_i^±=c_i±Lu_i. By the proof of Lemma 4.5, for each ordered pair i≠j and sign σ there is a third line ℓ_l, l≠i,j, whose transversal intersection y_L with the plane through p_i^σ and ℓ_j is in the relative interiors of the triangle conv(p_i^σ,p_j^−,p_j^+) and the segment [p_l^−,p_l^+] for all sufficiently large L. Moreover y_L converges to a finite point. Thus write

    y_L = α p_i^σ + β_- p_j^− + β_+ p_j^+
        = γ_- p_l^− + γ_+ p_l^+,

where all weights are strictly positive and each side's weights sum to 1. Project perpendicular to u_j, with origin c_j. The projected y_L remains bounded, while p_i^σ has a term of size L with nonzero projected direction, so αL is bounded. Comparing the u_j component now gives L(β_+−β_−)=O(1), hence α→0 and β_±→1/2. Also γ_±→1/2.

The case d=3 is the source result. For d>3 put m=d−3, h=ceil(m/2), H=R^m=R^h⊕R^{m−h}. Choose a surjective linear P:R^h→R^{m−h} and distinct real t_i. Let U_i be the graph of t_iP, an h-dimensional subspace of H. For i≠j, U_i+U_j=H: subtracting graph vectors with common first coordinate generates the second summand, and either graph projects onto the first summand. Choose an h-simplex T_i⊂U_i containing 0 in its relative interior.

Define the i-th part

    C_i = {(p_i^−,0)} ∪ {(p_i^+,v): v is a vertex of T_i}.

It consists of h+2=ceil((d+1)/2) points. The convex hulls project to disjoint base segments; each contains the base segment at height zero.

Consider moving (p_i^σ,v) from C_i to C_j, where v=0 or a simplex vertex. Choose the blocking l and weights above. Since U_j+U_l=H, a fixed linear right inverse of (u,w)↦w−u gives u∈U_j,w∈U_l satisfying w−u=αv and norms O(α). Hence for sufficiently large L, u/β_+ and w/γ_+ lie in the relative interiors of T_j and T_l, respectively. We obtain

    (y_L,w) = α(p_i^σ,v)+β_−(p_j^−,0)+β_+(p_j^+,u/β_+)
            = γ_−(p_l^−,0)+γ_+(p_l^+,w/γ_+).

Expanding the simplex interior points barycentrically gives positive weights on every point of each of the two indicated sets. Their convex hulls intersect in their relative interiors.

The sum of their affine direction spaces contains the pure-height space U_j+U_l=H via differences of simplex vertices. Modulo H it contains u_j, u_l and the direction from c_j to p_i^σ: the first and third span the original triangle plane, and u_l is transverse to it. Thus the sum of direction spaces is R^d. A weakly separating hyperplane would contain both affine hulls, since the common point lies in both relative interiors, which is impossible. Every move from one part to another therefore creates a stable crossing. All finitely many move obstructions and the pairwise disjoint original hulls persist under a sufficiently small common perturbation by source Lemma 4.8(ii). General-position configurations are dense; choose a perturbation in general position. The count is k(h+2), strictly below the source bound in all d≥4.

For the equal-size lower bound, suppose each of k≥2 parts has t≥2 points in general position and the partition is isolated. Move any point to another part; it remains a nonempty partition but must create intersecting hulls. The only possible new crossing involves the augmented target and a different part, with at most 2t+1 total points. Disjoint subsets of an affinely independent set have disjoint convex hulls, so a general-position crossing needs at least d+2 points. Therefore 2t+1≥d+2, giving the claimed optimality in this equal-size setting.

## 2. The lift is radial

For d≥4, choose pairwise strict base separators w·x=c for the original disjoint segments. Fix a unit e∈H. For R large the hyperplanes

    w·x+(c/R)⟨e,y⟩=c

still separate the finite lifted parts strictly, because their heights are bounded. All these hyperplanes contain the common point p=(0,Re). So the partition is radial. Strictness survives the general-position perturbation above. We may also tweak p to be generic and so that all directions from p to S lie in one open hemisphere. Central projection from p to a transversal affine plane is then injective (choose p off every pair-line). Ordering the images by a generic linear functional yields another radial partition: take one consecutive block of n−k+1 points and k−1 singleton blocks. Their affine separators in the transversal plane lift to separating hyperplanes through p. It is different from the isolated equal-size partition. Thus even for a fixed generic p the radial graph is disconnected in these examples, for every d≥4 and k≥6.

## 3. Planar radial graphs are connected

Let S⊂R², n=|S| and 2≤k≤n. First fix a generic p, i.e. p lies on no pair-line of S. Polar angles θ_i of the n points are strictly increasing in a periodic lift, θ_{i+n}=θ_i+2π, with no antipodal pair.

A radial part is contained in an open semicircle, by strict separation from any other part. Its cone subtends a unique short closed arc of angle <π. No direction belonging to another part can lie in this arc, since that would make strict separation through p impossible. Thus the parts are exactly cyclic consecutive blocks each of angular span <π. Conversely two disjoint such arcs with compatible lifts [a,b],[c,d], a≤b<c≤d<a+2π, are separated by the line through p having ray angle t chosen in (b,c)∩(d−π,a+π). The intersection is nonempty by the short-span inequalities, and the opposite ray t+π is in (d,a+2π). This proves the characterization.

Represent blocks by their cuts b_1<…<b_k with b_{i+k}=b_i+n, the i-th block having indices b_i+1 through b_{i+1}. Define

    F(x)=max{j≥x+1 : θ_j−θ_{x+1}<π}.

Then the exact constraints are b_i+1≤b_{i+1}≤F(b_i), F is nondecreasing, and F(x+n)=F(x)+n. Since no ray is antipodal to another, θ_{F(x)+1}>θ_{x+1}+π, whence F(F(x))>x+n. If there is an angular gap >π, it must be a cut in every admissible partition, and the other cuts are arbitrary on a line of gaps, whose slide graph is connected. Otherwise F(x)≥x+2 for every x.

The case k=n is trivial. For two feasible cut sequences b,c choose periodic lifts such that b_i≤c_i for all i (add a large multiple of n to c). An index is active when b_i<c_i. Incrementing an active b_i by one is feasible exactly if it does not collide with b_{i+1} and does not exceed F(b_{i−1}); the other upper constraint remains valid by monotonicity of F. If no active index can increment, point each active index to an active neighbor blocking it: forward if b_{i+1}=b_i+1 (next is active by the strict inequalities for c), backward if b_i=F(b_{i−1}) (previous is active by feasibility of c and monotonicity). A directed cycle exists. An all-forward cycle gives n=k, impossible. An all-backward cycle gives F^k(x)=x+n, contradicting F²(x)>x+n and F(x)>x. A mixed cycle must contain an adjacent two-cycle, forcing F(b_i)=b_i+1, also impossible. These cases include k=2 by considering the two periodic neighbor directions. Hence an active cut can increment; after finitely many increments the sequence reaches c. Each increment moves one point without emptying a part. The fixed-p graph is connected.

Now consider arbitrary radial partitions with possibly different radial points. Strict separation allows perturbing those points to generic ones (source Lemma 5.9). Join them by a polygonal path which crosses each pair-line encountered transversally and avoids S and intersections of distinct pair-lines. On each generic interval of this path the angular cyclic order and the signs of pair determinants are fixed, so the set of feasible radial partitions is unchanged. At a crossing x let m be the number of distinct rays. If m≥k, source Proposition 5.4 supplies a radial partition at x; strict separation makes it common to both nearby generic cells. If m<k, split each ray group of size r_g into h_g consecutive chunks ordered by distance from x, choosing 1≤h_g≤r_g with sum k. Near either side of the pair-line, the ray groups occupy disjoint small arcs, and each group's order is preserved up to reversal (the determinant between two points on its ray has sign determined by the transverse displacement and the difference of distances). Therefore each chunk is a short consecutive angular block on both sides. The same partition occurs in both generic cells. Concatenating paths in fixed-p graphs through these common partitions proves connectivity of the entire radial graph.

## 4. Dimension classification and scope

Dimension three is covered by source Theorem 5.10. In dimension one a nonempty radial graph has k≤2; for k=2 its partitions are cuts in a line, giving a connected path (k=1 trivial). For k≥3 there is no radial partition on a line, so if connectivity is defined to exclude empty graphs dimension one has this necessary caveat. In dimensions two and three all admissible graphs are connected. Section 2 provides counterexamples for every d≥4, hence in particular for d<15. This answers the explicit universal dimension question, but does not settle the special k=4,5 cases, monotonicity in k, or the minimum for unrestricted unequal sizes.

## Source and priority

The source's §6 point-count and radial-dimension questions are separate explicit questions. This construction uses (and credits) the source's surrounded-line and transversal-intersection lemmas rather than claiming their novelty. Bounded searches using original title, arXiv ID, authors, radial partition graphs, immovable partitions and surrounded lines, including actual IIS, Luminary, WRS, TruReTuring, Transoperability and other public solution indexes, found no matching earlier answer; one unrelated same-author tree-token problem is not this problem. Candidate proofs pending independent external review.
