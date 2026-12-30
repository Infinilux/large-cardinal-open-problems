# The open orthogonality chromatic number of S² is six

**Candidate paper answer to Feldman–Wilce [Question 3](https://arxiv.org/html/2608.13320v1#S5)** in *A Note on Compactness and Clique Size*. The question asks for the least number of open sets covering S² each of which contains no orthogonal pair, and for estimates in higher dimension. We prove χ_op(S²,⊥)=6. The original paper records 4≤χ_op≤24 and suggests the lower bound 5. We also prove a dimension-uniform topological lower bound and a direct exponential upper bound.

An orthogonality-free set U in S^{n−1}⊂Rⁿ is a set with x·y≠0 for any x,y∈U. We require open covering sets, not an unrestricted coloring or a partition into measurable classes; overlaps are allowed.

## 1. A multiplicity lemma for open covers

**Lemma.** For n≥2, every finite open orthogonality-free cover U₁,…,U_k of S^{n−1} has a point lying in at least n differently labelled U_i.

Split each U_i into its connected components, which are open because the sphere is locally connected. Across all the U_i these component opens cover the compact sphere, so a finite subcollection V₁,…,V_M still covers it; each retains the label of its original U_i. Choose v_j∈V_j. On the connected component V_j the continuous function x↦x·v_j never vanishes and is positive at v_j; consequently it is positive everywhere on V_j. Take a continuous partition of unity φ_j subordinate to the finite cover by the V_j (only the implication φ_j(x)>0⇒x∈V_j is needed). Define
     
    F(x)=Σ_j φ_j(x)v_j.

Then x·F(x)>0 for every x. Thus F never vanishes, and x↦F(x)/||F(x)|| defines a continuous endomorphism of S^{n−1} homotopic to the identity by normalizing the straight-line interpolation between x and F(x): their inner products with x are positive throughout. This endomorphism is surjective, since its degree is one (a map missing a point factors through a contractible punctured sphere and has degree zero).

Suppose no point belongs to n original labels. The components of each single U_i are pairwise disjoint, so at every x at most n−1 of the partition functions can be positive. The vector F(x) therefore belongs to the span of at most n−1 of the finite list v_j. The normalized image lies in a finite union of proper linear subspheres, which cannot cover S^{n−1} (each has empty interior). This contradicts surjectivity and proves the lemma.

## 2. Quadratic lower bound in all dimensions

Write c_n=χ_op(S^{n−1},⊥). Take any finite cover and choose x in at least n labels by the lemma. Each of those n sets is disjoint from the whole orthogonal subsphere S^{n−1}∩x^⊥≅S^{n−2}, because it contains x and is orthogonality-free. The remaining at most k−n sets restrict to an open orthogonality-free cover of that subsphere. Hence

    c_n ≥ n+c_{n−1}.

On S⁰ there is no orthogonal pair, so c₁=1. Induction yields

    c_n ≥ n(n+1)/2,

in particular c₃≥6. The proof uses openness essentially through the component cover and continuous partition of unity. It does not imply the same bound for arbitrary graph colorings.

## 3. Six explicit open labels cover S²

Use these six unit axes (each sign choice is a separate axis):
     
    (2,±1,0)/√5,   (0,2,±1)/√5,   (±1,0,2)/√5.

For such an axis v let U_v={x∈S²: |v·x|>1/√2}. It is open and independent: given x,y∈U_v, first negate either if necessary so both have positive dot product with v. Their components parallel to v then have product >1/2, whereas the product of the norms of their perpendicular components is <1/2. Cauchy–Schwarz gives a positive inner product for these sign-adjusted points, hence the original inner product is nonzero.

It remains to show these six U_v cover. If x has absolute coordinate values a,b,c, put M=max(a+b/2,b+c/2,c+a/2). The vector (a,b,c)/M belongs to the bounded polytope
     
    P={a,b,c≥0: a+b/2≤1, b+c/2≤1, c+a/2≤1}.

The convex function a²+b²+c² attains its maximum on a vertex. A vertex with two zero coordinates has squared norm at most 1. With one coordinate zero, the other two lie (by cyclic symmetry) at a vertex of the quadrilateral with vertices (0,0),(1,0),(1/2,1),(0,1); its squared norm is at most 5/4. With all three coordinates positive all three displayed upper inequalities must be tight at a vertex, giving (2/3,2/3,2/3) with squared norm 4/3. Thus for every point of P, its squared norm is ≤4/3. Since a²+b²+c²=1 for x∈S², M≥√3/2.

The maximum absolute inner product of x with the six axes is exactly (2/√5)M (the sign choices give the sum of absolute coordinate values). It is therefore at least √(3/5)>1/√2. This shows x lies in at least one U_v. Our six open sets cover, and Section 2 shows fewer cannot. Consequently
     
    χ_op(S²,⊥)=6.

For S¹ the same lower bound gives three; the three unoriented axes at angles 0°,60°,120° have angular distance at most 30° from every point up to sign, so their open double caps of radius 45° give equality there as well.

## 4. Higher-dimensional estimates

The following upper bound is independent of the lower-bound argument. For n large, take a spherical ε-net with ε=1/(2n) in geodesic distance; a maximal Euclidean 1/(4n)-separated set is such a net and has cardinal ≤(1+8n)^n by the elementary packing bound in Rⁿ. A random uniform axis covers any fixed net point by its double cap of angular radius ρ=π/4−1/n with probability p≥c n^{-1/2}2^{-n/2} for an absolute c>0. Indeed a single cap probability is proportional to the ratio

    ∫₀^ρ sin^{n−2}(θ)dθ / ∫₀^π sin^{n−2}(θ)dθ.

Restrict the numerator to [ρ−1/n,ρ]: there sin θ≥2^{−1/2}(1−O(1/n)), giving a numerator ≥c'2^{-n/2}/n. The denominator is O(n^{-1/2}) by shifting by π/2 and using cos u≤exp(−u²/2). The double cap only increases that probability. With M=ceil((log N+1)/p) independent axes for a net of size N the probability some net point is uncovered is at most N exp(−pM)<1. Fix a successful choice. Allowing the cap radius to increase to exactly π/4 and using open caps covers the entire sphere by the ε-net and the strict spare radius. Each double cap is orthogonality-free as shown in Section 3. Hence
     
    n(n+1)/2 ≤ χ_op(S^{n−1},⊥) ≤ O(n^{3/2} log n ·2^{n/2}).

Recent Ibiapina et al. [2610.27523v1, Corollaries 4.2 and 4.6](https://arxiv.org/abs/2610.27523) report the double-cap measure upper bound for measurable independent sets, which if applied to these open covers gives the exponential lower bound 1/δ_n=Θ(√n·2^{n/2}); combined with the direct net bound above it yields exponential base √2. Any such exponential conclusion using their measure theorem is credited to that antecedent result, not claimed as an independent proof of the double-cap theorem. The exact value six on S² and the topological recurrence above do not use any such measure theorem.

## Source and priority status

The original paper's §5 Question 3 is present in its current arXiv v1 (PDF p.11), and the [source authors' repository](https://github.com/DavidVFeldman/compactness-clique-size) likewise identifies this question as open at the time of checking. Their published formalization bounds the open number, rather than determining six. Questions 1 and 2 of the same paper have preceding public answers and are not claimed here. Actual WRS research/answer JSON, IIS, aiXiv, Luminary, TruReTuring and Transoperability checks plus statement-level searches for open chromatic sphere coverings found no corresponding prior exact open value; related unrestricted and dense colorings, circular chromatic questions and double-cap measure results were distinguished. This candidate is paper-proved only and has not been externally refereed; search coverage does not guarantee worldwide priority.
