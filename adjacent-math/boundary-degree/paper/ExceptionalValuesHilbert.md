# Exact exceptional-value set for compact maps on arbitrary bounded closed Hilbert sets

**Candidate full answer to Nguyen Nhat Huy–Doan Quang Tien, [Question 5, arXiv:2612.41146v1, p.56](https://arxiv.org/pdf/2612.41146v1#page=56).** We retain all the conditions of Theorem 8.43, without convexity or finite-dimensionality.

Let C be closed bounded in a real Hilbert space H and contain 0. Put T=T_C^w(0), the cone of weak limits x_j/t_j with x_j∈C, t_j>0 tending to zero. For δ>0 set
    W_δ=closure in H_weak × R of {(x,||x||): x∈∂C, 0<||x||≤δ},
and for v∈H define
    D_v(δ)=sup { (⟨u,v⟩−s²)_+ / ||u|| : (u,s)∈W_δ, u≠0 },
where an empty supremum is zero. These sets depend only on C and the Hilbert topology; D_v is increasing in δ and between 0 and ||v||. In particular the following is a geometric criterion rather than a quantification over candidate compact maps.

**Theorem.** There exists a continuous relatively compact-image map K:C→H with no fixed point, K(0)=v, and ⟨x,K(x)⟩≤||x||² for every x∈∂C, if and only if
    v≠0, v∈T° and lim_{δ↓0} D_v(δ)=0,
where T°={v: ⟨u,v⟩≤0 for every u∈T}.

## Necessity

The first two conditions are Theorem 8.43 in the source. Define ω(δ)=sup{||K(x)−v||:x∈C,||x||≤δ}; continuity at zero gives ω(δ)→0. Take any (u,s)∈W_δ with u≠0. By the definition of the closure, choose a net of boundary points x_i with 0<||x_i||≤δ, weakly converging to u and with norms converging to s. Relative compactness of the image supplies a subnet on which K(x_i) converges in norm to some w. Then ||w−v||≤ω(δ) and boundedness of x_i and the boundary inequality give ⟨u,w⟩≤s². Consequently (⟨u,v⟩−s²)_+≤||u||ω(δ). Taking the supremum proves D_v(δ)≤ω(δ).

## Sufficiency

Write a=||v||>0. Since v∈T°, there is a δ>0 for which every x∈C with 0<||x||≤δ obeys ⟨x/||x||,v⟩≤a/2. Otherwise take x_j→0 violating the inequality; the unit vectors x_j/||x_j|| have a weakly convergent subsequence by weak sequential compactness of the Hilbert unit ball, and its limit belongs to T and has positive inner product with v, contradiction. Decrease δ to ensure D_v(δ)<a/8.

**Shell construction.** Fix 0<r≤R≤δ and let A={x∈∂C:r≤||x||≤R}. Let W_A be the weak-times-usual closure of the pairs (x,||x||) for x∈A. It is a compact Hausdorff space (contained in the weakly compact radius-R ball times [r,R]), and is contained in W_R. For each (u,s)∈W_A there is a vector w with ||w−v||≤D_v(R)+ε and ⟨u,w⟩<s², for any ε>0: use v itself if u=0 (s≥r>0); otherwise subtract from v the vector
    [ (⟨u,v⟩−s²)_+ / ||u|| + ε ] u/||u||.
The strict inequality persists on a neighborhood of (u,s) in W_A. Take a finite such cover and a continuous partition of unity subordinate to it. The resulting convex combination of finitely many vectors w defines a continuous map on W_A satisfying the strict sign inequality, with values in the finite convex hull and norm distance from v at most D_v(R)+ε. Compose with x↦(x,||x||) to get a norm-continuous g_A on the shell boundary. Empty shells require no map or condition.

**Assemble near 0.** Let r_j=δ2^(−j) for j≥0. Choose ε_j>0 tending to zero with ε_j≤a/8. Use the shell construction for g_0 on [r_1,r_0] and for g_j on [r_{j+1},r_{j−1}] when j≥1. On [r_{j+1},r_j] interpolate linearly in radius between g_{j+1} and g_j (coefficient of g_j equals 1 at r_j and 0 at r_{j+1}). The shells overlap exactly where both maps are needed. Set g(0)=v on the boundary if 0 belongs to it. The map g is continuous on ∂C∩closed B_δ, satisfies ⟨x,g(x)⟩≤||x||² there, and ||g(x)−v||≤a/4. Indeed the bounds D_v(r_{j−1})+ε_j tend to zero on the shrinking shells, ensuring continuity at zero. Its image has compact closure: outside any small initial radial interval only finitely many g_j occur, each with image in a finite compact convex hull; all values on sufficiently small radii are close to v. Thus the entire image is totally bounded in the complete Hilbert space.

On the closed subset E=(∂C∩closed B_δ)∪{0} of C∩closed B_δ use the same map, including g(0)=v. (If 0 is isolated in E, no continuity condition there is needed.) By Dugundji's extension theorem extend it continuously to g̃ on C∩closed B_δ, with values in the closed convex hull of its image. This hull is compact: approximate the original compact closure by a finite ε-net, approximate its convex hull by the compact convex hull of those finitely many net points, and pass to the closure. It is also contained in the closed ball of radius a/4 about v.

Choose a continuous cutoff η:[0,∞)→[0,1] with η(0)=1 and η(t)=0 for t≥δ. Define K(x)=η(||x||)g̃(x) within the closed ball and K(x)=0 outside. It is continuous and has relatively compact image, since the scalar interval [0,1] times the compact extension range is compact. On boundary points in the ball, multiplying the sign inequality by η preserves the bound ||x||²; elsewhere it is automatic. Also K(0)=v.

Finally K has no fixed point: zero is not fixed, and any nonzero fixed point x must have 0<||x||<δ and η(||x||)>0, so its direction is that of some z with ||z−v||≤a/4. Then
    ⟨x/||x||,v⟩=⟨z,v⟩/||z||≥(a²−a²/4)/(a+a/4)=3a/5,
contradicting the choice of δ. This completes both directions.

## Checks against the original examples

If C is convex, v∈T° means ⟨x,v⟩≤0 for all x∈C and all weak limits u of points of C; hence D_v(δ)=0 and the criterion reduces to the source's known normal-cone answer. In Example 8.44, for any 0<r<δ the weak shell closure includes (r^{3/2}e,r). For v=se, s>0, this gives D_v(δ)≥(s−√r)_+, so the new condition excludes every positive v on that ray, exactly as intended. The compactness restriction is thus explicitly detected by weak shell closures, rather than just the weak contingent cone.

Prior-art checks for the source and exceptional-cone terminology included the current WRS research and answer indexes, IIS posed/claims, TruReTuring, Luminary and Transoperability and ordinary literature searches. No matching prior exact criterion was found. Classical weak compactness, partition of unity and extension theorems are credited; the candidate proof requires expert review and is not a claim of world priority.
