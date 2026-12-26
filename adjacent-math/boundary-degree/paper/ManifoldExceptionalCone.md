# Exceptional values and index sum for boundary-gradient constraints on compact manifolds

**Candidate answer to Nguyen Nhat Huy–Doan Quang Tien, [Question 9, arXiv:2612.41146v1, p.64](https://arxiv.org/pdf/2612.41146v1#page=64).** Let M be a compact smooth manifold with boundary, Φ:M→R smooth with unique critical point o∈∂M, and X a continuous tangent vector field on M obeying dΦ(X)≤0 on ∂M. There is no convexity or orientability assumption. We describe exactly the possible value X(o) if X has no zero, and give the index-sum replacement asked for. The source notes that its questions arose from its investigations and does not certify that they are all historically open; this answer applies established degree and index techniques to its specified problem.

Fix a smooth Riemannian metric and Ψ=∇Φ. Choose a small coordinate half-ball around o and a smooth orthonormal frame there oriented like the coordinates. Write U for the interior of the closed half-ball (excluding the flat face in ∂M), F for the components of Ψ in this frame, and identify T_oM with R^n in the frame at o. Define
    S=closure(F(∂U) ∪ {p outside F(∂U):deg(F,U,p)≠0} ∪ {0}),
    N={v: ⟨v,u⟩≤0 for all limiting unit directions u of S at 0}.
All these are local constructions: the spherical face is compact and F nonzero there, so shrinking the chart leaves the formulas at sufficiently small target values unchanged by excision.

**Theorem.** Each admissible continuous field X has a zero or X(o) belongs to N\{0}; every nonzero v∈N is in fact realized by a zero-free field. Further, if X is nonzero on ∂M and has finitely many isolated interior zeros, with v=X(o), then its total interior index is
    Σ ind_x(X)=(-1)^n deg(F,U,εv)
for every sufficiently small ε>0. This degree is defined and eventually constant. The exceptional condition is intrinsic although the formula uses a local frame.

## Boundary homotopy

Assume first v is the nonzero value of a boundary-nonvanishing admissible field. Let B be the limiting unit directions of F applied to the flat boundary near o. Boundary sign and continuity imply ⟨v,u⟩≤0 for each u∈B. In particular v/||v||∉B; its sufficiently short positive ray is disjoint from F(∂U), so the degree on it is constant.

More generally take any nonzero v satisfying those inequalities. Choose a continuous smooth vector field W supported inside the half-ball chart (and vanishing near the spherical face), equal to constant frame coordinates v near o. On ∂M away from o put
    a(y)=max(0,⟨W(y), Ψ(y)/||Ψ(y)||⟩),
    g(y)=W(y)−a(y) Ψ(y)/||Ψ(y)||−Ψ(y),
and set g(o)=v. The positive part a tends to zero along the boundary approaching o, by the condition on B, so g is continuous and satisfies ⟨Ψ,g⟩<0 on ∂M\{o}. Outside the chart it equals −Ψ. Any original boundary field with value v and no boundary zero is homotopic to g through nonvanishing boundary fields: the segment homotopy has strict inward sign at each positive interpolation parameter away from o, and constant value v at o.

For sufficiently small ε>0, g is also homotopic on the boundary through nonzero fields to the restriction of εW−Ψ, even if that endpoint no longer obeys the sign condition. Indeed a zero in their linear homotopy at t∈[0,1] away from o would require W≠0 to point in the same direction as Ψ and would require
    (1−t+tε)||W||=(1−t)||W||+||Ψ||,
so Ψ=tεW, necessarily t>0. Near o the direction of W is constant v in the frame, excluded from boundary images by v/||v||∉B. Away from o, compactness gives a positive lower bound for ||Ψ||, larger than ε sup||W|| when ε is small. At o the homotopy is a positive multiple of v. This proves nonvanishing.

## Local degree and existence of extensions

On the boundary sphere of the half-ball (flat face and spherical face together) combine g on the flat face with −Ψ on the spherical face. They agree on the rim, and none vanishes. The preceding homotopy, fixed on the spherical face, connects this map to εW−Ψ. All zeros of that last field lie near o for small ε, where W has constant frame components v. Thus the Brouwer degree of its local coordinate map at zero equals (-1)^n deg(F,U,εv) by excision and multiplication of the target by −1.

For a field X nonzero on ∂M, the sum of its isolated interior zero indices is invariant under homotopy of its nonzero boundary section (relative Poincaré–Hopf, or relative Euler obstruction). This standard local-index assertion does not require orientability: one uses the orientation local system of the tangent bundle, and relative evaluation is the local index sum; equivalently coordinate and frame reversals cancel in the local degree. On any component not containing o the boundary homotopy goes to the globally nonzero −Ψ, giving zero contribution. On the component containing o it goes to εW−Ψ, whose zeros are all in the half-ball. Therefore the total index is the displayed degree. The same argument applies to a zero-free X, giving degree zero.

Conversely if the local degree is zero, the normalized boundary map of the half-ball to S^{n−1} is nullhomotopic by the Hopf degree theorem and extends across the ball without a zero. Extend the positive norm as well (for example extend its logarithm continuously), so that the extension agrees exactly with the original boundary section. In dimension one, the boundary consists of two points and degree zero is precisely equality of their normalized signs, yielding a nonzero extension along the interval. Using the frame, this is a tangent field on the half-ball with value v at o. Gluing to −Ψ outside constructs a zero-free field on M satisfying the source sign requirement. Thus no global orientability or other topological assumption was silently added.

## Identification of the cone

If v lies in the polar of B, the open hemisphere H_v={u∈S^{n−1}:⟨v,u⟩>0} avoids B and contains v/||v||. Directional degrees along sufficiently small rays are constant on H_v: any pair can be joined by a compact path in H_v avoiding B, and all sufficiently small radii along that path avoid the boundary image (otherwise compactness would produce a limiting direction in B). For n=1 the hemisphere has only one direction and the same assertion is immediate.

At a direction outside B there is a small conical neighborhood that avoids the boundary image, and degree is constant there. Such a direction belongs to the limiting directions of S exactly when that constant is nonzero. Passing to the closure in the definition of S adds no limiting directions: approximate a nonzero closure point by a member within little-o of its norm. All B directions already belong to S. Consequently a vector v satisfying the boundary polar condition has degree zero along εv if and only if no limiting direction of S pairs positively with v. This is exactly membership in N; conversely v∈N automatically obeys the boundary polar condition. The characterization and index formula follow, including dimension one.

## Provenance

The source's finite-dimensional local gradient/degree method (Propositions 8.31–32) and standard relative index invariance and Hopf degree theorem supply the prior ingredients. The local half-ball construction and exact cone criterion above apply to the whole manifold question, rather than presupposing a global real-coordinate representation. Source-specific live public indexes and literature keyword searches revealed no exact prior answer (standard manifold index theory is of course well developed). Candidate proof pending outside review.
