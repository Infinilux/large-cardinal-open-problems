# Exact critical-boundary and component-index criterion at the cut locus (Question 8)

Source: Nguyen–Doan, [Degree theory and its applications](https://arxiv.org/pdf/2612.41146#page=64), Question 8. This develops an exact necessary-and-sufficient reduction for arbitrary compact sets, including genuinely distance-critical cut points on the boundary. It refines the sufficient conditions in [CutLocusCriteria.md](CutLocusCriteria.md). In the finite-critical-set case it reduces the answer to finitely many local cone choices and integer indices. For general infinite critical sets the continuous-section condition on that smaller set may still be hard; this is not an effective algorithm for arbitrary compact subsets.

Let \(M,C,o,\Gamma(x)\) and the original all-minimizing-geodesic boundary sign condition be as in the preceding note; write \(n=\dim M\ge1\). For \(x\ne o\), define the closed convex cone in \(T_xM\)
\[
 Q_x=\{w:\langle w,\eta\rangle\ge0\ \forall\eta\in\Gamma(x)\},\qquad Q_o=T_oM .
\]
Put
\[
 E=\partial C\cup\{o\},\quad \Omega=\operatorname{int}C\setminus\{o\},
 \quad S=\{o\}\cup\{x\in\partial C\setminus\{o\}:0\in\operatorname{conv}\Gamma(x)\}.
\]
The set \(S\) is compact. Indeed the minimizing-direction correspondence has closed graph and compact values away from \(o\), as proved in the preceding note. By Carathéodory's theorem, convex combinations witnessing criticality require at most \(n+1\) directions; subsequential local-frame limits of these directions and weights witness criticality at a nonbase limit. A normal neighborhood of \(o\) has no other such critical points. At each \(x\in E\setminus S\), \(Q_x\) has a vector pairing strictly positively with every minimizing direction; a local continuous extension retains strictness.

## 1. Explicit local reachable cones on the critical set

For \(s\in S\), let
\[
 L_s=Q_s\cap
 \left\{w\in T_sM:
   \operatorname{dist}(w,Q_x)\longrightarrow0\quad
   (x\in E\setminus S,\ x\to s)
 \right\}.
 \tag{1}
\]
Distances in the limit use any continuous local orthonormal frame, identifying \(w\) with its coordinate-constant extension; the limit is independent of the frame because two such extensions differ by a quantity tending to zero and distance is 1-Lipschitz. The condition is vacuous when there is no such approaching sequence. Each \(L_s\) is a closed convex cone: distance to a closed convex cone is positively homogeneous, subadditive and 1-Lipschitz, hence the intersection with the zero-limit condition is a closed convex cone.

**Boundary extension lemma.** A continuous nowhere-zero section \(W\) on \(S\) extends to a continuous nowhere-zero section \(b\) on \(E\) satisfying \(b(x)\in Q_x\) on \(\partial C\) if and only if \(W(s)\in L_s\) for all \(s\). Moreover the extension can be made strictly positive against all directions of \(\Gamma(x)\) at every \(x\in E\setminus S\); all such strictly positive extensions of \(W\) are homotopic through nowhere-zero admissible boundary sections keeping \(W\) fixed.

Necessity follows from continuity of any extension and the boundary membership. For sufficiency first extend \(W\) continuously to a section \(\widetilde W\) on \(C\), using local bundle trivializations, Tietze extension and a partition of unity. The pointwise limits (1) and compactness imply the uniform limit
\[
 \gamma(r)=\sup\{\operatorname{dist}(\widetilde W(x),Q_x):
     x\in E\setminus S,\ d(x,S)\le r\}\longrightarrow0
 \quad(r\downarrow0),
\]
where empty suprema are zero. Otherwise a sequence with positive lower bound would converge, after a subsequence, to some \(s\in S\), contradicting (1) and the continuity of \(\widetilde W\). At each \(x\in E\setminus S\) choose a strictly positive \(w_x\) whose distance to \(\widetilde W(x)\) is at most \(\gamma(d(x,S))+2d(x,S)\): take a nearest point of \(Q_x\) and add a sufficiently small strict vector. Extend it in a local orthonormal frame. Shrink its neighborhood so it remains strict and its distance to \(\widetilde W(z)\) there is bounded by \(\gamma(2d(z,S))+6d(z,S)\), using continuity and comparable distances to \(S\). A locally finite partition of unity on \(E\setminus S\) combines these strict local fields. The resulting field is strict (convex combination of strict vectors), with the same error bound, hence glues continuously to \(W\) on \(S\). It is nowhere zero. If \(E\setminus S\) is empty simply take \(b=W\). The straight interpolation of two strict fields is strict on the regular part and fixed nonzero on \(S\); also any admissible nowhere-zero extension with only weak positivity is homotopic to a strict extension by the same interpolation.

## 2. Independent integer obstruction on each component

For an admissible \(W\) as above, choose any strict boundary extension \(b\) and extend it continuously to a vector field \(Z\) on all of \(C\) (local trivializations, partition of unity and Tietze again). All zeros lie in \(\Omega\) and form a compact subset there because \(Z\) is nonzero on \(E\). For each connected component \(O\) of \(\Omega\), define \(I_O(W)\in\mathbb Z\) to be the vector-field index of \(Z\) on \(O\). This is the usual local sum/degree; it is independent of orientation and only requires compact containment of the zero set. Indeed each component of the open manifold \(\Omega\) is relatively open and closed, and a compact subset can meet only finitely many components (use that open-component cover). To compute its index one may enclose the compact component-zero set in a relatively compact smooth domain in \(O\), by a regular level of a bump function, on whose boundary \(Z\) is nonzero. Consequently only finitely many of the indices are nonzero.

They do not depend on the extension or the comparison field chosen: straight homotopies between two extensions with the same \(W\) and strict boundary values never vanish on \(E\); all their zeros stay in a compact subset of \(\Omega\). The ordinary index homotopy property on each component applies. This also works between a weak admissible, nowhere-zero boundary field and a strict one.

**Exact criterion.** There exists a continuous nowhere-zero vector field \(V\) on \(C\) satisfying the original boundary sign condition and \(V|_S=W\) if and only if
\[
  W(s)\in L_s\setminus\{0\}\quad(s\in S),\quad W\text{ continuous},\qquad
 I_O(W)=0\quad\text{for every component }O\text{ of }\Omega.
 \tag{2}
\]
Necessity is the extension lemma and index independence, using the zero-free field as extension. For sufficiency use the boundary and interior extensions above. Perturb \(Z\) in a relatively compact open neighborhood of its zero set in \(\Omega\), fixing the complement, to have finitely many isolated nondegenerate zeros. For clarity, choose nested relatively compact open neighborhoods of the compact zero set in \(\Omega\); outside the smaller one the original norm has a positive minimum on \(C\). Smoothly approximate on the larger one and splice by a cutoff so no zeros appear away from the smaller neighborhood. In the smaller one, sufficiently small generic perturbations by finitely many smooth local-frame vectors with bump functions spanning the tangent spaces make the section transverse to zero (standard parametric transversality, or Sard's theorem in finitely many local charts). Compactness gives finitely many zeros, each of index \(+1\) or \(-1\). The total in each component is unchanged. In a connected manifold of dimension at least two, two zeros of opposite sign in one component can be joined by an embedded arc avoiding the other finite set of zeros. A sufficiently small closed tube with end balls is a topological \(n\)-ball with its boundary inside the nonzero locus and enclosing just these two zeros. Trivialize the tangent bundle on this ball. The boundary normalized field has degree zero since the two indices cancel, hence extends to the ball as a unit-vector field (classification of maps \(S^{n-1}\to S^{n-1}\) by degree). Extend its positive boundary magnitude to a positive continuous function on the ball. Replacing the field on the ball removes these zeros without changing anything outside. Repeat until each index-zero component has no zeros. For dimension one, in an orientable interval or circle a pair of adjacent simple zeros of opposite sign bounds a segment whose exterior endpoint values in a chosen frame have the same sign; interpolate with the same sign. Pair and remove until no zeros remain. Removing \(o\) from the interior domain ensures the prescribed value at \(o\) is never modified. This proves sufficiency without assuming smoothness of \(\partial C\) or orientability of \(M\).

In particular define the exceptional set \(\mathcal E_C\subset T_oM\setminus\{0\}\) as the set of \(W(o)\) over sections satisfying (2). Then the exact replacement of the alternative is
\[
 V^{-1}(0)\ne\varnothing\quad\text{or}\quad V(o)\in\mathcal E_C .
\]
It is sharp: every member of \(\mathcal E_C\) is achieved by a nowhere-zero admissible field. If \(T\) is the set of limiting unit directions of \(C\) at \(o\) defined in the preceding note, the original alternative holds unchanged **if and only if** \(\mathcal E_C\subseteq T^\circ\) (where the polar uses nonpositive pairing). This criterion needs a continuous section only on the critical boundary set \(S\), local cone reachability there, and integer indices of arbitrary extensions; it does not assume a zero-free field on \(C\) as input.

## 3. Finite critical sets

If \(S\) is finite, continuity of \(W\) is automatic. If some reachable cone \(L_s\) is \(\{0\}\), every admissible field has a zero. Otherwise each \(L_s\setminus\{0\}\) has at most two path components (two precisely when the cone is a whole line; any cone containing two noncollinear vectors has an elementary polygonal path avoiding zero between any nonzero vectors). Consider the at most \(2^{|S|}\) combinations of these components. The index vector is constant for the whole combination. To see this, for a single vertex change along a polygonal segment avoiding zero in its cone, choose strict extensions at its endpoints and interpolate linearly on \(E\) and \(C\): on \(S\) the values of the interpolated field are never zero, and on the regular boundary they remain strict. This preserves indices. Repeat over the finite set \(S\). Thus one arbitrary representative per combination suffices; precisely those with all indices zero are feasible, and every basepoint vector in the corresponding component of \(L_o\setminus\{0\}\) is attainable. This is a finite test in terms of local cones and index computations, not a claim of algorithmic computation for arbitrary representations of \(C\).

For general \(S\), the index vector is similarly locally constant in the uniform topology on the space of continuous sections taking values in \(L_s\setminus\{0\}\): sufficiently uniformly close sections have a nonzero straight interpolation on \(S\), and strict extensions interpolate nonzero on \(E\setminus S\). This section space is locally path connected, as an open subset of the convex cone of continuous sections satisfying the pointwise cone conditions. Indices consequently depend only on its path component.

## 4. Why local reachability matters

On the flat cylinder \(M=(\mathbb R/\mathbb Z)\times\mathbb R\), \(o=(0,0)\), take \(C=[0,1/2]\times[-a,a]\) with \(a>0\). At \(q=(1/2,0)\) the two minimizing directions are opposite horizontal vectors, so \(Q_q\) is the entire vertical line. But along the boundary \(x=(1/2,y)\) with \(y\ne0\), the two directions are proportional to \((\pm1/2,-y)\); any admissible boundary vector necessarily satisfies \(yV_y(x)\le0\). Approaching from positive and negative \(y\) forces \(V_y(q)=0\), while \(Q_q\) forces \(V_s(q)=0\). Equivalently \(L_q=\{0\}\), even though \(Q_q\) allows nonzero vectors. In contrast, for \(C=[0,1/2]\times[0,a]\), downward vertical \(W(q)\) is compatible and the downward constant field is everywhere nonzero and satisfies the boundary condition. Thus a pointwise polar test alone cannot replace (1).


## 5. Separating the local basepoint contribution from the cut-locus correction

In fact the dependence of the above indices on the prescribed value at \(o\) has an explicit formula. Write \(S'=S\setminus\{o\}\), a compact set because \(o\) is isolated in \(S\). Define
\[
 A_o=\{v\in T_oM:\langle v,u\rangle\le0
 \text{ for every limiting unit normal-coordinate direction }u
 \text{ of }\partial C\setminus\{o\}\text{ at }o\}.
\]
Then \(L_o=A_o\). Indeed for nearby boundary points the cone condition is a single halfspace with outward normal \(z/|z|\) under radial parallel transport, \(z=\log_o x\). The distance to that halfspace is exactly the positive part of the radial scalar product; the limiting-distance criterion (1) is precisely the polar condition. If no boundary approaches \(o\), the polar is the whole tangent space.

For any continuous nonzero feasible \(W'\) on \(S'\), choose a reference field \(Y_{W'}\) on \(C\) with boundary values \(W'\) on \(S'\), strict inward sign on \(\partial C\setminus(S'\cup\{o\})\), and equal to \(-P_z z\) on a small normal ball at \(o\) (\(P_z\) is radial transport). To construct it, apply the same strict-extension patching as in Section 1 on the boundary away from \(o\), use the radial field near \(o\) and interpolate with a cutoff away from \(S'\). Equivalently first construct an admissible boundary field away from a smaller normal ball, then use local strict choices and the partition of unity on that annulus. Extend to \(C\), patching to the radial field on the entire smaller ball. The value at \(o\) is zero, but all other zeros are compactly contained in \(\Omega\). Let \(J_O(W')\) be the index of this reference field in component \(O\) of \(\Omega\); it is independent of all choices by the same relative homotopy argument, with a common smaller normal ball on which the references agree.

For \(v\in A_o\setminus\{0\}\), the short positive ray \(\exp_o(tv)\), \(t>0\), cannot contain arbitrarily near boundary points, since these would have limiting direction \(v/|v|\). Therefore for sufficiently small \(t>0\) the ray is either wholly outside \(C\) or wholly in one component \(O_v\) of \(\Omega\). Write \(\mathbf e_{O_v}\) for the unit index vector at that component in the latter case, and zero in the former.

We claim the following exact formula, as vectors indexed by the components of \(\Omega\):
\[
 \boxed{\ I(W'\oplus v)=J(W')+(-1)^n\mathbf e_{O_v}.\ } \tag{3}
\]
Here \(W'\oplus v\) is the section on \(S\) with that basepoint value. To prove it, use a radial frame near \(o\), and on the near boundary replace \(v\) by
\[
 K(z)=v-\left(\left\langle v,\frac{z}{|z|}\right\rangle\right)_+\frac{z}{|z|},
 \qquad K(0)=v .
\]
In view of \(v\in A_o\) this is continuous on the relevant boundary subset at zero. Extend the correction \(K-v\) continuously to the small normal-coordinate region with value zero at the origin (coordinatewise Tietze extension on its closed subset, using a cutoff if needed). Then \(K(z)\to v\) on the full region, and it has nonpositive radial product on the boundary. Choose a cutoff \(\rho\in[0,1]\) supported where the reference is radial, equal to 1 near zero and with support disjoint from \(S'\); shrink the neighborhood so \(\langle K(z),v\rangle>0\) and \(K(z)\ne0\). Perturb by \(Y_{W'}+\varepsilon\rho P_z K(z)\). On the regular boundary near the origin the strict negative radial product of \(Y_{W'}\) remains strict; elsewhere the boundary values are unchanged. The value at \(o\) is \(\varepsilon v\), and a continuous positive rescaling equal to \(1/\varepsilon\) at \(o\) and 1 near \(S'\) changes it to \(v\) without changing indices or signs.

In the index calculation, homotope the perturbing vector \(K(z)\) to the constant \(v\) by straight interpolation. No boundary zero appears: where the cutoff is positive and the reference radial, a hypothetical zero would imply \(z=\varepsilon\rho((1-t)K(z)+tv)\). Pairing with \(K(z)\) contradicts its nonpositive radial product on the boundary and its positive product with the interpolated vector. At \(o\) the homotopy is the constant nonzero \(\varepsilon v\); outside the support it is unchanged. The resulting field \(Y_{W'}+\varepsilon\rho P_z v\) has just one new possible zero in the normal ball, \(z=\varepsilon v\): any solution satisfies \(|z|\le\varepsilon|v|\), so for small enough \(\varepsilon\) the cutoff is 1. The zero has index \((-1)^n\) by the radial frame, which is nonsingular and agrees at the origin with the normal-coordinate frame. This zero is inside \(C\) exactly when the ray is inside; all the old zeros away from the basepoint are unchanged. Formula (3) follows.

There is also an exact geometric relation between the ray and the full tangent polar:
\[
 v\in T^\circ\quad\Longleftrightarrow\quad
 \text{the short positive ray lies outside }C
 \qquad(v\in A_o\setminus\{0\}).
\]
The inward ray itself witnesses a direction with positive pairing. Conversely, if some limiting direction of \(C\) pairs positively with \(v\), choose a strictly positive threshold below that pairing. In small normal-coordinate spheres, the spherical cap of directions pairing above that threshold avoids \(\partial C\), by \(v\in A_o\). It is connected (in dimension one it is a singleton, when nonempty). For a sequence of small radii the cap contains the chosen point of \(C\), so contains its ray direction \(v/|v|\), since membership in \(C\) is locally constant off its boundary. The ray thus has points of \(C\) arbitrarily near \(o\) and is eventually interior.

Finally let \(\mathcal J_C\) be the set of all index vectors \(J(W')\) as \(W'\) ranges over feasible nonzero sections on \(S'\); when \(S'\) is empty there is a single such vector. Combining (2) and (3),
\[
 \boxed{\mathcal E_C=\{v\in A_o\setminus\{0\}:
           (-1)^{n+1}\mathbf e_{O_v}\in\mathcal J_C\}.}
\]
The original alternative holds unchanged exactly when none of the components reached by an inward ray of \(A_o\setminus\{0\}\) has its signed unit index vector in \(\mathcal J_C\). If \(S'\) is finite there are at most \(2^{|S'|}\) index vectors to test. For general \(S'\), each vector is constant on every component of the feasible critical-boundary section space.

For example the circle counterexample in the source has \(C=[0,3/5]\) on \(\mathbb R/\mathbb Z\), \(o=0\), \(S'=\varnothing\). The reference field points left near zero and right at \(3/5\) (the shortest direction back to zero there is positive), giving index \(+1\) on the interior interval. The inward positive ray contributes \(-1\), cancelling exactly; the outward ray does not, explaining why the constant positive field is a counterexample. This demonstrates the explicit integer correction induced by the cut locus even without boundary critical points.

This completes the stated exact critical-set/index characterization and the finite-critical-set classification. Finding more explicit geometric classifications of the relevant continuous sections for arbitrary infinite critical sets remains a separate task. Independent mathematical checking completed; external review pending.
