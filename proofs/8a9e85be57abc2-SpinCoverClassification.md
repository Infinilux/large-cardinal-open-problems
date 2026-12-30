# Spin coverings of symmetric products of nonorientable surfaces

Source: E. Jauhari, [LS-category and sequential topological complexity of symmetric products](https://arxiv.org/pdf/2503.04532v2#page=22), Question 6.3. Let N_g be the connected sum of g real projective planes, and M=SP^n(N_g) for n≥2. We classify exactly when the orientable double cover is spin, then determine the minimum degree of any finite connected spin cover.

The mod-2 cohomology ring of M is as stated in the source's Theorem 6.4: degree-one classes x_i (1≤i≤g), degree-two class d=x_i², and basis monomials with distinct x_i and a power of d, subject to the truncation when number of distinct x_i plus degree in d is >n. In particular d^n is the nonzero top class.

## Stiefel–Whitney classes and the orientation double cover

The degree-one orientation class is w₁=Σ_i x_i. To see its evaluation on the generators, fix n−1 distinct points of the surface and move the remaining point around each crosscap loop avoiding the fixed points. The corresponding loop of distinct configurations has local tangent charts given by the n surface factors, and it reverses orientation exactly once on the moving factor. Thus w₁ evaluates to one on every basis class; moving the fixed points from the basepoint to this distinct configuration gives a homotopy of the corresponding inclusion maps. This determines w₁.

We calculate w₂ directly by Wu classes. The basis of H²(M;F₂) is d and x_i x_j for i<j. The dual basis of H^{2n−2}(M;F₂) for Poincaré pairing consists of d^{n−1} and x_i x_j d^{n−2}: the matching products give d^n and every nonmatching product is zero by the truncation relations. By Cartan, instability and Sq¹d=0 (since d=x_i²),
\[
 Sq^2(d^{n-1})=(n-1)d^n,\qquad
 Sq^2(x_i x_j d^{n-2})
   =d^n+(n-2)x_i x_j d^{n-1}=d^n.
\]
In the second equality the latter monomial vanishes by truncation. The defining top-degree pairing of the second Wu class v₂ therefore gives
\[
 v_2=(n-1)d+\sum_{i<j} x_ix_j,
 \qquad
 w_2=v_2+w_1^2=(n-1+g)d+\sum_{i<j}x_ix_j.                      \tag{1}
\]
All coefficients here are mod two. The total-class formulas of Chernykh–Gugnin, [On bordism classes of symmetric products of surfaces](https://arxiv.org/abs/2611.07813) (November 2026), provide related independently published Stiefel–Whitney calculations in a different generator/genus convention; we use the direct Wu calculation above for the present covering question.

Let p:\widetilde M_{\mathrm{or}}\to M be the orientation double cover. It is the unit sphere bundle of the real orientation line bundle of M. Its mod-2 Gysin exact sequence gives
\[
 \ker(p^*:H^2(M;\mathbb F_2)\to H^2(\widetilde M_{\mathrm{or}};\mathbb F_2))
 =w_1\cdot H^1(M;\mathbb F_2).
\]
Thus the orientable cover is spin precisely when w₂=w₁(Σ_i a_i x_i) for some a_i∈F₂. Expanding with the basis relations, this is equivalent to
\[
 a_i+a_j=1\quad(i<j),\qquad
 \sum_i a_i=n-1+g\pmod 2.
\]
For g≥3 the first equations contradict one another on any three indices: the sum of the three left sides is zero, while that of the right sides is one. For g=2 the first equation forces the sum to be one, and it equals n−1+2 mod 2 precisely for even n. Hence the exact answer is
\[
 \boxed{\widetilde M_{\mathrm{or}}\text{ is spin iff }g=2\text{ and }n\text{ is even}\quad(g\ge2,\ n\ge2).}
\]
For g=1, M=RP^{2n} and the orientation double cover is S^{2n}, spin in all cases.

## Strengthening: minimum degree of a finite connected spin cover

The source also provides π=π₁(M)=H₁(N_g;Z) for n≥2. In the crosscap basis this is the abelian group Z^g/⟨2t⟩, where t=(1,…,1) represents its unique nonzero element of order two. Let V=π/2π=F₂^g and let E be its even-parity hyperplane. The orientation character is the sum of the coordinates on V.

Any finite connected cover corresponds to a finite-index subgroup H≤π, and it is orientable precisely when W=image(H→V) lies in E. We compute the spin obstruction in group cohomology: all x_i are pulled back along the classifying map M→Bπ, and (1), with d=x₁², is pulled back from a quadratic cohomology class on Bπ. For a connected cover M_H the pullback H²(BH;F₂)→H²(M_H;F₂) is injective: in the Serre spectral sequence for the universal-cover fibration with base BH, H¹ of the simply connected fiber is zero, so there is no incoming differential to E₂^{2,0}; the bottom row has no outgoing differential and the usual edge map gives the injection. Thus no information is lost by checking whether that class restricts to zero on BH.

The subgroup H is free abelian with possibly one C₂ torsion summand. The mod-two cohomology of its classifying space is the exterior algebra on degree-one free generators tensored, in the torsion case, with a polynomial algebra on one degree-one torsion generator. Evaluating the mixed-degree-two coefficients of the quadratic class on the mod-two images u,v of pairs of generators gives the alternating form
\[
 B(u,v)=\sum_{i<j}(u_i v_j+u_j v_i)
       =u\cdot v\quad(u,v\in E).
\]
The free-generator squares vanish. If H contains t, the square of the torsion generator has coefficient (n−1+g)+\binom g2, since all x_i evaluate to one on t. For g odd the orientation character of t is odd, so orientable H cannot contain it. For g=2k even this coefficient is n−1+k mod two, and all mixed terms between t and vectors in E vanish. Hence an orientable H is spin precisely when W is isotropic for the dot product on E and, if H contains t, n−1+k is even in the even-g case.

Every H with mod-two image W has index at least 2^{g−dim W}; equality is attained by taking the whole preimage of W. For odd g, the alternating form on E is nondegenerate with dimension g−1, so a maximal isotropic subspace has dimension (g−1)/2. Its preimage avoids t automatically and gives the least possible spin degree 2^{(g+1)/2}.

For g=2k even the radical of E is span(t mod 2π) and maximal isotropic dimension is k; all such maximal isotropic subspaces contain the radical. If n−1+k is even, take their whole preimage, giving minimum degree 2^k. If n−1+k is odd, a spin H with dim W=k must omit t despite W containing its image, so H is a proper subgroup of the whole preimage and its index is at least twice 2^k. If dim W≤k−1 the elementary index bound is already ≥2^{k+1}. Conversely choose a (k−1)-dimensional complement to the radical in a maximal isotropic subspace, and take its whole preimage. It avoids t and is spin, attaining 2^{k+1}.

Thus for n≥2 the minimum finite connected spin-cover degree is
\[
 \begin{cases}
 2^{(g+1)/2},&g\text{ odd},\\
 2^{g/2},&g=2k,\ n-1+k\equiv0\pmod2,\\
 2^{g/2+1},&g=2k,\ n-1+k\equiv1\pmod2.
 \end{cases}
\]
The odd formula includes g=1. This strengthens the specifically asked double-cover existence classification by calculating the minimum possible finite degree.

Status: complete independent paper proof using published cohomology ring and standard Wu/Gysin/group-cohomology facts; related published Stiefel–Whitney formulas are credited above. External review and first-priority claims remain pending.
