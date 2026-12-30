# Downward absoluteness for compact group algebras, including nonabelian groups

**Status:** Complete paper proof, pending independent review.
This complements the answer to the abelian locally compact example in [Tomasz Kania’s Question 6.2](https://doi.org/10.1007/s00153-026-01026-2). The class below contains noncommutative Banach algebras. No result for all nonabelian locally compact groups is claimed.

**Theorem.** Let \(M\subseteq N\) be transitive models of ZFC with the same reals, and let \(A\) be a complex Banach algebra in \(M\). If \(N\) sees the same algebra with its original norm as isometrically algebra-isomorphic to \(L^1(G)\) for a compact group \(G\), then \(M\) sees \(A\) as isometrically algebra-isomorphic to \(L^1(K)\) for a compact group \(K\).

We use the standard Peter–Weyl finite matrix blocks of \(L^1(G)\) and [Greenleaf, *Characterization of group algebras in terms of their translation operators*, Pacific J. Math. 18 (1966), §1.3, Theorem 1.3.3](https://msp.org/pjm/1966/18-2/pjm-v18-n2-p08-s.pdf#page=5). The latter identifies the onto linear isometric left multipliers of \(L^1(G)\) with all scalar multiples of left translations having scalar modulus one; it is also a topological identification for the strong operator topology. The proof below descends these data without assuming that the outer translation operators are ground objects.

## 1. Absolute finite blocks

Inside \(N\), fix an isometric algebra isomorphism with \(L^1(G)\). Normalize Haar measure to be a probability measure, which changes the group algebra only by an isometric algebra isomorphism. Let \(I\) be the set of nonzero primitive central idempotents of \(A\): the nonzero central idempotents which are not a sum of two nonzero orthogonal central idempotents. This is the same set in both models, since its definition quantifies over the same carrier and multiplication.

By Peter–Weyl, in \(N\) the elements \(e\in I\) correspond bijectively to the irreducible unitary representations of \(G\), and
\[
 A_e=eA\cong M_{d_e}(\mathbb C).
\]
For clarity, this standard block description follows by taking the Fourier transform convention \(\widehat a(\pi)=\int a(g)\pi(g)\,dg\). Schur orthogonality produces the single-block central idempotents and all their matrix entries, and the finite-block span is dense in \(C(G)\) uniformly, hence in \(L^1(G)\) in norm. Fourier coefficients determine functions in \(L^1(G)\): integrate against the uniformly dense matrix coefficients and use uniqueness of a regular finite measure from its integrals on \(C(G)\). Every central idempotent has entries 0 or the identity by Schur's lemma. It has only finitely many nonzero entries: approximate it in \(L^1\)-norm within 1 by a finite Fourier polynomial and use \(\|\widehat a(\pi)\|\leq \|a\|_1\) outside its finite set of nonzero blocks. Thus the single-block idempotents are exactly \(I\).

The spaces \(A_e\), the integers \(d_e\), and the algebraic direct sum \(A_{\rm fin}=\bigoplus_{e\in I} A_e\) are the same in both models. Indeed the carrier of \(A_e\) is given by multiplication by \(e\); a finite complex basis chosen in \(N\) belongs to \(M\) and is a basis there because the carrier and scalars agree. Orthogonality \(A_eA_f=0\) for \(e\ne f\) is absolute. Every finite list used in a decomposition as a finite-block vector is ground. Density of \(A_{\rm fin}\) in \(A\) descends by the existence of one such finite-block vector in each rational norm ball.

Fix also a ground nonzero contractive multiplicative complex linear functional \(\chi\) on \(A\). For its existence, use the product of coordinate disks \(\{|z|\leq\|a\|\}\), impose the closed linearity and multiplicativity equations, and impose a nonzero value at one fixed ground coordinate supplied by the outer Haar augmentation. Each finite subsystem has a ground witness by using the finitely many scalar values of that outer functional and setting the other coordinates to zero. Ground compactness gives a common solution. This argument does not require that augmentation itself be a ground functional.

## 2. The compact groups of normalized multipliers

For \(e\in I\), let \(U_e\) be the set of all \(u\in A_e\) for which left multiplication by \(u\) is an isometry on \(A_e\). These linear isometries are onto by finite dimension. The set \(U_e\) is a compact group: its defining norm equalities are closed, it is bounded by \(\|u\|=\|e\|\), and its elements are invertible in the block algebra with identity \(e\). All of these constructions use only the same finite-dimensional carrier over the common scalars. In particular \(U_e\) is the same set in both models, and its finite-dimensional topology has the same rational-radius basis.

In each model define \(K\subseteq\prod_{e\in I}U_e\) by requiring
\[
 \left\|\sum_{e\in F}u_e a_e\right\|=\left\|\sum_{e\in F}a_e\right\|,
 \qquad
 \chi\left(\sum_{e\in F}u_e a_e\right)=\chi\left(\sum_{e\in F}a_e\right)
 \tag{1}
\]
for every finite \(F\subseteq I\) and all \(a_e\in A_e\). These are closed finite-coordinate conditions. Their solution set is a subgroup: a tuple satisfying (1) gives an onto isometry of the algebraic direct sum, since each left block action is onto; its inverse and compositions again satisfy (1). Hence \(K\) is compact Hausdorff internally in each model.

Using the density of \(A_{\rm fin}\) and completeness of \(A\), each tuple gives an onto linear isometry \(T\) of \(A\) satisfying \(T(ab)=(Ta)b\) and \(\chi(Ta)=\chi(a)\). Conversely any such \(T\) preserves every block, since \(T(e)=T(e)e\) and \(T(ea)=T(e)a\), and the same applies to its inverse. Thus \(T(e)\in U_e\) is exactly its block coordinate. We use \(T\) and its tuple interchangeably. The topology of the product is the strong operator topology: evaluating on \(e\) reads one coordinate, convergence of all coordinates implies strong convergence on the finite-block span, and all operators have norm one, extending convergence to every element of \(A\).

Let \(K_M\) and \(K_N\) denote the ground and outer groups respectively, viewed as sets of tuples. \(K_M\) is a subgroup of \(K_N\), and it is dense in the outer topology. Indeed for a basic neighborhood of \(T\in K_N\), choose a closed smaller ball around the specified value in each of its finitely many coordinates. The constraints defining \(K\) plus these closed restrictions have the finite intersection property in \(M\): each finite subsystem is realized by a ground tuple which agrees with the outer tuple on all relevant coordinates and equals the identity on all other coordinates. The finite assignment is ground since each member of \(U_e\) is; the collection of all closed conditions belongs to \(M\). Apply compactness of the ground product in \(M\).

By Greenleaf's theorem, in \(N\) the normalized multiplier group is topologically isomorphic to \(G\): if \(\gamma\) is the continuous unitary group character corresponding to \(\chi\), the isomorphism sends \(g\) to
\[
 T_g=\gamma(g)^{-1} L_g,\qquad (L_g a)(t)=a(g^{-1}t).
 \tag{2}
\]
Indeed \(\chi\) is nonzero on the dense algebraic sum of the matrix blocks, and hence nonzero on some block \(A_e\). There it is a unital homomorphism because \(\chi(e)=1\); it is zero on every other block by orthogonality. A complex matrix algebra admits a complex unital homomorphism to \(\mathbb C\) only in dimension one, by simplicity. Thus in the outer model \(\chi\) is precisely the Fourier coordinate of one one-dimensional unitary representation \(\gamma\) of \(G\), first on \(A_{\rm fin}\) and then on \(A\) by continuity. Left translation \(L_g\) acts on that block by \(\gamma(g)\), so the condition \(\chi(Ta)=\chi(a)\) selects exactly the scalar \(\gamma(g)^{-1}\) among the phase multiples of \(L_g\). This gives (2), with no commutativity of \(G\) used.

## 3. Comparing normalized Haar means without comparing measures

We use the following observation for these two compact groups. If \(h\) is continuous on \(K_N\) in \(N\) and its restriction to \(K_M\) is the ground continuous function \(h_0\), then
\[
  \int_{K_N} h\,d\mu_N=\int_{K_M} h_0\,d\mu_M,
  \tag{3}
\]
where the two integrals use their internally computed normalized Haar measures, and the equality compares the resulting complex numbers.

Indeed, given rational \(\varepsilon>0\), in \(M\) choose finitely many points \(s_j\in K_M\) and nonnegative weights \(c_j\in\mathbb R^M\) summing to 1 such that
\[
 \left|\sum_j c_j h_0(t s_j)-\int_{K_M}h_0\,d\mu_M\right|\leq\varepsilon
 \quad\text{for all }t\in K_M.
\]
To do so, use continuity on the compact product \(K_M\times K_M\) to find a finite Borel partition of \(K_M\) on each cell of which the oscillation of \(s\mapsto h_0(ts)\) is less than \(\varepsilon\) uniformly in \(t\). Take one \(s_j\) in each nonempty cell and take its Haar measure as \(c_j\). Left invariance makes \(\int h_0(ts)\,d\mu_M(s)\) independent of \(t\). The displayed inequality for the outer function \(h\) holds on \(K_N\) by density and continuity. Integrating this inequality against \(\mu_N\), use right invariance of normalized Haar measure on the compact group. Thus the two integrals differ by at most \(\varepsilon\), proving (3).

## 4. The actual isomorphism in the ground model

For a finite-block vector \(a=\sum_e a_e\), set
\[
 h_a(T)=\sum_{a_e\ne0}\operatorname{Tr}\!\left(L_{\,a_e T(e)^{-1}}\ \big|\ A_e\right)
 \qquad(T\in K_M),
 \tag{4}
\]
where \(\operatorname{Tr}\) is the trace of a finite-dimensional linear operator and \(T(e)^{-1}\) is the block inverse with identity \(e\). Formula (4) also defines an outer continuous function; the restriction is the same on ground tuples. The trace of left multiplication on \(M_d(\mathbb C)\) is \(d\) times matrix trace. With (2), \(T_g(e)\) corresponds in the \(\pi_e\) block to \(\gamma(g)^{-1}\pi_e(g)\). Peter–Weyl Fourier inversion therefore identifies the outer function (4) with
\[
 g\longmapsto \gamma(g)\sum_e d_e\operatorname{tr}\big(\widehat a(\pi_e)\pi_e(g^{-1})\big)
              =\gamma(g)a(g),
\]
where \(a(g)\) is the finite Fourier polynomial representative. Multiplication by a unitary group character is an isometric convolution-algebra isomorphism. In particular the outer polynomial map is norm preserving and respects convolution.

By (3) applied to \(|h_a|\), the same norm identity \(\|h_a\|_{L^1(K_M)}=\|a\|_A\) holds in \(M\). For \(T\in K_M\), apply (3) to the outer function \(S\mapsto h_a(S)h_b(S^{-1}T)\), which restricts to the same ground continuous function. It follows that \(h_{ab}=h_a*h_b\) holds on \(K_M\) with its ground Haar measure. Thus we have an isometric algebra embedding of \(A_{\rm fin}\) into \(L^1(K_M)\) in \(M\).

Its image is norm dense. In the outer model it consists of all finite Fourier polynomials on \(G\) transported by the isomorphism (2): multiplication by \(\gamma\) permutes matrix-coefficient spaces of irreducibles by twisting. Consequently the ground functions \(h_a\) contain constants and are closed under products and conjugation. Each required witness is another finite-block vector in the outer model, hence an actual member of the same ground \(A_{\rm fin}\); the equality restricts to \(K_M\). They separate points of \(K_M\) directly by (4), using that distinct tuples differ in a block and the trace pairing of square matrices is nondegenerate. Ground-model Stone–Weierstrass gives uniform density in \(C(K_M)\), and \(C(K_M)\) is norm dense in \(L^1(K_M)\). Completing the isometric algebra embedding **inside \(M\)** gives the desired surjective isometric algebra isomorphism \(A\cong L^1(K_M)\). For the one-point group, the construction is literal: there is one one-dimensional block, its phase circle is reduced to the identity by \(\chi\), and the ground reconstruction is again the one-point group.
