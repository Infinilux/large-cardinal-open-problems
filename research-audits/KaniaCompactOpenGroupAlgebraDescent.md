# Group-algebra descent for groups with a compact open subgroup

**Status:** Complete paper proof, pending independent review.
**Theorem.** Let \(M\subseteq N\) be transitive models of ZFC with the same reals, and let \(A\in M\) be a complex Banach algebra. Suppose \(N\) sees an isometric complex Banach-algebra isomorphism \(A\cong L^1(G)\), where \(G\) is a locally compact Hausdorff group with a compact open subgroup. Then \(M\) sees an isometric complex Banach-algebra isomorphism \(A\cong L^1(H)\), where \(H\) is a locally compact Hausdorff group with a compact open subgroup.

By van Dantzig's theorem this covers all totally disconnected locally compact \(G\), and in that case \(H\) is also totally disconnected. No countability, commutativity, or normality of the compact open subgroup is needed. This is an extension of the compact and locally compact abelian cases of Kania's [Question 6.2](https://doi.org/10.1007/s00153-026-01026-2), not a classification of all Banach algebras or a claim for all locally compact groups.

Use left Haar measures, left translations \(\ell_g a(x)=a(g^{-1}x)\), and convolution \((a*b)(x)=\int a(y)b(y^{-1}x)\,dy\). In \(N\) fix the identification, a compact open subgroup \(K\leq G\), and Haar measure normalized by \(m_G(K)=1\). Write \(\chi\) for a character of \(A\) to be constructed, not for the augmentation of \(L^1(G)\). We use the same ground carrier \(A\) and its fixed operations in both models. In particular each member of \(A\) belongs to \(M\), even when described by means of the outer identification. The two models have the same scalars and agree on any finite tuple of ground objects and on all the norm inequalities involving ground vectors.

## 1. The subgroup and coset bands in the ground algebra

Write \(p=1_K\) under the identification in \(N\). This is one element of \(A\), hence belongs to \(M\). For \(u,v\in A\) define \(u\perp v\) by the two norm equations
\[
 \|u+v\|=\|u-v\|=\|u\|+\|v\|.
\]
In \(L^1\) this says that \(u,v\) are disjointly supported modulo null sets: the two triangle defects are nonnegative pointwise and integrate to zero, and a pair of nonzero complex numbers cannot attain equality for both signs. For \(q\in A\), let \(F_q=\{q\}^{\perp\perp}\), with complements taken in \(A\). Then \(E=F_p\) is, in \(N\), \(L^1(K)\) extended by zero; both \(E\) and the bands \(F_q\) are sets in \(M\) and absolute. For a function nonzero almost everywhere on one coset and zero elsewhere, the double complement is exactly its coset band: if a vector has nonzero part off the coset, its own off-coset part witnesses failure of membership in the double complement.

In \(N\), right convolution by \(p\) identifies \(Ap\) with the isometric copy of \(\ell^1(G/K)\) spanned by \(1_{gK}\). Indeed, for \(a\in C_c(G)\),
\[
 (a*p)(x)=\int_{xK}a(y)\,dm_G(y),
\]
and \(a\) has support in finitely many cosets because the cosets are open and partition \(G\); the formula extends to all of \(A\) by density. Each \(1_{gK}\) has norm one and is fixed by right convolution by \(p\). Since cosets are disjoint, the norm of a finite sum of these indicators is the \(\ell^1\) norm of the coefficients. The extreme points of the complex unit ball of \(Ap\) are thus precisely the vectors \(\zeta 1_{gK}\) with \(|\zeta|=1\): a vector with two nonzero entries admits a norm-preserving perturbation by transferring a small amount of coefficient modulus, and a unit vector supported at one index is extreme by strict convexity of that coordinate's complex disk. Extremality quantifies over the same ground unit ball and is absolute. For each such \(q\), \(F_q=L^1(gK)\) in \(N\), a closed right \(E\)-module; \(\ell_g:E\to F_q\) is a surjective right \(E\)-module isometry.

There is a contractive complex character \(\chi:A\to\mathbb C\) with \(\chi(p)=1\) in \(M\). In \(M\) take the compact product with one disk \(\{z:|z|\leq\|a\|\}\) for every \(a\in A\). Impose the closed linearity and multiplicativity equations and the normalization at \(p\). In \(N\) the augmentation \(\int_G a\) satisfies all these requirements, and its finite tuples of values lie in \(M\). Hence every finite subsystem has a solution in \(M\) (fill all unused coordinates with zero). Compactness in \(M\) gives the asserted \(\chi\).

## 2. Normalized translations and finite-block interpolation

Use Wendel's [*Left centralizers and isomorphisms of group algebras*, Theorem 3](https://msp.org/pjm/1952/2-2/pjm-v2-n2-p13-s.pdf#page=5), with the sides interchanged from its right-Haar convention. A surjective linear isometry \(U:L^1(G)\to L^1(G)\) satisfying \(U(ab)=U(a)b\) is uniquely of the form \(\zeta\ell_g\) with \(|\zeta|=1\). We will also use this for \(K\).

For any such \(U\) in \(N\) and any left approximate identity \(e_i\) in \(L^1(G)\), the right-module law gives
\[
 \chi(U(e_i a))=\chi(U(e_i))\chi(a).
\]
Taking \(a=p\) first gives \(\chi(U(e_i))\to\chi(U(p))\), so \(\chi\circ U=\chi(U(p))\chi\). As \(\|p\|=1\) and the inverse \(U^{-1}\) is also a right-module isometry, the two corresponding scalars have modulus at most one and product one. Thus there is a unique unit phase making \(\ell_g\) preserve \(\chi\); write \(U_g\) for the resulting map. Uniqueness shows \(U_gU_h=U_{gh}\). If \(k\in K\), then \(\ell_k(p)=p\), so \(U_k=\ell_k\).

Let \(\mathscr B\) be the set of central idempotents \(b\) of \(E\) such that \(E_b=bE\) is finite-dimensional. All these data are absolute: finite spanning bases and their witnesses are finite tuples from the algebra; quantification over the scalar field is unchanged. The Fourier decomposition of \(L^1(K)\) identifies \(\mathscr B\) with the finite sums of the identities of its irreducible matrix blocks (including the zero sum). To see this, a central idempotent acts on each irreducible matrix block as zero or identity, and a nonzero action on infinitely many blocks prevents its range ideal from being finite-dimensional. The Fourier transform is faithful, so the finite support determines the finite sum of block identities. Thus
\[
 D=\bigcup_{b\in\mathscr B}E_b
\]
is exactly the convolution algebra of trigonometric polynomials in \(N\), and a dense linear subalgebra of \(E\) in both models by Peter–Weyl and the usual density of continuous functions in \(L^1\). An element of \(D\) has a unique continuous polynomial representative on \(K\): nonempty open sets in a compact group have positive Haar measure.

Fix any absolute extreme point \(q\) described in §1. For each \(b\in\mathscr B\), the space \(F_q b=\{v b:v\in F_q\}\) is absolute and finite-dimensional, of the same dimension as \(E_b\) by any reference coset translation in \(N\). The union of the spaces \(F_q b\) is dense in \(F_q\), by translating the density of \(D\) into this coset. This density descends, as it is a formula about the same vectors and rational errors.

In \(M\) choose, for every \(d\in D\), a \(b_d\in\mathscr B\) with \(d=d b_d\). Form the product of the closed balls of radius \(\|d\|\) in \(F_q b_d\), with coordinates \(T(d)\). Impose the closed equations of complex linearity, \(\|T(d)\|=\|d\|\), \(\chi(T(d))=\chi(d)\), and
\[
 T(de)=T(d)e\qquad(d,e\in D).
\]
All finite subsystems are satisfiable in \(M\): a normalized translation \(U_g\) with the specified coset in \(N\) is a simultaneous witness there, any finite tuple of its values lies in \(M\), and unused coordinates can be set to zero. Compactness therefore produces a linear isometry on \(D\) in \(M\). The same argument applies with finitely many additional closed conditions \(T(d_i)=v_i\) whenever these are met by an outer normalized translation and \(v_i\in A\).

The isometry extends to a right \(E\)-module map \(T:E\to F_q\) by density and continuity of multiplication. It is onto: for each \(b\in\mathscr B\), \(T(x)=T(xb)=T(x)b\) for \(x\in E_b\), so \(T(E_b)\subseteq F_q b\). The finite-dimensional isometry is onto that block by equality of dimensions. The range of \(T\) is closed as \(E\) is complete, and it contains the dense union of the \(F_q b\)'s. In \(N\), if \(gK\) is the coset of \(q\), then \(U_g^{-1}T\) is a surjective isometric right \(E\)-module map of \(E\) preserving \(\chi\) there. Wendel for \(K\) makes this a unit phase times \(\ell_k\) for some \(k\in K\). Evaluating \(\chi\) at \(p\) makes the phase \(1\); hence \(T=U_{gk}|_E\) in \(N\).

The full map \(U_{gk}\) can now be recovered *in* \(M\). On the span of \(EA\) define
\[
 \sum_{i=1}^m e_i a_i\ \longmapsto\ \sum_{i=1}^m T(e_i)a_i.
 \tag{1}
\]
In \(N\) this is the restriction of \(U_{gk}\); thus it is well-defined and isometric, facts about the same finite lists and the same algebra in \(M\). The span of \(EA\) is dense: in \(N\) one may choose a left approximate identity for \(L^1(G)\) supported in \(K\), since \(K\) is an open neighborhood of the identity; the existential density statement again descends. Also the span of \(DA\) is dense by approximation of each \(e_i\) by \(D\) in (1). The extension of (1) by completion in \(M\) agrees with \(U_{gk}\) in \(N\) by density and continuity. It preserves \(\chi\), is a right \(A\)-module map, and is onto over the same carrier. This both constructs and uniquely determines the extending ground map from the values on \(D\).

## 3. The reconstructed locally compact group

In \(M\) let \(H\) be the group of all \(\chi\)-preserving surjective linear isometric right \(A\)-module maps of \(A\). Give it the topology of pointwise norm convergence on \(A\). It is a Hausdorff topological group: for isometries, product continuity follows from the triangle inequality at a fixed vector and its image under the limiting second map; for inversion use
\[
 \|U^{-1}(a)-V^{-1}(a)\|=\|a-U(V^{-1}(a))\|.
\]
There is in \(N\) an injective group homomorphism \(\iota:H\to G\) taking \(U_g\) to \(g\) by Wendel and the uniqueness of normalization. This is an assertion about the old set \(H\); no claim is made that \(H\) contains all the maps which \(N\) could construct.

Let \(H_0=\{h\in H:h(p)=p\}\). Under \(\iota\) it consists exactly of the old maps whose translations lie in \(K\). It is open in \(M\): for \(g\notin K\), \(\|U_g(p)-p\|=2\) since the two coset bands have disjoint supports. It is compact in \(M\). In fact, take the compact closed solution space of §2 for \(q=p\). Every solution extends to an element of \(H_0\) by (1), and every member of \(H_0\) restricts to a solution, since right-module maps commute with multiplication by each \(b\). Restriction is continuous, and its inverse is continuous: on a vector \(\sum_i d_i a_i\) the norm difference of two extended maps is bounded by \(\sum_i \|T(d_i)-T'(d_i)\|\|a_i\|\); approximate any \(a\in A\) by such a vector, using the uniform norm-one bound for all maps. Thus \(H_0\) is a compact open subgroup in \(M\).

Every left coset \(gK\) in \(N\) is hit by \(\iota\), by applying the construction to \(q=1_{gK}\). In \(M\) the cosets \(sH_0\) thereby correspond bijectively to the cosets \(gK\) of \(N\): the relation \(\iota(s)^{-1}\iota(t)\in K\) is exactly \(s^{-1}t\in H_0\). In addition, \(\iota[H_0]\) is dense in \(K\) in \(N\). The representation \(k\mapsto\ell_k\) on \(A\) is strongly continuous by the standard left-translation continuity in \(L^1(G)\) (first check on \(C_c(G)\), then use density and that the translations are isometries). It is injective, and \(K\) is compact, so its topology is precisely the pointwise norm topology of its image. It suffices there to test finitely many \(D\)-coordinates: the same estimate on the span of \(DA\) just proved controls the other coordinates. Given an outer \(k\in K\) and any finite set of \(d_i\in D\), the values \(\ell_k(d_i)\) are ground vectors. Impose exactly these values in the last part of the compactness construction, with \(q=p\). The resulting \(h\in H_0\) agrees on those tests, proving density in the outer \(K\). This argument does not use persistence of compactness of the old set \(H_0\) into \(N\).

## 4. Polynomial coefficients, Haar and the isometry

Normalize Haar measure of \(H\) in \(M\) by \(m_H(H_0)=1\). For \(d\in D\) and \(b\in\mathscr B\) supporting \(d\), define on \(H_0\)
\[
 f_d(h)=\operatorname{tr}\!\left(L_{h^{-1}(d)}\big|_{E_b}\right),
 \tag{2}
\]
where \(L_u\) is left convolution by \(u\) in the finite-dimensional algebra \(E_b\). The right-module law guarantees \(h^{-1}(d)\in E_b\). The trace and the resulting continuous function are formed in \(M\). In \(N\), for \(k=\iota(h)\in K\), this equals the continuous polynomial representative \(d(k)\): with \(\widehat d(\pi)=\int_K d(t)\pi(t)\,dt\), the trace of left multiplication on the block \(M_{n_\pi}(\mathbb C)\) is \(n_\pi\operatorname{tr}\) of the multiplying matrix. Applied to the \(\pi\)-block of \(\ell_{k^{-1}}d\), it gives the summand \(n_\pi\operatorname{tr}(\pi(k^{-1})\widehat d(\pi))\) of the finite Peter–Weyl inversion formula. Blocks outside the support contribute zero. This also proves independence of the chosen \(b\).

The functions \(f_d\) form, in \(M\), a unital self-adjoint, point-separating algebra on \(H_0\). For each pair of ground polynomials, their pointwise product and each complex conjugate on \(K\) are polynomials (by tensor products and conjugate representations), whose vectors belong to the same ground \(D\). Restricting to the old points verifies the closure assertions in \(M\). The constant \(1\) comes from \(d=p\). Separation follows from Peter–Weyl on \(K\), since distinct old maps correspond to distinct points of \(K\) and the separating polynomial is again a member of \(D\). Stone–Weierstrass in \(M\) therefore gives uniform density in \(C(H_0)\).

If \(G\) is totally disconnected, the compact group \(K\) is zero-dimensional. For two distinct old points of \(H_0\), choose in \(N\) a clopen subset of \(K\) separating their images, and approximate its characteristic function uniformly within \(1/3\) by a polynomial \(d\in D\). Then the ground function \(\Re f_d\) avoids the interval \([1/3,2/3]\) on the same underlying set \(H_0\), so the ground subset \(\{\Re f_d>1/2\}\) is clopen and separates those points in \(M\). Thus \(H_0\), and hence \(H\) as a union of clopen cosets, is totally disconnected in \(M\).

The two normalized Haar integrals agree on polynomials:
\[
 \int_{H_0} f_d\,dm_H=\int_K d\,dm_G.
 \tag{3}
\]
In \(N\) the left side, computed in \(M\), is a linear functional of \(d\in D\) with the same sup-norm bound as on \(K\) since \(\iota[H_0]\) is dense. It is well-defined, positive on nonnegative polynomials, and sends \(1\) to \(1\). Extend it by uniform continuity to \(C(K)\) by Peter–Weyl/Stone–Weierstrass; positivity extends by real polynomial approximation and addition of an arbitrarily small positive constant. It is invariant under the old subgroup, because left translation of a polynomial by an old \(h\in H_0\) restricts to the ground translate on \(H_0\), and ground Haar is invariant. Invariance extends to \(K\) by density and norm continuity of translations on \(C(K)\). By uniqueness of normalized Haar this gives (3). It also gives the following comparison, for subsequent use: if \(F\in C(K)\) in \(N\) restricts to \(F_0\in C(H_0)\) in \(M\) along \(\iota\), then their integrals agree. Approximate \(F_0\) using the ground polynomials with arbitrarily small uniform error; the error bound holds on all of \(K\) by density, so (3) gives equality upon taking the limit.

Choose a set of representatives \(s\) of left cosets \(H/H_0\) in \(M\). For a function \(f\) on \(H\) supported in a single chosen coset, with \(f(sh)=f_d(h)\) on that coset, set \(\Phi(f)=s(d)\). Extend this linearly to all finite coset polynomial sums. The definition is unambiguous: continuous functions on compact cosets are determined by their \(L^1\) classes, and \(d\mapsto f_d\) is injective by density in \(K\). The norm of a single cell agrees by the integral comparison applied to \(|d|\), with restriction \(|f_d|\). This is exactly \(\|s(d)\|=\|d\|\). Distinct cell functions have disjoint coset supports; their images have disjoint supports on the corresponding outer cosets. Their \(L^1\) norms thus add on both sides. The finite-cell polynomial subspace is dense in \(L^1(H)\) in \(M\), because compactly supported continuous functions meet finitely many cosets and (2) is uniformly dense on each such coset. The image is dense in \(A\): in \(N\), any compactly supported continuous function on \(G\) meets finitely many \(gK\)'s, represented by the ground \(s\)'s, and the \(s(D)\)'s are dense in their coset bands. The last statement is about the same finite sums and norm inequalities in \(M\). Thus \(\Phi\) extends in \(M\) to a surjective linear isometry \(L^1(H)\to A\).

## 5. Compatibility with convolution

Work in \(M\). For \(f\in C_c(H)\) integrate the continuous Banach-valued action to form
\[
 R_f(a)=\int_H f(h)h(a)\,dm_H(h).
\]
The integral exists over a compact support (continuous Banach-valued functions on a compact set have compact, hence separable, norm image), with \(\|R_f\|\leq\|f\|_1\). Extend in \(f\) to all of \(L^1(H)\). For compactly supported continuous \(f,g\), Fubini and left Haar invariance give \(R_{f*g}=R_fR_g\), because \(s(t(a))=(st)(a)\); continuity extends the identity to \(L^1(H)\).

For a polynomial cell as in §4, the ground integral tested against any \(\lambda\in A^*\cap M\) equals
\[
 \int_{H_0} f_d(h)\lambda\bigl(s h(a)\bigr)\,dm_H(h)
   =\int_K d(k)\lambda\bigl(s\,\ell_k(a)\bigr)\,dm_G(k).
 \tag{4}
\]
Here the functions are continuous on their respective compact groups, agree along \(\iota\), and the ground restriction is a function constructed in \(M\). The equality is the comparison following (3). On the outer side of (4), \(U_k=\ell_k\) on \(K\), and \(\int_K d(k)\ell_k(a)\,dm_G(k)=d*a\) in \(A\) by the convolution formula (or first on \(C_c(G)\) and then by \(L^1\) continuity). The right side of (4) is therefore \(\lambda(s(d*a))=\lambda(s(d)*a)\) by the right-module law. The ground dual separates all vectors of \(A\) by Hahn–Banach in \(M\); each of its given functionals retains its boundedness in \(N\) over the same carrier and scalars. Consequently \(R_f(a)=\Phi(f)a\) for the polynomial cell, and by linearity and continuity for all \(f\in L^1(H)\).

Finally left multiplication on \(A\) is faithful: in \(N\) a right approximate identity for \(L^1(G)\) shows that \(aA=0\) implies \(a=0\), a conclusion for the fixed ground algebra too. Since \(R_{f*g}=R_fR_g\), faithfulness proves \(\Phi(f*g)=\Phi(f)\Phi(g)\). This completes the isometric Banach-algebra reconstruction in \(M\).

**Sources.** Kania, *Canonical reconstruction and forcing absoluteness of standard structures*, *Archive for Mathematical Logic*, final §6, Question 6.2, linked above; Wendel 1952, Theorem 3, linked above; Peter–Weyl and compact Fourier inversion in A. W. Knapp, [*Advanced Real Analysis*, Ch. VI, Compact and Locally Compact Groups](https://projecteuclid.org/ebooks/books-by-independent-authors/Advanced-Real-Analysis/chapter/Chapter-VI-Compact-and-Locally-Compact-Groups/10.3792/euclid/9781429799911-6). In the project this is an addendum to the abelian and compact cases, not a separate problem count.
