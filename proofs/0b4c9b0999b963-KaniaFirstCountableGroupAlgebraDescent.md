# Same-real group-algebra descent for first-countable locally compact groups

**Status:** Complete paper proof for the first-countable case, pending independent external review. This is an extension of the previously treated cases of Tomasz Kania's final [Question 6.2](https://link.springer.com/article/10.1007/s00153-026-01026-2#Sec31), not a separate solution count or a classification of Banach algebras. In particular the proof applies to connected noncompact nonabelian Lie groups, such as the orientation-preserving affine group of the real line, which need not fall in any of the abelian, compact, or compact-open cases.

**Theorem.** Let \(M\subseteq N\) be transitive models of ZFC with the same reals. Let \(A\in M\) be a complex Banach algebra. If \(N\) has an isometric complex Banach-algebra isomorphism \(J:A\to L^1(G,\mu)\), where \(G\) is a first-countable locally compact Hausdorff group and \(\mu\) is a left Haar measure, then \(M\) has an isometric complex Banach-algebra isomorphism \(L^1(H,\nu)\to A\) for a first-countable locally compact Hausdorff group \(H\) in \(M\). No separability or \(\sigma\)-compactness of the whole of \(G\) is assumed. Moreover, under the identification below, \(H\) with its pointwise-norm basis interpreted in \(N\) is topologically isomorphic to \(G\), including equality of all group points under this identification, not just density of the old translations.

The alphabet of scalars, the carrier \(A\), its norm and all algebra operations are fixed in both models. Every element of \(A\) belongs to \(M\), even if selected by means of \(J\) in \(N\). We write \(\lambda_g\) for the left translation \(a(x)\mapsto a(g^{-1}x)\), transported by \(J\) to \(A\), as appropriate. The convolution convention on a left Haar group is
\[
(f*a)(x)=\int f(g)a(g^{-1}x)\,d\mu(g).
\]

## 1. A second-countable open subgroup and separable ground bands

In \(N\) choose a symmetric compact identity neighborhood \(C\) of \(G\). The subgroup \(K=\bigcup_{n\ge1}C^n\) is open and \(\sigma\)-compact. It is second countable: take a symmetric countable local base \((V_n)\) of \(K\); for each \(m,n\), cover \(C^m\) by finitely many translates of \(V_n\) with centers in \(K\). The countable family of all these translates is a base. Indeed, for \(x\in O\) with \(O\) open, choose \(n\) with \(xV_n^2\subset O\) and choose \(m\) with \(x\in C^m\); a selected translate of \(V_n\) containing \(x\) is contained in \(xV_n^2\).

Choose \(p\in A\) whose image under \(J\) is nonnegative, strictly positive almost everywhere on \(K\), zero off \(K\), and has integral \(1\). For example normalize the sum of the indicators of \(C^n\), weighted by \(2^{-n}/(1+\mu(C^n))\). For \(a,b\in A\) put
\[
a\perp b\quad\Longleftrightarrow\quad
\|a+b\|=\|a-b\|=\|a\|+\|b\|.
\]
In \(L^1\), the two nonnegative triangle defects must each vanish almost everywhere, which is equivalent to disjointness modulo null sets of the nonzero loci: no two nonzero complex scalars have equality in both triangle inequalities. Thus \(E=\{p\}^{\perp\perp}\) is \(L^1(K)\) extended by zero. For each \(g\in G\) put \(q_g=\lambda_g p\), one member of the old set \(A\), and \(F_g=\{q_g\}^{\perp\perp}\). This is \(L^1(gK)\) extended by zero. To check the double-orthogonal calculation, if \(a\) is not supported in the prescribed coset, multiply \(J(a)\) by the complementary indicator to get a witness in the single orthogonal disjoint from the chosen positive function but not from \(a\). Since the orthogonal definitions quantify over the same \(A\) with its same norm, \(E,F_g\) are ground closed Banach subspaces. Closedness in \(M\) also follows directly from their definition by intersections of norm-closed sets. All are separable in \(N\). Indeed, on a second-countable locally compact Hausdorff space with a Radon measure, indicators of finite unions of relatively compact base opens approximate measurable finite-measure sets in \(L^1\), by choosing compact and open regularity approximants and covering the compact one inside the open one by finitely many base opens. Rational complex simple functions from that countable family then give norm density. Left translation transports the result for \(K\) to each \(gK\).

Two elementary same-real facts give the descent we need.

* An \(M\)-metric space \(X\) that \(N\) sees as separable is separable in \(M\). In \(M\) choose a maximal \(1/n\)-separated set for each \(n\ge1\). Each is countable in \(N\) by separability, and is countable in \(M\): otherwise it would admit an \(M\)-injection of \(\omega_1^M\), and \(\omega_1^M=\omega_1^N\) since countable ordinal well-orders are coded by reals. Their union is dense by maximality and countable in \(M\).
* For separable \(M\)-metric spaces \(X,Y\) with \(Y\) complete in \(M\), an \(N\)-Lipschitz map \(T:X\to Y\) belongs to \(M\). Fix dense sequences \((x_j)\), \((y_i)\) in \(M\). In \(N\) code by one real the least \(i(j,n)\) such that \(d(T(x_j),y_{i(j,n)})<2^{-n}\). This code is in \(M\). For every \(j\) the sequence it determines is Cauchy in \(M\) and has the same limit there as in \(N\); the inequalities and convergence of this fixed sequence to each fixed point are absolute. In \(M\) extend these dense values uniquely by their Lipschitz bound (use any larger integer bound if needed). The extension agrees with \(T\) by density in \(N\). The graph is recovered as a set in \(M\). In particular no new countable sequences from an *arbitrary* nonseparable ground space have been assumed absent.

It follows that each restriction \(\lambda_g:E\to F_g\) is in \(M\). The full map \(\lambda_g:A\to A\) is also in \(M\). Indeed, for \(T=\lambda_g|_E\), form in \(M\) the map on \(\operatorname{span}(EA)\) given by
\[
\sum_{j=1}^m e_j a_j\longmapsto\sum_{j=1}^m T(e_j)a_j .
\]
This is the restriction of \(\lambda_g\) in \(N\), because translations are right \(A\)-module maps. Thus it is well defined and isometric, facts about the same sets and finite tuples in \(M\). The span is dense: in \(N\) there is a left approximate identity supported in \(K\), obtained by taking integral-one nonnegative bumps supported in successively smaller identity neighborhoods inside this open subgroup. Left translation continuity shows that their left convolutions converge to each \(a\) in norm. Explicitly, the norm error is bounded by \(\sup_{g\in V}\|\lambda_g a-a\|\) for a bump supported in \(V\). The density statement uses only finite tuples, witnesses inside \(A\) and rational errors, hence descends to \(M\). Extend the map by continuity in \(M\); by the same density and uniform norm bound there, the extension equals \(\lambda_g\) in \(N\). This argument descends each multiplier as a whole map without requiring that the collection indexed by the outer \(G\) itself belong to \(M\).

## 2. Normalization and reconstruction of the group and its local topology

In \(M\) choose a contractive complex character \(\chi:A\to\mathbb C\) with \(\chi(p)=1\). In the compact \(M\)-product of disks of radii \(\|a\|\), indexed by \(a\in A\), impose the closed equations of complex linearity, multiplicativity and \(\chi(p)=1\). Each finite list of equations has a solution in \(M\): the \(N\)-augmentation \(\int_G J(a)\,d\mu\) provides the finitely many involved values, all common scalars, and one may fill the other coordinates with zero. Compactness gives \(\chi\).

If \(U\) is a surjective complex-linear isometric right \(A\)-module map, a left approximate identity \((e_i)\) in \(N\) gives
\[
\chi(U(e_i a))=\chi(U(e_i))\chi(a).
\]
With \(a=p\) this identifies the scalar limit \(c_U=\chi(U(p))\); consequently \(\chi\circ U=c_U\chi\). The inverse is also a right-module isometry. Since \(\|p\|=1\), both \(c_U,c_{U^{-1}}\) have modulus at most one, and their product is \(1\); hence \(|c_U|=1\). In particular \(c(g)=c_{\lambda_g}\) is a unitary character of \(G\). It is continuous since \(c(g)=\chi(\lambda_g p)\). Strong continuity of ordinary left translations for left Haar measure is obtained first on \(C_c(G)\) by uniform continuity under translations near the identity on a fixed compact set containing the supports in question, and then on \(L^1\) by \(C_c\)-density and isometry.

Let \(H\) in \(M\) be the group of all such maps \(U\) with \(\chi\circ U=\chi\). We use [Wendel's Theorem 3](https://msp.org/pjm/1952/2-2/pjm-v2-n2-p13-s.pdf#page=5): in the left Haar convention, a linear isometric map on \(L^1(G)\) commuting with right multiplication is of the form \(\zeta\lambda_g\), uniquely for \(|\zeta|=1\) and \(g\in G\). To match Wendel's right Haar convention, inversion transports left Haar to right Haar and reverses the multiplication, so his isometric left centralizers yield exactly these maps. Each \(U\in H\) meets the same equations in \(N\), and for every \(g\in G\) the map
\[
U_g=c(g)^{-1}\lambda_g
\]
belongs to \(M\) by §1 and agreement of scalars; it belongs to \(H\) since its defining equations and surjectivity are absolute over \(A\). Wendel and normalization therefore give in \(N\) a bijective group homomorphism \(\iota:H\to G\) with \(\iota(U_g)=g\).

Give \(H\) its pointwise norm topology in \(M\), a Hausdorff group topology: for the product use isometry of the outer operator in a two-term difference; for the inverse use
\(\|U^{-1}a-V^{-1}a\|=\|a-U(V^{-1}a)\|\).
The pointwise basic sets are defined by finitely many tests on vectors in \(A\) with norm bounds, so the base itself has exactly the same members in \(N\). In \(N\) this base induces precisely the \(G\) topology through \(\iota\). Continuity of \(g\mapsto U_g\) was shown above. For its inverse, given a neighborhood \(O\) of \(1\), choose an open \(V\) with \(VV^{-1}\subset O\) and a nonzero bump in \(C_c(V)\), regarded as a vector \(b\in A\). When \(g\notin O\), \(gV\cap V=\varnothing\), so \(\|U_g b-b\|=2\|b\|\), independently of the phase. Thus a single pointwise test at the identity detects membership in \(O\), and the homomorphism property gives inverse continuity everywhere.

Define \(H_0=\{U\in H:U[E]=E\}\) in \(M\). Under the bijection this is exactly \(K\), since \(U_g E=L^1(gK)\). It is open in \(M\): if \(g\notin K\) the vector \(p\) has disjoint support from \(U_g p\), and \(\|U_g p-p\|=2\), so \(H_0\) contains a basic identity neighborhood. On \(H_0\) it suffices to test the pointwise norm topology on \(E\). On \(a=\sum e_j a_j\) one has the uniform bound
\[
\|U(a)-V(a)\|\leq \sum_j\|U(e_j)-V(e_j)\|\|a_j\|,
\]
and \(\operatorname{span}(EA)\) is dense with all operators isometric. Test only at an \(M\)-dense sequence in \(E\), and take rational-radius norm balls centered at a fixed dense sequence in \(E\), since all the test values lie in \(E\). Finite intersections of these conditions give a single countable base on \(H_0\) in both models: the estimates just given reduce arbitrary tests on \(A\) to those tests. The topology on \(H_0\) is identical as a set of subsets in \(M\) and \(N\), since every union of members of a fixed countably enumerated base is coded by a real. For a common subset \(D\) of \(H_0\), compactness is also absolute: an open cover witnessing failure of compactness can be refined to a subfamily of this same base, coded by one real; this subfamily covers the same point set and has the same finite subcover behavior in both models. So choose in \(N\) a basic identity neighborhood with compact closure in \(H_0\); the opening is in \(M\), its closure is computed by the same topology, and compactness reflects. Thus \(M\) sees \(H\) locally compact and first countable (translate from its open subgroup). We do **not** assume that arbitrary unions of basic opens across all cosets belong to \(M\); outside \(H_0\) the outer topology means the topology generated in \(N\) by the common base.

## 3. Continuous compact supports and comparison of Haar integrals

On \(H_0\) the spaces \(C_c\) agree between \(M\) and \(N\). For the nontrivial inclusion, choose in \(M\) a countable dense subset, using its countable base. Any \(N\)-continuous complex function on \(H_0\) has its values there coded by one real and hence in \(M\); they determine the function uniquely. To see that the graph is reconstructed, take the common countable base and, at each point \(x\), read the unique scalar \(z\) satisfying: for every rational \(\epsilon>0\), some basic neighborhood \(B\ni x\) has all specified dense-set values in \(B\) within \(\epsilon\) of \(z\). Existence and uniqueness of this scalar are absolute for each of the same points, by density, the common base and scalar field. This defines the graph by Separation in \(M\). Continuity, closure of the nonzero locus, and compactness of the resulting support are absolute on \(H_0\).

The spaces \(C_c(H)\) also agree if \(N\) uses the topology specified in §2. Every compact support lies in finitely many open left cosets of \(H_0\). Each such coset is clopen and obtained by left translation by a ground member of \(H\), giving the common topology just analyzed. For an outer \(C_c\) function, restrict it to each of finitely many cosets covering its support and translate back to \(H_0\) to descend these compactly supported functions. In \(M\) glue them and zero elsewhere, using the finitely many coset representatives (a ground tuple), to obtain the same function with compact support. Conversely every ground compact support is covered in \(M\) by finitely many clopen cosets. The pieces have common topology and absolute compactness, so the function is also continuous and compactly supported in \(N\).

Take any left Haar measure \(\nu\) on \(H\) in \(M\). The ground Haar integral restricted to \(C_c(H_0)\) is a positive nonzero left-invariant linear functional in \(N\) as well: all functions and group elements tested are the same, and all norms, signs, sums and translates in the tests agree. The Riesz representation theorem and uniqueness of Haar measure identify this functional with integration against an \(N\)-left Haar measure on \(H_0\). After transport by \(\iota\) it is \(s\mu|_K\) for some \(s>0\) in the common real field. Left translation and the finite coset decomposition give, for every common \(f\in C_c(H)\),
\[
 \left(\int_H f(h)\,d\nu(h)\right)^M
 = s\int_G f(\iota^{-1}(g))\,d\mu(g) \qquad\text{in }N .
\tag{1}
\]
In particular the norm formula follows by taking \(|f|\). This comparison does not identify the two models' \(\sigma\)-algebras of arbitrary measurable subsets of \(H\).

## 4. Integrating the ground normalized action

For \(f\in C_c(H)^M\) in \(M\) define the bounded operator
\[
R_f(a)=\int_H f(h)h(a)\,d\nu(h).
\]
This is a Bochner integral: the integrand is continuous, its image on its compact support is norm-compact and separable, and its norm is bounded there. The norm bound is \(\|R_f\|\leq\|f\|_{1,\nu}\). Also \(R_{f*k}=R_fR_k\) for \(f,k\in C_c(H)^M\): apply Fubini on the product of their compact supports, use \(s(t(a))=(st)(a)\), and substitute \(u=st\) in the inner integral using left Haar invariance. The integrands have compact support, and \(f*k\in C_c(H)^M\) by ordinary convolution theory in \(M\).

Fix \(a\in A\) and a ground bounded linear functional \(\ell\) on \(A\). The function \(h\mapsto f(h)\ell(h(a))\) is a common \(C_c(H)\) function. Apply (1). Each such \(\ell\) still has the same boundedness in \(N\) since its domain and scalars are the same, and the ground dual separates the common points of \(A\) by Hahn–Banach in \(M\). Thus the ground integral for \(R_f(a)\) agrees in \(N\) with the Bochner integral of \(g\mapsto s f(\iota^{-1}(g)) U_g(a)\) against \(\mu\). Under \(J\) this is convolution on the left by the compactly supported continuous function
\[
 b_f(g)=s\,c(g)^{-1} f(\iota^{-1}(g)).
\tag{2}
\]
This follows directly from \(\lambda_g a(x)=a(g^{-1}x)\) and the left-Haar convolution formula, first on compactly supported continuous vectors and then by \(L^1\) norm continuity. There is no modular-function factor: only left translations and left Haar were used; the factor \(c(g)^{-1}\) corrects the normalization by \(\chi\), and \(s\) is the Haar scaling in (1).

The \(A\)-element of \(N\) corresponding under \(J\) to \(b_f\) is a member of the ground carrier. It therefore witnesses, in \(M\), the formula
\[
\exists b\in A\ \forall a\in A\ (R_f(a)=ba).
\]
It is unique: in \(N\) the usual right approximate identity in \(L^1(G)\) shows that \(bA=0\) implies \(b=0\), which is the same statement about \(A\) in \(M\). This gives the map \(\Phi(f)=b\) by a ground definition, not by descending \(J\) as a graph. Formula (2), \(|c(g)|=1\), and (1) on \(|f|\) give
\[
\|\Phi(f)\|=\int_G |b_f(g)|\,d\mu(g)
             =\left(\int_H |f(h)|\,d\nu(h)\right)^M .
\]
Linearity follows from integration and uniqueness; multiplicativity follows from \(R_{f*k}=R_fR_k\) and faithfulness of left multiplication. The image is dense: in \(N\) equation (2) ranges over *all* \(C_c(G)\), since \(\iota\) is a homeomorphism for the common basis and every compactly supported continuous function so pulled back, including after multiplication by the reciprocal phase/scalar, is a ground \(C_c(H)\) function. Their classes are dense in \(L^1(G)\). The resulting density statement refers only to the ground map on the ground set \(C_c(H)^M\) and the same norm and carrier \(A\), so it holds in \(M\). In \(M\), \(C_c(H)\) is dense in \(L^1(H,\nu)\); extending the isometric homomorphism by completion gives the asserted isometric Banach-algebra isomorphism onto \(A\).

**Source and overlap check.** Kania, *Canonical reconstruction and forcing absoluteness of standard structures*, *Archive for Mathematical Logic* 65 (2026), 845–871, §6, Q6.2, DOI 10.1007/s00153-026-01026-2; his printed example is the locally compact **abelian** case. J. G. Wendel, *Left centralizers and isomorphisms of group algebras*, *Pacific J. Math.* 2 (1952), 251–261, Theorem 3. Public main at `75bf769c` contains the abelian, compact, and compact-open addenda, but not the first-countable case; this proof overlaps those where the hypotheses intersect and requires a new separable-band coding step for the remaining groups. The references and targeted follow-up searches did not locate a published first-countable descent statement. The countable-base and no-new-real arguments do not apply to an arbitrary non-first-countable group.
