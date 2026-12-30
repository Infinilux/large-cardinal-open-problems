# A common UDSP modulus for all real and complex JB*-triples (Problem 10.2)

Source: Peralta–Saavedra, [Double spheres, measures of eccentricity, partial isometries and tripotents](https://arxiv.org/pdf/2612.39683#page=61), Problem 10.2. We prove that **every real or complex JB*-triple with complete tripotents has UDSP and a single common modulus can be chosen across the entire class**. The modulus is constructive up to compact finite-dimensional minima over the exceptional Cartan factors; no explicit optimal formula is claimed. In particular, the exceptional abstract factors are covered, and the actual antipode is constructed in the original triple, not merely its bidual.

We use the concrete JC*-triple construction in [ConcreteTripleUniformity.md](ConcreteTripleUniformity.md), but need a simultaneous version on arbitrary Cartan representations. We recall the required standard structure theorems. The complex JB*-triple Gelfand–Naimark theorem (Friedman–Russo) and the real analogue (Fernández, Martínez and Peralta, [Surjective isometries between real JB*-triples](https://www.ugr.es/~fqm199/Documentos/Surjective%20isometries%20between%20real%20JB-triples.pdf#page=16), Proposition 3.1) give an isometric triple embedding of \(E\) into the atomic part of \(E^{**}\), an \(\ell_\infty\)-sum of real or complex Cartan factors \(C_i\), with each coordinate image weak* dense. Types I–IV are concrete JC*-triples (the spin type via its operator realization), also when regarded as real or restricted to a real form. The remaining exceptional Cartan factors and their real forms comprise only finitely many finite-dimensional types (complex types V, VI; real octonionic types). See the Cartan classification in the same reference, Section 2. We can therefore use uniform finite-dimensional compactness constants over that finite exceptional list.

Fix a complete tripotent \(e\in E\) (equivalently an extreme point of its ball) and \(a\in B_E\) with \(\|a-e\|\ge\varepsilon>0\), \(0<\varepsilon\le2\). Each coordinate \(e_i\) is complete in \(C_i\): the Peirce-0 projection of \(e_i\) vanishes on the coordinate image of \(E\), because \(P_0(e)E=0\); its weak* continuity and coordinate density imply it vanishes on the factor. We omit zero factors. We use the Peirce-2 JB*-algebra \(E_2(e)\) with unit \(e\), product \(\{x,e,y\}\) and involution \(x^{*e}=\{e,x,e\}\). Let
\[
 h=\operatorname{Re}_e(P_2(e)a)
\]
there, a self-adjoint contraction, and \(h_i\) its coordinate images. This is a compatible functional calculus in each \(C_i{}_2(e_i)\).

## 1. A strict uniform cutoff lemma for the exceptional factors

Let \(C\) be a finite-dimensional Cartan factor in the exceptional list, \(p\) a nonzero tripotent of \(C\), and \(a\in B_C\). Suppose
\[
 \operatorname{Re}_p(P_2(p)a)\le(1-\gamma)p,\qquad\gamma>0.
 \tag{1}
\]
Then
\[
 \|a+p-P_0(p)a\|<2. \tag{2}
\]
Here \(-p+P_0(p)a\) is a unit vector, orthogonal sum of a norm-one tripotent and a contraction. To prove (2), suppose equality occurs and choose a norm-one functional \(\phi\) with \(\phi(a+p-P_0(p)a)=2\) (take real part if needed). The two summands \(a\) and \(p-P_0(p)a\) lie in the ball, hence \(\phi(a)=\phi(p-P_0(p)a)=1\). Put \(a_0=P_0(p)a\). In this finite-dimensional triple write its spectral expansion \(a_0=\sum_j\lambda_j q_j\), where the \(q_j\) are mutually orthogonal tripotents orthogonal to \(p\), \(0<\lambda_j\le1\). Let \(q\) be the sum of the \(q_j\) with \(\lambda_j=1\), or zero if none. On the \(\ell_\infty\)-span of this family and \(p\), the norm bound of \(\phi\), together with \(\phi(p-a_0)=1\), implies
\[
 \phi(p)\ge0,\quad \phi(q)\le0
 \quad\text{as real numbers},\qquad \phi(p-q)=1.
\]
Indeed any coefficient of \(\phi\) at a spectral value strictly less than one must vanish, and all other contributions have their signs aligned in the norming equality.

If \(q\ne0\), then \(P_2(q)a=P_2(q)a_0=q\), and the standard face theorem of JB*-triples gives \(a=q+b\) with \(b\in B_{C_0(q)}\) (the face through a tripotent is \(q+B_{C_0(q)}\)). Orthogonality of \(q,b\) forces \(|\phi(b)|\le1-|\phi(q)|\) by the \(\ell_\infty\)-sum norm. Since \(\phi(a)=1\), this implies \(\phi(q)=0\); the same is trivial for \(q=0\). Hence \(\phi(p)=1\). A norm-one functional taking value one at a tripotent is supported on its Peirce-2 corner, and its restriction is a state there (see the source Lemma 5.15(a), and its Peirce/state discussion, equally valid for real triples). Thus (1) gives \(\operatorname{Re}\phi(a)\le1-\gamma\), contradicting \(\phi(a)=1\). This proves (2).

For any fixed \(\gamma>0\) small enough (we only use values \(\le1\)), there is a common \(\tau(\gamma)>0\) such that (1) implies the left side of (2) is \(\le2-\tau(\gamma)\) over the entire finite exceptional list. In each finite-dimensional factor, the set of pairs \((p,a)\) in question is compact: norm-one tripotents form a closed subset of the unit sphere, the ball is compact, and (1) is closed. For the last fact, the positive element in the variable Peirce-2 algebra has a bounded self-adjoint square root in that algebra; pass to a convergent subsequence of roots and use continuity of the Peirce operations and square. The maximum in (2) is strictly less than 2 by compactness; take the smallest positive gap over the finite list, ignoring empty sets.

## 2. The global lowest spectral value detects distance from the complete tripotent

Put \(c=\inf_i\min\sigma(h_i)\in[-1,1]\). We show that for the fixed distance \(\varepsilon\) there is a universal \(\eta=\eta(\varepsilon)>0\), \(\eta\le1\), with \(c\le1-\eta\).

By the isometric representation some coordinate satisfies \(\|a_i-e_i\|\ge\varepsilon/2\). If it is concrete, the domain-range estimate of the preceding note (take adjoints if necessary in that factor alone) yields \(\min\sigma(h_i)\le1-\varepsilon^2/16\); taking adjoints preserves this spectrum by the Peirce-2 algebra identification. If it is exceptional, compactness gives a positive gap from 1. Indeed the set of pairs with \(e_i\) a complete tripotent and \(a_i\) a ball contraction at distance at least \(\varepsilon/2\) is compact (completeness is the closed identity \(P_0(e_i)=0\)). If the minimum spectrum tends to 1, then \(h_i\to e_i\) in the corresponding variable corner since \(h_i\le e_i\) and the spectral order-unit norm controls the difference. At a limit pair \(e',a'\), continuity gives \(\operatorname{Re}_{e'}P_2(e')a'=e'\). But \(P_2(e')a'\) and its involution are ball elements of the corner whose average is the extreme unit \(e'\). Therefore \(P_2(e')a'=e'\); the face theorem and completeness imply \(a'=e'\), contradicting the distance. Taking the minimum of these positive gaps over the finite exceptional types yields \(\eta_{\rm exc}(\varepsilon)\) (take 1 if no such pair occurs). Set \(\eta=\min(1,\varepsilon^2/16,\eta_{\rm exc}(\varepsilon))\).

## 3. Uniform spectral smoothing and clipping in E

Set \(\Delta=\eta^2/8\). Choose \(N\) disjoint narrow transition intervals around thresholds \(t_j\in(c+\Delta/2,c+\Delta)\). Choose a *witness factor* with \(\min\sigma(h_i)<c+\Delta/2\), which exists by the definition of infimum. If it is exceptional, choose the intervals additionally to avoid its finite spectrum; this is always possible inside a nonempty open interval.

In \(E_2(e)\) choose real continuous functional calculus elements \(g_j=g_j(h)\) that equal zero below the corresponding transition, equal the unit \(e\) above it, and are between zero and \(e\). Put \(x_j=e-g_j,\ F_j=e-g_j^2\) (squares in the corner). Define
\[
 w_j=-F_j+B(x_j,e)a,\qquad
 B(x,e)=I-2L(x,e)+Q(x)Q(e),\qquad
 w=N^{-1}\sum_jw_j\in E .
\]
These are intrinsic triple expressions, with the continuous functional calculus in the original space. In each factor put \(p_j=\chi_{(-\infty,t_j]}(h_i)\), a corner projection which is a tripotent below \(e_i\), possibly zero. Define the factor comparison \(v_j=-p_j+P_0(p_j)a_i\), interpreting it as \(a_i\) for \(p_j=0\). When the transition contains no spectral point, the value of \(g_j\) in that factor is exactly \(e_i-p_j\), so \(w_j=v_j\). This follows from the Peirce identity \(B(p_j,e_i)=P_0(p_j)\) for a projection \(p_j\le e_i\): \(L(p_j,e_i)=L(p_j,p_j)\), \(Q(p_j)Q(e_i)=P_2(p_j)\), and the Peirce eigenvalues give the identity.

In a concrete factor, the proof of [ConcreteTripleUniformity.md](ConcreteTripleUniformity.md) applies with the global lower spectral value \(c\): if \(p_j\ne0\), its projection comparison satisfies
\[
 \|a_i-v_j\|\le M=\sqrt{4-3\eta^2/4};
\]
if \(p_j=0\), the error is zero. The operator formula for \(w_j\) agrees with the intrinsic one as proved there. Simultaneous smoothing at the disjoint bands gives
\[
 \left\|w_i-N^{-1}\sum_jv_j\right\|\le 1/N+2/\sqrt N.
\]
This uses only disjoint spectral supports, factor by factor, uniformly. Also each concrete \(w_j\) is a contraction by the row/column argument.

In an exceptional factor, every nonzero \(p_j\) satisfies
\[
 \operatorname{Re}_{p_j}P_2(p_j)a_i
    =U_{p_j}^{e_i} h_i\le t_jp_j\le(1-7\eta/8)p_j.
\]
The equality uses the Peirce-2 corner compression in the \(e_i\)-algebra and compatibility of its involution. The strict-gap lemma gives \(\|a_i-v_j\|\le2-\tau(7\eta/8)\) for all nonzero \(p_j\), and zero otherwise. Every comparison is a contraction by Peirce orthogonality. Let \(d\) be a uniform upper bound on dimensions of all exceptional factors. At most \(d\) of the disjoint transition intervals meet the finite spectrum of \(h_i\). For every other \(j\) we have exact \(w_j=v_j\). For the at most \(d\) remaining indices, use the crude bound \(\|w_j\|\le5\) from \(\|F_j\|,\|x_j\|,\|e_i\|,\|a_i\|\le1\) and the triple operator norm inequalities, so \(\|w_j-v_j\|\le6\). The average error is at most \(6d/N\), uniformly even across infinitely many copies of the exceptional factors.

Let \(M_0=\max(M,2-\tau(7\eta/8))<2\) and \(r_N=1/N+2/\sqrt N+6d/N\). The isometric embedding and these uniform factor estimates imply
\[
 \|w\|\le1+r_N,\qquad \|a-w\|\le M_0+r_N .
 \tag{3}
\]
We also have an exact antipodal component in the chosen witness factor. In fact its nonzero spectral projection \(p_0=\chi_{(-\infty,c+\Delta/2]}(h_i)\) is below every cutoff; the concrete operator formula shows \(w_i=-p_0+b_0\) with \(b_0\in C_i{}_0(p_0)\). In an exceptional witness factor all transitions were chosen to avoid its spectrum, so \(w_j=v_j\) exactly and the same decomposition follows from \(p_0\le p_j\) and Peirce orthogonality.

Clip the singular values of \(w\), using its one-element triple functional calculus with the real function \(s\mapsto\min(s,1)\) for \(s\ge0\). The resulting \(v\) belongs to \(E\), has norm at most 1 and \(\|w-v\|\le r_N\) by (3). Triple homomorphisms respect this calculus. In the witness coordinate the orthogonal summand \(-p_0\) is already of norm 1 and is unchanged by the clipping (one-element functional calculus decomposes on orthogonal summands). Hence \(v_i=-p_0+b'_0\) with \(b'_0\perp p_0\). Since \(p_0\le e_i\), \(P_2(p_0)(e_i-v_i)=2p_0\). Contractivity of the Peirce projection now gives \(\|e-v\|\ge2\), while the triangle inequality gives \(\le2\). Thus \(v\) is a genuine unit antipode of \(e\), in \(E\) itself.

Finally choose \(N\) so that \(2r_N\le (2-M_0)/2\). Then
\[
 \|a-v\|\le M_0+2r_N\le2-\tfrac12(2-M_0).
\]
The positive number \(\delta(\varepsilon)=\tfrac12(2-M_0)\) depends only on \(\varepsilon\), the two fixed finite exceptional classification lists, and the explicit concrete bound, not on \(E,e,a\). All operations were formed in the original triple. This proves the shared UDSP modulus for all real and complex JB*-triples with complete tripotents, thereby answering Problem 10.2. Independent mathematical checking completed; external review pending.
