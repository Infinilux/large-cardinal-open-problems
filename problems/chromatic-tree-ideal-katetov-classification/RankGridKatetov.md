# Exact Katětov classification of Pelayo-Gómez's two-rank grid

**Status:** candidate complete paper proof, ZFC; no Lean or external peer review.  
**Source:** José de Jesús Pelayo-Gómez, [*Tree-derived ideals: Fubini iterations, limit amalgamations, and Katětov obstructions*, arXiv:2607.16572v1, Remark 7.4 and Problem 9.8](https://arxiv.org/html/2607.16572v1#S9). Problem 9.8 asks for strictness of the two-rank grid in the Katětov order and whether its natural coordinate parametrization embeds the product of the ordinal orders. The earlier repository proof [§8.4](PaperProof.md) dealt with inclusion only and explicitly left the Katětov comparison unsettled. This file proves the full comparison, not merely a counterexample to strictness.

## 1. Notation and the theorem

Use the tree partition of the source, or equivalently its countable dense branch dictionary \(B\subseteq\omega^\omega\) meeting every basic cylinder infinitely. We identify the original countable carrier with \(B\) by the injective branch map of Definition 2.1. For \(X\subseteq B\), put
\[
 T_X^\infty=\{s\in\omega^{<\omega}:|X\cap[s]|=\aleph_0\},
 \qquad D(T)=\{s\in T:s^\frown n\in T\text{ for infinitely many }n\}.
\]
Iteration is \(D^0(T)=T\), \(D^{\beta+1}=D\circ D^\beta\), with intersection at limit ordinals. Use the source's convention
\[
 \mathcal H_\gamma=\{X:\varnothing\notin D^\gamma(T_X^\infty)\}.
\]
The closed accumulation set \(P_X=X'\) in the ambient Baire space is \([T_X^\infty]\) by Lemma 7.1. A prime on a set denotes its ambient accumulation set; for an already closed set \(P\), write \(P^{(\alpha)}\) for its iterated Cantor–Bendixson derivative, starting with \(P^{(0)}=P\).

As in the earlier repository inclusion proof, the rank here is **deletion rank**:
\[
 \mathcal C_\alpha=\{X:P_X^{(\alpha)}=\varnothing\},\qquad
 \mathcal M_{\alpha,\gamma}=\mathcal C_\alpha\cap\mathcal H_\gamma.
\]
All ordinals are countable. A set in \(\mathcal C_\alpha\) has countable closed accumulation set (a scattered closed subset of a second-countable space is countable). In particular, rank zero means empty accumulation set, rank one includes a single accumulation point. If instead one labels a single-point closed space by rank zero, reindex the Cantor–Bendixson coordinate accordingly.

Recall \(I\le_K J\) means there is a map from the carrier of \(J\) to the carrier of \(I\) such that the inverse image of each \(I\)-small set is \(J\)-small.

**Theorem.** For \(0<\alpha,\gamma,\alpha',\gamma'<\omega_1\),
\[
 \boxed{\quad
 \mathcal M_{\alpha',\gamma'}\le_K\mathcal M_{\alpha,\gamma}
 \quad\Longleftrightarrow\quad
 \alpha'\le\alpha\ \ \text{and}\ \ 
 \min(\alpha',\gamma')\le\gamma .
 \quad}
\]
Equivalently, the nondegenerate cells, modulo Katětov equivalence, are parametrized by
\[
 (\alpha,\min(\alpha,\gamma))\in
 \{(\alpha,\delta):1\le\delta\le\alpha<\omega_1\},
\]
ordered by the coordinatewise product order.

All cells with \(\alpha=0\) or \(\gamma=0\) are Katětov-equivalent to \(\mathrm{Fin}\) and are strictly below every nondegenerate cell. Thus:

- The first coordinate is strictly increasing in the Katětov order for every fixed \(\gamma\ge1\).
- For fixed \(\alpha\ge1\), the second coordinate increases strictly up to \(\alpha\) and stabilizes there. In fact \(\mathcal M_{\alpha,\gamma}\equiv_K\mathcal C_\alpha\) iff \(\gamma\ge\alpha\).
- The original natural grid map does not embed the full product of the two ordinal orders. Its exact quotient order is the truncated triangle above, together with the least degree \(\mathrm{Fin}\).

We do not assert that an abstract copy of the full product cannot occur elsewhere in the Katětov order.

## 2. The unary compactification: simultaneous upper bounds

Use the continuous topological embedding
\[
 \varphi:\omega^\omega\longrightarrow2^\omega,\qquad
 (x(0),x(1),\ldots)\longmapsto
 0^{x(0)}1\,0^{x(1)}1\cdots.
\]
Its image is the set of binary sequences with infinitely many ones; the inverse reads the successive zero-run lengths. The target \(2^\omega\) is compact.

For a finite node \(s=(s(0),\ldots,s(k-1))\), let \(v_s=0^{s(0)}1\cdots0^{s(k-1)}1\), and \(q_s=v_s0^\omega\). The clopen cylinders
\[
 [v_{s^\frown n}]=[v_s0^n1]
\]
are mutually disjoint and approach \(q_s\) uniformly as \(n\to\infty\).

**Compactification lemma.** For any \(X\subseteq B\), put \(P=(\varphi[X])'\) in \(2^\omega\). Then for every \(\beta\ge1\) and every \(s\),
\[
 s\in D^\beta(T_X^\infty)\quad\Longrightarrow\quad
 q_s\in P^{(\beta)}. \tag{1}
\]

For \(\beta=1\), infinitely many \(n\) satisfy \(s^\frown n\in T_X^\infty\). Each such child cylinder has infinitely many points of \(\varphi[X]\) inside its compact clopen coding cylinder. Hence it contains some point \(z_n\in P\), by compactness. The \(z_n\) are distinct for distinct \(n\) and converge to \(q_s\); thus \(q_s\in P'\). Note that this base case uses an *accumulation point* in each child, rather than just one point of the original image.

Suppose (1) holds for \(\beta\ge1\). If \(s\in D^{\beta+1}(T_X^\infty)\), infinitely many \(s^\frown n\in D^\beta(T_X^\infty)\). Their distinct points \(q_{s^\frown n}\in P^{(\beta)}\) converge to \(q_s\), giving (1) at \(\beta+1\). At a nonzero limit \(\lambda\), apply every positive stage \(\beta<\lambda\) and take the intersection. Derivatives are decreasing, so this proves (1) for every countable positive ordinal. ∎

Also the original Baire accumulation set is not lost by this compactification:
\[
 \varphi[(X')^{(\beta)}]\subseteq P^{(\beta)}
 \qquad(\beta\ge0). \tag{2}
\]
For \(\beta=0\) use that a convergent sequence of distinct points remains convergent and distinct under the embedding. The successor induction is the same argument on already derived sets; at limits take the intersection of the preceding pointwise memberships. In particular, \(P^{(\alpha)}=\varnothing\) implies \(X\in\mathcal C_\alpha\).

Equations (1) and (2) show that if \(P^{(\alpha)}=\varnothing\) and \(\alpha>0\), then \(X\) belongs to \(\mathcal C_\alpha\cap\mathcal H_\alpha\). At \(\alpha=0\), a subset of the compact metric space \(2^\omega\) without accumulation points is finite, and injectivity of \(\varphi\) makes \(X\) finite too. Thus the same conclusion holds at zero.

We must turn this compact coding into a genuine map between the prescribed countable carriers. Let
\[
 B'=B\cup\varphi[B]\subseteq\omega^\omega
\]
using \(2^\omega\) as a closed subspace of Baire space. This set is countable and dense and meets every cylinder infinitely. The source's Lemma 2.3 gives a separation-level-preserving bijection \(B'\to B\). The induced tree automorphism extends it to a homeomorphism \(h:\omega^\omega\to\omega^\omega\). Thus
\[
 F=h\circ\varphi\restriction B:B\longrightarrow B
\]
is an actual single injection into the target carrier. Its range lies in the compact set \(h[2^\omega]\). For every \(X\subseteq B\), its ambient accumulation set is precisely the image under \(h\) of \((\varphi[X])'\) computed in \(2^\omega\): the compact set \(2^\omega\) is closed in Baire space, and \(h\) preserves ambient convergence and all subsequent derivatives.

We have proved, **uniformly in \(\alpha\)**,
\[
 F[X]\in\mathcal C_\alpha
 \quad\Longrightarrow\quad
 X\in\mathcal C_\alpha\cap\mathcal H_\alpha. \tag{3}
\]
Consequently
\[
 \mathcal C_\alpha\le_{KB}\mathcal M_{\alpha,\alpha}
 \quad\text{and hence}\quad
 \mathcal M_{\alpha,\gamma}\equiv_K\mathcal C_\alpha
 \quad(\gamma\ge\alpha). \tag{4}
\]
The reverse comparison in (4) is inclusion, and (3) proves its nontrivial direction. More generally (3) directly gives
\(\mathcal C_\theta\le_K\mathcal M_{\alpha,\gamma}\) whenever \(\theta\le\min(\alpha,\gamma)\).

In particular, this proves the sufficiency in the main theorem. If \(\gamma'\le\gamma\) and \(\alpha'\le\alpha\), use inclusion. If \(\gamma'>\gamma\) while \(\min(\alpha',\gamma')\le\gamma\), then \(\alpha'\le\min(\alpha,\gamma)\); equation (3) gives the required reduction because \(\mathcal M_{\alpha',\gamma'}\subseteq\mathcal C_{\alpha'}\).

## 3. A compact thinning lemma for arbitrary reductions

To prove necessity, the map under test is completely arbitrary, with no assumptions of continuity, injectivity, or finite fibers.

Let \(g:B\to K_*\) be any map into a compact metric space. For a set of its values, a prime now denotes ambient accumulation in \(K_*\).

**Thinning lemma.** For every finite node \(s\) and countable ordinal \(\beta\), there is a point \(p\in K_*\) with the following property. For every open neighborhood \(U\ni p\) there is \(X\subseteq B\cap[s]\) such that
\[
 s\in D^\beta(T_X^\infty),\qquad
 g[X]\subseteq U,\qquad
 ((g[X])')^{(\beta+1)}=\varnothing. \tag{5}
\]

For \(\beta=0\), take any sequence of distinct points in \(B\cap[s]\), which is infinite. Its image has a convergent subsequence with limit \(p\); that subsequence is allowed to be constant. Discarding finitely many terms puts its image inside any given \(U\ni p\). The chosen source set is infinite and its image accumulation set is contained in \(\{p\}\), proving (5).

Proceed by transfinite induction. At a successor \(\beta=\delta+1\) put \(\beta_n=\delta\) for all \(n\). At a nonzero limit \(\beta\) choose a nondecreasing cofinal sequence \(\beta_n<\beta\). For each \(s^\frown n\) use the inductive assertion at rank \(\beta_n\) to obtain a center \(p_n\). Pass to an infinite subsequence of indices \(n_j\) with \(p_{n_j}\to p\); the ranks remain cofinal in the limit case. For any given \(U\ni p\), discard finitely many of these centers outside \(U\). Choose neighborhoods \(U_j\ni p_{n_j}\) contained in \(U\) of diameter tending to zero. In particular, for each \(z\ne p\), some neighborhood of \(z\) misses all but finitely many \(U_j\).

Choose the inductive witnesses \(X_j\) below \(s^\frown n_j\) localized to \(U_j\), and take \(X=\bigcup_jX_j\). Every chosen child has the required rank in \(T_X^\infty\) by monotonicity. At the successor stage infinitely many children survive rank \(\delta\), so the parent survives rank \(\delta+1\) by the persistence of the source's Lemma 3.2(c). At a limit \(\beta\), infinitely many children survive each fixed rank \(\eta<\beta\); hence the parent survives every \(\eta+1<\beta\), and therefore rank \(\beta\). The image is contained in \(U\).

Write \(P_j=(g[X_j])'\), \(P=(g[X])'\). Away from \(p\), every point has a neighborhood meeting images from only finitely many children. Thus locally away from \(p\) the accumulation set \(P\) is contained in the union of finitely many \(P_j\). This local containment also holds at each derivative stage, since accumulation is local, derivatives are monotone, and derivatives commute with finite unions (at limit stages use finiteness and the decreasing property). Each \(P_j\) satisfies \(P_j^{(\beta_n+1)}=\varnothing\) with \(\beta_n+1\le\beta\). Consequently \(P^{(\beta)}\subseteq\{p\}\), and \(P^{(\beta+1)}=\varnothing\), as required. ∎

Apply this lemma to any prospective reduction \(f:B\to B\) with \(g=\varphi\circ f\), \(s=\varnothing\) and \(\beta=\gamma\). Use \(U=2^\omega\). It gives a source set \(X\notin\mathcal H_\gamma\) with
\[
 ((\varphi[f[X]])')^{(\gamma+1)}=\varnothing.
\]
By (1) at positive rank \(\gamma+1\) and by (2), the target set satisfies
\[
 f[X]\in\mathcal C_{\gamma+1}\cap\mathcal H_{\gamma+1}. \tag{6}
\]
Thus if \(\alpha'>\gamma\) and \(\gamma'>\gamma\), then \(f[X]\in\mathcal M_{\alpha',\gamma'}\) while \(X\notin\mathcal M_{\alpha,\gamma}\). This refutes the proposed reduction and proves the necessity of
\(\min(\alpha',\gamma')\le\gamma\).

The same construction, ignoring the \(\mathcal H\) condition on the target, proves \(\mathcal C_\alpha\not\le_K\mathcal H_\gamma\) whenever \(\alpha>\gamma\). Together with (3), this gives the exact separate comparison
\(\mathcal C_\alpha\le_K\mathcal H_\gamma\) iff \(\alpha\le\gamma\).
In particular the stabilization threshold in (4) is sharp.

## 4. The other coordinate: preserving source Cantor–Bendixson rank

The previous thinning argument produces source derivative rank but may produce no genuine branch accumulation. We need a different argument for necessity of the first-coordinate condition. We prove:

**Claim.** For every \(f:B\to B\) and every \(\alpha<\omega_1\), there exists \(X\subseteq B\) with
\[
 X\notin\mathcal C_\alpha,\qquad
 f[X]\in\mathcal H_1\cap\mathcal C_{\alpha+1}. \tag{7}
\]

Partition \(B\) by the inverse images of first-coordinate cylinders in the target, setting \(E_m=f^{-1}[B\cap[\langle m\rangle]]\).

If every \(E_m\) is nowhere dense in Baire space (its closure has empty interior), then for each source basic cylinder in an enumeration choose a point of \(B\) in it outside the union of the finitely many already used \(E_m\). This is possible: the complement of the closures of those finitely many nowhere dense sets is dense open, and \(B\) is dense. The resulting \(X\) is dense in Baire space, so its accumulation set is the whole perfect Baire space and \(X\notin\mathcal C_\alpha\) for every countable \(\alpha\). Meanwhile its image has at most one point in every target first-coordinate cylinder, so \(f[X]\in\mathcal C_0\cap\mathcal H_1\), proving (7).

Otherwise some \(E_m\) is dense in a nonempty source basic cylinder \(U\). Let \(E=E_m\cap U\), and consider the graph of \(g=\varphi\circ f\) restricted to \(E\). Its closure \(Z\) in \(U\times2^\omega\) is closed and projects onto \(U\): each point of \(U\) is a limit of points from \(E\), and the associated second coordinates have a convergent subsequence by compactness.

### Perfect set of graph accumulation points with injective source projection

Construct a Cantor scheme of rectangles \(V_t\times W_t\) indexed by \(t\in2^{<\omega}\), where \(V_t\) is a nonempty basic cylinder contained in \(U\), \(W_t\) is a nonempty clopen cylinder in \(2^\omega\), and the projection onto \(U\) of \(Z\cap(V_t\times W_t)\) is uncountable. Start with \(U\times2^\omega\).

An uncountable subset of a basic cylinder has two disjoint subcylinders each meeting it uncountably: otherwise at each length there is a unique cylinder meeting it uncountably, and all points outside the resulting single branch lie in countably many cylinders with countable intersections, a contradiction. For the two children of \(t\), first choose such disjoint source subcylinders inside \(V_t\), refining to arbitrarily small diameter while preserving uncountable intersection. Next split \(W_t\) into a finite clopen partition of sufficiently small diameter and, for each of these source cylinders, choose a target piece maintaining uncountable projection (otherwise the finite union has countable projection).

Ensure diameters tend to zero in both coordinates and nest. Each binary branch then determines a point of \(Z\), since the ambient factor spaces are complete and \(Z\) is closed. The resulting map from Cantor space is continuous, and the distinct source cylinders for sibling branches ensure its source projection is injective. Its image \(K\) is a compact perfect subset of \(Z\), with source projection a homeomorphism onto its compact image. Every point of \(K\) is a non-isolated point of \(Z\), and hence an accumulation point of the graph of \(g\restriction E\): a neighborhood meeting that dense graph in only finitely many points cannot contain a non-isolated point of its closure. The graph is functional on \(E\), so arbitrarily many distinct graph points means arbitrarily many distinct source coordinates.

### Select a scattered rank witness inside that perfect set

Choose a compact countable \(L\subseteq K\) of Cantor–Bendixson deletion rank exactly \(\alpha+1\). For \(\alpha=0\) take a singleton. Otherwise use an embedded copy of the countable compact ordinal space \(\omega^\alpha+1\), which is zero-dimensional metrizable and has the stated deletion rank. Such compact spaces embed in Cantor space by a countable clopen separating basis, and \(K\) is homeomorphic to Cantor space.

Enumerate the points of \(L\) in a sequence in which every point occurs infinitely often (also in the singleton case). For the \(i\)-th occurrence choose a point of the graph of \(g\restriction E\) within distance \(1/(i+1)\) of that listed point, using a different source coordinate from all previous choices. This is possible by the accumulation property just proved. Denote the selected graph set by \(Q\) and its source projection by \(X\). Then the accumulation set of \(Q\) is exactly \(L\): every member is approached by a distinct subsequence, and the distances to the compact \(L\) tend to zero, so any other accumulation point is impossible.

Write \(\pi_1,\pi_2\) for the coordinate projections. We claim
\[
 X'=\pi_1[L],\qquad (g[X])'\subseteq\pi_2[L]. \tag{8}
\]
The first reverse inclusion \(\pi_1[L]\subseteq X'\) uses the sequences just selected and their distinct source coordinates. For the other inclusion, any sequence of distinct source coordinates converging to a point can be paired with its graph points and a subsequence whose second coordinates converge, by compactness of Cantor space; the joint limit lies in \(L\). Since \(U\) is closed in Baire space, this describes the entire ambient source accumulation set. For the second assertion, take a converging sequence of distinct target values in \(g[X]\) and one selected graph point for each. Any infinite sequence of distinct selected graph points has a subsequence converging into \(L\), by their vanishing distances to the compact set \(L\). The target limit is thus in \(\pi_2[L]\).

The source projection is injective on \(K\), hence a homeomorphism on \(L\) onto its compact source image; by (8) the source accumulation set has deletion rank exactly \(\alpha+1>\alpha\). For the target we use the elementary fact that a continuous image of a compact metrizable scattered space has deletion rank no larger than the space itself. Indeed for a continuous map \(h\) on compact \(L\),
\[
 (h[L])^{(\eta)}\subseteq h[L^{(\eta)}]
\]
by transfinite induction: at a successor choose a sequence of distinct image values, lift to distinct points in the preceding closed derivative, and extract a convergent subsequence by compactness; at a limit use nested nonempty compact fibers to interchange the necessary intersection with the image inclusion. Thus \(\pi_2[L]\) has deletion rank at most \(\alpha+1\), and so does its closed subset \((g[X])'\). By (2) applied to the target \(f[X]\), its original Baire accumulation set has rank at most \(\alpha+1\) too. Finally \(X\subset E\subset E_m\), so \(f[X]\) lies entirely in a single target first-coordinate cylinder and belongs to \(\mathcal H_1\). This completes (7). ∎

If \(\alpha'>\alpha\) and \(\gamma'\ge1\), (7) gives a source set \(X\notin\mathcal M_{\alpha,\gamma}\) with \(f[X]\in\mathcal M_{\alpha',\gamma'}\). Therefore no such map can witness the reduction, proving the necessity of \(\alpha'\le\alpha\).

Combining this with Section 3 and the sufficiency in Section 2 proves the full formula in Theorem 1 for nondegenerate cells.

## 5. The boundary cells and consequences

\(\mathcal H_0=\mathrm{Fin}\), so \(\mathcal M_{\alpha,0}=\mathrm{Fin}\). By (3) at zero, \(\mathcal C_0\le_K\mathrm{Fin}\); conversely \(\mathrm{Fin}\le_K\mathcal C_0\). Equation (4) then makes every \(\mathcal M_{0,\gamma}\) equivalent to \(\mathrm{Fin}\) as well.

For \(\alpha,\gamma\ge1\), \(\mathcal M_{\alpha,\gamma}\) is tall. Given an infinite set \(X\), first thin it to an infinite subset lying entirely in one first-coordinate cylinder, if there is one, or otherwise meeting each such cylinder at most once. Either way it belongs to \(\mathcal H_1\). If this subset has no accumulation point, it belongs to \(\mathcal C_0\). If it has an accumulation point, a sequence of distinct points converging to that point lies in \(\mathcal C_1\) (and continues to be \(\mathcal H_1\)-small). Thus \(X\) contains an infinite member of \(\mathcal C_1\cap\mathcal H_1\).

A tall ideal containing all finite sets cannot be Katětov-below \(\mathrm{Fin}\): an inverse-image reduction into the finite ideal would be finite-to-one, and an infinite subset of its image that is small by tallness would then have infinite preimage, a contradiction. The degenerate cells are therefore strictly below all the nondegenerate cells, as asserted.

One additional consequence of (7) with \(\gamma'\) omitted is that \(\mathcal C_{\alpha'}\not\le_K\mathcal C_\alpha\) whenever \(\alpha'>\alpha\); inclusion gives the opposite direction. More substantially the rank-lifting argument in Section 4 and the derivative-rank thinning of Section 3 supply the two independent obstructions required for the full two-coordinate comparison, even for noninjective witnesses.

**Prior-art and counting note.** This resolves the remaining Katětov part of Problem 9.8 in the existing Pelayo-Gómez research direction. It does not repeat the earlier inclusion proof, nor count the comparison of the two separate rank hierarchies as a separate problem. Searches of the original arXiv version, the exact grid and problem-number terms, indexed WRS/Hexagon entries, and the existing repository did not locate the above full classification. The source's existing rank orthogonality theorem and basic tree methods are credited; exhaustive priority and peer-reviewed correctness are not claimed. The arbitrary-ideal rank hierarchy in Problem 9.7 and forcing-equivalence Problem 9.5 are not settled by this file.