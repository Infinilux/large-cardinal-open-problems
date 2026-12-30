# A ground-model Menger filter need not become Hurewicz under its Mathias product

**Source.** David Chodounský, Dušan Repovš and Lyubomyr Zdomskyy, *Mathias forcing and combinatorial covering properties of filters*, J. Symbolic Logic 80 (2015), 1398–1410, [arXiv:1401.2283v2, Theorem 5.2 and its concluding unnumbered question, p. 10](https://arxiv.org/pdf/1401.2283#page=10), also in the [published PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/725F31CB4B307A544531F56682D06B6D/S0022481214000735a.pdf/div-class-title-mathias-forcing-and-combinatorial-covering-properties-of-filters-div.pdf#page=10). In that theorem the authors take the finite-support product \(P_G=\prod_{\alpha<\omega_1}M_G\) of the Mathias forcing associated to a Menger filter G. They show the generated filter in the extension is Hurewicz, and leave open whether the old set G itself becomes Hurewicz under this particular product. No hypothesis excludes sigma-compact filters.

**Answer.** No. Already a countably generated free filter different from the cofinite filter is a counterexample. Indeed among countably generated free filters the ground-model set G is Hurewicz after this product exactly for the cofinite filter.

**Attribution and status.** This is a short application of previously established topology and Cohen forcing facts, not a new foundational theorem. In particular Scheepers–Tall, *Lindelöf indestructibility, topological games and selection principles*, Fundamenta Mathematicae 210 (2010), 1–46, [p. 26](https://www.impan.pl/shop/publication/transaction/download/product/88477#page=26), already explicitly show the non-Hurewicz nature of the set of all ground-model reals after adding arbitrarily many Cohen reals. We apply that observation to a closed subspace of the particular ground-model filter in the 2015 question (and include a direct proof). Public searches of the paper's question, its subsequent citations, WRS and publicly indexed Hexagon/aiXiv/Transoperability material through 28 December 2026 did not locate a previous statement of this exact filter application. Full direct Hexagon search was unavailable. This is a literature-derived answer, not a claim of priority or an answer to the separate general Scheepers-space Question 5.1.

## 1. The Cohen observation

Suppose V is a ground model and \(W=V[H]\) is obtained by adding \(\kappa\ge1\) Cohen reals with finite conditions. Let \(R=(2^\omega)^V\), regarded as a subspace of \((2^\omega)^W\). We show directly in W that R is not Hurewicz.

First R is nonmeager in the ambient Cantor space of W. Here is the preservation argument, including arbitrary many coordinates.

If some condition p forced the old reals into a meager set, it would force them into a countable union of closed nowhere dense subsets coded by a real. By the countable chain condition, such a code name uses only a countable set of coordinates: take nice antichains deciding each bit of the real code and unite their finite supports. Include the finitely many coordinates of p as well. Factor the product into those countably many coordinates S and the remaining ones. Since membership of a particular old real in a coded closed set, and closed nowhere denseness for a closed-set code, are absolute between the two extensions, p would already force the corresponding cover in the countable-coordinate forcing. (One can use tree codes for closed sets: membership is decided by the sequence of finite prefixes, and empty interior is expressed by the absence of full cones.)

That countable-coordinate forcing Q is a countable poset. Work below p in Q, and write \(\dot C_n\) for the names of the closed nowhere dense sets. For every \(q\le p\) and every n form in V the open set

\[
O_{q,n}=\bigcup\{[t]:t\in2^{<\omega},\
     \exists r\le q\ (r\Vdash [t]\cap\dot C_n=\varnothing)\}.
\]

It is dense in \(2^\omega\): given a basic open cylinder, q forces that there is a smaller basic cylinder inside it disjoint from \(\dot C_n\), and some \(r\le q\) decides a particular such cylinder. There are only countably many pairs \((q,n)\). By the Baire category theorem choose \(z\in(2^\omega)^V\) in the intersection of all the \(O_{q,n}\). Then for every n the conditions forcing \(z\notin\dot C_n\) are dense below p, so \(p\Vdash z\notin\bigcup_n\dot C_n\). This contradicts p forcing that union contains all the old reals. The same exclusion persists in the full extension by absoluteness of closed-set membership.

Next choose a new Cohen real \(c\in W\setminus V\). Let D be the set of its finite modifications. This is countable and dense in the ambient Cantor space, and disjoint from R: if one such modification were in V, undoing its finitely many ground-model changes would give \(c\in V\). Enumerate \(D=\{d_i:i<\omega\}\) and put \(Y=(2^\omega)^W\setminus D\). The complement is a dense \(G_\delta\) subset, and \(R\subseteq Y\).

The subspace R is nonmeager also in Y. Indeed a relatively nowhere dense subset of a dense subspace has ambient nowhere dense closure: if its ambient closure contained a nonempty open set, intersecting that open set with the dense subspace would contradict relative nowhere denseness. Hence relative meagerness here would imply ambient meagerness.

Define a continuous \(h:Y\to\omega^\omega\) by

\[
h(y)(n)=\min\{k:(\forall i\le n)\ y\upharpoonright k\ne d_i\upharpoonright k\}.
\]

Each coordinate is finite for every \(y\in Y\), and is locally constant because the finitely many relevant prefix disagreements are detected at a finite length. For any \(g\in\omega^\omega\) and \(N<\omega\), the set

\[
D_{g,N}=\{y\in Y:(\forall n\ge N)\ h(y)(n)\le g(n)\}
\]

is closed in Y and has empty interior there. To verify the latter, choose a nonempty ambient basic cylinder \([u]\) whose intersection with Y lies in a given relatively open set. By density of D, choose \(d_i\in[u]\). Pick \(n\ge\max(i,N)\) and \(k\ge\max(|u|,g(n))\). The nonempty cylinder \([d_i\upharpoonright k]\cap Y\) lies in the given relatively open set, and its elements all have \(h(y)(n)>g(n)\). It is disjoint from \(D_{g,N}\).

It follows that for every g the set \(\{y:h(y)\leq^*g\}=\bigcup_N D_{g,N}\) is meager in Y. Since R is nonmeager in Y, \(h[R]\) is not eventually bounded. If R were Hurewicz, the sequence of relative open covers

\[
\Bigl(\{\{y\in R:h(y)(n)\le k\}:k<\omega\}:n<\omega\Bigr)
\]

would admit finite selections covering every point of R for all sufficiently late n; taking the largest selected k in each cover would give an eventual bound for \(h[R]\), a contradiction. Therefore the ground-model Cantor set R is not Hurewicz in W. This proves the needed classical observation independently of the literature citation.

## 2. A filter giving the negative answer

Fix in V an infinite coinfinite \(A\subseteq\omega\) and set

\[
G=\{B\subseteq\omega:A\subseteq^* B\},
\qquad\text{all sets computed in V}.
\]

This is a free filter with countable decreasing base \(\langle A\setminus n:n<\omega\rangle\). In V it is sigma-compact, since it is the union of the compact upward cones \(\uparrow(A\setminus n)\), and hence is Menger (even Hurewicz).

Its Mathias forcing \(M_G\) has a countable dense suborder consisting of conditions \((s,A\setminus n)\) with finite s and \(n>\max s\). Indeed, given a condition \((s,B)\), the hypothesis \(A\subseteq^* B\) allows one to choose such a tail entirely contained in B, with the same stem. The suborder remains atomless: choose two distinct possible next entries from its infinite reservoir and extend the stem in the two incompatible ways, further truncating the reservoir. The standard characterization of countable atomless separative forcing (applied to the separative quotient if necessary) makes \(M_G\) forcing equivalent to one Cohen real. Using the corresponding dense equivalences coordinatewise, its finite-support product of \(\omega_1\) copies is forcing equivalent to \(\operatorname{Add}(\omega,\omega_1)\).

In the resulting extension W, regard the original set \(G^V\) as a subspace of the full Cantor space. Its subset

\[
K=\{B\in G^V:A\subseteq B\}
=G^V\cap\uparrow A
\]

is relatively closed, because \(\uparrow A\) is closed in the ambient Cantor space. Here K consists exactly of \(A\cup C\) for \(C\subseteq\omega\setminus A\) belonging to V. Fix in V a bijection from \(\omega\setminus A\) onto omega. The corresponding restriction-and-relabeling homeomorphism identifies K, as a topological space in W, with the ground-model Cantor reals \((2^\omega)^V\).

By §1 the latter space is not Hurewicz in W. The Hurewicz property is hereditary to closed subspaces: extend an open cover of a closed subspace to an ambient open cover by including the complement of the closed subspace, apply the Hurewicz property, and restrict the finite selections back to the subspace. Thus \(G^V\) itself cannot be Hurewicz in W.

In contrast the filter G' **generated in W** by the old filter is

\[
G'=\{B\subseteq\omega:A\subseteq^*B\}
     =\bigcup_{n<\omega}\uparrow(A\setminus n),
\]

where now all subsets of omega in W are included. The equality follows because each old filter member contains one of the old base tails, and all those tails themselves are old filter members. This is sigma-compact in W and hence Hurewicz. These two statements distinguish precisely the filter objects in the source's Theorem 5.2 and following question.

## 3. Exact classification for countably generated free filters

The argument actually applies to any countably generated free filter G other than the cofinite filter. Such a filter must contain an infinite coinfinite A: if every member were cofinite, then because it contains all cofinite sets it would equal the cofinite filter. The old set \(G^V\) therefore contains as a relatively closed subspace the entire old cone \((\uparrow A)^V\), homeomorphic in the extension to the ground-model Cantor reals as before. Mathias forcing with any countably generated free filter has a countable dense suborder (take its countable base and all finite stems, truncating reservoirs as necessary), which is atomless by the same two-next-entries argument. Its \(\omega_1\)-fold finite-support product is again Cohen forcing. Thus \(G^V\) is not Hurewicz in that product extension.

For the cofinite filter itself, \(G^V\) is countable and remains countable in every extension. A countable space is Hurewicz: enumerate its points and choose finitely many cover members covering the first n points at stage n. Hence for this filter \(G^V\) is Hurewicz, including after \(P_G\).

This completes the counterexample and the stated classification. No claim is made that this behavior characterizes the old sets of all uncountably generated Menger filters, or that it settles which arbitrary Scheepers spaces can be made Hurewicz without adding dominating reals.
