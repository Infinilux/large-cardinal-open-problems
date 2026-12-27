# A topologically homogeneous entangled set under CH

**Source problem.** R. Carroy, M. Levine and L. Notaro, *Some questions on entangled linear orders*, [arXiv:2507.17503v2](https://arxiv.org/abs/2507.17503), Question 4.6, p.16 in the authors' [published manuscript](https://home.mathematik.uni-freiburg.de/maxwell/onentangledsets-website.pdf); [Journal of Symbolic Logic, published online 28 April 2026](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/some-questions-on-entangled-linear-orders/4FADB8DB0768940E639FA2055413EFB4). The question asks whether CH implies the existence of an entangled set which is homogeneous as a topological space.

**Answer:** yes. In fact we construct a dense subset of the Cantor space of size \(\aleph_1\), entangled in its lexicographic order, whose subspace topology admits a topological group structure. The group translations act transitively. The construction also avoids the countable set of endpoints of jumps in the Cantor order, so that the inherited order topology and the subspace topology coincide.

Throughout we work in ZFC. Recall that an uncountable linear order is *\(n\)-entangled* if, for every uncountable family \(\mathcal A\) of pairwise disjoint increasing \(n\)-tuples and every \(\varepsilon\in 2^n\), there are distinct \(u,v\in\mathcal A\) with
\[
 u_i<v_i\quad\Longleftrightarrow\quad \varepsilon_i=0
 \qquad (i<n).
\]
It is entangled if this holds for every positive integer \(n\). We will establish the slightly stronger version with the tuples not required to be increasing, only injective and mutually disjoint.

## 1. A homeomorphism with all finite local comparison patterns

Put \(K=2^\omega\), with its compact product topology, its group addition over \(\mathbb F_2\), and its lexicographic order \(<_{\rm lex}\). The set of pairs \((x,y)\) with \(x<_{\rm lex}y\) is open in \(K^2\): strict comparison is witnessed by the first coordinate at which the sequences differ. The order topology of \(K\) equals its compact product topology. We write \(\mathcal H={\rm Homeo}(K)\), a Polish group in the compact-open topology (equivalently the topology of uniform convergence of both maps and their inverses).

Given integers \(r\geq0\), \(d\geq1\), and \(n\geq1\), consider any list of pairwise different linear forms
\[
 L_i(a,b)=\sum_{j<r}u_{ij}a_j+\sum_{k<d}v_{ik}b_k\qquad(i<n),
 \tag{1}
\]
where the coefficients are in \(\mathbb F_2\), \(a\in K^r\), \(b\in K^d\), and for every \(i\) some \(v_{ik}=1\). The last condition means that each form depends nontrivially on the moving parameters \(b\). By "different" we mean different formal coefficient vectors of length \(r+d\). Here \(K^0\) is the one-point space.

**Lemma 1.** There are \(h\in\mathcal H\) and, for every \(r\geq0\), a comeager \(G_\delta\) set \(S_r\subseteq K^r\) such that the following holds. For every \(a\in S_r\), every list (1), every nonempty open \(U\subseteq K^d\), and every \(\varepsilon\in 2^n\), there are \(b,c\in U\) satisfying
\[
 h(L_i(a,b))<_{\rm lex}h(L_i(a,c))\quad\Longleftrightarrow\quad\varepsilon_i=0
 \tag{2}
\]
for all \(i<n\), with both sides of each pair distinct.

Moreover we may require that \(h(0)\) is not eventually constant.

*Proof.* Fix \(r,d,n,L_i,U,\varepsilon\) as above, with \(U\) a nonempty basic open set. In \(\mathcal H\times K^r\), consider the set of all \((h,a)\) for which there exist \(b,c\in U\) satisfying the indicated strict inequalities (in the reverse direction for \(\varepsilon_i=1\)). This set is open by joint continuity of evaluation and openness of strict lexicographic comparison. We prove density.

Take any product neighborhood \(\mathcal N\times V\), with \(\mathcal N\) a nonempty open neighborhood of a homeomorphism \(h_0\), and \(V\subseteq K^r\) nonempty open. Choose a finite clopen partition \(\mathcal P\) of the target \(K\) so fine that for any homeomorphism \(q\) mapping each cell of \(\mathcal P\) to itself, \(q\circ h_0\in\mathcal N\). Such a partition exists by compactness, uniform continuity of \(h_0^{-1}\), and the description of the topology of \(\mathcal H\) above.

Choose \(a\in V\) such that whenever \(i\ne j\) have the same moving coefficient vector \((v_{ik})_{k<d}=(v_{jk})_{k<d}\), their constant parts at \(a\) are different. For such a pair, the difference of the root coefficient vectors is nonzero, since the forms are formally different. Its evaluation is a nonzero linear map \(K^r\to K\) with kernel closed and nowhere dense. Indeed, changing an input coordinate with coefficient 1 arbitrarily far out changes the output at that position. Avoid the finitely many kernels. For \(r=0\) this condition is vacuous.

Now for this \(a\), choose a nonempty open \(U_0\subseteq U\) so small that, for each \(i\), \(h_0(L_i(a,b))\) belongs to one fixed cell of \(\mathcal P\) throughout \(b\in U_0\). All the equalities among the \(2n\) expressions
\[
 \bigl\{L_i(a,b),L_i(a,c):i<n\bigr\}
\]
are avoidable in \(U_0\times U_0\). For equality between distinct forms evaluated at the same variable, the moving difference either vanishes identically (and the root values were chosen unequal) or is a nonzero linear map. For equality between forms evaluated at \(b\) and \(c\), the linear map in \((b,c)\) is nonzero because each form has a nonzero moving coefficient. In the nonzero cases each equality locus is closed and nowhere dense by the same far-out-coordinate argument, also for affine translates of a kernel. Hence there exist \(b,c\in U_0\) for which all \(2n\) points are distinct.

Apply \(h_0\) to the \(2n\) points. Each comparison pair belongs to a single cell of \(\mathcal P\), and no point belongs to two comparison pairs. Within each cell choose the same number of distinct target points, arranged in an order satisfying the corresponding finitely many pairwise inequalities. This is possible because a nonempty clopen set in a Cantor space is infinite, and the prescribed inequalities are between disjoint pairs. Every bijection between two finite lists of distinct points of a nonempty clopen Cantor space extends to a homeomorphism of that space: take pairwise disjoint clopen neighborhoods of the listed domain points and of the designated image points, all small enough to leave nonempty clopen complements. Send the neighborhoods to the corresponding neighborhoods with the designated points matched, using the fact that any two nonempty clopen subsets are Cantor spaces and the Cantor space is homogeneous. Send the two clopen complements to each other. Gluing these maps gives the asserted homeomorphism. Apply this cell by cell to obtain \(q\) preserving \(\mathcal P\). Then \(h=q\circ h_0\in\mathcal N\), and all the desired comparisons hold at \(a,b,c\).

Thus the open set in the product is dense. By the Kuratowski–Ulam theorem, for a comeager set of \(h\in\mathcal H\), its section in \(K^r\) is open dense. There are only countably many choices of the integer parameters, lists of coefficients, basic open sets \(U\), and signs \(\varepsilon\). Intersect the corresponding comeager sets of homeomorphisms and fix one \(h\) in the intersection. For each \(r\), intersect all the resulting open dense sections to obtain \(S_r\). Every nonempty open set contains a basic open set, so the claim holds for arbitrary \(U\).

Finally, the eventually constant binary sequences form a countable set \(J\). For each \(z\in J\), the set of \(h\) with \(h(0)=z\) is closed nowhere dense in \(\mathcal H\), by the same small clopen-preserving postcomposition argument (one can move a single image point). Exclude these countably many closed sets when fixing \(h\). \(\square\)

## 2. A CH sequence generic for finite disjoint tuples

We now construct the group whose topology will be transported by \(h\). The following elementary Baire-category recursion is convenient; it avoids any use of forcing extensions or of mutual genericity over an unspecified model.

**Lemma 2 (CH).** Given countably many open dense requirements in the spaces \(K^m\) for positive integers \(m\), and a countable subset \(B\subseteq K\) with \(0\notin B\), there is a linearly independent sequence \(\langle x_\alpha:\alpha<\omega_1\rangle\) in the \(\mathbb F_2\)-vector space \(K\) with the following properties.

1. Every ordered finite tuple of distinct sequence members belongs to each of the given requirements in its corresponding finite power.
2. For every open dense \(D\subseteq K^m\) there is \(\alpha_D<\omega_1\) such that every ordered \(m\)-tuple of distinct sequence members with indices at least \(\alpha_D\) belongs to \(D\).
3. The group \(G={\rm span}_{\mathbb F_2}\{x_\alpha:\alpha<\omega_1\}\) avoids \(B\), and every nonempty basic open subset of \(K\) contains uncountably many of the \(x_\alpha\).

*Proof.* By CH, list all open dense sets in all positive finite powers of \(K\) in a sequence \(\langle D_\alpha:\alpha<\omega_1\rangle\), retaining each set's arity. These sets are coded by subsets of a countable base, so there are at most continuum many of them. Arrange also a sequence of nonempty basic open sets \(\langle V_\alpha:\alpha<\omega_1\rangle\) in \(K\) in which each such set occurs uncountably often.

Construct \(x_\alpha\) together with a countable increasing family \(\mathcal D_\alpha\) of open dense sets of varying positive arities. At stage \(\alpha\), include the countably many initial requirements, all \(D_\beta\) with \(\beta\leq\alpha\), all earlier families, and the following sections already formed at earlier stages: for \(\beta<\alpha\) and \(D\in\mathcal D_\beta\) of arity \(m\geq2\), include
\[
 D_{x_\beta}=\{y\in K^{m-1}:(x_\beta,y)\in D\}.
\]
These sections will be open dense by the choice of \(x_\beta\). Close the family under finite permutations of coordinates. The resulting family is countable because \(\alpha\) is a countable ordinal.

For an open dense \(D\subseteq K^m\), \(m\geq2\), the set of \(x\in K\) for which \(D_x\) is open dense in \(K^{m-1}\) is comeager: for each nonempty basic open \(W\subseteq K^{m-1}\), the set \(\{x:\exists y\in W\ (x,y)\in D\}\) is open dense, and their intersection gives the assertion. For unary \(D\) simply require \(x\in D\). Thus \(x\) can meet all these requirements simultaneously for \(\mathcal D_\alpha\) within \(V_\alpha\), by the Baire category theorem.

In addition let \(G_\alpha={\rm span}\{x_\beta:\beta<\alpha\}\). It is countable. Exclude from the choice of \(x\) the countable set
\[
 G_\alpha\ \cup\ (G_\alpha+B),
\]
which is meager in the Cantor space. The preceding comeager set still meets \(V_\alpha\). Choose such an \(x_\alpha\). The family construction therefore continues: the sections just specified are dense open.

By induction the sequence is linearly independent. The group at a successor stage is \(G_\alpha\cup(x_\alpha+G_\alpha)\). Neither part meets \(B\): the first part avoids it inductively (starting with \(\{0\}\)), and the second avoids it by the exclusion. At limits take unions. The density and uncountable visits follow from the \(V_\alpha\)-schedule.

To verify the finite-tuple property, let \(D\) have arity \(m\), and suppose \(D\in\mathcal D_\gamma\). For increasing indices \(\gamma\leq\alpha_0<\cdots<\alpha_{m-1}\), the first section \(D_{x_{\alpha_0}}\) is open dense and belongs to every later family. Repeatedly taking sections, the final unary section belongs to \(\mathcal D_{\alpha_{m-1}}\). Thus \((x_{\alpha_0},\ldots,x_{\alpha_{m-1}})\in D\). The permutation closure gives this in any coordinate order. Initial requirements are present from stage zero, while \(D_\gamma\) is present from its enumeration stage. This proves (1)–(3). \(\square\)

Apply Lemma 2 with all the countably many open dense sections defining the sets \(S_r\) of Lemma 1, for positive \(r\), as its initial requirements. Let \(B=h^{-1}[J]\), where \(J\) is the countable set of eventually constant binary sequences. Lemma 1 ensured that \(0\notin B\), so the lemma applies. Fix the resulting sequence and its group \(G\). In particular, for any tuple \(a\) of distinct basis members, \(a\in S_r\) (and \(S_0=K^0\)). Set
\[
 E=h[G]\subseteq K.
\]
Because \(G\) has a basis of size \(\omega_1\), it has cardinality \(\omega_1\); hence so does \(E\). Also \(G\) is dense and has uncountable intersection with every nonempty open subset of \(K\), and the same is true of \(E\). By construction \(E\cap J=\varnothing\).

## 3. Entanglement

Fix \(n\geq1\), any uncountable family \(\mathcal A\) of mutually disjoint injective \(n\)-tuples in \(E\), and \(\varepsilon\in 2^n\). We will find two tuples realizing \(\varepsilon\). For each tuple \(t\in\mathcal A\), each coordinate \(h^{-1}(t_i)\) has a unique finite support in the linearly independent basis \(\{x_\alpha\}\) of \(G\). The union \(F_t\) of these \(n\) finite sets of indices is finite. Each particular finite support union can give only finitely many tuples, since its span is finite. We may thus first retain uncountably many tuples with different \(F_t\)'s.

Apply the usual uncountable \(\Delta\)-system lemma to these finite support unions. After thinning to an uncountable subfamily \(\mathcal A'\), they have a common finite root \(R\), and the petals \(P_t=F_t\setminus R\) are mutually disjoint. Thin again to make the cardinality \(d\) of each petal constant. Let \(r=|R|\), list the root indices increasingly, and write \(a\in K^r\) for their corresponding basis members. Likewise list each petal increasingly and write \(b_t\in K^d\) for its basis members. There are only finitely many choices of coefficient vectors for each of the \(n\) coordinates in these \(r+d\) variables. Thin once more to obtain one fixed list \(L_0,\ldots,L_{n-1}\) of forms of the shape (1) with
\[
 t_i=h(L_i(a,b_t))\quad(t\in\mathcal A',\ i<n).
\]
Formal coefficient vectors are pairwise different because each tuple is injective and its basis expansion is unique. Also each form uses at least one petal coordinate: otherwise the corresponding entry would be the same for all tuples of \(\mathcal A'\), violating mutual disjointness. In particular \(d\geq1\). The fixed root tuple \(a\) belongs to \(S_r\).

Consider the set \(M=\{b_t:t\in\mathcal A'\}\subseteq K^d\). We claim its closure has nonempty interior. If not, \(D=K^d\setminus\overline M\) is open dense. Let \(\gamma=\alpha_D\) from Lemma 2(2). Since the petals are mutually disjoint sets of indices, at most countably many of them contain an index below the countable ordinal \(\gamma\). For a tuple whose petal avoids those indices, all entries of \(b_t\) are distinct basis members with indices at least \(\gamma\). Lemma 2 implies \(b_t\in D\), a contradiction. This proves the claim.

Let \(U\) be a nonempty open set contained in \(\overline M\). By Lemma 1, there are \(b,c\in U\) which satisfy (2) for the fixed forms, root \(a\), and vector \(\varepsilon\). Each inequality is strict. Hence, by continuity and openness of strict lexicographic comparison, there are open neighborhoods \(U_b,U_c\subseteq U\) of \(b,c\) such that all the same signs hold for every pair \((b',c')\in U_b\times U_c\). We may make the neighborhoods disjoint, since the strict comparisons imply \(b\ne c\). As \(M\) is dense in \(U\), choose \(b_t\in M\cap U_b\) and \(b_{t'}\in M\cap U_c\). The associated distinct tuples \(t,t'\in\mathcal A'\) realize \(\varepsilon\). This proves \(n\)-entanglement for arbitrary positive \(n\).

## 4. Topological homogeneity and the real line

The group operation on \(G\) is the restriction of continuous addition on \(K\); consequently it is a topological group with its subspace topology. Transporting that structure by the homeomorphism \(h:G\to E\) gives a topological group structure on \(E\). For any \(u,v\in E\), addition by \(h^{-1}(u)+h^{-1}(v)\in G\) sends \(h^{-1}(u)\) to \(h^{-1}(v)\), so its conjugate by \(h\) is a homeomorphism of \(E\) sending \(u\) to \(v\). These maps are topological homeomorphisms; they are not required to preserve the lexicographic order.

For completeness, every point of \(K\setminus J\) has both 0's and 1's arbitrarily far along its binary sequence. Therefore each basic cylinder containing it contains points of \(K\) strictly smaller and strictly greater than it. Since \(E\) is dense in \(K\), each such cylinder about a point of \(E\) also contains members of \(E\) strictly on both sides. These members bound an order interval in \(E\) lying in that cylinder (cylinders are convex for lexicographic order). Thus the order topology of \(E\) is identical to the subspace topology inherited from \(K\). The converse inclusion also follows directly from openness of lexicographic strict comparison. Under the standard strictly increasing homeomorphic embedding \(x\mapsto \sum_{k<\omega}2x(k)3^{-k-1}\) of the Cantor space into \(\mathbb R\), all the conclusions remain true.

This proves the assertion of Question 4.6. No claim about the separate Question 4.5 or the necessity of CH is made.

## Source and status

- Original [arXiv:2507.17503v2](https://arxiv.org/abs/2507.17503), Question 4.6; [published JSL article](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/some-questions-on-entangled-linear-orders/4FADB8DB0768940E639FA2055413EFB4). Definition of entangledness is in the introduction/preliminaries.
- J. A. Cruz-Chapital, [arXiv:2509.01029](https://arxiv.org/abs/2509.01029), addresses the different Question 3.5 and gives additional results on construction schemes; this is not cited as an answer to Question 4.6. Rinot and collaborators' *Partition relations for trees II: Entangled linear orders* concerns distinct separation questions on degrees of entanglement.
- Public literature / exact title and problem-number searches, including Hexagon and aiXiv web-index queries, and the local WRS answer/paper indices did not locate a prior solution to this precise question. Such searches are not exhaustive, and this paper proof should receive independent mathematical review before any publication claim. No Lean formalization is asserted.

## Independent AI audit (2026-12-28)

Candidate paper proof, not Lean-verified or peer-reviewed. The original Q4.6 asks for topological, rather than order, homogeneity. The source's entanglement definition and exact CH premise were checked. In Lemma 1, shrinking the moving-parameter neighborhood ensures each comparison pair lies within a single target clopen atom; all point collisions are avoided by nonzero linear-map conditions, and finite point matching inside each atom preserves the chosen homeomorphism neighborhood. The CH recursion was checked for countability, density of sections, closure under coordinate permutations, and the full finite-tuple avoidance property, rather than assuming genericity without proof. The disjoint petals argument forces nonempty interior of their tuple closure, so the required strict signs transfer to actual members of the family. Group translation supplies topological homogeneity, not order preservation. Direct Hexagon searches for `homogeneous entangled`, `2507.17503`, `entangled linear orders`, `Carroy`, and `Levine Notaro` found no works. No exact prior answer was located; priority is unverified.
