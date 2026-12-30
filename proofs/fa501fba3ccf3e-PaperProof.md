# Reasonable set mappings without even a free pair in a Cohen model

**Problem addressed.** S. Garti, *Dense Free Sets*, Order 33 (2016), DOI [10.1007/s11083-015-9375-7](https://doi.org/10.1007/s11083-015-9375-7), [arXiv:1509.05132v1](https://arxiv.org/pdf/1509.05132#page=8), Question 1.9 (preprint p. 8; the preprint numbering is used here). Does adding many Cohen reals ensure an infinite free set, or a dense free set, for every reasonable set mapping on the reals?

**Answer:** No to both assertions, even in the usual model obtained by adding \(\aleph_2\) Cohen reals over GCH. The counterexample satisfies the stronger \(\omega_1\)-intersection conditions simultaneously and has no free pair. In fact the following construction works for every uncountable ground-model cardinal \(\lambda\) with \(\lambda^\omega=\lambda\).

## 1. Definitions

For an uncountable cardinal \(\kappa\) and a mapping \(f:S\to\mathcal P(S)\) with \(|S|=\kappa\), use the author's definitions: \(C(\eta,\theta)\) means that
\[
 \left|\bigcap_{s\in A}f(s)\right|<\theta
 \qquad(A\in[S]^\eta).
\]
The mapping is \(\kappa\)-reasonable when it satisfies \(C(\omega,\kappa)\) and \(C(\kappa,\omega)\). A subset \(F\subseteq S\) is free when \(x\notin f(y)\) for every two distinct \(x,y\in F\). Our mappings also omit their own arguments.

## 2. The Cohen tournament

Let \(V\models\mathsf{ZFC}\), let \(\lambda\ge\omega_1\) be a ground-model cardinal, and let
\[
 P=\operatorname{Fn}([\lambda]^2,2,{<}\omega)
\]
be the finite partial functions, ordered by extension (stronger conditions give more values). As \(|[\lambda]^2|=\lambda=|\lambda\times\omega|\) in \(V\), this forcing is isomorphic to \(\operatorname{Add}(\omega,\lambda)\) by a bijection of coordinate sets in \(V\). The finite-domain \(\Delta\)-system argument proves ccc: in an uncountable family of conditions, thin the domains to a common finite root and then thin their values to agree on that root. Thus all cardinals are preserved.

Let \(G\) be generic and \(c=\bigcup G:[\lambda]^2\to 2\). In \(V[G]\), orient each pair in exactly one direction: for \(\alpha<\beta<\lambda\), declare
\[
 \alpha\longrightarrow\beta\iff c(\{\alpha,\beta\})=0,\qquad
 \beta\longrightarrow\alpha\iff c(\{\alpha,\beta\})=1.
\]
There are no loops. The symbol \(\longrightarrow\) in this definition denotes an edge of the tournament, not a partition relation.

For a set of vertices \(A\), define its common out-neighbors and in-neighbors by
\[
 O(A)=\{\beta<\lambda:\forall \alpha\in A\ (\alpha\longrightarrow\beta)\},
 \qquad
 I(A)=\{\beta<\lambda:\forall \alpha\in A\ (\beta\longrightarrow\alpha)\}.
\]

**Lemma.** Every countably infinite \(A\subseteq\lambda\) in \(V[G]\) has both \(O(A)\) and \(I(A)\) countable.

**Proof.** Choose in the extension an enumeration \(a:\omega\to A\). By the forcing theorem, use a name \(\dot a\) and a condition \(p_0\in G\) forcing it to be such a function with ordinal values below \(\lambda\). In \(V\), for each \(n<\omega\) choose a maximal antichain of conditions below \(p_0\) deciding \(\dot a(n)\). Every antichain is countable. Let \(S\subseteq\lambda\), in \(V\), be the union of all possible ordinal values of these decisions and all endpoints of all pairs appearing in their domains or the domain of \(p_0\). This is a countable ground set.

The antichain descriptions may be evaluated using \(G_S=G\upharpoonright [S]^2\) alone. Indeed, each displayed antichain is contained in the coordinate subforcing, and a condition in it is in the original generic filter exactly when it is a restriction of the corresponding generic bit function. The same holds for \(p_0\). Therefore \(a\) and \(A\) belong to the intermediate model \(V[G_S]\), and \(A\subseteq S\).

The original forcing factors exactly as the product of its two disjoint coordinate forcings. Consequently, the remaining generic bits, on \([\lambda]^2\setminus [S]^2\), are generic for the finite partial functions on that set over \(V[G_S]\).

Fix any \(\beta\in\lambda\setminus S\). All coordinates \(\{\alpha,\beta\}\), for \(\alpha\in A\), belong to the remaining factor and are distinct. Over \(V[G_S]\), each of the following two requirements is dense:
* for at least one \(\alpha\in A\), decide the edge \(\alpha\longrightarrow\beta\);
* for at least one \(\alpha\in A\), decide the edge \(\beta\longrightarrow\alpha\).

In fact these can be imposed together with distinct \(\alpha\)'s, or with the \(\alpha\)'s outside any prescribed finite subset of \(A\): every condition has finite domain, so one can choose fresh coordinates and assign their bits according to the displayed orientation rule. The requirement uses only parameters \(A,\beta\) and the remaining forcing in the intermediate model. Genericity therefore gives both directions among the edges joining \(\beta\) to \(A\). Thus \(\beta\notin O(A)\cup I(A)\).

The argument applies to every \(\beta\notin S\), all of which are ground ordinals. So \(O(A)\cup I(A)\subseteq S\). Countability of \(S\) is preserved. \(\square\)

## 3. Intersection properties and nonexistence of free pairs

Define
\[
 f(\alpha)=\{\beta<\lambda:\alpha\longrightarrow\beta\}.
\]
For every countably infinite \(A\subseteq\lambda\) the intersection of its images is \(O(A)\), which by the lemma is countable. Hence \(f\) satisfies \(C(\omega,\omega_1)\).

Let \(B\subseteq\lambda\) have cardinality \(\omega_1\). If \(\bigcap_{\beta\in B}f(\beta)\) were infinite, choose a countably infinite subset \(A\) of that intersection. Every \(\beta\in B\) would satisfy \(\beta\longrightarrow\alpha\) for every \(\alpha\in A\). In other words \(B\subseteq I(A)\). The lemma makes \(I(A)\) countable, a contradiction. Thus the intersection is finite. This proves \(C(\omega_1,\omega)\).

Every two distinct vertices are connected by an edge of precisely one direction. Thus they never form a free pair. In particular there is no infinite free set.

The same conclusions hold for the restriction to any subset \(K\subseteq\lambda\) of uncountable cardinality, with images restricted to \(K\). The intersection conditions follow by containment in the old intersections, and every pair is still oriented. This establishes the following stronger statement:

> In the \(\lambda\)-Cohen extension, for every uncountable \(\kappa\le\lambda\) there is a mapping on a set of size \(\kappa\) satisfying \(C(\omega,\omega_1)\) and \(C(\omega_1,\omega)\), hence \(\kappa\)-reasonable, without any free pair.

No assumption on cofinality of \(\kappa\) or \(\lambda\) was used in this statement.

## 4. The entire real line and Question 1.9

Now suppose \(\lambda^\omega=\lambda\) in \(V\). For example, choose \(\lambda=\aleph_2\) over GCH. As usual, \(\operatorname{Add}(\omega,\lambda)\) adds \(\lambda\) mutually distinct reals; distinctness follows from the dense requirements that different coordinate reals disagree somewhere. Conversely every real name has a nice representative coded by a countable collection of conditions: for each of its countably many bits one can choose a maximal countable deciding antichain, together with the decisions. There are at most \((\lambda^{\aleph_0})^V=\lambda\) possibilities for these codes, since \(|P|=\lambda\). Thus \(\mathfrak c=\lambda\) in the extension.

Take a bijection \(b:\lambda\to\mathbb R^{V[G]}\) and define
\[
 F(x)=b[f(b^{-1}(x))].
\]
This transports the two stronger intersection properties and the absence of free pairs to all reals in the extension. In particular \(F\) is \(\mathfrak c\)-reasonable. Neither an infinite free set nor a dense free set exists for it, as every dense subset of \(\mathbb R\) has at least two elements.

This answers both parts of Question 1.9 negatively. It is not necessary to assume CH in the resulting model. Forcing over a GCH ground with \(\lambda=\aleph_2\) explicitly gives \(\mathfrak c=\aleph_2>\aleph_1\).

## 5. Scope and literature

The original paper's Remark 1.3(β) discusses the failure of certain polarized partition relations in Cohen extensions, and its Question 1.9 asks the separate question about reasonable mappings. The present argument constructs the required mapping directly, not just a negative polarized coloring.

The distinct Question 1.8 concerns an implication from the mere failure of the strong polarized relation. S. Garti and S. Shelah, *Tiltan and Superclub*, C. R. Math. 361 (2023), pp. 853–861, [DOI 10.5802/crmath.434](https://doi.org/10.5802/crmath.434), [p. 859, Corollary 8](https://www.numdam.org/item/10.5802/crmath.434.pdf#page=7), already show that this failure is consistent with the universal conclusion that every reasonable mapping has an infinite free set. Our Cohen construction proves a failure of that universal conclusion in the specified Cohen models; it does not claim to resolve Question 1.8 anew. Nor does it settle the positive consistency question about free sets of cardinality continuum (Question 1.10).

The countable-support argument for generic edge bits is standard. In particular, D. Uhrik, *Complete Bipartite Partition Relations in Cohen Extensions*, J. Symb. Log. 90 (2025), 1014–1021, [DOI 10.1017/jsl.2023.44](https://doi.org/10.1017/jsl.2023.44) (online 2023), Proposition 3.1, uses the same coordinate presentation on \([\lambda]^2\) and small-support factorization to exclude homogeneous ordered \((\omega:\omega_1)\) configurations in the ordinary Cohen case. The proof above is the corresponding direct argument for both common incoming and outgoing neighborhoods, without requiring the two sets of vertices to be ordered one above the other. The contribution here is its interpretation as a reasonable-mapping counterexample to Garti's distinct question; the underlying Cohen coloring method is not new. The original literature explicitly attributes an \(\omega_1\) example under CH to K. Muthuvel, *Free sets for set mappings satisfying some intersection conditions*, Topology Appl. 183 (2015), 127–129, [DOI 10.1016/j.topol.2015.01.001](https://doi.org/10.1016/j.topol.2015.01.001). Here the stronger example holds with arbitrarily prescribed uncountable \(\mathfrak c=\lambda\) satisfying the indicated ground arithmetic, in the actual \(\lambda\)-Cohen extension.

Priority check: the 2015 arXiv preprint, the cited 2023 follow-up, author/title/DOI and problem-specific public literature searches, both local WRS indexes, repository index, and publicly indexed Hexagon/aiXiv results were checked. No exact prior answer to the Cohen question was located. This is a candidate paper proof, not an assertion of exhaustive novelty. The publisher's final 2016 full text was not independently accessed, so the numbering above explicitly refers to the arXiv version. The manuscript is a paper proof, not Lean formalization or a claim of peer review.
