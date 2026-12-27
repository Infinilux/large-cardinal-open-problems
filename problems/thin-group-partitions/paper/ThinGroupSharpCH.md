# Partitioning thin subsets of groups of cardinality ℵ₁: a ZFC upper bound and sharpness under CH

**Source question.** Taras Banakh and Igor Protasov, *Set-theoretical problems in asymptology*, Questions and Answers in General Topology 40(2) (2022), 67–89, Problem **6.10**, arXiv:2004.01979v5, §6, PDF p. 17 (journal PDF p. 21). See https://arxiv.org/pdf/2004.01979v5 and https://www.jstage.jst.go.jp/article/qagt/40/2/40_67/_pdf/-char/en . The question asks whether in **every** group of cardinality \(\aleph_1\), equipped with its finitary coarse group structure, every \(n\)-thin subset can be partitioned into \(n\) thin subsets.

**Results and precise logical scope.** In ZFC, every such \(n\)-thin subset can be partitioned into at most \(2n-1\) thin sets. Under CH, for each \(n\ge2\) there exists such a group and \(n\)-thin subset requiring exactly \(2n-1\) thin sets. Thus the proposed bound \(n\) is false under CH, and \(2n-1\) is optimal as a uniform bound in ZFC relative to consistency of ZFC. This establishes a consistency-side negative answer to Problem 6.10. We do **not** claim an unconditional ZFC construction of the lower-bound example, nor that the original assertion is independent of ZFC (the positive consistency direction is not proved here). When \(n=1\) the assertion is tautological.

The arXiv version of Protasov–Slobodianiuk, *Thin subsets of groups* (2013), Theorem 3, gives \(n^2\) thin pieces in arbitrary groups of size \(\aleph_1\): https://arxiv.org/pdf/1308.1497v1 . Their *The dynamical look at the subsets of a group*, Applied General Topology 16(2) (2015), 217–224, Theorem 4.4, gives the sharper \(n\) bound in **Abelian** groups of this size, and Remark 4.5 asks about general groups; https://doi.org/10.4995/agt.2015.3584 . The countable companion argument below is in the spirit of their Lemma 4.1. Searches for the exact source question and for the \(2n-1\) bound, CH counterexamples, and HNN-extension constructions did not locate these conclusions as of 27 December 2026. The current structured public catalogue TBE-OP-3281 lists Problem 6.10 as open. Searches of WRS problem/answer data, publicly indexed Hexagon, Aixiv, Left to Solve results and the working repository did not locate a matching solution. This records search scope, not a guarantee of priority. The proofs below use standard free group and HNN normal-form theory and are paper proofs, not a claimed Lean verification.

## 1. Translate conventions

Let \(e\) denote the identity of a group \(G\). For a subset \(A\subseteq G\) and \(g\ne e\) put

\[
E_g(A)=\{a\in A:ga\in A\}.
\]

The finitary coarse structure of the source uses finite left translation sets, with balls of the form \(Fx\) for finite \(F\subseteq G\) containing \(e\), and possibly extra pairs from a fixed finite set of points. Consequently \(A\) is \(n\)-thin exactly when, for each such \(F\), all but finitely many \(a\in A\) have \(|Fa\cap A|\le n\). The additional finite pairs do not alter this condition.

Equivalently,

\[
\bigcap_{i=1}^{n}E_{g_i}(A)\text{ is finite whenever }
g_1,\ldots,g_n\text{ are distinct nonidentity elements}. \tag{1}
\]

Indeed a point in this intersection has its \(n+1\) distinct translates by \(e,g_1,\ldots,g_n\) in \(A\). Conversely every violation of the finite-ball condition lies in one of the finitely many intersections of this form whose labels are in \(F\). This gives the equivalence. In particular, thinness is finiteness of each \(E_g(A)\).

The often-used version allowing every centre \(x\in G\), not only \(x\in A\), is also equivalent. If a finite translate ball \(Fx\) contains more than \(n\) points of \(A\), choose one of them \(a=fx\) with \(f\in F\). Then \(Ff^{-1}a\) contains the same points and contains its centre \(a\); the finitely many possible \(f\)'s convert a finite exceptional set of bad centres in \(A\) into a finite exceptional set in \(G\).

A colouring of \(A\) by finitely many colours is a partition into thin sets precisely when each nonidentity \(g\) has only finitely many monochromatic ordered pairs \((a,ga)\) inside \(A\). Indeed the union of the exceptional sets for the finitely many colours is still finite. Also a cover by that many thin sets gives such a colouring by assigning each point to one of its covering sets.

## 2. The unconditional \(2n-1\) upper bound

We first give the needed countable companion lemma with all finiteness claims.

**Lemma 1 (countable companion).** Suppose \(K\) is a countable group and \(B\subseteq K\) is \(n\)-thin. There exists a graph \(\Lambda\) on \(B\) whose connected components have at most \(n\) vertices, and such that for each \(g\in K\setminus\{e\}\), all but finitely many of the pairs \(\{b,gb\}\) with \(b,gb\in B\) are edges of \(\Lambda\).

*Proof.* Choose increasing finite symmetric sets \(F_k\) containing \(e\) with union \(K\). Let \(\Gamma_k\) have vertex set \(B\), with edges \(\{b,hb\}\) whenever \(h\in F_k\setminus\{e\}\) and both points lie in \(B\).

Only finitely many vertices belong to components of \(\Gamma_k\) with more than \(n\) vertices. Indeed every vertex \(b\) in such a component is contained in a connected set of \(n+1\) vertices of that component: start at \(b\) and repeatedly add an adjacent new vertex until this size is reached. These vertices all lie in \(F_k^n b\cap B\). Since \(F_k^n\) is a finite translation set containing \(e\), \(n\)-thinness puts every such \(b\) in a fixed finite exceptional set. In particular every component of \(\Gamma_k\) is finite, even the exceptional larger components.

Construct nested finite sets \(D_k\subseteq B\) such that:

* their union is \(B\) (include successively the first \(k+1\) terms of an enumeration of \(B\), if nonempty);
* \(D_k\) contains \(D_{k-1}\) and every vertex belonging to an oversized component of \(\Gamma_k\);
* \(D_k\) is a union of whole \(\Gamma_k\)-components.

At stage \(k\) start from the finite sets in the first two requirements, and add their entire \(\Gamma_k\)-components. Each of the finitely many encountered components is finite, so the resulting set is still finite. This works also when \(B\) is finite or empty.

Now partition \(B\) into the singleton points of \(D_0\) and the \(\Gamma_k\)-components in each shell \(D_{k+1}\setminus D_k\). Both \(D_k\) and \(D_{k+1}\) are unions of \(\Gamma_k\)-components (for the latter use \(\Gamma_k\subseteq\Gamma_{k+1}\)), so no component is cut by the shell. Each retained component is outside \(D_k\), hence has size at most \(n\). Let \(\Lambda\) be the disjoint union of complete graphs on these partition classes.

For a fixed \(g\ne e\) choose \(m\) with \(g\in F_m\). If \(b,gb\in B\) and \(b\notin D_m\), then \(b\) is in a shell \(D_{k+1}\setminus D_k\) with \(k\ge m\). The pair \(\{b,gb\}\) is a \(\Gamma_k\)-edge, so its other endpoint belongs to the same shell and the same \(\Gamma_k\)-component. It is therefore a \(\Lambda\)-edge. There are only finitely many remaining possible sources \(b\in D_m\). ∎

We next adapt the subgroup filtration to the original subset.

**Theorem 2.** Let \(|G|\le\aleph_1\), \(n\ge1\), and \(A\subseteq G\) be \(n\)-thin. Then \(A\) is a union of at most \(2n-1\) thin subsets.

*Proof.* If \(G\) is countable, colour the components of Lemma 1 injectively with \(n\) colours, which suffices. Assume therefore that \(|G|=\aleph_1\).

For each finite \(F\subseteq G\) containing \(e\) choose a finite exceptional set \(H_F\subseteq G\) such that \(|Fa\cap A|\le n\) for all \(a\in A\setminus H_F\). Call a countable subgroup \(K\) closed under the exceptions when \(H_F\subseteq K\) for all such finite \(F\subseteq K\). Every countable subset of \(G\) is contained in a countable subgroup closed under the exceptions: generate a countable subgroup, adjoin the finitely many elements of \(H_F\) for each of its countably many finite sets \(F\), generate a subgroup again, and repeat countably often. Their union is countable and has the required closure, because every finite \(F\) in the union already occurs at a finite stage.

Obtain an increasing continuous chain \((G_\alpha)_{\alpha<\omega_1}\) of countable subgroups, each closed under the exceptions, with union \(G\), by this construction at the initial and successor stages, successively including every element of a fixed \(\omega_1\)-enumeration of \(G\). At each countable limit take the union, which is countable and retains the closure property for finite sets.

We will use the fact that

\[
|G_\alpha x\cap A|\le n\qquad(x\notin G_\alpha). \tag{2}
\]

Indeed, if there were \(n+1\) distinct points \(a_0,\ldots,a_n\in G_\alpha x\cap A\), then \(a_i a_0^{-1}\in G_\alpha\). The finite set \(F=\{a_i a_0^{-1}:0\le i\le n\}\) contains \(e\), and \(|Fa_0\cap A|\ge n+1\). Thus \(a_0\in H_F\subseteq G_\alpha\). But \(G_\alpha x\) is disjoint from \(G_\alpha\) because \(x\notin G_\alpha\), a contradiction.

Use a fixed palette of \(2n-1\) colours. First colour \(A\cap G_0\) by the countable companion lemma with \(n\) of these colours. At every successor stage \(\alpha+1\), the vertices of \(A\cap G_\alpha\) already have colours and these colours must not change. Apply Lemma 1 to the entire countable set \(A\cap G_{\alpha+1}\) in \(G_{\alpha+1}\), obtaining a graph \(\Lambda_\alpha\) as in that lemma. The subset is indeed \(n\)-thin there, by heredity and restriction of finite translation sets.

Enumerate the new vertices \(A\cap(G_{\alpha+1}\setminus G_\alpha)\) in a finite or countably infinite sequence, and colour them greedily. For each new vertex \(a\), avoid the colours of all already coloured vertices in:

1. its orbit \(G_\alpha a\cap A\), other than itself;
2. its connected component in \(\Lambda_\alpha\), other than itself.

By (2), the first set has at most \(n-1\) vertices other than \(a\), all in the new slice. The second set also has at most \(n-1\) other vertices, and may contain old precoloured vertices. The total number of colours forbidden is at most \(2n-2\), so an available colour always exists. This is compatible with **any** earlier colouring. It guarantees distinct colours in each first-type orbit and distinct colours on every \(\Lambda_\alpha\)-edge that has at least one new endpoint. (We deliberately do not require distinct colours for two old endpoints.)

At limit stages take the union of the compatible colourings. Since the subgroup chain is continuous and has union \(G\), this colours all of \(A\).

Fix \(g\ne e\). If \(g\in G_0\), the initial colouring has finitely many monochromatic \(g\)-pairs in \(G_0\). Any such pair outside \(G_0\) is in one later slice: multiplication by any element of \(G_\alpha\) preserves each layer at and beyond \(G_\alpha\), and preserves its complement. In that slice the two points lie in the same orbit of its preceding subgroup, so have distinct colours by requirement 1.

Otherwise let \(\alpha+1\) be the first stage at which \(g\) enters the chain. Such a stage is a successor by continuity. Within \(A\cap G_{\alpha+1}\) every \(g\)-pair has at least one new endpoint: if both belonged to \(G_\alpha\), then \(g=(ga)a^{-1}\in G_\alpha\), a contradiction. By Lemma 1 all but finitely many of these \(g\)-pairs are edges of \(\Lambda_\alpha\); requirement 2 makes every captured pair properly coloured. All \(g\)-pairs in later slices are properly coloured by requirement 1, since \(g\) lies in the preceding subgroup of each such slice. No pair crosses between \(G_{\alpha+1}\) and its complement or between these later slices. Thus there are at most finitely many monochromatic \(g\)-pairs.

As this holds for every nonidentity \(g\), all colour classes are thin by the translate characterization. ∎

## 3. A sharp lower bound under CH for every \(n\ge2\)

Fix \(n\ge2\) and assume CH. Set \(q=2n-2\). We will construct an \(n\)-thin set of a group of cardinality \(\aleph_1\) that cannot be partitioned into \(q\) thin sets.

### 3.1. Countable base blocks and almost disjoint layers

Let \(H\) be the free group with free generators

\[
a_1,\ldots,a_{n-2};\qquad
x_m\ (m\in\omega);\qquad
h_{\ell,r}\ (\ell\in\omega,\ 1\le r<n),
\]

all distinct. For notational convenience put \(a_0=e\) and \(h_{\ell,0}=e\); these are not generators. Define finite base blocks and their union by

\[
B_m=\{a_i x_m:0\le i<n-1\},\qquad
A_* =\bigcup_{m\in\omega} B_m.
\]

The blocks are disjoint, and each has \(n-1\) points, by the usual unique reduced-word representation in a free group.

Partition the index set \(\omega\) of the base blocks into disjoint finite macroblocks \(J_\ell\), indexed by \(\ell\in\omega\), all of the same size

\[
N=n\sum_{k=1}^{n-1}\binom{q}{k}.
\]

For any \(q\)-colouring of \(A_*\), classify each block \(B_m\) by its palette (the set of colours appearing on that block). There are at most \(\sum_{k=1}^{n-1}\binom{q}{k}\) possibilities, even if some colours repeat within a block. Thus in each \(J_\ell\) at least \(n\) blocks have the same palette.

Under CH, the set of all \(q\)-colourings of the countable set \(A_*\) has cardinality \(\aleph_1\). Choose a sequence \((c_\alpha)_{\alpha<\omega_1}\) of those colourings in which each colouring occurs uncountably many times (use a bijection between \(\omega_1\) and \(\omega_1\times\omega_1\)).

We also choose a pairwise almost disjoint family of infinite sets \((I_\alpha)_{\alpha<\omega_1}\) of **macroblock indices**. Here is a direct recursion that guarantees its existence without any maximal-almost-disjoint-family assumptions. Begin with a fixed countably infinite partition \((P_j)_{j<\omega}\) of \(\omega\) into infinite sets, and require every \(I_\alpha\) to be almost disjoint from every \(P_j\) as well as all earlier \(I_\beta\). At stage \(\alpha\), the family of all \(P_j\)'s and earlier \(I_\beta\)'s is countable. The complement of any finite union from that family is infinite: choose a partition cell not among the finitely many \(P_j\)'s used, and remove only the finite intersections with the finitely many \(I_\beta\)'s used. Enumerate the forbidden family and choose distinct natural numbers, one at each step avoiding the initial segment of that enumeration through the current step and all previous choices. This produces an infinite \(I_\alpha\) almost disjoint from each forbidden set. This recursion gives the required family.

For every \(\alpha<\omega_1\) and \(\ell\in I_\alpha\), select distinct base-block indices

\[
m_{\alpha,\ell,0},\ldots,m_{\alpha,\ell,n-1}\in J_\ell
\]

whose blocks have the same palette under \(c_\alpha\), possible by the macroblock choice. Choose an ordering, for example increasing order. Let

\[
M_\alpha=\{m_{\alpha,\ell,r}:\ell\in I_\alpha,\ 0\le r<n\}.
\]

For distinct \(\alpha,\beta\), the sets \(M_\alpha\) and \(M_\beta\) have finite intersection, since common indices must be in macroblocks belonging to the finite intersection \(I_\alpha\cap I_\beta\).

### 3.2. Multiple HNN extension

For each \(\alpha\) let \(L_\alpha\) be the subgroup of \(H\) generated by

\[
d_{\alpha,\ell,r}
=x_{m_{\alpha,\ell,r}}x_{m_{\alpha,\ell,0}}^{-1}
\qquad(\ell\in I_\alpha,\ 1\le r<n),
\]

and put \(d_{\alpha,\ell,0}=e\). Let \(K_\alpha\le H\) be generated by \(h_{\ell,r}\) for the same ranges of \(\ell,r\).

The generating family of \(L_\alpha\) is a free basis of that subgroup. In fact perform the following free-basis change in \(H\), for this fixed \(\alpha\): replace each selected nonanchor generator \(x_{m_{\alpha,\ell,r}}\), \(r\ge1\), by \(d_{\alpha,\ell,r}\), and leave the selected anchors \(x_{m_{\alpha,\ell,0}}\), all unselected generators, and the \(a\)- and \(h\)-generators unchanged. The selected groups of \(x\)-generators for different \(\ell\)'s are disjoint; this basis change is invertible by multiplying each new generator on the right by the unchanged anchor. More explicitly, the endomorphism sending those original nonanchor generators to their products with the inverse anchor has inverse sending each original nonanchor generator to its product with the anchor, with all other generators fixed. Hence it is an automorphism. It maps a subset of the original free basis to the displayed basis of \(L_\alpha\). The basis of \(K_\alpha\) is the indicated subset of the original \(h\)-generators. We therefore have an isomorphism \(L_\alpha\to K_\alpha\) sending \(d_{\alpha,\ell,r}\) to \(h_{\ell,r}\).

Form the multiple HNN extension

\[
G=\left\langle
H,\ t_\alpha\ (\alpha<\omega_1)\ \middle|\
t_\alpha d_{\alpha,\ell,r}t_\alpha^{-1}=h_{\ell,r}
\quad(\ell\in I_\alpha,\ 1\le r<n)
\right\rangle. \tag{3}
\]

These are subgroup isomorphisms, not identifications of arbitrary quotients. The HNN embedding and normal-form theorem (Britton's lemma for multiple HNN extensions; e.g. Lyndon and Schupp, *Combinatorial Group Theory*, Chapter IV) applies: the copy of \(H\) embeds into \(G\). The usual reduced expressions alternate base group elements and stable letters. The forbidden pinches are \(t_\alpha u t_\alpha^{-1}\) with \(u\in L_\alpha\) and \(t_\alpha^{-1}v t_\alpha\) with \(v\in K_\alpha\). A reduced expression containing a stable letter cannot represent a base group element.

We also use the immediate normal-form consequence that two reduced expressions for the same group element have the same sequence of stable letters, including signs. To see this from Britton's lemma, multiply the inverse of one by the other. With both expressions reduced, any initial pinch must be at the join of the two, so the first stable letters of the original expressions must match, with equal signs before inversion. Collapse the pinch, shorten the two sequences by one matched letter apiece, and repeat at the new join. If the sequences do not match exactly, a reduced word containing a stable letter remains, contradicting equality. For expressions of the special form used below with fixed outer stable words and a single middle base element, equality then means equality of that base element by cancellation. These facts hold with arbitrarily many stable letters: each word involves finitely many, and the normal-form theorem is the multiple-isomorphism version.

The group has cardinality exactly \(\aleph_1\): the generators give the upper bound by countability of \(H\) and finiteness of words, while collapsing all of \(H\) to the identity defines a quotient onto the free group on \(\{t_\alpha:\alpha<\omega_1\}\), giving the lower bound.

We need a further specific test inside the base group. For distinct \(m,p\in M_\alpha\),

\[
x_m x_p^{-1}\in L_\alpha
\quad\Longleftrightarrow\quad
m,p\text{ are in the same selected }n\text{-tuple for some }\ell\in I_\alpha. \tag{4}
\]

Indeed in the changed basis each selected \(x_m\) has form \(d\,x_{u}\), where \(u\) is its tuple's anchor, and \(d\) is the appropriate new generator or identity. If the anchors agree, the ratio equals \(dd'^{-1}\) and belongs to \(L_\alpha\). If they differ, the reduced ratio contains the two distinct unchanged anchor generators between the optional \(d\)-letters. Neither anchor lies in the free basis generating \(L_\alpha\); they cannot cancel, and membership fails. For the positive case of (4), conjugation in (3) gives

\[
t_\alpha x_{m_{\alpha,\ell,r}}x_{m_{\alpha,\ell,s}}^{-1}t_\alpha^{-1}
=h_{\ell,r}h_{\ell,s}^{-1}. \tag{5}
\]

### 3.3. The set and complete difference classification

Our candidate is

\[
A=A_*\ \cup\ \bigcup_{\alpha<\omega_1} A_\alpha,
\qquad
A_\alpha=\{t_\alpha x_m:m\in M_\alpha\}.
\tag{6}
\]

The base layer \(A_*\) and all fresh layers \(A_\alpha\) are disjoint, by the HNN normal form, and their displayed points are distinct within each layer. We classify \(E_g(A)\) for all nonidentity \(g\). Throughout, differences have the orientation \(g=(\text{target})(\text{source})^{-1}\).

**(a) Both endpoints base points.** Write source \(a_i x_m\) and target \(a_j x_p\). The difference is the base word

\[
a_j x_p x_m^{-1}a_i^{-1}.
\]

If \(p=m\), distinctness says \(j\ne i\), and the difference is \(a_j a_i^{-1}\). The nonidentity words of this form determine their ordered indices \((j,i)\), including when one index is zero: all positive-index \(a\)'s are free generators. Such a fixed label thus has exactly the sources \(\{a_i x_m:m\in\omega\}\) in the base layer. If \(p\ne m\), the reduced word containing \(x_p x_m^{-1}\) uniquely determines \((j,p,m,i)\), so each such label has only one source in the base layer.

**(b) From base to fresh layer \(\alpha\).** The difference for source \(a_i x_m\) and target \(t_\alpha x_p\) is

\[
t_\alpha x_p x_m^{-1} a_i^{-1}.
\]

It is reduced and has the sole positive stable letter \(t_\alpha\). If \(p=m\), the label is \(t_\alpha a_i^{-1}\), with exactly the sources \(\{a_i x_m:m\in M_\alpha\}\). If \(p\ne m\), the reduced base factor \(x_p x_m^{-1} a_i^{-1}\) determines \((p,m,i)\), so the label has one source. The two cases do not overlap. The layer index is determined by the stable-letter sequence.

**(c) From fresh layer \(\alpha\) to base.** These labels are exactly the inverses of those in (b). The potentially repeated labels are \(a_i t_\alpha^{-1}\), each with exactly the sources \(A_\alpha\); all other labels have one source. They are reduced with one negative stable letter, so do not overlap the labels in (b).

**(d) Between distinct fresh layers \(\alpha\) (source) and \(\beta\) (target).** These labels are

\[
t_\beta x_p x_m^{-1}t_\alpha^{-1},
\qquad\beta\ne\alpha.
\]

They are reduced even when \(p=m\), because adjacent stable letters have different indices. Their stable-letter sequence determines \(\beta,\alpha\), and their middle base factor is then fixed by equality. If \(p\ne m\), the pair of \(x\)-generators is uniquely determined and there is one source. If \(p=m\), the sources are \(\{t_\alpha x_m:m\in M_\alpha\cap M_\beta\}\), a finite set by almost disjointness. Thus every such label has finitely many sources.

**(e) Within one fresh layer \(\alpha\).** Here the difference for source \(t_\alpha x_m\) and target \(t_\alpha x_p\), \(m\ne p\), is \(t_\alpha x_p x_m^{-1}t_\alpha^{-1}\). If the selected tuple indices differ, (4) makes this expression reduced. As in (d), a fixed label then determines \(\alpha,p,m\) and has a single source. Otherwise the two indices belong to one selected tuple \(\ell\) at positions \(s\) (source) and \(r\) (target), with \(r\ne s\). Formula (5) makes the difference the horizontal label \(h_{\ell,r}h_{\ell,s}^{-1}\). For nonidentity labels of this form, the distinct free generators \(h_{\ell,r}\) (and the convention \(h_{\ell,0}=e\)) determine \(\ell,r,s\) uniquely. The exact source set for this label is

\[
E_{h_{\ell,r}h_{\ell,s}^{-1}}(A)
=\{t_\alpha x_{m_{\alpha,\ell,s}}: \ell\in I_\alpha\}. \tag{7}
\]

In particular it has at most one source in each given fresh layer.

This list is exhaustive. The reduced expressions with different stable-letter sequences cannot coincide, by the normal-form consequence above. Among the base group outputs the \(x\)- and \(a\)-words of (a) are nontrivial and written on generators disjoint from the \(h\)-words of (e), so cannot coincide. Within each fixed stable-letter sequence cancellation and the indicated free word uniqueness show that the listed exceptional, potentially repeated labels have no further sources. Any labels not arising at all have empty source set.

We prove \(n\)-thinness using (1). Take \(n\) distinct nonidentity labels. If any has finitely many sources then the intersection of their source sets is finite. Otherwise every label belongs to the four possible infinite-source types just described:

* base-to-base \(a_j a_i^{-1}\);
* base-to-fresh \(t_\alpha a_i^{-1}\);
* fresh-to-base \(a_i t_\alpha^{-1}\);
* horizontal \(h_{\ell,r}h_{\ell,s}^{-1}\).

At a base source, at most \(n-2\) distinct nonidentity base-to-base labels are possible (the other points of its base block). For each fixed fresh layer there is at most one base-to-fresh label at this source, as its base type \(i\) is fixed. Therefore a common base source for \(n\) labels requires at least two base-to-fresh labels of distinct layers \(\alpha,\beta\). Such common sources must have block index in \(M_\alpha\cap M_\beta\), which is finite; the base type has finitely many possibilities. If two prescribed base-to-fresh labels have the same layer and different base types there is no common source at all. This covers all possibilities for base sources.

At a fresh source in layer \(\alpha\), at most \(n-1\) fresh-to-base labels and at most \(n-1\) horizontal labels are possible: the former go to the \(n-1\) base points of its block, the latter to the other \(n-1\) points in its selected tuple. Hence a common fresh source of \(n\) prescribed labels requires at least one of each type. The prescribed fresh-to-base label fixes its layer \(\alpha\); the prescribed horizontal label fixes its macroblock and source position, yielding at most **one** such point in the fixed layer by (7). If two prescribed inverse stable-letter labels specify different layers no common fresh source exists. Thus every mixed case has finite common source set. Base and fresh exhaust (6).

Consequently the intersection for any \(n\) distinct nonidentity labels is finite, proving that \(A\) is \(n\)-thin.

### 3.4. No partition into \(2n-2\) thin sets

Suppose, seeking a contradiction, that there is a \(q=2n-2\) colouring \(c:A\to\{0,\ldots,q-1\}\) with all colour classes thin.

There are only finitely many labels \(a_j a_i^{-1}\) with \(0\le i,j<n-1\) and \(i\ne j\). For each such label the monochromatic pairs in \(A\) are finite, by thinness of the finitely many colour classes. Therefore all but finitely many of the base blocks \(B_m\) have pairwise distinct colours. (For \(n=2\) the blocks are singletons and this is automatic.) All but finitely many macroblocks \(J_\ell\) consist entirely of such good blocks.

There are uncountably many \(\alpha\) for which \(c_\alpha=c\restriction A_*\), by our CH enumeration. Fix any such \(\alpha\). For each \(0\le i<n-1\), the label \(t_\alpha a_i^{-1}\) gives a pair

\[
a_i x_m\longmapsto t_\alpha x_m
\qquad(m\in M_\alpha).
\]

Only finitely many of those pairs are monochromatic. Since there are only \(n-1\) values of \(i\), for all but finitely many \(m\in M_\alpha\) the colour of the fresh point \(t_\alpha x_m\) differs from **every** colour of the base block \(B_m\).

It follows that for all but finitely many \(\ell\in I_\alpha\), its selected \(n\) base blocks are good, and each of the \(n\) fresh points associated to them avoids every colour of its corresponding base block. Under \(c_\alpha=c\restriction A_*\) these selected blocks have a common palette of size \(n-1\). Its complement in the \(q=2n-2\) colours also has size \(n-1\). The \(n\) fresh points must all take colours in this complement, so two of them have the same colour. Their difference is a nonidentity horizontal label \(h_{\ell,r}h_{\ell,s}^{-1}\) by (5).

Thus for each of the uncountably many matching \(\alpha\)'s there is a monochromatic horizontal ordered pair in its fresh layer (indeed infinitely many). Choose one such pair per layer and record its label and colour. There are countably many horizontal labels and finitely many colours, so uncountably many chosen pairs have the same label and colour. Their source vertices in the distinct layers are distinct. This contradicts the assumed thinness of that colour class, which permits only finitely many pairs with any one fixed nonidentity difference.

This proves that the set (6) cannot be partitioned, or covered, by \(2n-2\) thin subsets. Theorem 2 gives a partition into \(2n-1\), so its thin partition number is exactly \(2n-1\).

## 4. Conclusion

For every positive integer \(n\) put

\[
p_n=\min\{k\in\omega:
\text{every }n\text{-thin subset of every group of cardinality }\aleph_1
\text{ can be covered by }k\text{ thin subsets}\}.
\]

Existence follows from Theorem 2. In ZFC, \(p_n\le2n-1\), whereas under CH the construction in Section 3 proves \(p_n=2n-1\) for every \(n\ge2\) (and \(p_1=1\) trivially, since a nonempty thin set exists). In particular CH refutes the proposed \(p_n=n\) conclusion for all \(n\ge2\). The upper bound and the model-conditional sharp examples both concern arbitrary groups, not only Abelian ones. No claim is made here about whether \(p_n=2n-1\) holds outright in ZFC or whether there are models with smaller \(p_n\).


Independent mathematical audit: checked the source question and the two translate-centre conventions; the finite component closure and successive coset colouring handle all pairs, including old/new pairs at first entry of a label. The HNN comparison uses the actual injective subgroup isomorphisms, the explicitly invertible Nielsen changes, and Britton's stable-letter sequence invariance. Each repeated difference has the stated source set; all fixed mixed labels have finite intersections by either almost disjointness or the unique source in one layer. The CH enumeration targets every base colouring uncountably often. The result is a CH counterexample and sharp uniform ZFC upper bound, not a proof of independence or a ZFC lower-bound example. Direct Hexagon catalogue checks for `thin subsets`, `asymptology`, and `Banakh Protasov` returned no matching works on 2026-12-28, not a guarantee of priority. No human peer review or Lean verification.
