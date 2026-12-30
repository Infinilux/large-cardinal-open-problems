# A proper tree forcing with distinct local and global meager ideals

**Candidate paper proof, ZFC.** In S. Müller, P. Schlicht, D. Schrittesser, and T. Weinert, *Lebesgue's density theorem and definable selectors for ideals*, Israel J. Math. **249** (2022), 501–551, [DOI: 10.1007/s11856-022-2312-8](https://doi.org/10.1007/s11856-022-2312-8), [arXiv:1811.06489v5, §4.3, immediately after Definition 4.9, p. 10](https://arxiv.org/pdf/1811.06489v5#page=10), the authors explicitly leave open whether \(I_{\mathbb P}=I_{\mathbb P}^{*}\) for all proper tree forcings.

We give a ZFC counterexample, with a Borel set witnessing strict inclusion. Every condition in a dense subclass has a cone order-isomorphic to ordinary Miller forcing. The distinction is that the tree bodies are represented in a compact Cantor space and retain countable dense traces of a fixed set. This does not change the properness of the cones, but changes the branch-avoidance ideals.

## 1. A graph-selection lemma

Let \(C=2^\omega\), choose the countable dense subset \(D\subseteq C\) of eventually-zero binary sequences, and let
\[
 X=C^\omega,\qquad B=D^\omega\subseteq X.
\]
The space \(X\) is itself a compact Cantor space, identified with \(2^\omega\) by fixing a bijection \(\omega\times\omega\to\omega\). It carries its ordinary product topology. The set \(B\) is Borel in this topology, since \(D\) is countable F-sigma and \(B\) is the intersection over all coordinates of the inverse images of \(D\).

In addition, give \(B\) the **finer topology** obtained by regarding each copy of \(D\) as discrete and taking their countable product. With the finer topology \(B\) is Polish, homeomorphic to \(\omega^\omega\), and in particular is Baire. A basic finer cylinder fixes finitely many **whole row values**. By adding finitely many requirements we may use cylinders fixing an initial block of rows.

**Lemma.** If \(M\subseteq B\) is dense in a nonempty basic finer cylinder
\[
 V=\{z\in B:(\forall j<m)\ z_j=u_j\},\qquad u_j\in D,
\]
then there is a nonempty compact perfect nowhere dense set \(K\subseteq X\) such that
\[
 B\cap K\text{ is countable and dense in }K,\qquad B\cap K\subseteq M\cap V.
                                                                    \tag{1}
\]
Moreover every point of \(K\) has its first \(m\) rows fixed to \(u_j\).

**Proof.** Enumerate \(D=\{d_n:n<\omega\}\) without repetitions. We will construct one \(y_n\in M\cap V\) for each \(d_n\), with row \(m\) equal to \(d_n\), together with locally constant maps of finite range
\[
 g_n:C\longrightarrow D\qquad(n<\omega)
\]
such that for all \(j,n<\omega\),
\[
 g_n(d_j)=(y_j)_{m+1+n}.                                           \tag{2}
\]
Each \(g_n\) is continuous even with the discrete topology on its finite range.

Here is the recursion in full. At stage \(n\) suppose \(y_j\) and \(g_j\) have been defined for \(j<n\), with the required compatibility between the defined objects. Choose \(y_n\in M\cap V\) satisfying
\[
 (y_n)_m=d_n,\qquad
 (y_n)_{m+1+k}=g_k(d_n)\quad(k<n).
\]
These are finitely many whole-row constraints belonging to \(D\); they specify a nonempty finer cylinder in \(V\), so the assumed density of \(M\) gives the choice. Now define \(g_n\) to take the prescribed value \((y_j)_{m+1+n}\) at each of the finitely many distinct points \(d_j\), \(j\le n\). Choose pairwise disjoint clopen neighborhoods of these points in the Cantor space \(C\), put the indicated constant value on each neighborhood, and put any fixed element of \(D\) on the remaining clopen part. This is a continuous finite-range map. It is compatible with all previously selected \(y_j\). For a later \(y_\ell\), \(\ell>n\), the rule for choosing it will enforce the already fixed \(g_n(d_\ell)\). Consequently (2) holds for every pair \(j,n\) after the recursion.

Define \(f:C\to X\) by
\[
 f(t)_j=
 \begin{cases}
 u_j,&j<m,\\
 t,&j=m,\\
 g_{j-m-1}(t),&j>m.
 \end{cases}
\]
All coordinate functions are continuous, and the row \(m\) is the identity, so \(f\) is a continuous embedding. Put \(K=f[C]\). This is homeomorphic to the Cantor space, hence compact and perfect. The image of row \(m+1\) in \(K\) is finite, so \(K\) has empty ordinary interior in \(X\): every nonempty ordinary product cylinder leaves infinitely many possible values at that row. Thus \(K\) is nowhere dense. All rows besides \(m\) lie in \(D\); therefore \(f(t)\in B\) iff \(t\in D\). By (2) and the choices of the fixed rows, \(f(d_j)=y_j\). This proves
\[
 B\cap K=f[D]=\{y_j:j<\omega\}\subseteq M\cap V .
\]
The trace is countable and dense in \(K\), as claimed. \(\square\)

A consequence that will also be used is that such sets \(K\) can be found inside every nonempty ordinary open subset of \(X\). Given a basic ordinary product cylinder, choose \(m\) beyond all the rows on which that cylinder imposes a condition, and choose the fixed \(u_j\in D\) in those specified ordinary row cylinders. This is possible because \(D\) is dense. The resulting finer cylinder \(V\subseteq B\) is nonempty. Apply the lemma with \(M=B\). The entire graph \(K\), including its points outside \(B\), satisfies the fixed row requirements and therefore is contained in the given ordinary cylinder.

## 2. The tree forcing and its properness

Let
\[
 \mathbb P_0=\{K\subseteq X:K\text{ nonempty compact perfect},\
                B\cap K\text{ countable and dense in }K\}.
\]
Let \(\mathbb P\) consist of \(\mathbb P_0\) together with the full space \(X=2^\omega\) and all the ordinary binary clopen cylinders (under the fixed coordinate identification). Conditions are ordered by inclusion, with smaller sets stronger.

Every member of \(\mathbb P_0\) has empty ordinary interior, because \(B\) has uncountable intersection with every nonempty ordinary open set. In fact any ordinary open set contains a finer cylinder in \(B\), hence at least continuum many points of \(B\). Thus the adjoined cylinders do not lie below any \(\mathbb P_0\) condition. If a nonempty clopen cylinder intersects a member \(K\) of \(\mathbb P_0\), the intersection is relatively clopen in \(K\), remains compact perfect, and its \(B\)-trace is countable dense. Consequently \(\mathbb P\), when coded by the trees of finite binary prefixes of its conditions, contains the full tree, contains all node restrictions of its trees, and uses inclusion as its extension relation. It is a tree forcing exactly of the kind in the source's §4.1. The consequence of the graph lemma shows that \(\mathbb P_0\) is dense in \(\mathbb P\).

We verify properness in a manner independent of possible differences in the definitions of rational-perfect-set forcing.

**Lemma.** For every \(K\in\mathbb P_0\), the cone \(\mathbb P\upharpoonright K\) is order-isomorphic to ordinary Miller forcing (superperfect trees on \(\omega\) ordered by inclusion).

**Proof.** Write \(Q=B\cap K\), a countable dense subset of the compact perfect space \(K\). Since \(K\) is perfect, every nonempty relatively open subset of \(K\) is uncountable. Thus \(Y=K\setminus Q\) is dense in \(K\), and is a nonempty zero-dimensional Polish space (it is G-delta in \(K\)).

It is nowhere locally compact. If a point of \(Y\) had a compact neighborhood \(C'\) in \(Y\), there would be a nonempty relatively open subset \(V\subseteq K\) with \(Y\cap V\subseteq C'\). The compact set \(C'\) is closed in \(K\). Since \(Y\) is dense in \(K\), this would imply \(V\subseteq C'\). But \(Q\) is dense in \(K\), so \(V\) contains points of \(Q\), contrary to \(C'\subseteq Y\).

By the standard Alexandrov–Urysohn characterization of Baire space, \(Y\) is homeomorphic to \(\omega^\omega\). One elementary proof in this setting is to fix a complete compatible metric on \(Y\), and recursively partition each nonempty clopen piece at level \(n\) into countably infinitely many nonempty clopen pieces of diameter at most \(2^{-n}\). Such a partition exists: the piece is complete and not compact, hence not totally bounded. Choose a sufficiently small positive diameter bound for which no finite cover is possible, take a countable clopen cover subordinate to this bound, and make the cover disjoint by successive finite subtraction. Infinitely many nonempty pieces remain, or there would have been a finite cover. Enumerating each such partition by \(\omega\), completeness and decreasing diameters yield a unique point along each sequence of partition choices. The partitions are clopen and their diameters tend to zero, giving the desired homeomorphism \(h:Y\to\omega^\omega\).

Below \(K\) the conditions are exactly the nonempty compact perfect \(L\subseteq K\) with \(L\cap Q\) dense in \(L\). For such \(L\), the set \(F=L\setminus Q\) is closed in \(Y\) and is dense in \(L\), again because \(Q\) is countable and \(L\) perfect. By exactly the compact-neighborhood argument applied inside \(L\), with its dense trace \(Q\cap L\), \(F\) is nowhere locally compact.

Conversely, take a nonempty closed nowhere locally compact subset \(F\subseteq Y\), and put \(L=\overline F^{\,K}\). The set \(F\) has no isolated points (an isolated point would be a compact neighborhood), so \(L\) is compact perfect. Since \(F\) is closed in \(Y\),
\[
 L\setminus Q=L\cap Y=F.
\]
We claim \(L\cap Q\) is dense in \(L\). Otherwise there is a nonempty relatively clopen subset \(V\subseteq L\) disjoint from \(Q\), using the zero-dimensionality of \(L\). Then \(V\subseteq F\), and \(V\) is a nonempty compact relatively open subset of \(F\). This contradicts the nowhere-local-compactness of \(F\). Hence \(L\in\mathbb P_0\upharpoonright K\).

The assignments \(L\mapsto L\setminus Q\) and \(F\mapsto\overline F^{\,K}\) are inverse and preserve inclusion, giving an order isomorphism between the cone and the nonempty closed nowhere locally compact subsets of \(Y\). Applying \(h\) gives the corresponding subsets of \(\omega^\omega\).

For clarity, the latter poset really is ordinary Miller forcing. For a nonempty closed \(E\subseteq\omega^\omega\), let \(T_E\) be the tree of all finite initial segments of elements of \(E\); it is pruned and has body \(E\). If some node has no extension with infinitely many immediate successors, its cone is finitely branching, hence has a nonempty compact body (compactness of a product of finite discrete coordinate sets). That is a compact relatively clopen subset of \(E\). Conversely if every node extends to an infinitely splitting node, each nonempty relatively clopen basic set in \(E\) contains such a node's noncompact cone. In particular no point has a compact relative neighborhood: any such neighborhood would contain a nonempty basic relative clopen set, which would be compact as a closed subset of the compact neighborhood. Thus \(E\) is nowhere locally compact iff \(T_E\) is a Miller superperfect tree. These tree/body correspondences are inverse and order preserving. This proves the asserted isomorphism. \(\square\)

The properness of Miller forcing is classical (A. W. Miller, *Rational perfect set forcing*, Contemporary Mathematics **31** (1984), 143–159; [author's original paper](https://people.math.wisc.edu/~awmille1/res/rat.pdf)). It is also the properness of the superperfect-tree presentation used in the source: see its statement in §4.2 immediately before Lemma 4.4 and the Miller definition in §6. The preceding lemma supplies the concrete local identification with that presentation, so we do not merely infer preservation properties from similar names of forcings.

A forcing with a dense subclass of conditions whose cones are proper is proper. Explicitly, for a countable elementary submodel \(M\) of a sufficiently large \(H(\theta)\) containing \(\mathbb P\), choose any \(p\in\mathbb P\cap M\). By density and elementarity there is a \(K\in M\cap\mathbb P_0\) with \(K\le p\). Here the dense subclass is also definable from \(\mathbb P\), as its non-clopen conditions. The cone \(\mathbb P\upharpoonright K\) belongs to \(M\) and is proper by the lemma. Choose an \((M,\mathbb P\upharpoonright K)\)-generic condition below \(K\). Every dense subset of \(\mathbb P\) in \(M\), restricted to that cone, is dense there and belongs to \(M\), so this condition is also \((M,\mathbb P)\)-generic. This proves \(\mathbb P\) proper.

(Equivalently, take a maximal antichain of \(\mathbb P_0\) conditions; the disjoint sum of their proper Miller cones is forcing-equivalent to \(\mathbb P\).)

## 3. The strict inclusion

As in Definitions 4.2 and 4.9 of the source, let \(N_{\mathbb P}\) consist of those subsets \(A\) of \(X\) such that every condition has a refinement disjoint from \(A\). Let \(I_{\mathbb P}\) be the sigma-ideal generated by these sets, and put
\[
 I_{\mathbb P}^{*}
   =\{A\subseteq X:(\forall K\in\mathbb P)(\exists L\le K)\
                                 L\cap A\in I_{\mathbb P}\}.
\]
The family \(N_{\mathbb P}\) is a downward-closed ideal (finite unions are dealt with by successive refinements); membership in \(I_{\mathbb P}\) therefore means coverage by countably many \(N_{\mathbb P}\)-sets. Clearly \(I_{\mathbb P}\subseteq I_{\mathbb P}^{*}\).

**Theorem.** For the proper tree forcing constructed above, \(B\in I_{\mathbb P}^{*}\setminus I_{\mathbb P}\).

**Proof.** First, for any \(z\in X\), the singleton \(\{z\}\) is in \(N_{\mathbb P}\): given a condition, take a nonempty clopen node-restriction which avoids \(z\), possible since every condition is perfect. Thus every countable subset of \(X\) belongs to \(I_{\mathbb P}\).

For each \(K\in\mathbb P\) choose a stronger \(L\in\mathbb P_0\). By definition \(L\cap B\) is countable, hence lies in \(I_{\mathbb P}\). This proves \(B\in I_{\mathbb P}^{*}\).

Suppose toward contradiction that \(B\in I_{\mathbb P}\). Choose \(N_n\in N_{\mathbb P}\) with \(B\subseteq\bigcup_n N_n\). In the **finer** product-discrete topology on \(B\), it cannot be that every \(N_n\cap B\) is nowhere dense, since \(B\) is a nonempty Baire space. Thus some \(M=N_n\cap B\) is dense in a nonempty basic finer cylinder (choose a cylinder inside the interior of its finer closure). No Baire property of the arbitrary sets \(N_n\) is assumed or used.

Apply the graph lemma to this \(M\). It gives \(K\in\mathbb P_0\) with \(B\cap K\subseteq N_n\). Any refinement \(L\le K\) in \(\mathbb P\) also belongs to \(\mathbb P_0\), because no ordinary cylinder is contained in the nowhere dense \(K\). Consequently \(B\cap L\) is dense in the nonempty \(L\) and in particular is nonempty. Every point in this intersection belongs to \(B\cap K\subseteq N_n\). Hence no refinement of \(K\) can be disjoint from \(N_n\), contradicting \(N_n\in N_{\mathbb P}\).

This proves the strict inclusion \(I_{\mathbb P}\subsetneq I_{\mathbb P}^{*}\), witnessed by the Borel set \(B\). \(\square\)

The construction also shows that \(N_{\mathbb P}\ne I_{\mathbb P}\): for any \(K\in\mathbb P_0\) the countable set \(B\cap K\) is in \(I_{\mathbb P}\) but cannot be avoided by any refinement of \(K\). In particular our tree presentation cannot satisfy the strong **branch-space covering fusion** condition in footnote 19 of the source (which yields \(N_{\mathbb P}=I_{\mathbb P}\)). The cones nevertheless have ordinary Miller properness through the noncompact-space representation proved in §2. Thus there is no conflict with the established Miller fusion theorem, or with the source's equality for tree presentations which have the stronger branch-cover property.

Finally, this is **not** a counterexample to the measurability of all Borel sets for proper tree forcings. Indeed \(B\in I_{\mathbb P}^{*}\) means it is already locally null modulo \(I_{\mathbb P}\), hence is \(\mathbb P\)-measurable according to Definition 4.3. The source's Lemma 4.7 remains applicable to our proper forcing. The result resolves the different, explicit open question immediately after Definition 4.9, not Question 8.3 on arbitrary tree forcings without the covering hypothesis.

## Sources and priority

* [Original unnumbered open question, arXiv:1811.06489v5 p. 10 after Definition 4.9, including footnotes 17–19](https://arxiv.org/pdf/1811.06489v5#page=10). The [author publication page](https://dmg.tuwien.ac.at/sandramueller/publication/published/2022/05/02/PaperLebesgueDensity.html) identifies the published article and links the author version. The final publisher text was not independently accessible.
* Miller's properness theorem is classical and explicitly credited. The proof above gives the local order isomorphism directly, and does not rely on assuming that the branch ideals of two abstractly forcing-equivalent presentations coincide. In particular the standard rational-perfect-set presentation is conceptually related, but a single Miller cone by itself does not provide the global \(I_{\mathbb P}^{*}\setminus I_{\mathbb P}\) witness obtained here.
* Public searches for the exact open sentence, the source title and ID, proper-tree-forcing null and local-ideal equality, author updates, WRS, indexed Hexagon/aiXiv/Transoperability results and the current repository have not identified a matching answer; the distinct Q8.1 and Q8.2 papers in this folder do not address it. Priority remains provisional.
* This is a ZFC candidate paper proof in the exact §4.1 tree forcing framework, with the classical properness of Miller forcing as an established input. It makes no claim of Lean verification, human peer review, or a solution to Q8.3.
