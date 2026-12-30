# A square can map onto all partitions in ZF

**Source question:** Guozhen Shen, *Cantor's theorem may fail for finitary partitions*, [arXiv:2309.00235v1, Question 5.1(5), p. 18](https://arxiv.org/pdf/2309.00235#page=18), *Journal of Symbolic Logic* 91(2) (2026), 599–616, [doi:10.1017/jsl.2024.24](https://doi.org/10.1017/jsl.2024.24). The question concerns the relative consistency of an infinite set \(A\) admitting a surjection from its square onto \(\operatorname{Part}(A)\), the collection of **all** its partitions, with no restrictions on block sizes or the number of blocks.

**Answer:** Yes, relative to ZF. In fact a two-element-subset domain suffices.

**Method and attribution:** We modify the colored-graph permutation model of Yinhe Peng, Guozhen Shen and Liuzhen Wu, [*A surjection from square onto power*, arXiv:2207.13300, §3, Lemmas 3.1–3.5](https://arxiv.org/pdf/2207.13300). Their construction yields a surjection onto the power set. The change is to use labeled partition codes rather than subset codes, and to prove a new classification of supported equivalence relations. Their extension-property and back-and-forth arguments are recalled below for the changed palette; the power-set conclusion alone does not imply the partition conclusion.

## 1. A modified layered model

Work first in an ambient model of ZFA with choice and GCH, with countably many disjoint layers of atoms. Choose nested initial segments \(A_n\), \(n<\omega\), with \(|A_n|=\aleph_n\), \(A=\bigcup_n A_n\), and let \(L_n=A_{n+1}\setminus A_n\), so that \(|L_n|=\aleph_{n+1}\). These are arrangements of the atoms, not claimed ordinal identifications inside the eventual permutation model.

Let \(X_n=A_n\sqcup\omega\), with the natural disjoint-union tags, the natural numbers being pure sets. Write \(\operatorname{Eq}(X_n)\) for all equivalence relations on \(X_n\) in the ambient universe. The color palette for \(L_n\) is
\[
K_n=\operatorname{Eq}(X_n)\times\mathcal P(\omega).
\]
Its cardinality is at most \(2^{\aleph_n}=\aleph_{n+1}\): an equivalence relation is a subset of \(X_n^2\). A permutation \(\sigma\) of \(A_n\) acts on \(K_n\) by transporting the relation via the induced permutation of \(X_n\), which acts as the identity on its natural-number summand, and leaving the second component fixed. Denote this action by \(\sigma\cdot c\).

For each \(n\), choose a surjection
\[
h_n:[L_n]^2\longrightarrow K_n
\]
with the following extension property: for every \(Y\subseteq L_n\) of cardinality less than \(\aleph_{n+1}\) and every \(g:Y\to K_n\), there is \(v\in L_n\setminus Y\) with \(h_n(\{v,y\})=g(y)\) for all \(y\in Y\).

Here is the usual construction (the same as Peng–Shen–Wu Lemma 3.1). Put \(\kappa=\aleph_{n+1}\); in the ambient universe \(\kappa\) is regular and \(\kappa^{<\kappa}=\kappa\) by GCH. Build a colored graph in \(\kappa\) stages, starting with the empty graph. At stage \(\alpha+1\), for each pair consisting of a subset of the current vertices of size less than \(\kappa\) and a prescribed color function on it, add a distinct new vertex, prescribing those edges. There are at most \(\kappa\) such requests; no two prescribed edges conflict. Assign any fixed color to the remaining new edges. Take unions at limits. The resulting graph has exactly \(\kappa\) vertices (there is a new vertex for the empty request at every successor stage), and any set of fewer than \(\kappa\) vertices occurs in one stage by regularity. This gives the extension property. It also entails surjectivity by using a one-vertex request of any color. Identify its vertex set with \(L_n\).

Let \(G\) be the group of all permutations \(\pi\) of \(A\) preserving every \(A_n\) setwise and satisfying
\[
h_n(\{\pi(v),\pi(w)\})
=(\pi\upharpoonright A_n)\cdot h_n(\{v,w\})
\quad(n<\omega,\ v,w\in L_n,\ v\ne w).
\]
For \(m<\omega\), let \(G_m\) be the pointwise stabilizer of \(A_m\) in \(G\). These form a decreasing family of normal subgroups, since all \(A_m\) are \(G\)-invariant. Their generated normal filter contains the stabilizer of each atom. Let \(M\) be its hereditarily symmetric permutation model. The entire sequence of layers and the sequence of functions \(h_n\) are in \(M\): their definitions are covariant under \(G\), and an individual color's components involving elements of \(A_n\) are hereditarily symmetric with support \(A_n\). The natural-number summands and their subsets are pure. Also \(A\in M\) and \(A\) is infinite in \(M\), since even an ambient enumeration of the countably infinite \(A_0\) is supported by \(A_0\).

### Homogeneity

Fix \(n\). Suppose a permutation \(\sigma\) of \(A_n\) preserves all earlier layers and their color functions in the required covariant sense. Suppose also that \(q\) is a partial bijection on \(L_n\) of domain size less than \(\kappa=\aleph_{n+1}\) and respects colors twisted by \(\sigma\):
\[
h_n(\{q(v),q(w)\})=\sigma\cdot h_n(\{v,w\})
\]
for all distinct domain vertices. The extension property allows adding any vertex to the domain: prescribe the colors from a new image vertex to each previously used image vertex by applying \(\sigma\) to the corresponding original color. The extension property also allows adding any vertex to the range, using \(\sigma^{-1}\) for the analogous prescription. In each case the new vertex is outside the already used vertices. Alternating these two operations along enumerations of \(L_n\) in a back-and-forth recursion of length \(\kappa\), with unions at limits, extends \(q\) to a permutation of \(L_n\). At each intermediate stage its domain has cardinality less than \(\kappa\), so the property continues to apply. Thus \(\sigma\cup q\) extends to a compatible permutation of \(A_{n+1}\).

Starting with the identity on \(A_n\), and repeating this extension at all later layers, gives two consequences in \(G_n\).

1. **Vertex transitivity:** any vertex of \(L_n\) can be sent to any other.
2. **Same-color edge transitivity:** any unordered pair in \([L_n]^2\) can be sent to any other unordered pair of the same color. Indeed either bijection of the two-element sets respects the sole unordered edge color; begin the back-and-forth with that bijection.

These are actual automorphisms of the whole atom structure, not merely maps of one layer.

## 2. Classification of supported equivalence relations

Let \(P\in\operatorname{Part}(A)^M\) and let \(E\) be its associated equivalence relation on \(A\). Choose \(m\) with \(G_m\) fixing \(P\), hence fixing \(E\) as a relation. In the ambient universe examine the tail layers \(L_n\) for \(n\ge m\). They are exactly the layers outside \(A_m\).

**Claim 1.** The restriction of \(E\) to each tail layer is either equality or the universal relation.

If no two distinct elements of \(L_n\) are \(E\)-equivalent, it is equality. Otherwise choose distinct \(x,y\in L_n\) with \(xEy\), and put \(c=h_n(\{x,y\})\). As \(G_n\subseteq G_m\), same-color edge transitivity implies that every edge in \(L_n\) of color \(c\) has \(E\)-equivalent endpoints. Given any \(z\ne x\) in \(L_n\), apply the extension property to \(\{x,z\}\), prescribing color \(c\) for both edges. The resulting vertex \(w\notin\{x,z\}\) satisfies \(xEwEz\), so \(xEz\). Transitivity of \(E\) shows that the layer is one \(E\)-class when restricted to itself. This proves the claim.

**Claim 2.** If \(E\) relates an atom of \(L_n\), \(n\ge m\), to an atom outside that layer, and \(L_n\) is a tail layer, then necessarily \(E\) is universal on \(L_n\). Any relation between two distinct tail layers joins them in their entirety.

First consider \(x\in A_n\) and \(y\in L_n\) with \(xEy\). Every member of \(L_n\) is a \(G_n\)-translate of \(y\), while \(x\) is fixed pointwise by \(G_n\). Thus \(x\) is equivalent to every member of \(L_n\), proving universality on \(L_n\).

Now let \(m\le i<n\), \(x\in L_i\), \(y\in L_n\), and \(xEy\). By the preceding argument all of \(L_n\) lies in the class of \(x\). For any \(x'\in L_i\), a permutation in \(G_i\subseteq G_m\) sends \(x\) to \(x'\). It preserves the set \(L_n\), so there is some member of \(L_n\) equivalent to \(x'\). Since that entire layer is one equivalence class, \(x'\) lies in the original class of \(x\). This proves that the lower layer too lies entirely in this class. It was not necessary to fix the original higher vertex during the lower-layer motion.

Finally any atom outside \(L_n\) either precedes it (the first argument) or belongs to a higher tail layer (the second argument). This establishes Claim 2.

By these two claims every tail layer is either completely discrete, with all its atoms singleton classes even in the full partition of \(A\), or completely collapsed to one equivalence class (which can contain other entire collapsed layers and atoms of \(A_m\)). The behavior on \(A_m\) itself is arbitrary. This is the new part of the argument: a color-invariant equivalence relation cannot use an intermediate nontrivial equivalence structure within a tail layer.

## 3. Decode all partitions using one pair of atoms

We now define an explicit decoding function, in the ambient universe. For \(c=(R,D)\in K_n\), call \(D\subseteq\omega\) the indices of discrete tail layers. Here an index \(k<\omega\) denotes \(L_{n+k}\). Restrict \(R\) to
\[
A_n\sqcup(\omega\setminus D).
\]
Define a partition \(\operatorname{Dec}_n(c)\) of \(A\) as follows:

* each atom of \(L_{n+k}\) with \(k\in D\) is a singleton block;
* the rest of \(A\) is partitioned by pulling back the restricted equivalence relation along the map taking \(a\in A_n\) to its tagged atom, and all atoms of \(L_{n+k}\), \(k\notin D\), to the tagged index \(k\).

The disjoint tags in \(X_n\) distinguish atoms from natural-number indices. Any connections in the original relation \(R\) involving unused indices in \(D\) are ignored. The restricted \(R\) is an equivalence relation on its domain. Thus this description gives a genuine partition for every color, with no consistency conditions on the palette. Its stabilizer contains \(G_n\); each individual block is also symmetric (a singleton is supported by an initial segment containing its atom, and every other block is a union of atoms of \(A_n\) and a specified collection of entire layers, supported by \(A_n\)). Hence \(\operatorname{Dec}_n(c)\in M\).

The two claims show that every \(P\in\operatorname{Part}(A)^M\) equals \(\operatorname{Dec}_m(c)\) for some \(c\in K_m\). Indeed take \(D\) to consist of the completely discrete layers. Each nondiscrete layer can be represented by a single tagged index; the original \(E\) induces an equivalence on the tagged atoms and these nondiscrete indices, since each corresponding layer is wholly in one class. Extend this equivalence to \(X_m\) by adding each unused index as a new singleton. This defines \(R\), and the decoding reproduces \(P\).

For an unordered pair \(u\in[A]^2\) set
\[
F(u)=
\begin{cases}
\operatorname{Dec}_n(h_n(u)),&u\in[L_n]^2\text{ for some }n<\omega,\\
\{\{a\}:a\in A\},&\text{otherwise}.
\end{cases}
\]
It is equivariant under \(G\), since the layer sequence is invariant, the color maps are covariant, and decoding commutes with the action on atoms in the lower segment and with fixing the tail indices. Every element of its graph is hereditarily symmetric: its domain pairs are finite sets of atoms, and its values were verified to be in \(M\). Thus its graph is hereditarily symmetric with full \(G\) as stabilizer, so \(F\in M\).

For any \(P\) in the internal partition set, take \(m,c\) as above. Surjectivity of \(h_m\) gives an edge \(u\in[L_m]^2\) of color \(c\); every finite pair of atoms belongs to \(M\). Then \(F(u)=P\). Consequently \(M\models F:[A]^2\twoheadrightarrow\operatorname{Part}(A)\). Composing with the map from \(A^2\) to \([A]^2\) that takes distinct entries to their unordered pair and sends diagonal entries to one fixed dummy pair, gives a surjection from \(A^2\) as well. Only a single pair is chosen; it belongs to \(M\).

## 4. Transfer to ZF

Apply the Jech–Sochor embedding theorem, as in Peng–Shen–Wu Theorem 3.6. The existence of this map is a bounded finite-rank assertion over \(A\): partitions are subsets of \(\mathcal P(A)\), ordered pairs use the usual finite-rank coding, and the graph of a map with domain \(A^2\) and range \(\operatorname{Part}(A)\) lies within a fixed finite iterated power-set rank over the atoms. Infinitude of \(A\) can likewise be expressed at bounded rank by asserting that no fixed finite cardinal exhausts it (or using Dedekind infinitude, witnessed already by the countable initial segment). Thus the permutation-model example transfers to a model of ZF with an infinite set satisfying the same assertion.

This gives the following relative consistency result.

**Theorem.** If ZF is consistent, so is ZF together with the existence of an infinite \(A\) and a surjection \([A]^2\to\operatorname{Part}(A)\). In particular \(A^2\) can surject onto \(\operatorname{Part}(A)\).

This answers Question 5.1(5) of Shen. It strengthens the analogous power-set consistency theorem in precisely the direction asked. The broad model method and graph extension lemma are credited to Peng–Shen–Wu; the supported-equivalence classification and partition-code palette are the additional argument. Searches by the source title, question number, the predecessor paper and solution keywords, including the author's publication list as updated 24 December 2026, did not locate an already published answer to this partition question. No completeness claim is made for the literature search.
