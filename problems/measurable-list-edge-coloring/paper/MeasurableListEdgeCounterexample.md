# Even-regular counterexamples to the measurable list-edge-coloring conjecture

**Problem resolved negatively (both questions).** A. S. Kechris and A. S. Marks, [*Descriptive Graph Combinatorics*](https://math.berkeley.edu/~marks/papers/combinatorics20book.pdf), preliminary version dated October 9, 2020, Problem 8.6, p. 89, asks whether a bounded-degree Borel graph of maximum degree at least three must have equal Baire measurable edge and list-edge chromatic numbers, and whether the analogous equality holds for every Borel probability measure. (A copy of the same page is also hosted by [Caltech](https://www.pma.caltech.edu/documents/5616/combinatorics20book.pdf#page=89).)

We refute both assertions on the same simple $d$-regular Borel graph for every even $d\ge4$. Its connected components are bipartite, and it admits a Borel proper $d$-edge-coloring. A particular Borel assignment of lists of size $d$ has no proper list-edge-coloring on any invariant conull or comeager Borel set. The argument extends the two-regular obstruction in the source's Proposition 8.4, using a finite edge-colored block and an exact counting inequality.

## 1. The two-ended orientation obstruction

Let $\Gamma=\langle a,b\mid a^2=b^2=1\rangle$ be the infinite dihedral group, $\Omega=2^\Gamma$ the product of two-point discrete spaces, and let $\Gamma$ act by the left Bernoulli shift $(g\cdot x)(h)=x(g^{-1}h)$. Write $X\subseteq\Omega$ for the free part, and $\nu$ for the fair Bernoulli product probability restricted to $X$. The free part is an invariant, conull, comeager $G_\delta$ subspace, hence is Polish. Indeed, for each nonidentity $g$ the fixed-point set is closed and nowhere dense: every finite assignment can be extended with different bits at two fresh coordinates $h,g^{-1}h$. In addition, there are infinitely many pairwise disjoint such coordinate pairs (select them recursively avoiding finitely many previously used coordinates and their translates), so the probability of being fixed is at most $2^{-N}$ for every $N$. Now take the countable union over $g\ne1$.

Let $P$ have edges $\{x,ax\}$ and $\{x,bx\}$ for $x\in X$. Freeness implies that each orbit is a doubly infinite path, with its two edge types alternating. Write $r=ab$, which has infinite order. The action of $r$ on $(X,\nu)$ is mixing; it is also topologically mixing on $X$. In fact any two finite coordinate cylinders in $\Omega$ have disjoint coordinate constraints after translation of one by $r^n$, for all sufficiently large $|n|$, since $r$ has infinite order. Their measures then multiply, and their intersection is a nonempty open cylinder. Approximation by cylinders yields measure mixing for all measurable sets. For topological mixing, refine any two nonempty relatively open subsets of $X$ to such cylinders intersected with $X$, and use that $X$ is invariant and dense.

**Lemma.** On no invariant conull or invariant comeager Borel subset $A\subseteq X$ does $P|A$ admit a Borel orientation with indegree at most one everywhere. The same holds if the orientation is only measurable (respectively, has Baire measurable edge-direction indicators).

**Proof.** Supposing such an orientation exists, let $S\subseteq A$ consist of vertices with zero indegree. Each path component contains at most one vertex of $S$: if there were two distinct such vertices, the finite path between them would have its first edge directed away from the first, and its last edge directed away from the second. If the length is one this already contradicts orientation of the single edge. If the length is greater, somewhere the edge directions along that path switch from forward to backward, giving indegree two at the vertex of the switch. Thus $S$ contains at most one point of each $\Gamma$-orbit. Freeness implies that its distinct group translates are pairwise disjoint.

In the probability case invariance of $\nu$ and infinitely many disjoint translates imply $\nu(S)=0$. In the category case $S$ must be meager: otherwise it is comeager in some nonempty relatively open $U\subseteq X$ by its Baire property. Choose a nonzero power $r^n$ with $r^nU\cap U$ nonempty using topological mixing. Both $r^nS$ and $S$ are comeager in the nonempty open intersection, contradicting disjointness. These arguments also apply for relative measurability/Baire property on the invariant conull/comeager Borel domain $A$, since the corresponding sets have the needed property in $X$.

Remove the $\Gamma$-saturation of $S$ from $A$. This leaves an invariant conull (respectively comeager) set $A'$ where each vertex has indegree exactly one. It has the same respective regularity properties; in the Borel case it is Borel. Define a $\{0,1\}$-valued map $t$ on $A'$ by setting $t(x)=1$ exactly when the $a$-edge at $x$ is incoming. Reversing which endpoint is examined gives $t(ax)=1-t(x)$. The incoming indicator of the $b$-edge at $x$ is $1-t(x)$, so $t(bx)=1-t(x)$ as well. Consequently $t(rx)=t(x)$.

In the probability case ergodicity of $r$ implies that the invariant set $\{x\in A':t(x)=1\}$ is null or conull. But $a$ exchanges it with its complement in $A'$ and preserves the probability, so its measure must be $1/2$. In the category case the $r$-invariant set is either meager or comeager: if it and its complement in $A'$ were both nonmeager, they would be comeager in nonempty open sets $U,V\subseteq X$, and a translate $r^nU$ intersecting $V$ would contradict invariance. Yet $a$ exchanges the two sets and is a homeomorphism. One of two complementary sets in a comeager space cannot then be meager without the other being meager too. This is a contradiction. $\square$

## 2. Raising the degree without raising the ordinary edge-coloring obstruction

Fix an even integer $d\ge4$ and let $I=\{L_0,\ldots,L_{d-1},R_0,\ldots,R_{d-1}\}$, equipped with the discrete topology. On the Polish space $Y=X\times I$ define a graph $G_d$ as follows. For each $x\in X$, the block $B_x=\{x\}\times I$ induces a copy of $K_{d,d}$ with the single edge $L_0R_0$ deleted. The only edges between different blocks are

\[
(x,L_0)\sim(ax,L_0),\qquad (x,R_0)\sim(bx,R_0).
\]

These prescriptions give a symmetric irreflexive Borel relation (indeed a closed one in $Y^2$). Each block is connected; both ports have internal degree $d-1$ and one external edge, while the other vertices have internal degree $d$. Thus the graph is simple and $d$-regular. The connectedness relation is precisely membership in blocks whose first coordinates lie in the same $\Gamma$-orbit. Every inter-block edge is a bridge: deleting the corresponding edge of the path $P$ splits that orbit into two components, and there are no other inter-block edges across the split. Every cycle is therefore contained in a block and has even length; in particular $G_d$ is bipartite in the usual, not necessarily Borel, sense.

Give each internal edge $(x,L_i)(x,R_j)$ the color $j-i\pmod d$, and each external edge color $0$. The original complete bipartite block would see every color once at every vertex. The deleted edge has color $0$, and its endpoints each recover precisely this missing color through their respective external edge. Hence this is a Borel proper edge-coloring by $d$ colors. A proper edge-coloring must use at least $d$ colors at every vertex of degree $d$.

Take the Borel probability $\mu=\nu\times u_I$ on $Y$, where $u_I$ is the uniform probability on $I$. The graph is $\mu$-measure preserving: each of the finitely many color classes defines a Borel involution by swapping the endpoints of its matching, and each such involution is a finite combination on clopen coordinate slices of swaps of the finite labels and the measure-preserving maps $a,b$. In particular this example meets even the graphing convention.

Every $E_{G_d}$-invariant subset $C$ of $Y$ is exactly $A\times I$ for a $\Gamma$-invariant subset $A\subseteq X$, by block connectivity and the two types of external edges. If $C$ is invariant Borel and conull for $\mu$ or comeager, then $A$ is likewise Borel and conull for $\nu$ or comeager in $X$. In particular the restricted graph is still $d$-regular on a nonempty space. Thus, also with the source's invariant conull/comeager convention from p. 18, we have

\[
\chi'_B(G_d)=\chi'_{BM}(G_d)=\chi'_\mu(G_d)=d.
\]

## 3. A specific impossible list assignment

Choose a countable Borel proper vertex-coloring $c:Y\to\mathbb N$ of $G_d$. For completeness one can construct this without invoking a coloring theorem. Fix an enumeration of $\Gamma$ and let $n(x)$ be the least positive integer for which the prefix of $x$ on the first $n(x)$ coordinates differs from both prefixes of $ax,bx$ there; it exists by freeness. The finite word together with its length is a countable Borel proper coloring of $P$, since equal words of equal length at neighboring vertices contradict the condition on that length. Pair this word (and length) with the block label in $I$ to obtain $c$. Internal adjacent vertices have different block labels and external adjacent vertices have different words or lengths.

Set $k=d/2$ and assign to each vertex $v$ its set of $k$ colors

\[
C(v)=\{(c(v),j):0\le j<k\}.
\]

All colors lie in the countable discrete space $\mathbb N\times\{0,\ldots,k-1\}$. For an edge $e=\{u,v\}$ set $L(e)=C(u)\cup C(v)$. This is a Borel list assignment, with **exactly $d$ elements in every list**, since $c(u)\ne c(v)$ for adjacent vertices.

Suppose a Borel proper list-edge-coloring exists on $G_d|Z$ for some invariant conull or invariant comeager Borel set $Z=A\times I$. For every edge orient it toward the unique endpoint whose set $C(v)$ contains its chosen color. Since distinct incident edges have distinct chosen colors and $|C(v)|=k$, the indegree at every vertex is at most $k$.

For each $x\in A$ sum indegrees over the $2d$ vertices of the block $B_x$. Every internal edge contributes exactly one; the external incoming edges at its two ports each contribute one and other external edges do not contribute. There are $d^2-1$ internal edges. Writing $q(x)$ for the number of external incoming edges at the block gives

\[
 d^2-1+q(x)
 =\sum_{v\in B_x}\operatorname{indeg}(v)
 \ \le\ 2d\frac d2=d^2.
\]

In particular $q(x)\le1$. Orient the $a$-edge or $b$-edge of $P|A$ in the direction of its corresponding external edge of $G_d|C$. This is a Borel orientation, and its indegree at $x$ is precisely $q(x)\le1$, contrary to the lemma. Therefore the displayed list assignment has no such coloring.

This also excludes a color map defined everywhere with measurable (respectively Baire measurable) edge color classes in the usual line-graph conventions, even without assuming a Borel map. Indeed in this graph the finitely many internal edge types are parameterized by copies of $X$; the two external types use the quotients of $X$ by the free involutions $a$ and $b$. The latter quotient maps are continuous open finite-to-one maps (locally on disjoint neighborhoods of the two points they are homeomorphisms). Hence Baire property pulls back to $X$. For the measure convention use the edge measure induced by choosing a vertex by $\mu$ and then one of its $d$ neighbors uniformly; each of the finitely many edge parameterizations sends $\nu$ to a measure absolutely continuous with respect to that edge measure. Thus the induced direction indicators are measurable or Baire measurable, respectively, and the same lemma applies. Equivalently, for a coloring legal outside a null (respectively meager) set in this line-graph formulation, remove the endpoints of illegal edges and their saturation; the finitely many parametrizations followed by the countable group shifts preserve null/meager sets, so there is again an invariant conull/comeager domain of whole blocks where the argument applies.

Combining this with the explicit $d$-coloring yields

\[
\boxed{\quad
\chi'_{BM}(G_d)=\chi'_\mu(G_d)=d
<\min\{\operatorname{ch}'_{BM}(G_d),\operatorname{ch}'_\mu(G_d)\}.
\quad}
\]

The list assignment is also a witness to $\operatorname{ch}'_B(G_d)>d$. This answers both questions in Problem 8.6 in the negative; it does not attempt to calculate the precise list-edge chromatic number of $G_d$, nor the list-edge chromatic numbers of the regular free-product Bernoulli Schreier graphs discussed separately in the source.

## Source and priority check

The 2020 survey's Proposition 8.4 already gives the basic two-regular orientation obstruction and uses lists of two endpoint colors. The extension here consists of an explicit even-regular connected block (a complete bipartite graph with one edge removed), its unchanged proper edge-coloring, and a list-capacity bound forcing the orientation of the contracted original path. The proof above uses no unproved statement about high-degree measurable list-edge-coloring.

Public literature searches through 27 December 2026 using the precise problem number, source authors, both list-edge-coloring spellings, and the keywords measurable/Baire/regular/balanced orientation, as well as the WRS paper and question-answer index, aiXiv and publicly indexed Hexagon pages and the current project repository, did not find an earlier resolution of Problem 8.6 by this or another construction. This report gives the complete mathematical argument, not a claim of exhaustive priority or peer review.

Direct Hexagon catalog checks on 2026-12-27 (`measurable list edge coloring`, `Kechris Marks`, `Descriptive Graph Combinatorics`) returned zero works; `list-edge-coloring` found one unrelated finite Young-tableau paper. This is an AI-assisted candidate proof pending independent human review.
