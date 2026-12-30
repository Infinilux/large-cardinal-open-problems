# Classification of the compatible bases of a bilinear algebra of the Rado graph

**Source.** ItsTomAgain, [*Rado graph and linear algebra*](https://mathoverflow.net/questions/433976/rado-graph-and-linear-algebra), MathOverflow 433976, November 2022.

**Result.** The answer to the posted question is **no**. More precisely, up to enumerating their elements in a different order, the bases in the question are exactly the ordinary basis and one star basis for each choice of a vertex as its centre. This gives a complete classification of the counterexamples. As an additional consequence, the automorphism group of the original bilinear algebra does coincide with the automorphism group of the Rado graph.

## 1. Setting and the classification theorem

Let $G=(V,E)$ be the countable Rado graph, $V=\omega$, with its usual adjacency indicator $e(a,b)\in\mathbb F_2$. Let

$$W=\bigoplus_{v\in V}\mathbb F_2 x_v,$$

and define the bilinear map $b:W\times W\to W$ by

$$b(x_a,x_b)=e(a,b)(x_a+x_b).$$

Every vector has finite support. A basis $\mathcal Y$ of $W$ is called compatible if

$$ b(y,z)\in\operatorname{span}_{\mathbb F_2}\{y,z\}\qquad(y,z\in\mathcal Y).\tag{1}$$

The source asks whether every compatible basis must equal the standard basis (up to permutation). We use the characteristic Rado extension property: for any finite disjoint sets $A,B\subseteq V$, there exists a vertex outside $A\cup B$ adjacent to every element of $A$ and to no element of $B$. In particular every prescribed adjacency pattern on a finite set can be realized by a vertex outside it.

**Theorem.** The compatible bases, as unordered subsets of $W$, are precisely

$$\mathcal Y_{\mathrm{std}}=\{x_v:v\in V\}$$

and, for each $c\in V$,

$$\mathcal Y_c=\{x_c\}\cup\{x_c+x_v:v\in V\setminus\{c\}\}.\tag{2}$$

We give a proof of necessity followed by sufficiency.

## 2. Every compatible basis vector has support of size at most two

The map $b$ is symmetric and alternating ($b(w,w)=0$ for every $w\in W$), since the displayed formula is symmetric and has zero diagonal in characteristic two. Fix any $u\in\mathcal Y$ and consider the linear map $T_u(w)=b(u,w)$. Because $T_u(u)=0$, it induces a linear map $\overline T_u$ on $W/\langle u\rangle$. By (1), modulo $u$ each of the other basis vectors is an eigenvector of $\overline T_u$ with eigenvalue in $\mathbb F_2=\{0,1\}$. Their residue classes form a basis of the quotient. Consequently $\overline T_u^2=\overline T_u$, which is equivalent to

$$ b(u,b(u,w))+b(u,w)\in\langle u\rangle\qquad(w\in W).\tag{3}$$

Write $U=\operatorname{supp}(u)$, so $u=\sum_{v\in U}x_v$. For each $S\subseteq U$ put $s=\sum_{v\in S}x_v$ and $p=|S|\bmod 2\in\mathbb F_2$. By the Rado extension property, choose $j\notin U$ whose neighbors in $U$ are exactly $S$. Directly from bilinearity and the defining formula,

$$b(u,x_j)=s+p x_j.$$

Taking $w=x_j$ in (3), and using $(p+1)p=0$ in $\mathbb F_2$, gives

$$\begin{aligned}
b(u,b(u,x_j))+b(u,x_j)
   &=b(u,s)+(p+1)b(u,x_j)\\
   &=b(u,s)+(p+1)s\in\langle u\rangle.
\end{aligned}\tag{4}$$

This holds for **every** subset $S\subseteq U$.

In particular, for each $i\in U$ use $S=\{i\}$, so $p=1$. Then $b(u,x_i)\in\langle u\rangle=\{0,u\}$. The coefficient of $x_k$ for $k\in U\setminus\{i\}$ in this vector is exactly $e(k,i)$. Thus if $b(u,x_i)=0$, the vertex $i$ is isolated in $G[U]$; if $b(u,x_i)=u$, it is adjacent to every other vertex of $U$. It follows that $G[U]$ is either edgeless or complete: if there is any edge, each endpoint is universal in $U$, so every other vertex also has a neighbor and is therefore universal. In the edgeless case all $b(u,x_i)=0$; in the complete case with $|U|\ge2$ all $b(u,x_i)=u$.

Suppose $|U|\ge3$, and choose $S$ of cardinality 2. Its characteristic $p$ is 0, and in either of the two cases above $b(u,s)=0$ (in the complete case it is $u+u$). Equation (4) would yield $s\in\{0,u\}$. But $s$ is a nonzero vector whose support is a proper two-element subset of $U$. This is impossible. Hence $|U|\le2$, as claimed. In particular every element of $\mathcal Y$ is either $x_v$ or $x_a+x_b$ with $a\ne b$.

## 3. The support forest and its distinguished roots

Introduce an auxiliary graph $F$ on $V$ (different from the Rado graph): it has the edge $\{a,b\}$ if and only if $x_a+x_b\in\mathcal Y$. Mark the vertices $v$ for which $x_v\in\mathcal Y$; call these marked vertices roots.

This auxiliary graph is a forest, and each of its connected components has exactly one root. Indeed, a finite cycle would give a zero sum of its distinct corresponding two-support basis vectors, contradicting independence. If two different roots belonged to the same component, the sum of the vectors on a finite path between them, together with the two singleton root vectors, would also be a nontrivial zero sum. Finally, a component with no root would have no way to express any $x_v$ belonging to it: the linear functional summing coordinates on that component would take value zero on every basis vector (each pair has either both endpoints in the component or neither), but value one on $x_v$. This is a contradiction to spanning. Thus there is exactly one root in each tree component, even if the component is an isolated vertex.

For any edge $e=\{a,b\}$ of $F$, define a function on vertices outside the endpoints by

$$\chi_e(v)=e_G(a,v)+e_G(b,v)\in\mathbb F_2,$$

where $e_G$ denotes adjacency in the original graph $G$. (The notation $e$ for the auxiliary edge is distinguished here from $e_G$.) Compatibility gives two useful constraints.

* If $r$ is a root outside $\{a,b\}$, then $\chi_e(r)=0$. In fact $b(x_a+x_b,x_r)$ has coefficients $e_G(a,r)$ and $e_G(b,r)$ at $x_a,x_b$, respectively. Equation (1), with the two-support vector and the singleton vector, requires these coefficients to agree.
* If $f=\{v,w\}$ is another edge of $F$ disjoint from $e$, then $\chi_e(v)=\chi_e(w)$. In fact the coefficients at $x_v,x_w$ of $b(x_a+x_b,x_v+x_w)$ are $\chi_e(v),\chi_e(w)$, respectively. Equation (1) with the two disjoint support pairs requires those coefficients to agree.

In particular, $\chi_e$ is identically zero on **any component of $F$ not containing $e$**: its value at the component's root is zero by the first constraint and stays constant along every finite path from that root by the second.

## 4. If an edge exists, the support forest is connected

Suppose $F$ has at least one edge. If two different components had edges $e=\{a,b\}$ and $f=\{c,d\}$, the four endpoints would all be distinct. The Rado extension property would give a vertex $v$ outside those endpoints with $\chi_e(v)=\chi_f(v)=1$ (for instance, prescribe adjacency to $a,c$ and nonadjacency to $b,d$). By the conclusion of §3 it would have to belong to the components of both $e$ and $f$. This is impossible.

Thus there is only one component $C$ having edges, and any other component would be an isolated root $r$. For each edge $f$ of $C$ we would have $\chi_f(r)=0$, so in the original graph $G$ all vertices of $C$ have the same adjacency to $r$: equality propagates along each finite path through edges of $C$. Write that common adjacency value as $\epsilon\in\mathbb F_2$.

Fix an edge $e=\{a,b\}$ of $C$. By the Rado extension property there is a vertex $v$ outside $\{a,b,r\}$ such that $\chi_e(v)=1$ and $e_G(v,r)=1-\epsilon$. These requirements can be prescribed together, for example by making $v$ adjacent to $a$ but not to $b$, and choosing its adjacency to $r$ as specified. The first requirement forces $v$ to belong to $C$ by §3, while the second contradicts the constant adjacency to $r$ on $C$. Thus there can be no isolated roots outside $C$. The graph $F$ is connected.

If, on the other hand, there are no edges at all in $F$, each isolated vertex is its own component and hence its own root, giving the standard basis immediately. It remains only to classify the connected case with edges.

## 5. The connected support tree is a star

We show that the connected tree $F$ cannot contain a path of length three. Suppose it contains a path $v_0-v_1-v_2-v_3$. Let $e=\{v_0,v_1\}$ and $f=\{v_2,v_3\}$ be its two disjoint end edges. The second constraint in §3 yields

$$\chi_e(v_2)=\chi_e(v_3)=\eta,\qquad\chi_f(v_0)=\chi_f(v_1)=\theta$$

for some $\eta,\theta\in\mathbb F_2$.

Consider any vertex $v$ outside the four path vertices. There is exactly one first vertex of this path encountered on the path in $F$ from $v$ to the four-vertex subtree. More formally, any component of the complement of a connected subtree of a tree attaches to at most one vertex of the subtree (two attachments would create a cycle); connectedness ensures there is an attachment. Call that attachment $u$. The finite path from $v$ to $u$ avoids the other three vertices of the subtree.

If $u\in\{v_0,v_1\}$, every edge along that path is disjoint from $f$, so repeated use of §3 gives $\chi_f(v)=\chi_f(u)=\theta$. If $u\in\{v_2,v_3\}$, the analogous argument with $e$ gives $\chi_e(v)=\chi_e(u)=\eta$. Therefore every vertex outside these four must satisfy

$$\chi_f(v)=\theta\quad\text{or}\quad\chi_e(v)=\eta.\tag{5}$$

But $e,f$ have disjoint endpoints, so we may prescribe their adjacency parities independently via the Rado extension property. In particular, a vertex outside the four exists with $\chi_e(v)=1-\eta$ and $\chi_f(v)=1-\theta$. This contradicts (5).

The connected tree has all distances at most two, since a longer simple path would contain a path of length three. An infinite connected tree of diameter at most two is a star: take any path $a-c-b$ of length two, which exists in a connected acyclic graph with at least three vertices. Any other vertex not adjacent to $c$ has a path to the subtree $a-c-b$ that either meets it at an endpoint (giving a length-three path through the other endpoint) or meets it at $c$ from distance at least two (giving a length-three path through either endpoint). Both are impossible. Thus every other vertex is adjacent to $c$, and acyclicity excludes all edges between distinct leaves. The centre $c$ is unique for the infinite star.

The unique root of this star must be its centre. If instead the root were a leaf $r\ne c$, then for every $v\notin\{c,r\}$ the edge $\{c,v\}$ is disjoint from the singleton root $r$. By the first constraint in §3, $e_G(c,r)=e_G(v,r)$. Hence adjacency to $r$ would be constant on all vertices other than $r$, making $r$ isolated or universal in $G$. The Rado extension property gives both a neighbor and a nonneighbor of each vertex, so this is impossible.

We have proved that in the connected case the edges of $F$ are precisely $\{c,v\}$ for $v\ne c$ and the only root is $c$. The basis is therefore exactly the set in (2), finishing necessity.

## 6. Sufficiency and the immediate counterexample

The standard basis is compatible by the definition of $b$. For any vertex $c$, the set in (2) is a basis: $x_c$ is present and $x_v=(x_c+x_v)+x_c$ for each $v\ne c$, giving spanning; in a finite linear combination, the coefficient at $x_v$ for $v\ne c$ is the coefficient of the single star vector $x_c+x_v$, so a zero sum forces all these coefficients and then the singleton coefficient to vanish, giving independence.

The defining map $b$ always has even total coordinate parity, since each summand of a defining value is either zero or $x_a+x_b$. For distinct $u,v\ne c$, the value $b(x_c+x_u,x_c+x_v)$ is also supported within $\{c,u,v\}$. The even-parity subspace supported on these three vertices equals the two-dimensional space spanned by $x_c+x_u$ and $x_c+x_v$. Thus the required condition (1) holds for distinct star vectors. For the pair consisting of the centre singleton and one star vector, bilinearity gives

$$b(x_c,x_c+x_v)=e_G(c,v)(x_c+x_v),$$

which again lies in the required span. Identical input vectors have zero output by alternation. Hence every star basis is compatible. This argument for sufficiency works for an arbitrary simple graph, not just the Rado graph. Since each star basis differs from the standard basis, it directly answers the original question negatively. The theorem is proved. $\square$

## 7. Corollary: automorphisms of the original bilinear map

**Corollary.** If $T:W\to W$ is a linear automorphism satisfying $T(b(x,y))=b(Tx,Ty)$ for every $x,y\in W$, then it comes from a graph automorphism of the Rado graph. Conversely each graph automorphism gives such a linear automorphism.

Indeed the image of the standard basis under $T$ is compatible and so must be one of the bases in the theorem. Preservation of the defining map requires that on every pair of distinct vectors of the image basis the value of $b$ be either zero or the sum of those two vectors. However, in a star basis centred at $c$, choose a neighbor $v$ of $c$ in $G$, which exists by the Rado property. The value $b(x_c,x_c+x_v)=x_c+x_v$ is neither zero nor the sum $x_v$ of those two basis vectors. Thus no star basis can be the image of a $b$-preserving automorphism. The remaining possibility is that $T$ permutes the standard basis. The defining formula then says exactly that its permutation preserves adjacency and nonadjacency. Conversely this condition plainly suffices by bilinearity. $\square$

## 8. Source and priority notes

The MathOverflow post defines the bilinear map over $\mathbb F_2$ with the direct-sum (finite support) vector space. The author clarifies in the comments that the required two-vector span is the ordinary linear span $\{0,y_i,y_j,y_i+y_j\}$, not the stronger requirement used in the corollary. The actual MathOverflow question had zero answers on checking the Stack Exchange API on 2026-12-27. The simple star counterexample answers that exact weak condition; the support-forest argument gives the substantially stronger classification and separates compatibility from genuine algebra automorphisms. The WRS problem/answer catalogues, the project's existing papers, public searches by question title/number and the relevant Rado-bilinear-algebra terminology, including Hexagon, Aixiv, ProbXiv and Left to Solve, yielded no earlier solution to this problem. This is a paper proof, not a Lean formalization; no exhaustive mathematical-priority claim is made.

## Independent AI audit (2026-12-27)

Candidate paper proof, not Lean-verified or peer-reviewed. The original F2 bilinear-map definition and the author's clarification of the span condition were checked. The quotient idempotence identity (4) follows directly from the compatibility eigenbasis and characteristic two. Applying it to all singleton and two-element subsets gives the support bound. The forest root argument uses finite sums and parity functionals; the extension property excludes distinct edge components, isolated external roots, and a three-edge path via two independent adjacency parities. The star sufficiency follows from even output parity, whereas genuine algebra automorphisms exclude a star by a center-neighbor value. Direct Hexagon searches for `Rado graph`, `433976`, `Rado bilinear`, `compatible bases`, and `ItsTomAgain` found no works. No matching answer was located, but priority is not guaranteed.
