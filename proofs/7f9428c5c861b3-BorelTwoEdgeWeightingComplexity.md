# Borel vertex-coloring two-edge weightings are Σ¹₂-complete

**Question answered affirmatively.** Junhao Chen and Wei Dai, [*The 1–2–3 Conjecture for Borel Combinatorics*](https://arxiv.org/abs/2611.03320), arXiv:2611.03320v1 (2 November 2026), Question 5.4, p. 20, asks whether the class of codes for locally finite Borel graphs without isolated edges that have a Borel vertex-coloring 2-edge weighting is boldface Σ¹₂-complete. In fact this holds already for graphs of maximum degree 11 having no isolated vertices. The proof uses the existing finite gadgets of Dudek–Wajc and the existing Σ¹₂-hardness theorem for Borel 3-colorability of 3-regular acyclic Borel graphs. Its point is that the finite gadgets can be made of **fixed size**, attached independently to each vertex, and realized Borel-uniformly, so that these two known theorems combine to answer the Borel question.

## 1. Definitions and a fixed finite gadget

A Borel graph is a symmetric, irreflexive Borel edge relation on a standard Borel vertex space. Write

\[
\sigma_w(v)=\sum_{u\sim v} w(vu)
\]

for the vertex sum of a symmetric edge weighting $w:E\to\{1,2\}$. We call $w$ proper if $\sigma_w(u)\ne\sigma_w(v)$ on every edge, which is exactly the source paper's vertex-coloring condition. We will work with locally finite graphs, so all sums are finite.

The following gadgets are from §3 of A. Dudek and D. Wajc, [*On the complexity of vertex-coloring edge-weightings*](https://www.cs.cmu.edu/~dwajc/pdfs/dudek11.pdf), DMTCS 13(3), 2011, pp. 45–50 (especially pp. 47–49). All private vertices of any copy have no neighbors outside that copy except through its indicated attachment vertex. Different copies have disjoint private vertices. For self-containment, we spell out every local constraint and an explicit assignment satisfying it.

**Triangle gadget.** Attach a triangle $xab$ to its top $x$. In a proper weighting, the two weights on $xa,xb$ are different: the sums at $a,b$ are $w(xa)+w(ab)$ and $w(xb)+w(ab)$. Thus the gadget contributes exactly 3 to the sum at $x$. The choice $w(xa)=2$, $w(xb)=w(ab)=1$ gives sums 3 and 2 at $a,b$. It is always legal against a top sum larger than 3.

**Forced-weight-2 gadget.** The top $x$ is joined by the single edge $xc$ to a private complete graph on $c,d,e,f$. In a proper weighting necessarily $w(xc)=2$. To see this, suppose it equals 1 and let $J$ be the graph on $c,d,e,f$ whose edges have weight 2 within the complete graph. The sums at $d,e,f$ are $3+\deg_J(d),3+\deg_J(e),3+\deg_J(f)$, and at $c$ the sum is $4+\deg_J(c)$. Since $d,e,f$ form a triangle, their three $J$-degrees are distinct elements of $\{0,1,2,3\}$. No graph on four vertices has both an isolated vertex and a degree-3 vertex, so these three degrees are either $\{0,1,2\}$ or $\{1,2,3\}$.

In the first case, rename $d,e,f$ so that their degrees are $0,1,2$, in that order. The edges of $J$ incident to $f$ must be $fe,fc$, since $d$ is isolated. Then $e$ has exhausted its one edge and $\deg_J(c)=1$. The sums at $c,f$ both equal 5, impossible. In the second case rename them so their degrees are $1,2,3$. Now $f$ is adjacent in $J$ to all three others, $d$ has no other edge, and the other edge at $e$ must be $ec$. Thus $\deg_J(c)=2$ and both $c,f$ have sum 6, again impossible.

There is also a fixed legal internal labeling with the desired bridge of weight 2: use

\[
w(xc)=w(cd)=w(ce)=w(de)=w(df)=2,
\qquad w(cf)=w(ef)=1.
\]

The private sums at $c,d,e,f$ are respectively $7,6,5,4$, hence all their edges are proper. The bridge is also proper whenever the top sum differs from 7, and the contribution to that top is exactly 2.

**A gadget forbidding a root sum $k$**, for each $k\in\{17,18,19\}$. Start with a main triangle $vxy$ rooted at $v$. When $k$ is odd, attach $(k-3)/2$ forced-weight-2 gadgets to each of $x$ and $y$. When $k$ is even, attach $(k-6)/2$ forced-weight-2 gadgets and one private triangle gadget to each of $x$ and $y$. In either case every proper weighting contributes exactly $k-3$ to each of $x,y$ via these additional attachments. Since $xy$ is an edge, it follows that $w(vx)\ne w(vy)$; otherwise $x$ and $y$ would have the same sum. Hence the contribution to $v$ via this gadget is exactly 3. The unordered pair of sums at $x,y$ is

\[
\{k-1,k\}\quad\text{if }w(xy)=1,
\qquad
\{k,k+1\}\quad\text{if }w(xy)=2.
\]

Both $x$ and $y$ are neighbors of $v$, so the root's sum cannot equal $k$.

For the reverse implication, there is a single fixed labeling of each forbidding gadget that is legal whenever the total root sum is in $\{14,15,16\}$. Use $w(vx)=w(xy)=2$, $w(vy)=1$, and the assignments already exhibited in its subgadgets. The sums at $x,y$ are $k+1,k$, respectively, so their edge and their edges to $v$ are proper. All their edges to subgadgets are proper as their sums are at least 17, larger than the private sums 2, 3 or 7 encountered on those edges. All other edges are internal to an already verified subgadget.

## 2. A uniform equivalence for 3-regular Borel graphs

**Proposition.** To every 3-regular Borel graph $G$ one can associate a Borel graph $\widehat G$ of maximum degree 11, without isolated vertices, for which

\[
\chi_B(G)\le3
\quad\Longleftrightarrow\quad
\widehat G\text{ has a proper Borel weighting in }\{1,2\}.
\tag{1}
\]

The construction is Borel-uniform on Borel families of graphs with fixed vertex space.

**Proof.** Keep the original vertices and edges. For every original vertex $v$, attach two private leaves $s_v,t_v$ and one copy of each of the gadgets forbidding 17, 18 and 19, all rooted at $v$. Let $F$ be this fixed finite attachment graph including its root. Thus if $X$ is the vertex space of $G$, the new vertex space is $X\times V(F)$, and the edges are precisely

* the original edges between $(v,\mathrm{root})$ and $(u,\mathrm{root})$ for $(v,u)\in E(G)$; and
* the edges $(v,i)(v,j)$ inside a copy whenever $ij\in E(F)$.

This describes a Borel graph on a fixed finite product, with no choices of vertex orders, neighbors, or component representatives. A root has degree $3+2+3\cdot 2=11$. The $k$-gadget main-triangle vertices have degree at most 10 (eight bridge attachments and two main-triangle edges for $k=19$). The other degrees are $1,2,3$ or $4$. Every vertex has a neighbor. In particular there is no component with just one edge: the two leaves have roots of degree 11, and all other edges have endpoints of degree at least 2.

Suppose first that $w$ is a proper Borel weighting of $\widehat G$. At each root the three original incident edges contribute between 3 and 6, the two leaf edges between 2 and 4, and the three disallowing gadgets contribute exactly 9. Thus its sum lies between 14 and 19 inclusive. The forbidden values give

\[
\sigma_w(v,\mathrm{root})\in\{14,15,16\}.
\]

Because the original edges are retained, the map $v\mapsto \sigma_w(v,\mathrm{root})-14$ is a proper 3-coloring of $G$. It is Borel: incident neighbors can be Borel-enumerated by Lusin–Novikov for the locally finite edge relation; alternatively the cardinalities of the two finite fibers of incident edges carrying weights 1 and 2 are Borel. Taking their weighted sum is Borel.

Conversely, let $c:X\to\{0,1,2\}$ be a Borel proper 3-coloring of $G$. Give every original edge weight 1. Set the two leaf edge weights to $(1,1)$, $(1,2)$, or $(2,2)$ as $c(v)=0,1,2$, respectively. Use the fixed legal assignment of §1 on every attached gadget. Therefore the root sum is

\[
\sigma_w(v,\mathrm{root})=3+(2+c(v))+9=14+c(v).
\]

The original edges are proper because $c$ is proper. The root–leaf edges are proper because the sum at a leaf is 1 or 2. Each forbidden-value attachment is proper against the root sum by the explicit local construction; all other edges were checked there. The assignment is Borel: edge types are given by the finite tags, the assignments on fixed attachments and original edges are constants, and the only nonconstant choices are the root's two leaf edge weights determined by $c(v)$. This proves (1).

Finally, if the input edges form a Borel set $R\subseteq P\times X^2$ with parameter $p\in P$, the displayed finite-tag construction gives the edges of $\widehat G_p$ by the same formulas using $(p,v,u)\in R$ for the original edges. In the full parameter product the resulting edge relation is Borel. This is the required uniformity. ∎

## 3. Complexity of the set of graph codes

We use the standard boldface Borel-set coding convention on any fixed uncountable Polish space. For example, Proposition 1.4 of Brandt et al. (reference below) gives a coanalytic set $\mathrm{BC}(Z)$ of Borel codes, analytic and coanalytic uniform membership predicates agreeing on valid codes, and the following slicing property: for a Borel $R\subseteq P\times Z$ there is a Borel function assigning to each $p$ a valid code of $R_p$.

### Upper bound

As already noted by Chen–Dai, existence of a Borel solution of this local weighting problem is Σ¹₂. Here is an explicit coding argument, including local finiteness. For a graph code on a fixed vertex space $X$, existentially quantify Borel codes for two additional functions: a finite neighbor list $L:X\to X^{<\omega}$ and a two-valued weight function $W:X^2\to\{1,2\}$, where $W$ off the edge relation is arbitrary. Require that:

1. the graph code and function codes are valid (with the function codes referring to total functions into the indicated standard Borel spaces);
2. the graph relation is symmetric and irreflexive, and every $L(x)$ is a list without repetitions of exactly the neighbors of $x$;
3. $W(x,y)=W(y,x)$ on each edge; and the sums computed from $L(x)$ and $L(y)$ are unequal on each edge $xy$.

The list-exactness condition can be expressed by universally quantifying $x,y$ and testing that $y$ belongs to the finite list precisely when $xy$ belongs to the coded graph. Each of these requirements, once the function codes are given, is coanalytic: code validity is coanalytic, and failures of the remaining universal tests are existential real witnesses to finite evaluations of the coded Borel relations/functions, whose positive and negative outcomes have analytic representations on valid codes. Equivalently one can use the usual Π¹₁ verification of Borel functions and pointwise tests from the cited coding convention. The existentially quantified Borel codes therefore give a Σ¹₂ condition. For locally finite Borel graphs such a neighbor-list function is Borel by Lusin–Novikov, so this condition holds exactly when a proper Borel 2-edge weighting exists on a locally finite Borel graph. An isolated edge forming a two-vertex component would necessarily have equal sums at both endpoints, so the condition automatically excludes isolated edges. The same argument, with the extra finite-list length bound $1\le |L(x)|\le11$, gives the upper bound for the subclass with maximum degree 11 and no isolated vertices.

### Lower bound

Use S. Brandt, Y.-J. Chang, J. Grebík, C. Grunau, V. Rozhoň and Z. Vidnyánszky, [*On homomorphism graphs*](https://doi.org/10.1017/fmp.2024.8), Forum of Mathematics, Pi 12 (2024), e10, Theorem 0.2. The published theorem, restated on p. 14 and proved on pp. 14–15, establishes Σ¹₂-completeness of codes for Δ-regular acyclic Borel graphs admitting a Borel Δ-coloring for each integer Δ>2. We need its **uniform family** rather than simply treating an arbitrary set of graph codes as a jointly Borel relation: the proof constructs, from Proposition 4.5, a Borel graph $H_\Delta$ on $\mathbb N^{\mathbb N}\times Y$ whose edges stay in the parameter fibers, where each fiber graph $G_p$ on $Y$ is Δ-regular acyclic and

\[
S=\{p:\chi_B(G_p)\le\Delta\}
\]

is Σ¹₂-hard. In particular take Δ=3. The exact fiberwise construction is at the end of the proof of Theorem 0.2, p. 15. Consequently the edge relation $R=\{(p,x,y): (p,x)\sim_{H_3}(p,y)\}$ is jointly Borel, and all parameters produce valid input graphs, not just the yes-instances.

Apply the uniform construction of §2 to the family $G_p$. The output edge relation $\widehat R\subseteq\mathbb N^{\mathbb N}\times (Y\times V(F))^2$ is Borel. A fixed Borel isomorphism of the uncountable standard Borel space $Y\times V(F)$ with any chosen uncountable Polish vertex space $X$ allows us to view $\widehat R$ as a Borel subset of $\mathbb N^{\mathbb N}\times X^2$. By the slicing property (Brandt et al., Proposition 1.4, p. 5), there is a Borel map $b:\mathbb N^{\mathbb N}\to\mathbb N^{\mathbb N}$ assigning to each $p$ a valid Borel code of the transformed output edge relation. By (1),

\[
p\in S \quad\Longleftrightarrow\quad
b(p)\text{ codes a graph admitting a proper Borel weighting in }\{1,2\}.
\]

All output graphs have maximum degree 11 and no isolated vertices. This is a Borel reduction from a Σ¹₂-hard set to the desired class of codes, and also to its above bounded-degree subclass. In the boldface pointclass here, Σ¹₂-hardness for Borel reductions implies Σ¹₂-hardness for continuous reductions: this is the result of Sabok, *Complexity of Ramsey null sets*, Adv. Math. 230(3) (2012), 1184–1195, Theorem 6 (which applies already to more general reductions), used explicitly at the start of the proof of Brandt et al., Theorem 0.2. Thus the conclusion has the usual strength of completeness, not merely a comparison between abstract graph properties. Combining with the upper bound proves the theorem. ∎

## 4. Scope and priority note

The proof answers Question 5.4 in full. It is not a resolution of the different weight-existence questions 5.1–5.3. It uses the finite gadgets and weight assignments already given by Dudek–Wajc, with their finite parameter $n$ taken to be 4 and their degree-padding vertices unnecessary because the input graph is 3-regular. The mathematical addition is the combination with the 2024 descriptive-set-theoretic hardness theorem, along with checking uniform Borel realization and the code-level reduction. We make no independent-discovery claim for the gadgets or the hardness theorem.

Source version checked: arXiv:2611.03320v1, as listed in the submission history on 27 December 2026. Searches on that date for the title, arXiv ID, Question 5.4, “Borel vertex-coloring 2-edge weighting” and its Σ¹₂-completeness, public Hexagon/aiXiv, and Watch Research/Solve (WRS) question/answer indices did not reveal an earlier solution of this Borel question. This is a paper proof based on published theorems, not a Lean verification. A search necessarily does not certify absolute priority; if a prior solution is found, it should receive credit.

Direct Hexagon catalog searches on 2026-12-27 (`Borel edge weighting`, `2611.03320`, `1-2-3 conjecture Borel`, `vertex-coloring edge weighting`) all returned zero matching works. For the coanalytic function-code convention see also the first paragraph of the proof of Brandt et al. Theorem 0.2, which explicitly uses coanalytic validity of Borel function codes. This is an AI-assisted candidate proof pending independent human review.
