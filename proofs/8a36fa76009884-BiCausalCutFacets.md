# Bi-causal correlations: explicit all-facet formula and polynomial-time membership

Source: Ä. Baumeler, E.-E. Tselentis and S. Wolf, [Graphical Tests of Causality](https://arxiv.org/abs/2511.22552), JLAMP 151 (2026), 101133, DOI 10.1016/j.jlamp.2026.101133. Section 6 asks for all bi-causal facet inequalities; Theorem 6 already identifies minimally strong digraph inequalities but does not exhaust the facets. This note gives a complete algebraic enumeration by directed cuts, not a short list of combinatorial graph patterns. It also proves polynomial-time testing. The argument is independent of the conjectured weak/definite causal equality.

## 1. Cut description

Let $n\ge2$, $V=[n]$, $E=\{(i,j):i\ne j\}$, and $d=|E|$. Write $Q$ for the convex hull of incidence vectors of non-strongly-connected digraphs (source paper, Theorem 5 and Definition 11). In complementary coordinates $x_e=1-q_e$, let $R=1-Q$. For each nonempty proper $S\subset V$ write $C_S=\delta^+(S)=\{(i,j):i\in S,j\notin S\}$. A digraph is not strongly connected iff it omits every arc in some $C_S$: one direction follows from the impossibility of leaving $S$, the other by taking the vertices reachable from a vertex that cannot reach all vertices.

Consequently $R$ is the convex hull of the unit boxes with $x_e=1$ for $e\in C_S$. It has the following exact description:
$$
R=\{x\in[0,1]^E:\exists(\lambda_S)_S\ge0,\ \sum_S\lambda_S=1,\ \sum_{S:e\in C_S}\lambda_S\le x_e\ (e\in E)\}.
$$
Necessity uses a missing cut for every digraph in a convex decomposition. For sufficiency sample $S$ with probabilities $\lambda_S$ and force its cut arcs missing. If $a_e=\sum_{S:e\in C_S}\lambda_S$, then outside the forced cut make $e$ missing with probability $(x_e-a_e)/(1-a_e)$; when $a_e=1$ it is already missing surely. The expected missing-incidence vector is exactly $x$.

Put $B=\{w\in\mathbb R^E_{\ge0}:w(C_S)\ge1\ \forall S\}$. By finite-dimensional LP duality (or nonnegative separation of the upper closure of the cut incidence hull), within the unit box
$$
x\in R\quad\Longleftrightarrow\quad w\cdot x\ge1\quad \forall w\in B.
$$
For example, separation from the upper closure yields a nonnegative vector $w$ and $w\cdot x<\min_S w(C_S)$; since $x\ge0$, the minimum is positive so normalize it to 1. Conversely any cut contained in the missing set has weight at least 1. The upper closure intersected with the box equals $R$ by the explicit sampling construction above.

## 2. All non-box facets: finite cut-matrix recipe

The graph polytope is full-dimensional, since the empty digraph and every single-arc digraph are non-strong. The complementary polytope is upward closed inside the box. A facet written $w\cdot x\ge c$ with a negative coefficient must be a box upper face: every tight point has $x_e=1$ at that coordinate, as increasing it would otherwise violate validity. A facet not contained in a box boundary therefore has $w\ge0$ and $c=\min_S w(C_S)>0$ (if $c=0$, a tight point has a zero coordinate where $w$ is positive). Normalize $c=1$.

For $w\in B$ write $J=\{e:w_e>0\}$ and let $\mathcal T=\{S:w(C_S)=1\}$. Then the inequality $w\cdot x\ge1$ is a facet iff both

1. the vectors $\mathbf1_{C_S\cap J}$, $S\in\mathcal T$, have linear rank $|J|$;
2. every $e\notin J$ is absent from at least one tight cut $C_S$, $S\in\mathcal T$.

Proof: a tight 0/1 missing-edge set contains a cut $C_S$. Since its total positive weight is 1 the cut is tight, and its restriction to $J$ equals $C_S\cap J$. Conversely any such tight cut with arbitrary additional zero-weight arcs gives a tight vertex. Restricted tight-cut vectors lie in $w_J\cdot z=1$, hence their affine dimension is their linear rank minus one. A zero-weight coordinate contributes its separate unit direction to the affine span precisely if some tight cut omits it: that cut's vertex and the same vertex with that arc added are both tight. If every tight cut contains it, that coordinate is fixed at 1. Thus the tight-face dimension is exactly
$$
\operatorname{rank}\{\mathbf1_{C_S\cap J}:S\in\mathcal T\}-1+
|\{e\notin J:\exists S\in\mathcal T\ e\notin C_S\}|,
$$
which is $d-1$ exactly under the two stated conditions.

In fact condition 2 is automatic whenever condition 1 holds. If a zero-weight arc $e=(u,v)$ belonged to every tight cut, then $v$ would lie outside every tight cut's vertex subset. No arc leaving $v$ could belong to a tight cut. But the singleton cut $\{v\}$ has weight at least 1, so some positive-weight arc leaves $v$; its column in the restricted tight-cut matrix would be zero, contradicting full rank. Equivalently, the retained weights are exactly the vertices of the blocker $B$: at a vertex the active nonnegativity equations fix the zero coordinates and active tight-cut equations span the positive coordinates, and conversely those equations determine the point uniquely. This is the standard fractional strongly-connected spanning subgraph cut polyhedron, so the formula links all non-box facets to its vertices, not a new definition of that optimisation polyhedron.

This yields an explicit finite recipe depending only on $n$:

* choose every nonempty subset $J\subseteq E$ and every $|J|$ directed cuts whose incidence rows on $J$ form a nonsingular square matrix $A$;
* set $w_J=A^{-1}\mathbf1$, $w_{E\setminus J}=0$; discard if some coordinate on $J$ is nonpositive or some cut has weight below 1;
* retain one representative per equal $w$. Condition 2 follows automatically from the nonsingular matrix.

Its output, together with the box facets, is exactly the facet list. Necessity follows from choosing a basis of tight restricted cut vectors; sufficiency follows from the rank and omission formula. For $n\ge3$ the graph box inequalities are all facets by the original Theorem 6; for $n=2$ the polytope in missing coordinates is the triangle $x_1,x_2\le1$, $x_1+x_2\ge1$, so only the upper box sides and the last inequality are facets. In graph coordinates the non-box recipe gives $w\cdot q\le\sum_e w_e-1$. (No supported single-arc non-box facet is possible since the single-arc digraph belongs to $Q$.)

## 3. Complete operational bi-causal facets

For a probability table $p=(p^0_e,p^1_e)_{e\in E}\in[0,1]^{2d}$, write $q_e=|p^0_e-p^1_e|$. Then
$$
p\in P_n^{\mathrm{bi}}\iff q\in Q.
$$
For necessity, use the operational 0/1 polytope from the source paper and Theorem 5. The absolute difference on each coordinate is no larger than the probability that the deterministic table signals on that arc; $Q$ is downward closed inside the box.

For sufficiency sample a non-strong digraph whose arc marginals are $q_e$. On a present arc use the deterministic pair $(1,0)$ or $(0,1)$ matching the sign of $p_e^0-p_e^1$. On an absent arc choose the constant pair $(1,1)$ with probability $\min(p_e^0,p_e^1)/(1-q_e)$ and $(0,0)$ otherwise; ignore this branch if $q_e=1$. Each resulting deterministic probability table has the sampled signaling graph, hence is bi-causal (the cut gives a fixed first/second partition, and the bits on nonsignaling arcs are independent of the input). The marginals are the desired table. This construction uses only the hereditary graph property and works for any such graph-polytope representation.

Therefore all operational facets are the probability box sides and, for every non-box $w$ retained in Section 2 and each independent sign vector $\sigma\in\{-1,1\}^{E}$,
$$
\sum_e\sigma_e w_e(p^0_e-p^1_e)\le\sum_e w_e-1.
$$
Duplicate inequalities induced by zero weights are removed. The graph box lower inequalities contribute nothing; upper bounds follow from the probability box. Every displayed non-box signed facet is a facet by the source paper's lifting lemma and sign-rotation symmetry (the graph inequality is nonnegative and has at least two positive coordinates). Here is also a direct proof. For the all-positive sign, tight incidence vectors $q$ lift to $(q,0)$, giving $d-1$ independent directions. For each arc $e$ there exists a tight vertex with $q_e=0$: if $w_e>0$ full rank gives a tight cut containing $e$, and if $w_e=0$ one can add $e$ to any tight missing-edge set. In such a lifted deterministic table, replace the pair $(0,0)$ on $e$ by $(1,1)$, keeping the graph and tightness. The resulting $d$ diagonal unit directions $(\mathbf1_e,\mathbf1_e)$ are linearly independent modulo the first $d-1$ directions. Thus the face has dimension $2d-1$; each sign change just swaps the two inputs on some arcs. The probability polytope is full-dimensional: tables in a sufficiently small neighborhood of the constant half table have $\sum_e q_e<1$, and $Q$ contains the simplex of empty and single-arc incidence vectors. Each probability box side is a facet: hold one coordinate at 0 or 1 and all other coordinates near 1/2, so the sum of absolute differences is strictly less than 1 and the relative box-face neighborhood belongs to the polytope. A full-dimensional polytope given as an intersection of finitely many facet halfspaces has no other facets. This answers the all-facets question in the explicit cut-matrix sense; a compact structural classification of the possible supports and weights is not asserted.

## 4. Polynomial-time membership

For rational input $x\in[0,1]^E$, minimize $w\cdot x$ subject to $w\in B$. It is sufficient to restrict $0\le w_e\le1$, since truncating a coordinate above 1 preserves every cut inequality and does not increase the objective. This appears exponential but has a polynomial-size extended LP. Fix a single root $r$. For each $v\ne r$, introduce independent unit $r$-to-$v$ and $v$-to-$r$ flows on the complete digraph, with $0\le f^{st}_e\le w_e$ and conservation at all intermediate vertices. The flow commodities are independent, not jointly constrained by shared summed capacities. All such flows exist iff every directed cut has capacity at least one, by max-flow/min-cut (choose a root-to-vertex or vertex-to-root pair separated by the cut for the reverse). There are $O(n^3)$ variables and inequalities and polynomially many conservation equations. Standard exact rational LP thus decides if the optimum is at least 1 in polynomial bit complexity. For operational probabilities, first compute $x_e=1-|p^0_e-p^1_e|$. No graph, cut, or facet enumeration is necessary for membership.

## Literature distinction

The related source-digraph equality has already received a [public proof report](https://www.trureturing.org/research/baumeler-tselentis-wolf-2025-source-digraph-polytope/), and the literal signed-all-facets definition of weak correlations has a [public counterexample report](https://www.trureturing.org/research/baumeler-tselentis-wolf-2025-correlation-lift/) (signing graph nonnegativity facets would falsely impose zero signaling). Neither is claimed here as a new result. The present argument concerns bi-causal rather than weakly causal correlations; it includes an all-facets test via directed cut matrices and polynomial-time membership, not a compact combinatorial list. The cut LP itself is standard in strongly-connected spanning subgraph optimization (see e.g. [arXiv:2611.35563, §2.1](https://arxiv.org/abs/2611.35563)); the application, all-facet correspondence, and operational coupling are the present conclusions. Literature searches for the bi-causal facet/membership result did not disclose a matching public proof; this is not a claim of priority. Paper proof only; external review and formalization pending.
