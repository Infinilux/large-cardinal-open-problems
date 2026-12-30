# Total clique isolation in highly connected graphs: sharp small orders and asymptotic bounds

Source: Xiao–Zhang, [On graphs with maximum total k-clique isolation number](https://arxiv.org/pdf/2612.41321#page=13), Problem 4.2. Write \(\iota_t(G,k)\) for the minimum cardinality of a vertex set \(D\) such that \(G[D]\) has no isolated vertices and \(G-N[D]\) has no \(K_k\). We give sharp small-order ranges, families of lower bounds, and asymptotically matching orders in high connectivity; the full exact sharp bound for all parameters remains open.

## 1. Exact maximum 2 for several small-order ranges

For a connected graph containing a \(K_k=A\), every edge of \(A\) is a two-point total set dominating all of \(A\). If \(n\le2k-1\), this leaves fewer than \(k\) points. For \(n=2k\) or \(2k+1\), if at least two distinct outside vertices have a neighbor in \(A\), choose an edge of \(A\) whose endpoints between them dominate two such vertices (if the same endpoint works for both, choose any second vertex in \(A\)). This dominates at least \(k+2\) vertices. Otherwise the sole outside neighbor \(v\) of \(A\) exists by connectivity; since there are more than \(k+1\) vertices, some vertex outside \(A\cup\{v\}\) is adjacent to \(v\). The edge from \(v\) to one of its neighbors in \(A\) again dominates at least \(k+2\). Thus \(\iota_t(G,k)=2\) whenever there is a \(K_k\) and \(n\le2k+1\). A graph without a \(K_k\) has value zero.

The bound extends to \(n=2k+2\), \(k\ge3\), for two-edge-connected graphs. Fix \(A=K_k\). If every \(K_k\) meets \(A\), any edge of \(A\) works. Otherwise choose a second disjoint \(K_k=B\) leaving just \(\{p,q\}\). If there is an \(A\)-\(B\) edge, choosing its endpoints dominates both cliques and leaves only two vertices. If not, some one of \(p,q\), say \(p\), is adjacent to both cliques. Otherwise connectivity forces the two remaining vertices to attach one to each clique and their connecting edge to be a bridge (vertices with no clique neighbors cannot attach both cliques), impossible. Choose an edge \(p-a\), \(a\in A\). If this fails to isolate, it dominates \(A,p\) and at least one \(b\in B\); the only possible surviving \(K_k\) requires that \(p\) has exactly one neighbor \(b\) in \(B\), that \(q\) is undominated, and that \((B\setminus\{b\})\cup\{q\}\) is a \(K_k\). Apply the symmetric test to \(p-b\). If it too fails, \(q\) also has all \(k-1\) vertices of \(A\setminus\{a\}\) as neighbors. Since \(k-1\ge2\), choose an edge from \(q\) into \(A\); this dominates \(A,q\) and at least two vertices of \(B\), leaving fewer than \(k\) vertices. This proves the bound; it is attained by \(K_n\).

For vertex connectivity \(\ell\), \(n\le\min(2k+\ell-1,3k-1)\) also implies the bound 2. Indeed if there are disjoint \(K_k\)'s \(A,B\), fewer than \(\ell\) vertices remain, so deleting them cannot disconnect the graph: there must be an \(A\)-\(B\) edge, whose endpoints dominate both cliques, leaving fewer than \(k\). If no such pair exists any edge of one clique works. Another simple range is \(n\le k+\ell+1\) for graphs of minimum degree \(\ell\): unless the connected graph is complete it has adjacent vertices not having identical closed neighborhoods (otherwise all vertices have identical closed neighborhoods along any path). The union of these two closed neighborhoods has at least \(\ell+2\) vertices, leaving at most \(k-1\). Again complete graphs show sharpness whenever the order and connectivity hypotheses admit them.

## 2. One further sharp value

For \(k\ge3,\ n=2k+4\), the maximum for two-edge-connected graphs is exactly 3. The source's Theorem 1.1 gives upper bound 4, and its Theorem 1.2 characterizes all equality graphs, each of which has a bridge, hence upper bound 3 in this class.

For sharpness take two disjoint cliques \(A,B\) of order \(k\), supports \(s_A,s_B\) joined to all vertices of their respective cliques, and two intermediate vertices \(t_1,t_2\); add only the four-cycle \(s_A,t_1,s_B,t_2,s_A\) among these four. All edges lie on cycles, so this connected graph is two-edge-connected. The distance between the two cliques is 4, so two adjacent selected vertices cannot have closed neighborhood meeting both; meeting a fixed \(K_k\) is necessary to isolate it. Hence \(\iota_t\ge3\). The three vertices \(s_A,t_1,s_B\) form a path and dominate both sides and the entire core, so attain 3.

## 3. Infinite constructions

For vertex connectivity \(\ell\ge2\), take \(m\ge1\) disjoint groups of cliques \(Q_i=K_k,S_i=K_\ell,C_i\) of size \(\ell\), with all \(C_i\) together forming one complete core. Fully join \(Q_i\) to \(S_i\) and \(S_i\) to \(C_i\), with no other edges. Removing fewer than \(\ell\) points leaves at least one vertex in each support and connector and preserves connectivity; the residual clique vertices attach to their nonempty supports. Thus the graph is \(\ell\)-connected and has \(n=m(k+2\ell)\). Every total isolating set must meet \(Q_i\cup S_i=N[Q_i]\), and any selected vertex therein must have a selected neighbor within \(Q_i\cup S_i\cup C_i\); hence at least two vertices are needed per group. Conversely choosing one adjacent support-connector pair in each group dominates the whole graph. Therefore the exact value of these graphs is \(2m=2n/(k+2\ell)\).

For edge connectivity \(2\le\ell\le k\), use a single support \(s_i\) instead of the support clique, joined to all vertices of both \(Q_i\) and \(C_i\), leaving the complete core as before. Each \(Q_i\cup\{s_i\}\) is \(K_{k+1}\), and the cut separating it from the core has \(\ell\) edges. Any partition which cuts a constituent internally has at least \(k\ge\ell\) edges there, any partition cutting the complete core has at least \(\ell-1\) edges in the core (at least \(\ell\) when \(m\ge2\)), and if all these pieces are internally unsplit, any nontrivial cut crosses an attachment of \(\ell\) edges. For \(m\ge2\) this proves \(\ell\)-edge connectivity, and the same proof of the isolation number gives \(2n/(k+\ell+1)\).

A different family improves some low-\(k\) constants. For \(2\le\ell\le k\), start with a complete core on \(q=(\ell+1)m\) vertices with \(m\ge2\), partitioned into groups of size \(\ell+1\). For each \(\ell\)-subset of each group add one support \(s\), joined to exactly those \(\ell\) core vertices, and a fresh \(K_k\) joined fully to \(s\), with no extra edges. There are \(q\) supports, so \(n=q(k+2)\). The \(\ell\)-edge-connectivity follows by the same cut check (internal constituent cuts have \(\ge k\), the complete core has edge-connectivity \(\ge\ell\), attachment cuts have \(\ell\)). Let \(C\) denote the selected core vertices. Each support-clique constituent \(U=\{s\}\cup K_k\) must contain a selected vertex; if it contains only one, that vertex has to be \(s\) and one of its associated core vertices must be selected (otherwise a selected vertex in \(U\) would be isolated). Thus at least
\[
 q+|C|+\#\{\text{supports with no selected associated core vertex}\}
\]
vertices are necessary. In each core group the last two terms contribute at least 2: zero selected core vertices leaves \(\ell+1\) uncovered supports, one leaves exactly one uncovered support, and at least two already costs two. Equality is achieved by selecting two core vertices in each group together with every support; every support has a selected core neighbor, core vertices have selected neighbors, and the whole graph is dominated. The exact value is
\[
 q+2m=\frac{\ell+3}{(\ell+1)(k+2)}\,n .
\]
In particular the two-edge-connected \(k=2\) family attains \(5n/12\).

## 4. Uniform high-connectivity upper bound

Any graph of order \(n\) and minimum degree at least \(\ell\ge2\) satisfies
\[
 \iota_t(G,k)\le n\min_{0\le p\le1}
 \left[p+p(1-p)^\ell+\frac2k(1-p)^{\ell+1}\right].
\]
Independently select each vertex with probability \(p\) to form \(A\). Give each isolated vertex in \(G[A]\) a selected neighbor by adding one arbitrary neighbor, producing a total set \(D_0\) of size at most \(|A|+\#\operatorname{isolates}(G[A])\). In \(G-N[D_0]\), repeatedly choose an edge of a surviving \(K_k\) and append its endpoints to the set. Every addition preserves totality and dominates at least \(k\) previously undominated vertices. Therefore the final size is at most \(|A|+\#\operatorname{isolates}(G[A])+2|V\setminus N[A]|/k\). Taking expectations proves the bound.

If \(\ell+1\ge k\), set \(p=1-(k/(\ell+1))^{1/(\ell+1)}\), using \(1-e^{-x}\le x\) and \((1-p)^\ell\le1\), to get
\[
 \iota_t(G,k)\le\frac{2n}{\ell+1}
 \left(1+\log\frac{\ell+1}{k}\right).
\]
This works both for vertex and edge connectivity \(\ell\).

## 5. The logarithmic factor is necessary in order for high connectivity

Put \(d=\lceil\ell/k\rceil\), \(m=d^2\), and take a random graph \(H\sim G(m,2/d)\) for large \(d\). With probability tending to one it has minimum degree at least \(3d/2\) by Chernoff's inequality and a union bound over \(m\) vertices. On that event, if deleting a set \(S\) of fewer than \(d\) vertices disconnects \(H\), the remaining graph has a nonempty component-side \(A\) of size \(a\le m/2\) with no edge to the other side of size at least \(m/2-d\); the degree bound implies \(a\ge d/2\). For fixed \(A,S\), the probability of this missing cut is at most
\[
 (1-2/d)^{a(m/2-d)}\le\exp(-(d-2)a).
\]
There are at most \(d m^{a+d}\le d m^{3a}\) choices at a given \(a\ge d/2\); summing over \(a\) tends to zero. Thus \(\kappa(H)\ge d\) whp.

Let \(t=\lfloor m\log d/(8d)\rfloor\). A fixed set of \(t\) vertices dominates \(H\) with probability at most
\[
 \exp(-(m-t)(1-2/d)^t).
\]
For large \(d\), \((1-2/d)^t\ge d^{-1/3}\), by taking logarithms. The union bound over at most \(m^t=\exp(O(m\log^2 d/d))\) sets tends to zero, because \(m d^{-1/3}\) dominates \(m\log^2d/d\). Hence some \(H\) is \(d\)-connected and has domination number \(>t\).

Replace each vertex of \(H\) by a clique \(K_k\), and each edge by the complete join of the corresponding cliques, obtaining \(G=H[K_k]\). Deleting fewer than \(kd\) vertices empties fewer than \(d\) blocks, so the nonempty blocks form a connected graph and all remaining vertices are connected. Thus \(G\) is \(\ell\)-connected. Any isolating set must meet a collection of blocks dominating \(H\); otherwise an entire unneighboring untouched block remains a \(K_k\). Consequently every total isolating set has more than \(t\) points. For \(n=km\) this gives
\[
 \frac{\iota_t(G,k)}n\ge \Omega\left(\frac{\log(\ell/k)}{\ell}\right)
 \quad\text{as }\ell/k\to\infty,
\]
along the indicated orders, with absolute positive constants. Combined with Section 4, this establishes the correct order of dependence on increasing connectivity in this regime, though not the exact universal constant or every finite order.

All these results are paper proofs; the complete sharp finite-parameter classification remains open. Independent mathematical checking completed; external review pending.
