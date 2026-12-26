# The three-colour case of the Albertson–Turán degree-monotone problem

Partial answers to items 1 and 2 of Caro–Tuza, [*The Albertson–Turán problem and degree-monotone paths*, Section 6](https://arxiv.org/pdf/2612.16388#page=11). The general parameter \(r\) is left open.

Write \(g(n,r+1)\) for the maximum number of edges of an \(n\)-vertex graph with no degree-monotone path on \(r+1\) vertices; \(f(n,r+1)\) is the maximum edge count of complete \(r\)-partite graphs with distinct positive part sizes, and \(T_r(n)\) the Turán edge count. We use the paper's facts that \(\chi(G)\le\operatorname{mp}(G)\) and \(g(n,r+1)\ge f(n,r+1)\).

**Theorem 1.** \(g(n,4)=f(n,4)\) for every \(n\ge6=\binom{4}{2}\), with no asymptotic size restriction.

**Theorem 2.** For \(n\ge6\), the exact minimum number of repeated-degree edges among all 3-colourable graphs with \(m>f(n,4)\) edges is given by the following table. The displayed values cover every admissible \(m\), since the Turán bound is an absolute maximum.

| \(n\) | \(m\) | Minimum number of repeated-degree edges |
|---|---|---|
| \(3t\) | \(T_3(n)\) | \(3t^2\) |
| \(3t+1\) | \(T_3(n)\) | \(t^2\) |
| \(3t+1\) | \(T_3(n)-1\) | \(t^2\) |
| \(3t+2\) | \(T_3(n)\) | \((t+1)^2\) |
| \(3t+2\) | \(T_3(n)-1\) | \(t^2\) |

### Reduction to five templates

We have \(t\ge2\) in the range in question. The optimally balanced distinct part sizes from Proposition 4 of the paper give
\[
T_3(n)-f(n,4)=
\begin{cases}
1 &n=3t,\\
2 &n=3t+1,3t+2.
\end{cases}
\]
For example the optimal distinct triples for the three residues respectively are
\((t-1,t,t+1)\), \((t-1,t,t+2)\), \((t-1,t+1,t+2)\).

Let \(G\) be 3-colourable with \(m>f(n,4)\) edges. A proper colouring into three classes, allowing empty ones, completes \(G\) to a complete tripartite graph \(H\). Then \(m\le e(H)\le T_3(n)\).

If \(n=3t\), necessarily \(m=T_3(n)\), and \(H=G=K_{t,t,t}\) by the equality case of balanced part sizes. When \(n=3t+1\) or \(3t+2\), the only possibilities are \(m=T_3(n)\) or \(T_3(n)-1\). In the former case \(G=H\) is the balanced complete tripartite graph.

In the latter case \(H\) is balanced and \(G\) is obtained from it by deleting one edge, or \(G=H\) is a complete tripartite graph of edge count \(T_3(n)-1\). To determine the latter triples, write part sizes \(t+d_i\). For \(n=3t+1\) their deviations sum to 1; the minimum possible sum of their squares is 1, and a one-edge deficit increases it to 3. The only integer triple with sum 1 and square sum 3, up to ordering, is \((-1,1,1)\). For \(n=3t+2\) their deviations sum to 2 and the corresponding square sums are 2 and 4; the only triple at square sum 4 is \((0,0,2)\). These give precisely \(K_{t-1,t+1,t+1}\) and \(K_{t,t,t+2}\). All parts in every case are positive.

### Proof of Theorem 1

If \(\operatorname{mp}(G)\le3\), then \(G\) is 3-colourable. Suppose \(e(G)>f(n,4)\). We exhibit a degree-monotone path on at least four vertices in every template.

The complete tripartite templates all have two equal-sized parts of size at least two. A four-vertex alternating path between those parts has constant degree.

For a balanced tripartite graph with one edge deleted, consider first the part sizes \(t,t,t+1\).

* If the missing edge joins the two size-\(t\) parts, its two endpoints both have degree \(2t\) in \(G\), the same as every vertex of the size-\(t+1\) part. They are both adjacent to every vertex of that latter part. Alternating between the two endpoints and two vertices of the latter part gives a path on four equal-degree vertices.
* If the missing edge joins a small part \(A\) and the large part, let \(x\) be its endpoint in \(A\), \(y\in A\setminus\{x\}\), and \(b,b'\) be two distinct vertices in the other small part. Then \(x,b,y,b'\) is a path of degrees \(2t,2t+1,2t+1,2t+1\). All its edges join the two small parts and are present.

For the balanced sizes \(t,t+1,t+1\), after deleting one edge each of the two large parts still has at least \(t\ge2\) untouched vertices. They induce a complete bipartite graph across the two parts and all have degree \(2t+1\). Alternating between them gives the required four-vertex path.

The templates exhaust every graph with edge count above \(f(n,4)\), yielding a contradiction in all cases. The opposite inequality comes from complete tripartite graphs with distinct part sizes, proving the theorem.

### Proof of Theorem 2

Within a complete multipartite graph, repeated-degree edges occur exactly across equal-sized parts. In particular their counts are as listed in the table for all balanced complete cases. The unbalanced complete templates with one-edge deficit give \((t+1)^2\) for \(n=3t+1\) and \(t^2\) for \(n=3t+2\).

It remains to count repeated-degree edges after deleting one edge from a balanced graph; the vertices not incident to the edge retain their old degrees.

For sizes \(t,t,t+1\), deleting between the two small parts removes both endpoints from their former degree class and puts them in the degree class of the large part. They contribute \(2(t+1)\) repeated-degree edges into that large part, and untouched small vertices contribute \((t-1)^2\), for total \(t^2+3\). Deleting between a small and the large part leaves \(t(t-1)\) repeated-degree edges between the untouched vertices of the small parts; the small endpoint's new degree matches the untouched large part, giving \(t\) additional repeated-degree edges. No other newly equal-degree pair is adjacent. The total is \(t^2\), and this deletion attains the desired minimum.

For sizes \(t,t+1,t+1\), deleting between the large parts leaves \(t^2\) repeated-degree edges among their untouched vertices. The two deleted-edge endpoints share a new degree with each other alone and are nonadjacent. Deleting instead between the small and a large part leaves \(t(t+1)\) repeated-degree edges among the untouched large vertices, and the modified small endpoint now has their degree and has \(t+(t+1)\) neighbors among them. The total is \(t^2+3t+1\). The equal-large-part deletion attains \(t^2\).

This proves the exact minimum in every listed case.

The proofs are finite classifications from the near-Turán edge bound, not numerical enumerations. The original questions for arbitrary \(r\), or uniqueness of all extremizers at \(m=f(n,r+1)\), are not resolved here.
