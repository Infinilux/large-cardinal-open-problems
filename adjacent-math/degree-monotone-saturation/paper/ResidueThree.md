# Exact 5-DM-saturation in residue 3 modulo 6

**Theorem.** For the degree-monotone saturation number \(h(n,5)\),
\[
h(3,5)=3,\qquad h(9,5)=11,\qquad h(6t+3,5)=7t+5\quad(t\ge2).
\]
This settles a third residue class left open in Randjelović, [*On the saturation number for degree-monotone paths*, §5](https://arxiv.org/pdf/2612.26514#page=12).

We use the same notation and established structural inequalities of Davoodi, [arXiv:2612.23384](https://arxiv.org/pdf/2612.23384), as in the [residue-four](ResidueFour.md) and [residue-five](ResidueFive.md) proofs. An increasing path means one whose vertex degrees are weakly increasing.

## 1. Lower bound for \(n\ge15\)

Let \(n=6t+3\) with \(t\ge2\), and assume there is a 5-DM-saturated graph \(G\) with exactly \(7t+4=\lceil7n/6\rceil\) edges. Put \(s=e(G)-n=t+1\ge3\), \(B=V_{\ge3}(G)\), \(H=G[B]\), \(b=|B|\), and let \(\ell\) count leaves and \(a\) count singleton degree-two components. Set \(T=\sum_{v\in B}(d_G(v)-3)=2s+\ell-b\) and \(h_0=2e(H)-b\). The incidence identity is
\[
6s-n=2T+h_0+a-3\ell=3.
\tag{1}
\]
The existing structural lemmas yield \(\ell\le1\), \(h_0\ge-1\), \(h_0\equiv\ell-T\pmod2\), at most one isolated vertex in \(H\), and degree-two components of order at most two. Two deficient local maxima (local maxima at which no increasing four-vertex path can end) must be adjacent.

We record a useful observation for cases with exactly one degree-four high vertex \(z\), all others cubic. Suppose \(p\) is a degree-two pair endpoint adjacent to \(z\). If any cubic vertex \(v\) is not adjacent to \(z\), then \(pv\) is a nonedge and inserting it fails saturation. Indeed \(v\) was a local maximum of degree three (the only greater-degree vertex is \(z\)), so raising it to four introduces no new increasing comparison on its old edges. The only old neighbors of \(p\) are its low mate and \(z\), and raising \(p\) to three introduces no new increasing comparison there either. Every new increasing path must use \(pv\) and hence end \(p,v\), of degrees three and four, preceded by at most the low mate (it cannot enter \(p\) from \(z\)). Thus no new increasing path reaches order five.

### Case \(\ell=0\)

The possibilities allowed by (1) and parity are
\[
(T,h_0,a)=(0,0,3),(0,2,1),(1,-1,2),(1,1,0).
\]

**\(T=0,h_0=0,a=3\).** All high vertices are cubic. The high graph is either a perfect matching, or one three-vertex path, one isolated vertex and a matching. In a matching component, a cubic vertex cannot have one singleton low neighbor and one low neighbor in a pair, by the [mixed-singleton/pair argument in the residue-five note](ResidueFive.md): inserting an edge from its pair endpoint to its matching mate then produces an affected high triangle of degrees \(3,3,4\), whose degree-three vertices have only singleton remaining low neighbors and hence no increasing path of order five. The argument also applies if other high components are unchanged and 5-DM-free.

If \(H\) is a perfect matching, the six incidences of the three singleton low vertices must therefore occur on exactly three high vertices, with two incidences each. The three distinct matching mates of those vertices (possibly themselves among the three) are deficient local maxima: an increasing four-vertex path ending at such a mate would have to enter both matched high vertices from a low pair adjacent to the first one, which has only singleton low neighbors. Among three distinct vertices of a matching, some two are nonadjacent. This contradicts the required adjacency of deficient maxima.

If \(H\) has a three-vertex path with an isolated vertex, each endpoint of the path has two low neighbors, all of which must be singletons (a pair followed by that high path would give a forbidden five-vertex path). The path's middle vertex is a deficient local maximum: entering it directly from at most two low vertices gives at most three vertices, and entering via either endpoint has at most one low predecessor. The isolated vertex of \(H\) is also deficient, and the two are nonadjacent. Again impossible.

**\(T=0,h_0=2,a=1\).** All high vertices are cubic. Any endpoint of a three-vertex path in \(H\) can have no low-pair neighbor, since such a pair followed by the path is forbidden. Consequently no component of \(H\) of order at least three has a vertex of degree one in \(H\): such a vertex is an endpoint of a three-vertex path and would need two low singleton neighbors, although there is only one low singleton in the whole graph.

Each component of order at least three thus has minimum degree at least two within \(H\). Its contribution to \(h_0\) is at least its order, hence at least three. Since \(h_0=2\) and at most one isolated vertex can contribute \(-1\), the only possibility beyond matching edges is one triangle and one isolated vertex. In the triangle each of its three cubic vertices has degree two within \(H\) and so needs one low singleton neighbor. One singleton provides only two such incidences, not three. This is impossible.

**\(T=1,h_0=-1,a=2\).** There is exactly one degree-four vertex \(z\), and the high graph is a matching plus one isolated vertex. If this isolated vertex \(w\) is not \(z\), inserting \(wz\) fails saturation exactly as in the residue-five proof: both are local maxima, the edge must be last \(w,z\), and at most two low vertices can precede \(w\). Thus \(z\) is isolated in \(H\). Its four neighbors are low, of which at most two are singletons. It therefore has a low-pair neighbor \(p\). There is a cubic vertex \(v\) because \(b=2s-1\ge5\); it is not adjacent to \(z\). The observation preceding the case analysis excludes this graph.

**\(T=1,h_0=1,a=0\).** Again there is exactly one degree-four vertex \(z\). If \(H\) has an isolated vertex it must be \(z\), by the same insertion of an edge from an isolated cubic vertex to \(z\). But such an isolated \(z\) has only low-pair neighbors, and the preceding observation excludes it as soon as there is a cubic vertex. Thus \(H\) has no isolated vertex. Its total degree is \(b+1\), so it consists of a three-vertex path and matching edges. The vertex \(z\) must lie in that path: if the path were entirely cubic, its endpoint would have two low neighbors in pairs, yielding a forbidden five-vertex path. Also \(z\) cannot be a path endpoint, since starting at the opposite cubic endpoint's low pair then following the high path toward \(z\) gives an increasing path of order five. Hence \(z\) is its middle vertex. Its other two neighbors are low-pair endpoints, and because \(b\ge5\) there is a cubic vertex in a separate matching component, nonadjacent to \(z\). The preceding observation applies again.

### Case \(\ell=1\)

Write \(w\) for the leaf at the unique maximum \(z\). There cannot be another local maximum \(v\), since inserting \(wv\) would introduce no new increasing comparisons on old edges, and any new increasing path using \(wv\) starts at the raised leaf and ends at the raised local maximum, of order only two. In particular all other cubic vertices neighbor \(z\) if \(z\) is uniquely higher-degree.

By (1), \(T\ge1\), parity and \(h_0\ge-1\), the possible triples are:
\[
\begin{array}{c|c}
 T & (h_0,a)\\ \hline
 1&(0,4),(2,2),(4,0)\\
 2&(-1,3),(1,1)\\
 3&(0,0).
\end{array}
\]

For \(T=1\), \(z\) has degree four and the other high vertices are cubic, all adjacent to \(z\). Together with the leaf this requires \(b\le4\), but \(b=2s\ge6\). For \(T=2\), uniqueness of the maximum forces \(z\) to have degree five, all other high vertices cubic and adjacent to \(z\). Hence \(b\le5\); moreover \(b=2s-1\ge5\), so \(e(H)\ge b-1\) implies \(h_0\ge b-2\ge3\), contradicting \(h_0\le1\). For \(T=3\), \(z\) has degree at least four (indeed at least five by uniqueness). Here \(h_0=0\) gives maximum degree at most two within \(H\), and \(a=0\) means there are no singleton low vertices. By the leaf restriction there are no low-pair neighbors of \(z\), either. Its degree is therefore at most three including the leaf, contradiction.

Thus every possibility has failed and \(h(6t+3,5)\ge7t+5\) for \(t\ge2\).

## 2. Upper bound for large orders

Use the nine-vertex twelve-edge block \(J\) consisting of two disjoint triangles \(a_1a_2a_3\), \(b_1b_2b_3\), joined by three internally disjoint paths \(a_i,p_i,b_i\) of length two, \(1\le i\le3\). All triangle vertices are cubic and all other vertices have degree two. An increasing path uses at most one low vertex followed by at most three high vertices of a single triangle, and so is of order at most four.

Every insertion within \(J\) creates an increasing five-vertex path:

* For triangle vertices \(u,v\) in different triangles, start at the low neighbor of one of the two unchanged vertices in the triangle of \(u\), traverse its three vertices ending at \(u\), then append \(v\). The degrees are \(2,3,3,4,4\).
* For a low vertex \(p_i\) and nonadjacent high vertex \(v\), traverse all three vertices of the triangle opposite \(v\), ending at the owner of \(p_i\) there. Append \(p_i,v\). The degrees are \(3,3,3,3,4\).
* For two different low vertices \(p_i,p_j\), traverse all three vertices of a triangle ending at an owner of \(p_i\), then append \(p_i,p_j\). Their degrees are all three.

Use this block together with copies of the usual six-cycle with a diameter \(F\) (six vertices, seven edges), as in the earlier proofs. Inserting an edge between \(J\) and \(F\) either is handled by the endpoint property of \(F\) (a raised low point produces an order-five path in \(F\), and a raised cubic point has an order-four increasing path ending there), or the \(J\) endpoint is low and the \(F\) endpoint cubic. In the latter case traverse a triangle of \(J\) ending at the owner of the raised low vertex, then the low vertex and finally the raised \(F\) endpoint, with degrees \(3,3,3,3,4\). Thus the union is saturated.

For \(n=6t+3=9+6(t-1)\), the resulting edge count is \(12+7(t-1)=7t+5\). This attains the lower bound when \(t\ge2\).

## 3. The exceptional order nine

For \(n=9\), the original lower bound is eleven. Define a nine-vertex eleven-edge block \(L\) with high vertices \(a,z,b\) forming a path \(a-z-b\), two internally disjoint length-three paths \(a,x_1,y_1,b\), \(a,x_2,y_2,b\), and a triangle \(z,p,q,z\). Its degrees are \(d(z)=4\), \(d(a)=d(b)=3\) and six low vertices of degree two. The induced low graph consists of the pairs \(x_i,y_i\) and \(p,q\). An increasing path uses at most two low vertices, one cubic vertex and the center, so is free.

The following insertion checks, up to the evident symmetries, prove saturation. In the last line, “long low” denotes one of \(x_i,y_i\), with mate its low neighbor and owner its cubic neighbor.
| Added nonedge | Increasing path after insertion |
|---|---|
| \(ab\) | \(y_1,x_1,a,z,b\) |
| \(zx_1\) | \(y_2,x_2,a,x_1,z\) |
| \(ay_1\) | \(x_2,y_2,b,y_1,a\) |
| \(ap\) | \(x_1,y_1,b,z,a\) |
| \(px_1\) | \(y_2,x_2,a,x_1,p\) |
| distinct nonadjacent long lows \(x,y\) | \(x^*,x,y,\operatorname{owner}(y),z\) |

These exhaust all nonedges; the displayed paths have weakly increasing degrees. Hence \(h(9,5)=11\). Finally \(h(3,5)=3\), since when the order is less than five saturation is possible only for the complete graph.

This completes residue three. The lower-bound argument is structural for arbitrary order, and the upper bounds have explicit finite insertion certificates rather than an exhaustive search.
