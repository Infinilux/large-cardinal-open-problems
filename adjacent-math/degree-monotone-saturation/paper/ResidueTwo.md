# Exact 5-DM-saturation in residue 2 modulo 6

**Theorem.** For degree-monotone saturation,
\[
h(2,5)=1,\qquad h(6t+2,5)=7t+4\quad(t\ge1).
\]
Together with the [residue-three](ResidueThree.md), [residue-four](ResidueFour.md) and [residue-five](ResidueFive.md) results, this settles the exact-value question for \(h(n,5)\) left open in Randjelović, [arXiv:2612.26514, §5](https://arxiv.org/pdf/2612.26514#page=12).

The proof uses the structural restrictions of Davoodi, [arXiv:2612.23384](https://arxiv.org/pdf/2612.23384), already recalled in the previous notes. We read degree-monotone paths in the direction of nondecreasing ambient degrees.

## 1. The lower bound

The result for \(n=2\) is immediate because a graph on fewer than five vertices is saturated only if it has no missing edge. Suppose \(n=6t+2\), \(t\ge1\). The known lower bound is \(7t+3=\lceil7n/6\rceil\). Assume for contradiction a saturated graph \(G\) has this edge count. Put \(s=e(G)-n=t+1\ge2\), \(B=V_{\ge3}(G)\), \(b=|B|\), \(H=G[B]\), \(\ell\) the number of leaves, and \(a\) the number of singleton degree-two components. With \(T=\sum_{v\in B}(d_G(v)-3)=2s+\ell-b\) and \(h_0=2e(H)-b\), the same incidence calculation gives
\[
6s-n=2T+h_0+a-3\ell=4.
\tag{1}
\]
Recall \(\ell\le1\), \(h_0\ge-1\), \(h_0\equiv\ell-T\pmod2\), at most one isolated vertex in \(H\), and low components of order one or two. A leaf (if present) is adjacent to the unique maximum \(z\), which has no low-pair neighbor. Two deficient local maxima must be adjacent, where deficient means that no increasing path of order four ends at the vertex.

The following insertion observations will be used repeatedly.

* If all high vertices are cubic, a high endpoint of a three-vertex path in \(H\) cannot have a low-pair neighbor: that pair followed by the three high vertices would form a forbidden increasing path. In particular a degree-one high vertex of a component of order at least three needs two singleton low neighbors.
* If two cubic high vertices are paired in a matching component of \(H\), neither can have one low singleton neighbor and one low-pair neighbor. Indeed, insert the missing edge from that low-pair endpoint to the matching mate. The affected high triangle has degrees \(3,3,4\); both cubic vertices then have only singleton remaining low neighbors. A path using all three high vertices has at most one low predecessor, and one using at most two high vertices has at most two low predecessors. This insertion fails saturation.
* If \(z\) is the unique degree-four high vertex and \(p\) is a low-pair neighbor of \(z\), a cubic vertex \(v\) not adjacent to \(z\) cannot exist. Inserting \(pv\) would introduce no new increasing comparison on old edges: \(v\) is a local maximum and \(p\) remains below \(z\) and above its low mate. Every newly increasing path would end \(p,v\), preceded by at most the low mate, impossible.
* If \(z\) is isolated in \(H\), has degree at least four, and all its low neighbors belong to pairs, choose two nonadjacent low neighbors \(x,y\) (possible since the low graph is a matching). Inserting \(xy\) introduces no new comparisons on old edges. Any increasing path using it has at most one low predecessor and can continue only to \(z\), which is isolated in the high graph. Saturation fails.

### Case A: no leaf

The triples \((T,h_0,a)\) satisfying (1) and parity are
\[
(0,0,4),\ (0,2,2),\ (0,4,0),\ (1,-1,3),\ (1,1,1),\ (2,0,0).
\]

**A1. \(T=0,h_0=0,a=4\).** Here \(H\) is a perfect matching, or a three-vertex path with one isolated vertex and matching edges. In the latter case each end of the three-vertex path can have only singleton low neighbors; hence its middle vertex is deficient, as is the isolated vertex of \(H\), and these are nonadjacent. In the matching case the eight singleton-to-high incidences, by the second observation above, occur on exactly four distinct high vertices, each with two singleton neighbors. Their four distinct matching mates are deficient (a four-vertex increasing path ending at a matching mate would first need a low pair attached to its special matching partner, which has only singleton neighbors). These four vertices cannot be pairwise adjacent in a matching. Both alternatives are impossible.

**A2. \(T=0,h_0=4,a=0\).** With no low singletons, every component of \(H\) of order at least three must be cubic and hence must be \(K_4\): a degree-one vertex is a three-vertex path endpoint; a degree-two vertex either is such an endpoint, or both its neighbors have degree one, already impossible. A connected cubic component with more than four vertices has a five-vertex path (the longest-path argument in the residue-four proof), forbidden here. Thus \(h_0=8j-i\), where \(j\ge0\) counts the \(K_4\)'s and \(i\in\{0,1\}\) the isolated vertices. This cannot equal four.

**A3. \(T=0,h_0=2,a=2\).** Let \(i\in\{0,1\}\) be the number of isolated vertices of \(H\). The total contribution \(\sum(d_H(v)-1)\) from nonisolated vertices is \(h_0+i\le3\), and there are only four incidences of low singletons available. A component with at least three vertices and a leaf cannot contain a cycle: it would contain at least four vertices with at least as many edges as vertices, contributing at least four to that sum. A tree component with a degree-three vertex has at least three leaves, each needing two low singletons, which would require at least six incidences. A path component of order at least four has two leaves consuming all four singleton incidences, yet an internal degree-two vertex which is an endpoint of a three-vertex path (the second vertex along the path suffices) also needs a singleton. Thus the only possible component with a leaf and order at least three is a three-vertex path. It consumes all four singleton incidences. Any other component of order at least three would then have to be cubic by the argument in A2, contributing at least eight; impossible within the budget. But one three-vertex path with only edges and at most one isolated vertex gives \(h_0\le1\), not two.

Consequently every component of order at least three has minimum degree two within \(H\), and the contribution budget at most three forces precisely one triangle and one isolated vertex \(w\), with remaining components matching edges. Each triangle vertex needs exactly one singleton neighbor. Of the four singleton incidences, the remaining one cannot go to a matching endpoint (it would have the mixed-singleton/pair type excluded above), so it goes to \(w\). Thus one low singleton \(p\) joins two triangle vertices \(u,v\), and the other singleton \(q\) joins the third triangle vertex \(c\) to \(w\). Insert \(pc\). The new high component on \(u,v,p,c\) is a \(K_4\) with degrees \(3,3,3,4\). Only \(c\) has a remaining low neighbor (namely \(q\)), and \(c\) must be last in an increasing path through the high component, so no order-five increasing path arises. Other high components are unchanged. This contradicts saturation.

**A4. \(T=1,h_0=-1,a=3\).** There is a unique degree-four high vertex \(z\), and \(H\) is a matching plus an isolated vertex. That isolated vertex must be \(z\): if it is a cubic \(w\), inserting \(wz\) joins two local maxima, with the only possible new increasing path ending \(w,z\), preceded by at most two low vertices. If \(z\) is the isolated vertex, its four low neighbors include at least one low-pair endpoint \(p\), because there are only three low singletons. Since \(b=2s-1\ge3\), a cubic vertex \(v\) exists, and it is not adjacent to \(z\). The third insertion observation excludes this case.

**A5. \(T=1,h_0=1,a=1\).** Again \(z\) is uniquely of degree four. If there is any isolated high vertex, it must be \(z\), by the preceding local-maxima insertion. With at most one singleton, \(z\) would then have a low-pair neighbor and the third observation gives a contradiction. Thus there is no isolated vertex and \(H\) consists of one three-vertex path and matching edges (the total degree of \(H\) is \(b+1\)). The path must contain \(z\): otherwise its cubic endpoints each have two low neighbors, of which at least one belongs to a pair, and a low pair followed by that path would be forbidden. Moreover \(z\) must be the center: if it is an end, the other end is cubic and has a low-pair predecessor path, which followed by the high path toward \(z\) is forbidden.

The center \(z\) has two low neighbors, at least one belonging to a pair, so there can be no other matching component of \(H\) by the third observation. Necessarily \(b=3\), \(s=2\), \(n=8\). The unique singleton has two distinct high neighbors and hence at least one P3 endpoint \(v\) as a neighbor. At \(v\) its other low neighbor \(x\) belongs to a pair. Insert \(xz\). The new degrees of \(x,z\) are three and five. The only new increasing comparison on old edges is \(v\to x\). A path using it and avoiding the new edge ends at \(x\); any path using the new edge ends with \(x,z\). Prior to \(x\), a path can reach it via its mate (which has degree two and is now without a low neighbor), or via \(v\) preceded by at most its one singleton (its only remaining low neighbor, and its high neighbor \(z\) cannot precede \(v\)). Thus every new increasing path has order at most four, impossible.

**A6. \(T=2,h_0=0,a=0\).** The high graph is a matching or a three-vertex path plus an isolated vertex and matching edges. Any isolated cubic vertex is excluded by inserting an edge to a global maximum of degree at least four as above. If the isolated vertex has degree at least four, the fourth insertion observation excludes it, as all low components are pairs. Thus \(H\) is a matching.

Take a maximum-degree vertex \(z\), with matching mate \(w\). If \(d(w)<d(z)\), choose two nonadjacent low-pair endpoints \(x,y\) neighboring \(z\); these exist because \(z\) has at least three low neighbors. Inserting \(xy\) has no new increasing comparisons on old edges. A new path using the edge has at most one low predecessor and can continue from it only to \(z\), whose mate is smaller in degree; the order is at most four. Thus \(d(w)=d(z)\). Since \(T=2\), both \(z,w\) have degree four. Choose any low neighbor \(p\) of \(z\), and insert \(pw\). Their new degrees are three, five; neither endpoint introduces a new increasing comparison on old edges, and an increasing path using \(pw\) must end there, with at most the low mate preceding \(p\) (its owner \(z\) has degree four). Saturation fails.

### Case B: one leaf

Write \(w\) for the leaf adjacent to the unique maximum \(z\). There are no other local maxima: inserting an edge from \(w\) to another local maximum introduces no new comparisons on old edges, and any newly increasing path using that edge starts at the raised leaf and immediately ends at the raised local maximum. Consequently, whenever \(z\) is the only high vertex of degree greater than three, every cubic vertex is adjacent to \(z\).

Here \(T\ge1\), and the possibilities from (1) are:
\[
\begin{array}{c|l}
T&(h_0,a)\\ \hline
1&(0,5),(2,3),(4,1)\\
2&(-1,4),(1,2),(3,0)\\
3&(0,1)\\
4&(-1,0).
\end{array}
\]

**B1. T=1.** The maximum \(z\) has degree four, with all other high vertices cubic and adjacent to \(z\). Since it has the leaf neighbor, \(b\le4\). But \(b=2s\ge4\), so \(s=2,b=4,n=8\). The high graph has at least the three edges of the star and \(h_0\ge2\).

For \(h_0=2,a=3\), \(H\) is exactly the star and all three low vertices are singletons. Insert an edge from the leaf \(w\) to any other high vertex \(v\). After insertion, \(w\) has degree two and \(v,z\) both have degree four. The induced graph on degree-two vertices remains independent, and every increasing high-vertex path has at most three high vertices, since the high graph is still a star. No increasing path has order five.

For \(h_0=4,a=1\), the high graph is the star plus an edge between two leaves \(u,v\). Each of these two cubic vertices has only one low neighbor. It cannot be a low-pair endpoint, since the pair followed by the high path \(u,v,z\) (or \(v,u,z\)) would yield a forbidden path. Therefore both are adjacent to the unique low singleton. The third cubic vertex \(c\) has its two low neighbors forming a pair \(x,y\), so the triangle \(c,x,y\) is present. Insert \(xz\). The new degrees of \(x,z\) are three, five. The only new increasing comparison on old edges is \(c\to x\). A newly increasing path avoiding the inserted edge must end at \(x\), since its other neighbor is its low mate and \(c\) was already used. Every newly increasing path using \(xz\) must end \(x,z\); before \(x\) it can have at most \(y,c\), or the low mate alone, because \(c\)'s only old neighbors besides \(x,y\) are \(z\) of higher degree. Both alternatives give at most four vertices. Thus saturation fails.

**B2. T=2.** The unique maximum \(z\) must have degree five (two maxima of degree four are forbidden); all others in \(B\) are cubic, and all adjacent to \(z\). Because of the leaf, \(b\le5\). Moreover \(b=2s-1\), so \(s=3,b=5,n=14\) or \(s=2,b=3,n=8\). Also \(h_0\ge b-2\).

For \(b=5\), only \(h_0=3,a=0\) is possible, and \(H\) is exactly a four-leaf star centered at \(z\). All low components are pairs, and \(z\) has no low neighbor. Insert an edge from \(w\) to any low-pair endpoint \(x\), whose owner \(u\) is cubic. The only newly increasing old-edge comparison is \(u\to x\); a newly increasing path avoiding the new edge must end at \(x\) with at most two low points before \(u\), so length at most four. A path using the new edge must start \(w,x\), then can continue only via \(u,z\). Saturation fails.

For \(b=3\), \(h_0\ge1\). If \(h_0=3,a=0\), the degree-five vertex \(z\) has at most two high neighbors and the leaf, with no singleton and no pair neighbor, impossible. If \(h_0=1,a=2\), \(H\) is a path on three vertices and \(z\) is its center (it needs two high neighbors to attain degree five with one leaf and at most two singleton neighbors). The two low singletons must both be adjacent to \(z\). If both connect \(z\) to the same cubic endpoint \(u\), the other cubic endpoint \(v\) has both remaining neighbors in the sole degree-two pair \(x,y\), forming a triangle. Insert \(xz\); exactly as in B1, a newly increasing path using the new edge has at most \(y,v,x,z\), and one avoiding the new edge is even shorter. If instead one singleton connects \(z\) to each cubic endpoint, the remaining low pair joins those endpoints. Insert \(xz\) for one pair endpoint \(x\), with cubic owner \(u\). The new degrees of \(x,z\) are three and six. The only newly increasing old-edge comparison is \(u\to x\). A new path using \(xz\) must end there, and has at most one preceding mate or one singleton followed by \(u\) before \(x\); a new path avoiding \(xz\) ends at \(x\). Again no five-vertex increasing path is created.

**B3. T=3 or 4.** If \(T=3\), uniqueness of the maximum implies \(d(z)\ge5\). The only parameters are \(h_0=0,a=1\); then \(H\) is a matching or a three-vertex path with an isolated vertex and matching edges, and \(z\) has at most two high neighbors. It cannot have low-pair neighbors and has at most one singleton and the leaf, so its degree is at most four. If \(T=4\), the parameters \(h_0=-1,a=0\) force \(H\) a matching plus an isolated vertex; \(z\) has at most one high neighbor and the leaf, with no low neighbor at all, again impossible.

This concludes all cases of (1), proving \(h(6t+2,5)\ge7t+4\).

## 2. A sharp construction

Define the eight-vertex eleven-edge block \(J\) with high vertices \(z,a,b,c,d\), where \(z\) is adjacent to all four others and \(ab\) is an edge. Add the three two-edge paths \(a,p,c\), \(b,q,d\), and \(c,r,d\). Thus \(z\) has degree four; \(a,b,c,d\) have degree three; \(p,q,r\) have degree two. The induced low graph is independent, the cubic graph has only the edge \(ab\), and \(z\) is the final possible vertex. Therefore any increasing path has at most four vertices.

The simultaneous interchange \((a\,b)(c\,d)(p\,q)\) is a graph symmetry. All nonedges, up to this symmetry, and increasing paths after their insertion are:
| Added nonedge | Increasing five-vertex path | Degrees after insertion |
|---|---|---|
| \(zp\) | \(b,a,p,c,z\) | \(3,3,3,3,5\) |
| \(zr\) | \(p,c,r,d,z\) | \(2,3,3,3,5\) |
| \(ac\) | \(q,b,z,a,c\) | \(2,3,4,4,4\) |
| \(ad\) | \(p,c,z,a,d\) | \(2,3,4,4,4\) |
| \(aq\) | \(b,q,d,z,a\) | \(3,3,3,4,4\) |
| \(ar\) | \(c,r,d,z,a\) | \(3,3,3,4,4\) |
| \(cd\) | \(a,b,z,c,d\) | \(3,3,4,4,4\) |
| \(cq\) | \(a,b,q,d,z\) | \(3,3,3,3,4\) |
| \(pq\) | \(a,b,q,d,z\) | \(3,3,3,3,4\) |
| \(pr\) | \(a,p,c,r,d\) | \(3,3,3,3,3\) |

There are 17 nonedges, three fixed by the symmetry (\(zr,cd,pq\)), hence ten orbits, represented exactly in the table. This proves saturation. Moreover raising any low vertex by one, even with no new internal edge, creates an increasing five-vertex path inside the block: for \(p\) use \(b,a,p,c,z\), for \(q\) the symmetric path, for \(r\) use \(p,c,r,d,z\).

Take the disjoint union of \(J\) with \(t-1\) copies of the six-cycle with a diameter \(F\) (six vertices, seven edges). Insertion between two copies of \(F\) is already known to give saturation. Insertion between \(F\) and \(J\) either is handled by the endpoint property of \(F\) (its endpoint is low, or both endpoints are high with \(d_F\le d_J\)), or raises a low endpoint of \(J\) when the \(F\) endpoint is cubic. That latter case creates the internal five-vertex path just displayed. Thus the union is 5-DM-saturated, with \(6t+2\) vertices and \(11+7(t-1)=7t+4\) edges.

This attains the lower bound and completes the last residue class.
