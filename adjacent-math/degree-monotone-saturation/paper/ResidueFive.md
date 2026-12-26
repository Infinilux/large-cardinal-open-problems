# Exact 5-degree-monotone saturation in the residue class 5 modulo 6

Let \(h(n,k)\) be the smallest number of edges in an \(n\)-vertex simple graph containing no degree-monotone path on \(k\) vertices, but such that inserting any missing edge creates such a path (with degrees evaluated after insertion).

This settles one of the four missing residue classes in §5 of Randjelović, [*On the saturation number for degree-monotone paths*](https://arxiv.org/pdf/2612.26514#page=12). We also use the independently established structural lemmas of Davoodi, [*Degree-monotone path saturation with bounded average degree*](https://arxiv.org/pdf/2612.23384), which gives \(h(n,5)\ge\lceil7n/6\rceil\) and the exact residues 0 and 1.

**Theorem.** For every integer \(t\ge1\),
\[
h(6t+5,5)=7t+7.
\]
This does not assert a formula for the remaining residues or the general limit problem.

## 1. Lower bound: eliminate the putative value \(7t+6\)

Let \(G\) be 5-DM-saturated, with \(n=6t+5\), \(t\ge1\), and assume \(e(G)=7t+6\). Write \(s=e(G)-n=t+1\), so \(6s-n=1\). Let \(B\) be its vertices of degree at least three, \(b=|B|\), \(H=G[B]\), \(\ell\) the number of leaves, and \(a\) the number of singleton components of the induced degree-two graph. Define
\[
T=\sum_{v\in B}(d_G(v)-3)=2s+\ell-b,\qquad
h_0=2e(H)-b .
\]
By Davoodi Lemma 2.2 and the argument in §3: \(\ell\le1\), there are no isolated vertices in \(G\), every component of the induced degree-two graph is a vertex or an edge, and \(H\) has at most one isolated vertex, so \(h_0\ge-1\). A leaf, when present, is adjacent to the unique maximum-degree vertex \(z\), which has degree at least four and has no neighbor belonging to a degree-two pair.

Each degree-two component has two incidences in \(B\), and their number is \(s+b-e(H)\), by the degree sum. Therefore the degree-two vertex count is twice this number minus \(a\). Substituting into the vertex count gives the identity
\[
6s-n=2T+h_0+a-3\ell=1.
\tag{1}
\]
Also \(h_0\equiv b\equiv\ell-T\pmod2\).

We use throughout these elementary insertion facts: if a nonedge is inserted, only the two endpoint degrees increase. Raising a local maximum cannot produce a new increasing step on its old edges. If no new increasing step on old edges is possible, every newly degree-monotone path uses the inserted edge. An increasing path cannot have any old neighbor after a raised local maximum.

### No leaf: \(\ell=0\)

Equation (1), nonnegativity of \(T,a\), \(h_0\ge-1\) and the parity relation leave two possibilities:
\[
(T,h_0,a)=(0,0,1)\quad\text{or}\quad(1,-1,0).
\]

In the first case every high vertex has degree three. With \(h_0=0\), \(H\) is either a perfect matching or a three-vertex path plus one isolated vertex and a matching. This follows by summing its degrees: all but possibly one vertex have degree at least one, and the total is \(b\).

A three-vertex path in \(H\) is impossible: either end of that path has two low neighbors, at least one of which belongs to a degree-two pair (there is only one singleton). Starting with that pair and continuing through the three high vertices gives an increasing path of order five before any insertion.

So \(H\) is a matching. The sole singleton low vertex has distinct high neighbors; take one of them \(u\). Because \(u\) is cubic and has one matching neighbor \(u'\), its other low neighbor \(x\) belongs to a degree-two pair. Insert the missing edge \(xu'\). The affected high component is the triangle \(u,x,u'\) of degrees \(3,3,4\). Each of \(u,x\) now has only one degree-two neighbor, itself a singleton in the remaining low graph: the old singleton at \(u\), or \(x\)'s old mate. Any increasing path using three high vertices in this triangle must end at \(u'\), and can have at most one preceding low vertex. Any increasing path using at most two high vertices has at most two low ones. Other high components are unchanged matching components. Hence no increasing path of order five is created, a contradiction.

In the second case \(H\) is a matching plus one isolated vertex \(w\); there is exactly one degree-four vertex \(z\), with all other high vertices cubic. If \(w\ne z\), insert \(wz\). Both were local maxima, and an increasing path using the new edge must end \(w,z\), since their new degrees are \(4,5\), and \(w\) has at most two preceding low vertices. Hence its order is at most four. If \(w=z\), all four neighbors of \(z\) are endpoints of degree-two pairs. Choose any two nonadjacent ones \(x,y\), which exist because low components are isolated edges, and insert \(xy\). Their degrees increase to three without introducing any new increasing comparisons on old edges. Any new increasing path using \(xy\) can only be preceded by the mate of its first endpoint and followed by \(z\), whose original high component is isolated. Its order is at most four. Again saturation fails.

### One leaf: \(\ell=1\)

Write \(w\) for the leaf, with unique old neighbor \(z\). Here \(T\ge1\) because \(z\) has degree at least four. Equation (1) and parity give exactly
\[
(T,h_0,a)=(1,0,2),\quad(1,2,0),\quad(2,-1,1).
\]

There can be no local maximum \(v\ne z\) in \(G\): inserting \(wv\) raises their degrees by one without creating a new increasing step on old edges, and an increasing path using \(wv\) would have to start at the raised leaf and end at the raised local maximum. Its order would be at most two. This contradicts saturation. In particular, every cubic high vertex other than \(z\) must neighbor \(z\) when \(z\) is the only vertex of greater degree.

For \(T=1\), \(z\) has degree four, all other high vertices are cubic, and \(b=2s\ge4\). With \(h_0=0\), \(e(H)=b/2\); since every other high vertex neighbors \(z\), this is at least \(b-1\), forcing \(b\le2\), impossible.

With \(T=1,h_0=2,a=0\), the absence of singleton low vertices and the leaf restriction imply that \(z\) has precisely three high neighbors (it cannot neighbor a low pair). Since every other high vertex neighbors \(z\), \(b=4\), and \(e(H)=(b+2)/2=3\), so \(H\) is the three-leaf star centered at \(z\). There are low pairs because \(n\ge11\). Take an endpoint \(x\) of any such pair, with cubic owner \(v\), and insert \(wx\). The new degrees are two for \(w\), three for \(x\). A path using the new edge has to start \(w,x\), and can then proceed via its cubic owner \(v\) to the maximum \(z\), at most four vertices. A newly increasing path not using the new edge must use the new old-edge comparison \(v\to x\), since all other old comparisons either remain unchanged or are lost. It then ends at \(x\); its prefix before \(v\) has at most two degree-two vertices, and cannot come from \(z\), of larger degree. Thus it also has order at most four, a contradiction.

Lastly \(T=2,h_0=-1,a=1\) forces \(z\) to have degree five (two degree-four vertices would contradict uniqueness of the maximum). The graph \(H\) is a matching plus an isolated vertex, so \(d_H(z)\le1\). However, besides the one leaf, \(z\)'s five neighbors contain at most the sole singleton low vertex and no pair endpoints, so it needs at least three high neighbors. This is impossible.

We have exhausted all cases of (1). The known lower bound \(\lceil7n/6\rceil=7t+6\) therefore improves to \(h(6t+5,5)\ge7t+7\).

## 2. Upper bound: an eleven-vertex block

Define \(J\) on vertices \(z,a,b,c,d,p,q,x_1,y_1,x_2,y_2\) by:
* \(z\) adjacent to \(a,b,c,d\);
* two length-two paths \(a,p,b\) and \(a,q,b\);
* two length-three paths \(c,x_1,y_1,d\) and \(c,x_2,y_2,d\).

There are 14 edges. The center \(z\) has degree four, \(a,b,c,d\) have degree three, and the other six vertices degree two. Increasing paths have at most two degree-two vertices, followed by at most one cubic vertex and then the center, thus at most four vertices.

We verify all possible insertions using the evident symmetries interchanging \(a,b\), interchanging \(c,d\) together with \(x_i,y_i\), and interchanging the two routes of either type. A “long low” vertex is one of \(x_i,y_i\); its mate is its degree-two neighbor on the same path, and its owner is its adjacent cubic vertex.

| Added nonedge (representatives or described cases) | Five-vertex increasing path in the new graph |
|---|---|
| two cubic vertices, at least one from \(a,b\) | pick an unchanged \(v\in\{c,d\}\), its adjacent long low \(l\), and an endpoint \(u\) of the added edge: \(l^*,l,v,z,u\) |
| \(cd\) | \(y_1,x_1,c,z,d\) |
| \(zp\) | \(q,a,p,b,z\) |
| \(zx_1\) | \(y_2,x_2,c,x_1,z\) |
| \(pc\) | \(q,a,p,c,z\) |
| \(x_1v\), cubic \(v\ne c\) | \(y_2,x_2,c,x_1,v\) |
| \(pq\) | \(a,p,q,b,z\) |
| two nonadjacent long lows \(x,y\) | \(x^*,x,y,\operatorname{owner}(y),z\) |
| short low \(p\), long low \(x\) | \(x^*,x,p,a,z\) |

The vertices listed are all distinct, the consecutive edges are present after the indicated insertion, and the degrees are weakly increasing. This exhausts the missing edges by type.

Let \(F\) be the six-cycle with a diameter, i.e. two cubic vertices adjacent by the diameter and joined by two internally disjoint length-three paths, all four internal vertices of degree two. The source papers prove that \(F\) and its disjoint repeated copies are 5-DM-saturated. In addition, if an insertion raises a degree-two vertex of \(F\), there is already an increasing path of order five in that block using old edges: for example label the pair paths \(u,l_1,l_2,v\), \(u,r_1,r_2,v\), and raise \(l_1\); use \(r_1,r_2,v,u,l_1\), of degrees \(2,2,3,3,3\). If instead an insertion raises a cubic vertex, a prefix of order four ending at it is available by taking a full low pair and the matching high edge.

Consider an insertion between a copy of \(F\) and \(J\). If the endpoint in \(F\) had degree at most that in \(J\), the preceding paths in \(F\) either already give order five or can be extended by the inserted edge to the higher or equal new degree of the \(J\) endpoint. The only other case is a cubic endpoint in \(F\) and a degree-two endpoint in \(J\). If the latter is long low, by symmetry \(x_1\), the path \(y_2,x_2,c,x_1\) followed by the raised cubic endpoint of \(F\) is increasing. If it is short low, by symmetry \(p\), raising \(p\) already gives the order-five path \(q,a,p,b,z\) inside \(J\) (degrees \(2,3,3,3,4\)).

Consequently the disjoint union of \(J\) and any number of copies of \(F\) is 5-DM-saturated. For \(n=6t+5\) use \(J\) plus \(t-1\) copies of \(F\). Its edge count is \(14+7(t-1)=7t+7\). Together with the lower bound this proves the theorem for every \(t\ge1\).

The proof of the construction is by the finite types of inserted edge, and the lower bound is structural for arbitrary order. Paper proof; external peer review and Lean verification pending.

## 3. The exceptional order five

For completeness, \(h(5,5)=9\). A degree-monotone Hamiltonian path is the only possible forbidden path at this order. The lower bound from Davoodi gives at least six edges.

If there are six edges, the counting identity (1) still applies, now with \(s=1\). All previous eliminations still hold except the subcase \((\ell,T,h_0,a)=(1,1,0,2)\), in which \(b=2\). In that case the two high vertices are \(z\) of degree four and \(v\) of degree three, adjacent to each other; the two singleton degree-two vertices \(p,q\) are both adjacent to \(z,v\), and the leaf \(w\) is adjacent to \(z\). Insert \(wp\). The two minimum-degree vertices \(w,q\) both have degree two and are nonadjacent. No degree-monotone Hamiltonian path is possible, so this graph is not saturated.

With seven edges, the complement has three edges. Its nontrivial components are, up to isomorphism, a triangle, a three-edge star, a four-vertex path, or a three-vertex path plus an edge. In the first three cases some missing edge can be inserted leaving exactly two adjacent missing edges: insert any triangle or star edge, or an end edge of the missing path. In the new graph the unique degree-two vertex neighbors only vertices of degree four, while other vertices have degree three; hence no increasing Hamiltonian path is possible. In the fourth case label the missing edges \(ab,bc,de\). The original graph already has the increasing path \(b,d,a,e,c\) of degrees \(2,3,3,3,3\), so is not free.

With eight edges, the two complement edges either are disjoint, say \(ab,cd\), or adjacent. For disjoint missing edges, \(a,c,b,d,e\) is already a degree-monotone Hamiltonian path (degrees \(3,3,3,3,4\)). For adjacent missing edges, inserting one leaves \(K_5\) minus one edge, which still has no degree-monotone Hamiltonian path. Thus no eight-edge graph is saturated.

The nine-edge graph \(K_5\) minus one edge is free because its two degree-three vertices are nonadjacent, and adding its sole missing edge produces \(K_5\) and therefore an increasing Hamiltonian path. This establishes the exceptional value.