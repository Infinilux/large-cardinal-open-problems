# Exact 5-DM-saturation in the residue class 4 modulo 6

**Theorem.** For every integer \(t\ge0\),
\[
h(6t+4,5)=7t+6.
\]
This settles a second missing residue class in Randjelović's [§5](https://arxiv.org/pdf/2612.26514#page=12), alongside the [residue-five result](ResidueFive.md). We use the structural notation and established lemmas of Davoodi and the previous calculation, as recalled below.

For \(t=0\), every four-vertex graph is 5-DM-free, so only \(K_4\) is saturated (no nonedges), with six edges. Suppose henceforth \(t\ge1\).

## Lower bound

The known lower bound is \(\lceil7n/6\rceil=7t+5\). Suppose a saturated graph \(G\) attains that value, and put \(s=e(G)-n=t+1\). With \(B\) its high vertices (degree at least three), \(b=|B|\), \(H=G[B]\), \(\ell\) the number of leaves, \(a\) the number of singleton degree-two components, \(T=\sum_{v\in B}(d_G(v)-3)=2s+\ell-b\), and \(h_0=2e(H)-b\), the same incidence count gives
\[
6s-n=2T+h_0+a-3\ell=2.
\tag{1}
\]
The structural lemmas give \(\ell\le1\), \(H\) has at most one isolated vertex, \(h_0\ge-1\), \(h_0\equiv\ell-T\pmod2\), and the degree-two components are singletons or pairs. A leaf's unique neighbor is the unique maximum-degree vertex \(z\), of degree at least four, and no low pair is incident with \(z\). We also use the fact that two deficient local maxima (local maxima at which no increasing four-vertex path ends) must be adjacent: otherwise inserting their edge can only create a new increasing path ending with that edge, of order at most four (Davoodi, Lemma 2.1).

### Case \(\ell=0\)

The allowable triples \((T,h_0,a)\) in (1) are
\[
(0,0,2),\ (0,2,0),\ (1,-1,1).
\]

First consider \(T=0,h_0=2,a=0\). Every high vertex is cubic. Any endpoint of a three-vertex path of \(H\) cannot have a degree-two neighbor: since there are no low singletons, the low neighbor and its mate followed by that path would give a forbidden increasing five-vertex path. Thus such an endpoint has degree three within \(H\).

A component of \(H\) of order at least three cannot contain a vertex of degree one, since the neighbor of that vertex has another neighbor, making it the endpoint of a three-vertex path. Nor can it contain a degree-two vertex \(v\): if either neighbor of \(v\) has another neighbor, \(v\) is an endpoint of such a path; if both neighbors have no other neighbor, they are degree-one vertices in this component, already ruled out. Therefore every component of order at least three is cubic. A connected cubic graph with more than four vertices contains a five-vertex path: if its longest path has four vertices, each endpoint is adjacent to all the other three vertices of that path. Consequently every vertex of the path can be an endpoint of a four-vertex path on the same set of vertices (reorder using the endpoint adjacencies). Connectedness and any vertex outside this set give an edge to the set, and hence a path of order five. A longest path cannot have fewer than four vertices because of minimum degree three. Thus a cubic component of \(H\) must be \(K_4\), since all its degrees in \(G\) are three. The components of \(H\) are therefore isolated vertices (at most one), edges and copies of \(K_4\). Their respective contributions to \(h_0\) are \(-1,0,8\), so \(h_0=2\) is impossible.

Next consider \(T=0,h_0=0,a=2\). The high graph \(H\) is a matching, or a three-vertex path together with one isolated vertex and some matching edges. In the matching case, a cubic vertex cannot have one singleton low neighbor and one low-pair neighbor: the mixed-singleton/pair insertion argument of [the residue-five case](ResidueFive.md#no-leaf--ell0) applies verbatim, inserting an edge from the low-pair endpoint to the cubic vertex's matching mate. For clarity, after insertion the affected high triangle has degrees \(3,3,4\); its two degree-three vertices each have only a singleton remaining low neighbor, so a three-high-vertex increasing path has at most one low predecessor, and any two-high-vertex path at most two low predecessors. No increasing path of order five is produced.

There are exactly two low singletons \(p,q\), hence exactly four singleton-to-high incidences. Without the mixed type, these incidences occur on exactly two cubic vertices \(u,v\), each adjacent to both \(p,q\). If \(u,v\) form a matching edge, this gives an isolated four-vertex component \(K_4-pq\), which is not saturated: adding \(pq\) produces no order-five path there or in another component. If they do not form a matching edge, their distinct mates \(u',v'\) in \(H\) are deficient local maxima: an order-four increasing path ending at one of these mates would need to enter both endpoints of its matching edge from a low pair attached to \(u\) or \(v\), which have only the two low singletons. These two deficient maxima are not adjacent, contradiction.

In the three-vertex path case, each path endpoint needs two low neighbors, and both must be singletons (otherwise a low pair followed by the high three-vertex path is forbidden). Thus \(p,q\) both join the two ends of the high path. Its middle vertex is a deficient local maximum: entering it directly from low vertices gives at most three vertices, while entering it via either end of the high path gives at most one low predecessor. The isolated vertex of \(H\) is also deficient, and these two local maxima are not adjacent. This is impossible.

Lastly \(T=1,h_0=-1,a=1\) means that \(H\) is a matching and one isolated vertex, with unique degree-four vertex \(z\) in \(G\). If the isolated vertex \(w\) is not \(z\), insert \(wz\). Both are local maxima, so the only possible new increasing path must end with the edge \(wz\), and \(w\) has at most two low predecessors. This fails saturation. If \(w=z\), the one low singleton has at least one cubic neighbor in a matching edge (its two neighbors are distinct). That cubic vertex has a second low neighbor, necessarily the endpoint of a low pair. Insert the edge from this endpoint to its cubic owner's matching mate. The same mixed-singleton/pair argument applies, as the degree-four isolated vertex \(z\) is a different high component and no high edge to it has been added. This again fails saturation.

### Case \(\ell=1\)

Let \(w\) be the leaf, with unique old neighbor and maximum-degree vertex \(z\). As in the residue-five proof, no other local maximum is possible: inserting an edge from \(w\) to one would create no new increasing step on old edges, and a path using the new edge can only start at the raised leaf and terminate at the raised local maximum. Thus every cubic vertex must neighbor \(z\) if \(z\) is the only higher-degree vertex. Since \(T\ge1\), the remaining possibilities from (1) and parity are
\[
(T,h_0,a)=(1,0,3),\ (1,2,1),\ (2,-1,2),\ (2,1,0).
\]

For \(T=1\), \(z\) has degree four and every other high vertex is cubic, all adjacent to \(z\). With \(b=2s\ge4\) and \(z\) adjacent to the leaf, this forces \(b=4\), and \(h_0\ge b-2=2\). Hence only \(h_0=2,a=1\) remains. The high graph is then the three-leaf star about \(z\), and \(z\) has no low neighbor. Since there are \(n-5\ge5\) degree-two vertices and only one singleton, a low pair exists. Insert an edge from the leaf \(w\) to a pair endpoint \(x\) with cubic owner \(v\). As in the star case of the residue-five proof, the new degrees are \(d(w)=2,d(x)=3\). An increasing path using \(wx\) must start \(w,x\) and can continue only via \(v,z\), length at most four. A new increasing path avoiding \(wx\) must use the new comparison \(v\to x\) on an old edge and ends at \(x\); its prefix before \(v\) has at most two low predecessors because \(z\) has larger degree. This also has length at most four, a contradiction.

For \(T=2\), uniqueness of the maximum forces the unique higher-degree vertex \(z\) to have degree five, all others in \(B\) cubic and adjacent to \(z\). Now \(b=2s-1\ge3\), so \(h_0\ge b-2\ge1\). Only \(h_0=1,a=0\) remains, forcing \(b=3\). But \(z\) cannot have any low-pair neighbor and there are no singletons; its at most two high neighbors and the leaf cannot give it degree five.

All cases fail. Therefore \(h(6t+4,5)\ge7t+6\).

## Upper bound

Take \(K_4\) together with \(t\) disjoint copies of the six-cycle with a diameter \(F\) from the residue-five note. Both kinds of block are 5-DM-free, and repeated copies of \(F\) form a saturated graph. An insertion between \(K_4\) and \(F\) raises the degree of the \(K_4\) endpoint from three to four. If the \(F\) endpoint is low, its raised degree already creates a five-vertex increasing path within \(F\); if it is cubic, a four-vertex increasing path ending there extends along the new edge to the raised \(K_4\) vertex. There are no missing edges within \(K_4\). This proves saturation and the edge count is \(6+7t\), attaining the lower bound.

The exact formula is now established for every order congruent to four modulo six. The cases congruent to two or three and the general asymptotic problem are not resolved here.
