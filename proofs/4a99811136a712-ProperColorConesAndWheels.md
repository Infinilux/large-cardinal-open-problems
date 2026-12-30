# Wild numbers of properly edge-colored cones over forests and cycles

Source: Anders et al., [The wild number of an edge-colored graph](https://arxiv.org/abs/2508.06711), Q7.3 asks what structural characteristics determine wild numbers under proper edge-coloring. These are exact graph families, not a full classification for all properly colored graphs. Paper proof, external review pending.

Let G be a cone over a graph H on n>=1 vertices, obtained by adding a hub adjacent to all H vertices. Give G a surjective proper edge-coloring with l colors; then l>=n because all n spokes differ. We establish the following:

* If H is a tree, w(G)=n−1 for l=n, and w(G)=n for l>n.
* If H is a disconnected forest, w(G)=n for every l>=n.
* If H is a cycle C_n, n>=3, w(G)=n−1 for l=n, and w(G)=n for l>n.

The value therefore depends only on n,l within each class (and whether the forest is connected).

Recall the [extreme criterion](ExtremeAndColorIndependent.md): w(G)<|V(G)|−1 iff some bond (cut with both sides connected) has every color, in which case the union of spanning trees on both sides is a wild set of size |V|−2. A wild set with <=|V|−3 edges leaves at least three contracted components, so every color needs at least two crossing edges; a wild edge itself contributes no crossing edge to its original color. In particular if a singleton color exists, at least |V|−2 wild edges are needed. Generally a spanning tree gives w(G)<=|V|−1.

## Cones over forests

The graph has at most 2n−1 edges, so l>=n forces a singleton color. This yields lower bound n−1. If H is connected and l=n, the hub cut is colorful and H itself is a wild spanning tree on the rim, achieving n−1.

For any bond choose the side A not containing the hub; H[A] is connected. It lies inside one tree component T of H (unless n=1, immediately covered). Every component of T-A has exactly one edge to A (otherwise a cycle). Thus the number of cut edges is |A|+|δ_T(A)|<=|T|, even when A=T. If H is connected and l>n no bond has all colors. If H is disconnected the same holds even when l=n because |T|<n. The extreme criterion gives all remaining asserted values.

## Cones over a cycle (wheels)

There are exactly 2n edges. If l>n or a singleton color exists, lower bound n−1 follows. In the other case l=n and every color has two edges. A wild set of size <=n−2 would leave at least three contracted components, requiring at least two crossing edges of every color; the original color of any nonempty wild edge has at most one remaining crossing edge. The empty set cannot work either since two edges cannot connect n+1>=4 vertices. Hence again w(G)>=n−1. For l=n, the hub cut is colorful and a spanning path on the cycle realizes n−1.

If l>n, the connected side A of any bond not containing the hub is either the entire cycle (n cut edges), or a contiguous proper segment (|A| spokes plus two cycle crossings). A colorful bond in the latter case needs |A|>=n−1, hence |A|=n−1. Write x for the only omitted rim vertex. The spoke hx is outside the cut; its color does not appear on other spokes by properness, nor on either of the crossing rim edges incident to x, again by properness. Thus the cut omits that color. There is no colorful bond and w(G)=n.

These formulas include all fans and wheels, with every proper surjective coloring and no search over colorings.
