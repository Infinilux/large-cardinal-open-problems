# Exact interaction of edge covers with color-connecting wild sets

Source: Anders et al., [arXiv:2508.06711](https://arxiv.org/abs/2508.06711), Question 7.8. A vertex covering of edges here means an edge cover (every vertex incident to a selected edge). Work with connected loopless finite graphs on at least two vertices and fixed nonempty palette. Paper proof, external review pending.

Write W for an edge set that when colored wild connects each color on the full vertex set.

## When must wild sets cover every vertex?

For an individual vertex v there exists a wild set not covering v iff every component K of G-v has an edge of every color from v to K.

Necessity: W avoids all edges incident to v. For each color i, connectivity of G_i union W forces an i-colored edge from v into every such component (no other edges leave it). Sufficiency: select W=E(G-v), which makes all components internally connected in every color. The assumed colored edges to v connect them all in every color. Thus every wild set is an edge cover iff for each vertex v some component K of G-v lacks an edge of some color to v.

In a proper edge coloring this criterion reduces to the statement that every vertex is either a cut vertex or misses at least one color on its incident edges. Indeed a non-cut vertex has just one component to connect, and a cut vertex cannot have each color into multiple components under properness.

## When are all edge covers wild?

Every edge cover is a wild set iff each nontrivial vertex cut (A,V-A) for which both induced sides have no isolated vertices contains an edge of each color.

Necessity: otherwise E(G[A]) union E(G[V-A]) is an edge cover which fails the missing color's connectivity. Sufficiency: if an edge cover W is not wild, take a nontrivial component A of G_i union W for a disconnected color i. No W edge crosses the cut, so edge-covering forces both induced sides to have no isolated vertices. But no i-edge crosses either, contrary to the cut condition.

These two explicit graph-only criteria completely characterize inclusion in either direction and hence equality of the two classes of edge sets. If both hold, ideal wild sets are exactly minimum edge covers and w(G)=|V|-ν(G), by the standard matching/edge-cover identity.

## Individual edge covers and ideality

For any given edge cover W, contract its connected components. It is wild iff each color is connected in the quotient (equivalently every union cut of components has every color). By the [optimal partition theorem](ContractionAndPartition.md) it is ideal iff it is a forest and the number of its components is maximum among connected-block partitions satisfying that cut condition. A wild set is a covering iff its component partition has no singleton block. In particular an ideal wild covering exists iff a maximum admissible partition with no singleton exists; every ideal wild set is a covering iff all maximum admissible partitions lack singleton blocks.

If only the first universal criterion is known, w(G)>=|V|-ν(G), with equality iff at least one minimum edge cover is wild. These statements answer the individual and universal interactions without assuming that edge-cover minimality alone implies wild optimality.
