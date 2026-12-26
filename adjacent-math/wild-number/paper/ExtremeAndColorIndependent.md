# Extreme wild numbers and color-independence classification (Questions 7.1 and 7.2)

Source: Anders–Foster-Greenwood–Garcia–Krawzik, [The wild number of an edge-colored graph](https://arxiv.org/pdf/2508.06711#page=21), Questions 7.1 and 7.2. We answer both by exact combinatorial criteria. In Question 7.2 the only connected simple graphs for which the wild number depends just on the graph order and the number of colors, regardless of the surjective edge-coloring, are trees and cycles. We also give the loopless multigraph extension.

Let \(G=(V,E)\) be a connected loopless graph, with nonempty color classes \(E_1,\ldots,E_\ell\). A wild set \(W\subset E\) is color-connecting if every \((V,E_i\cup W)\) is connected; the wild number is the least cardinality of such a set. Write \(G_i=(V,E_i)\) and \(\kappa_i\) for its number of components.

## 1. Exact extreme criteria (Question 7.1)

The following characterizes \(\operatorname{wld}(G)=1\):
- at least one \(G_i\) is disconnected;
- every \(G_i\) has at most two components;
- an edge of \(G\) crosses the cut between the two components of every disconnected \(G_i\).

Indeed a single wild edge can reduce the component count of any one color by at most one, and in the two-component case it succeeds exactly when its endpoints are separated by that component cut. Conversely an edge satisfying the third condition connects every disconnected color, while the first condition rules out wild number zero.

For the other extreme let a bond mean an edge cut \(\partial A\) where both nonempty induced sides \(G[A]\) and \(G[V\setminus A]\) are connected. Then, for \(n=|V|\ge2\),
\[
 \boxed{\operatorname{wld}(G)=n-1
       \iff\text{every bond misses at least one of the used colors}.}
\]
If a bond contains every color, choose spanning trees in its two sides and make their union wild. There are \(n-2\) wild edges; each color has an edge across, so it becomes connected. Conversely, suppose the wild number is at most \(n-2\). A minimum wild set \(W\) is a forest: removing an edge on a cycle in \(W\) preserves its components and hence connectivity after adjoining each color. Extend \(W\) to a spanning tree of \(G\) and remove any tree edge not in \(W\). Its two sides are both connected in \(G\) and \(W\) does not cross their bond; since every \(E_i\cup W\) is connected, every color crosses this bond. This proves the equivalence, including the \(n=2\) case.

This also gives the more general exact graph partition formula
\[
 \operatorname{wld}(G)=n-\max_{\mathcal P}|\mathcal P|,
\]
where the maximum is over partitions \(\mathcal P\) of the vertex set into nonempty connected induced blocks such that, for each used color and every nonempty proper union of blocks, some edge of that color crosses the corresponding cut. In one direction take the components of a minimum wild forest; in the other take the union of spanning trees of the blocks, and connectivity of the color quotient graphs follows from the crossing condition.

## 2. Which uncolored graphs have color-independent wild number?

For two colors red and blue the exact expression is
\[
 \operatorname{wld}(G)=\kappa_{\rm red}+\kappa_{\rm blue}-2.
 \tag{1}
\]
Indeed red wild edges have no effect on red connectivity; at least \(\kappa_{\rm blue}-1\) are needed to connect the blue components. The quotient by blue components is connected using the red edges because the original graph is connected, so that many red edges suffice (choose a spanning tree of the quotient). Symmetrically exactly \(\kappa_{\rm red}-1\) blue edges suffice and are necessary for red. Taking the union gives (1).

Now assume \(G\) is simple. If the cycle rank \(\beta=|E|-n+1\ge2\), choose a spanning tree \(T\) and distinct non-tree edges \(e,f\). First color only \(e\) red, all others blue. The red graph has \(n-1\) components and the blue graph contains \(T\), so the wild number is \(n-2\). Instead color only \(e,f\) red, all others blue. The two distinct simple edges form a forest, the red graph has \(n-2\) components, and again blue contains \(T\); the wild number is \(n-3\). Thus even with two used colors the value varies.

If \(\beta=1\) but the graph is not a cycle, it contains both a bridge \(b\) and a nonbridge edge \(e\). Coloring only \(e\) red gives value \(n-2\) by (1); coloring only \(b\) red gives \(n-1\), because blue now has two components. Again the value varies.

The only remaining connected simple graphs are trees and cycles, whose color-independence was established in the source. For completeness, the formulas are elementary. In a tree each edge is a bridge: when at least two colors are used, every edge must be wild to connect all colors, hence \(n-1\); for one color the wild number is zero. In a cycle, a color \(i\) connects if and only if at most one edge outside its color class remains nonwild. With at least two colors, the set of nonwild edges has size at most two: for any \(i\) it contains at most one edge whose color is not \(i\), and if it has two edges they must have distinct colors. If exactly two colors occur, leave one edge of each color nonwild, giving \(n-2\). If at least three colors occur, leaving two nonwild edges means any third color has two missing edges, violating connectivity; leaving one works, giving \(n-1\). The one-color value is zero. This proves the asserted complete classification for simple graphs.

**Loopless multigraphs.** There is one additional family: two vertices joined by any number of parallel edges (each used color is already connected, so wild number zero). Otherwise for \(n\ge3\) and cycle rank at least two, if there is a bridge, color only the bridge versus only a nonbridge edge as above to produce variation. In the bridgeless case choose a spanning tree. If it has two nonparallel non-tree edges, use the two red-forest colorings above, which work unchanged. If all its non-tree edges are parallel to one pair \(u,v\), every tree edge outside the \(u,v\) path is a bridge; so the tree is that path, which has length at least two as \(n\ge3\). Replace one of its edges by one non-tree \(uv\) edge, obtaining a new spanning tree whose non-tree edges include the removed path edge and another \(uv\) copy, now nonparallel. This gives the desired variation. Cycle rank zero or one behaves just as before (a two-edge digon counts as a cycle). This completes the loopless multigraph classification as well. Self-loops are not needed for either original extreme criterion or this loopless classification.

These results answer Questions 7.1 and 7.2 without enumerating colorings or graphs. Independent mathematical checking completed; external review pending.
