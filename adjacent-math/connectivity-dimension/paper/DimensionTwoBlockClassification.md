# Dimension two: complete multi-block classification, and a further single-block class

**Literature audit:** Zixuan He, [WRS-P010970-v1, 20 December 2026](https://worldresearchstate.com/research/papers/WRS-P010970/v/1/), already addresses dimension two via a two-root min-cut criterion and multi-block constructions. We retain the independent structural arguments below without treating them as a new solution of OP1.

Source: Gottwald–Hofmann [arXiv:2508.09336](https://arxiv.org/abs/2508.09336), Open Problem 1 (cdim=2). This is partial progress toward the original full classification: all connected graphs with at least two blocks are classified, while the arbitrary single 2-connected block case is left open. Also covers all maximally locally connected graphs and describes the disconnected reduction.

Use the sharp block bound in [SharpBlockLowerBound](SharpBlockLowerBound.md): a connected graph with dimension two has at most three blocks.

## Anchored nontrivial blocks

For k>=3, define an anchored block B at vertex v as a graph of order k in which two universal vertices w,z are joined to a disconnected antiregular graph H on k−2 vertices, with v one of its two vertices of repeated degree (for H a singleton designate that vertex). Here disconnected antiregular means degree multiset 0,1,...,j−2 with a single repeated value for order j>=2. These graphs are unique up to isomorphism with the repeated-degree vertices interchangeable: for j>=4 the zero degree vertex is unique since one vertex has degree j−2; after deleting it the universal vertex is unique since another vertex had degree 1. Delete both, reducing every remaining degree by one and obtaining the same property at order j−2. The j=2 and j=3 graphs are respectively two isolated vertices and K2 disjoint union one isolated vertex, with twins for the repeated value. The induction and its reverse prove uniqueness and the twin claim.

**Anchor condition.** A 2-connected graph B of order k with designated v admits a vertex w≠v such that the values κ(w,x) for x∈B minus {w,v} are all distinct iff it is an anchored block at v.

Necessity: there are k−2 such values, all in {2,...,k−1}, hence they exhaust that interval. At some z distinct from w,v the value is k−1, forcing w and z to be universal. For any x≠w, κ(w,x)=deg_B(x), since the direct edge and every other neighbor of x give internally disjoint paths to the universal w; the reverse bound is degree. Delete w,z. The remaining graph H has j=k−2 vertices including v, and the degrees on H-v exhaust {0,...,j−2}, so H is disconnected and has exactly the described degree multiset (for j=1 the set is empty). Conversely for the anchored pattern, choose a universal w: the distinct degrees for the remaining vertices other than v are exactly the required interval. This proves the condition.

## Connected graphs with two or three blocks

Two bridge blocks give P3, dimension two. With one bridge and one nontrivial block B, the graph is B with a leaf appended. It has dimension two iff B has dimension two: a resolving pair cannot contain the leaf, because then at most one landmark inside B remains and there are |B|−1 unselected B vertices with only |B|−2 available connectivity values to that landmark (all leaf coordinates 1). If both landmarks are in B they must resolve B; conversely such a pair also separates the appended leaf whose representation is all ones, unlike the vertices of B.

With two nontrivial blocks, they meet at a cut vertex v. Each block needs a landmark in its private vertices B-v: with no such landmark, its private vertices have all coordinates 1 except possibly the one at v, which cannot distinguish |B|−1 vertices using only |B|−2 values. Thus a resolving pair has one private landmark in each block. In each block the anchor condition at v is necessary. Conversely for two anchored blocks sharing v, choose their respective universal private landmarks. All private unselected vertices distinguish themselves within their single nontrivial coordinate, and are separated between blocks by that coordinate's location. The shared cut vertex has two nontrivial coordinates and is distinct from all private ones. Therefore this is exactly the two-nontrivial-block classification.

For three blocks, equality in the sharp-bound proof with d=2 and b=3 forces m=d=2, t=m, p=2, c=1 and q=1 in that paper's notation: m=d follows from b<=d+m/2; t=m from p<=m+t/2−c; c>=1 and p>=c then force c=1 (if c>=2 then p<=1); t=2 gives two active tight-light blocks, with no other active blocks. Each has one private distinct landmark and exactly one nonlandmark connector, so they meet in a single such cut vertex v. The sole inactive block must connect the active component to exactly one all-ones nonlandmark, with no other outside vertices. In the contracted incidence tree it has degree two, hence is a bridge to that outside leaf. The anchor condition applies to each active block's private unselected vertices. Thus exactly two anchored blocks sharing their anchor and one appended leaf (attached anywhere in their union) give dimension two. Conversely the same resolving pair as above works with that one leaf.

No connected graph with more than three blocks can have dimension two. The case of one arbitrary nontrivial block remains separate, including the condition on B in the bridge-plus-block construction.

## Maximally locally connected graphs

Suppose every pair of distinct vertices satisfies κ(x,y)=min(d(x),d(y)), and let t be the number of distinct degree values, m_top the multiplicity of the largest degree. Then for connected graphs with at least two vertices

    cdim(G)=n−t+1_{m_top=1}.

Every pair of equal-degree vertices are connectivity twins, so at least all but one member of each degree class must be landmarks. If the top class contains at least two vertices, this choice includes a top-degree landmark; its coordinate distinguishes all different degrees of unselected vertices. If the top class is a singleton and exactly n−t landmarks are chosen, every class has one omitted representative, and every chosen landmark's degree is at most the second highest. All such landmark coordinates coincide on the omitted highest and second-highest vertices. Thus at least one more landmark is needed; adding the highest-degree vertex suffices. This yields an exact cdim=2 test within the class without assuming a threshold graph.

For disconnected graphs, the source's Lemma 1 gives component additivity and an isolated-vertex contribution max(i−1,0), where i counts isolates. Dimension two is precisely: three isolated vertices alone; one dimension-two nontrivial connected component and zero or one isolate; one K2 plus two isolates; or two K2 components and zero or one isolate. The one-block connected case noted above remains open in general.
