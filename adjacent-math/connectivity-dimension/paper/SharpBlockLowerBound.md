# The sharp two-thirds lower bound for connectivity dimension

**Literature audit pending:** the WRS archive [20 December 2026, WRS-P010970](https://worldresearchstate.com/research/browse/2026-12/21/) lists *Connectivity dimension at the two extremes and a sharp block bound*. Its individual page was initially inaccessible. Provisionally exclude the question from new-result counts until comparison of the precise bound is possible. Below is an independent proof.

Source: Kurt Klement Gottwald and Tobias Hofmann, [The connectivity dimension of a graph](https://arxiv.org/abs/2508.09336), Open Problem 2. We close the gap between the source's lower bound 1/2 and its explicit example ratio 2/3.

**Theorem.** If G is a connected finite simple graph on at least two vertices with b(G) blocks, where a bridge counts as a two-vertex block, then cdim(G)>=ceil(2b(G)/3). The factor is optimal by the source's Example 18.

Let W be a connectivity resolving set of size d. A vertex v has representation (κ(v,w))_{w∈W}, where self-connectivity is infinity and κ for distinct vertices is the maximum number of internally vertex-disjoint paths. Distinct vertices in a connected graph have κ>=2 exactly when they share a nontrivial block (a 2-connected block with >=3 vertices). For distinct vertices within that block, κ is bounded by its order minus one, since a path cannot leave the block and return through the same articulation.

Call a nontrivial block active if it contains at least one landmark w∈W. Let p be the number of active blocks. The incidence graph with one node for each vertex and each block, joined at membership, is a tree (the block-cut tree with noncut vertices appended as leaves). Restrict to active block nodes and all their incident vertices; this is a forest with c components. Let m be the number of landmarks in this forest, let U be the set of nonlandmark vertices incident to at least two active blocks, and call every other nonlandmark in an active block private. For each active block B write w_B=|B∩W|, u_B=|B∩U|.

## Bound on active blocks

If w_B=1, write w for its unique landmark. Any private vertex v in B has κ(v,w)>=2 and all other landmark coordinates equal to 1 (v lies in no other active block). Its coordinate at w is in {2,...,|B|−1}. All private vertices must differ in that coordinate. If u_B=0 there are |B|−1 private vertices and only |B|−2 values, impossible. If u_B=1, exactly |B|−2 private vertices must fill all allowed values, including 2. In particular a given landmark w can be the sole landmark of at most one active block with u_B=1: two such blocks would have two distinct private vertices with identical global representations (value 2 at w and 1 elsewhere).

Partition active blocks into t blocks with w_B=1,u_B=1; l blocks with w_B=1,u_B>=2; and h with w_B>=2. Then p=t+l+h and t<=m. Delete private leaf vertices from the active forest. Its vertices are p block nodes, m landmark nodes and |U| connectors, still with c components. Therefore

    sum_B(w_B+u_B)=p+m+|U|−c.

We also have sum_B w_B>=p+h, sum_B u_B>=t+2l, and sum_B u_B>=2|U|. Subtracting p and rearranging,

    m−c >= h+sum_B u_B−|U|
          >= h+(t+2l)/2 = p−t/2.
    
So p <= m−c+t/2 <= 3m/2−c. This includes p=0 with c=m=0.

## Bound on inactive blocks

A nonlandmark vertex outside the active forest has every landmark coordinate equal to 1: sharing a nontrivial block with a landmark would place it in the forest. At most one such vertex exists by resolvability. The other outside vertices are exactly d−m landmarks.

Contract each of the c active forest components in the full incidence tree. The resulting tree has one part comprising the q=b(G)−p inactive block nodes, and another part of size at most c+d−m+1 (the contracted components and all outside vertices). Every inactive node has degree at least two: its block contains at least two vertices, and these cannot be in the same contracted component since that would have formed a cycle in the original incidence tree. A tree with q nodes on the first side, each degree >=2, and s on the second side has 2q<=q+s−1 and hence q<=s−1<=c+d−m.

Combining yields
    
    b(G)=p+q <= 3m/2−c + c+d−m = d+m/2 <= 3d/2.

Minimizing d over resolving sets proves the claimed ceil(2b/3) bound. The paper's triangle-chain-with-leaf family attains equality for multiples of three, giving exact infimum 2/3 for connected graphs. This uses only the elementary block decomposition and representation constraints; no finite enumeration. External review and Lean formalization pending.
