# Packing total coloring always needs an additional color

**Literature audit pending:** the WRS archive [20 December 2026, WRS-P010977](https://worldresearchstate.com/research/browse/2026-12/21/) lists an earlier report titled *A strict gap between vertex and total packing chromatic numbers*. Its individual page was not accessible in the initial check; provisionally exclude this question from new-result counts until its scope is confirmed. The proof below was independently derived.

Source: Ferme–Mesarič Štesl, [On packing total coloring](https://arxiv.org/abs/2508.08691), §5 first open question. The answer is no: no connected graph containing an edge has equal packing chromatic and packing total chromatic numbers. In fact the uniform bound

    χ_ρ(G) <= χ''_ρ(G)−1

holds for every graph containing an edge. Paper proof, external review pending.

First assume there are no isolated vertices. Let c be any packing coloring of the total graph T(G), using colors 1,...,k. For each vertex v of G choose an element A_v of T(G) as follows: if c(v)>=2, take A_v=v; if c(v)=1, take any edge of G incident to v. In the latter case c(A_v)>=2 because v and its incident edge are adjacent in the total graph.

The choices A_v are pairwise distinct. Vertices that choose themselves are distinct from one another and from any edge choices. Vertices with total color 1 are independent in G, so an edge cannot be incident to two vertices choosing incident edges (that would make the two vertices adjacent with the same color). Hence no two choices coincide.

For any two distinct vertices u,v we have

    d_{T(G)}(A_u,A_v) <= d_G(u,v)+1

when u,v lie in the same component. Indeed for vertex/vertex choices use a shortest vertex path. For vertex/edge choices follow the vertex path and take at most one additional step to the chosen incident edge. For edge/edge choices use the edges of a shortest u-v path as a line-graph walk, with at most one step from A_u to its first edge and at most one step from its last edge to A_v. A shortest path of length d has d edges, yielding at most (d−1)+2=d+1 steps, even if a chosen edge is already in the path.

Now define a vertex coloring c'(v)=c(A_v)−1. If c'(u)=c'(v)=j, their distinct chosen elements had total color j+1, so total-graph distance >=j+2. The distance bound implies d_G(u,v)>=j+1, exactly the packing condition for vertex color j. Vertices in different components have infinite distance. Thus c' is a packing coloring using at most k−1 colors.

If G has isolated vertices, color them 1 and apply the construction to all other components; if G has any edge then k>=3, so the isolated vertices do not raise the color count beyond k−1. Taking an optimal total coloring proves the bound. Equality of the two invariants is possible only for nonempty edgeless graphs, which have both equal to one.
