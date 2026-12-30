# LinkStones on block graphs and clique/cycle-block graphs

**Candidate complete graph-subclass extension** of Oginuma–Shinoda, [A New Combinatorial Game, LinkStones: Definition and Properties, §6](https://arxiv.org/html/2612.31793v1#S6), which asks to extend the tree perfect-matching characterization to other graph classes. We give a precise characterization for connected block graphs, and a polynomial-time winning/losing-position algorithm with winning moves for every legal position on every connected graph whose blocks are cliques or cycles (including all cactus graphs). This is not a solution for arbitrary graphs or an evaluation of Sprague–Grundy numbers.

Use the source's rules: the first move occupies one arbitrary vertex, and each subsequent move occupies an arbitrary nonempty subset of the unoccupied vertices already adjacent to an occupied vertex (the black vertices). All occupied vertices form a connected set. Normal play: the player making the final move wins. In analyzing a position, occupied vertices and edges between black vertices can be removed without changing moves, as in the original paper's §5. Its Theorem 4 states that the selective sum of independent positions is losing (P) exactly when every component is P. Indeed a player can move simultaneously in all N components to make each P, whereas a move in a sum of P components makes at least one component N.

## 1. Block graph characterization

A block graph is a connected graph all of whose blocks are complete graphs, including bridges as two-vertex cliques; its incident block-vertex bipartite graph (using all vertices, not just cut vertices) is a tree. In a nontrivial connected block graph, the second player wins from the empty board if and only if there is a subfamily A of blocks satisfying these conditions:

* each vertex lies in a chosen block;
* every chosen block contains at least two **private vertices**, meaning vertices belonging to no other chosen block.

For a tree all blocks are edges, and the condition reduces precisely to a perfect matching, the original characterization. The one-vertex game is a first-player win and has no such family of two-vertex-or-larger blocks.

### Message recursion

For an incident pair v,B, remove the corresponding incidence-tree edge and take the graph represented on the side containing v. Denote the position with v the unique black vertex and all other vertices white by P(v|B), and set m(v,B)=1 if this position is N, else 0. The only legal move in this position takes v. Each other block C incident to v then has its remaining vertices u all black; their black-black edges are irrelevant, and the untouched subtrees of the incidence tree attached to each u are independent. The resulting position is the selective sum of P(u|C) for all such C≠B and all u∈C\{v}. Thus
     
    m(v,B)=1 iff m(u,C)=0 for every C≠B incident to v and u∈C\{v}.

The definitions are unambiguous and yield unique messages: each right-hand branch is a strictly smaller incidence subtree, so induction from the leaves gives them (in either direction of each incidence edge). After an initial move at v, the remaining position consists of the analogous branches for every incident block C. Let
     
    k_B=Σ_{u∈B} m(u,B).
     
Call a block B bad at v if k_B−m(v,B)>0. The initial move at v is winning precisely if no incident block is bad at v. The message recursion says that m(v,B)=1 exactly if no other block is bad at v.

### Deriving the private-vertex condition

Suppose every initial move is losing for its mover, i.e. the second player wins regardless of the first choice. Then every vertex has some bad incident block. No block can have k_B=1: if v is its unique vertex with m(v,B)=1, the recursion makes every other incident block good at v, and B itself is good because k_B−m(v,B)=0. The opening at v would be winning, a contradiction. All blocks therefore have k_B=0 or k_B≥2. In the second case they are bad at every incident vertex; in the first they are good at every vertex.

Select A={B:k_B≥2}. Every vertex belongs to a chosen block. Under this cover, the recursion gives m(v,B)=1 precisely when B is the sole chosen block containing v (if B is unchosen, some other block is chosen and bad). Hence each chosen block, for which k_B≥2, has at least two private vertices.

Conversely suppose such a family A exists. Define m'(v,B)=1 precisely when B is the unique chosen block containing v. Then chosen blocks have k'_B≥2 by the private-vertex condition and unchosen ones have k'_B=0. Thus the bad blocks in this proposed assignment are precisely the chosen ones at every incident vertex. The cover and uniqueness condition show that m' satisfies the message recursion. By uniqueness of the messages on the finite incidence tree it is the actual assignment. Every vertex is incident to a bad block, so no first opening wins. This proves the characterization.

### Every legal nonempty position in a block graph

Let S be a connected nonempty occupied vertex set. In the incidence tree take the subtree U consisting of vertices of S and every block node meeting S. It is connected since every graph edge of a path in S corresponds to a two-edge incidence path. Every component of the remaining incidence tree attaches to U at a unique edge B—v with B meeting S, v not in S, since all blocks incident to S were included in U. Each such subtree represents precisely P(v|B); v is black, and no other vertex in that component is black. Indeed any black vertex must lie in a block meeting S; two such vertices in one outside component would give two boundary attachments of a tree. All edges between black vertices within touched cliques are immaterial. The remaining game is the selective sum of these branches. It is N exactly when one of their precomputed messages is 1, and a winning move takes the roots of all N branches, leaving P branches untouched. The recursion ensures that every resulting child is P. This is a strong solution in the sense of winning/losing positions and constructive winning moves, not Sprague–Grundy values.

## 2. Polynomial-time outcome for clique/cycle-block graphs, including cactus graphs

Suppose now every block is either a clique or a simple cycle, with the same incidence tree. For each incident pair v,B define b(v,B) as the outcome of the branch lying on the side of block B after v has just been occupied, excluding all blocks of the other incidence side at v. This is a position on the other vertices of B and their attached out-of-B subtrees. A singleton P(v|B) in the preceding proof had a single forced root move; the current direction b records the positions emitted by such a move.

For a clique B, every other vertex u∈B becomes black when v is occupied. Deleting black-black edges in B separates them into independent root-black branches with outcomes given by their moves into all blocks C≠B. Therefore b(v,B)=P iff every such root-black branch is P, and a root-black branch at u is N iff all of its emitted b(u,C) are P. This recovers the former message recursion.

For a cycle B, write its cyclic order as (v,u₁,…,u_m). Once v is occupied, the unoccupied part of B is a path u₁,…,u_m with both endpoints black and every interior vertex white. Each u_i retains its attached blocks C≠B on the incidence subtree. Mark u_i *safe* if all b(u_i,C) for those out-of-B blocks are P, computable recursively on that disjoint smaller incidence side. For any residual interval [i,j] of this path, set R(i,j)=P if empty. For nonempty intervals let

    R(i,j)=N iff a nonempty subset A of the endpoint set {i,j}
                consists only of safe vertices and the shorter
                interval with those endpoints removed has R=P.

For a singleton the endpoint is counted only once. The rule follows because the only legal moves in this path-with-subtrees branch occupy one or both black endpoints, each chosen vertex emitting its entire out-of-B branch selective sum. The resulting total is P iff the shorter residual interval is P and every emitted branch is P. An unsafe move is legal but cannot be winning. This gives an interval dynamic program with O(m²) entries and constant choices per entry. The message b(v,B) is R(1,m), and a winning move is given by one of the qualifying choices.

All directed incidence messages are obtainable recursively, since the messages used on the attached sides lie in strictly smaller disjoint incidence subtrees, and memoization provides a polynomial-time algorithm (a coarse O(n³) bound suffices). The initial position is a first-player win iff some v has all incident b(v,B) equal to P; after occupying such a v the selective sum is P.

This also solves every nonempty legal position. The occupied vertices are connected. In any touched cycle, their intersection with that cycle is a connected cyclic segment (possibly the whole cycle), since an alternative connection outside the cycle would project to a second path in the incidence tree. Thus the remaining vertices of that cycle form a single interval with black endpoints, or are empty. In a touched clique all unoccupied vertices are black and separate upon dropping its black-black edges. Untouched branches attach uniquely to these intervals or black vertices by the incidence-tree argument. Evaluate the independent branches as above, using the precomputed out-of-block messages, and choose a winning move in every N component simultaneously if any; a selective sum of all P components is itself P. This gives a polynomial winning/losing classification and winning moves from every reachable position on the entire clique/cycle-block family.

## Scope and source

This is a complete classification for block graphs and an exact polynomial outcome algorithm for an infinite additional graph class (all cactus graphs), as requested by the original paper's direction of extending tree results. It does not determine the ordinary 8×8 board, arbitrary graphs, or Sprague–Grundy numbers. The selective-sum theorem and tree characterization are explicitly credited to the original work. Actual WRS research/answer JSON, IIS and Luminary source ID/title/author searches, plus targeted English and Japanese searches including aiXiv/Hexagon/Transoperability/TruReTuring found no same result; the older Japanese GPW 2025 full paper was inaccessible at the time of checking, so coverage is incomplete. The later public arXiv v1 still explicitly lists extension beyond trees as a research direction. No priority claim or external review is implied.
