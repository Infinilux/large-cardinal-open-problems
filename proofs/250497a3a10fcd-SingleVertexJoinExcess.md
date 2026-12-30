# Sharp-order linear bounds and an eleven-vertex counterexample for adjacency dimension

**Source.** Murad ul Islam Khan, Sakander Hayat and Ghulam Haidar, [*The $k$-metric dimension of joins and lexicographic products of graphs*, arXiv:2612.29991v1, Remark 7.4, p. 26](https://arxiv.org/pdf/2612.29991v1#page=26), ask in particular:

* for $k=4,5$, is there a constant $d_k$ such that
  $\operatorname{adim}_k(K_1+H)\le\frac{k-1}{k-2}\operatorname{adim}_k(H)+d_k$
  whenever the join has a $k$-adjacency generator?
* does an eleven-vertex graph exist with $\operatorname{adim}_4(K_1+H)>\operatorname{adim}_4(H)+3$?

We give positive answers to both, and determine the exact excess supremum $E_4(s)$ of the source for every $s\ge8$. We make no claim about the remaining small values of $E_4(s)$.

## 1. Definitions and bounds

All graphs are finite and simple; $H$ need not be connected. The adjacency distance is zero at the same vertex, one between neighbors, and two otherwise. A $k$-adjacency generator is a set that distinguishes each distinct pair at least $k$ times, and $\operatorname{adim}_k$ is its minimum cardinality. Write $C_H(x,y)$ for the set of all vertices whose adjacency distances from $x,y$ differ. The join $J=K_1+H$ is obtained by adjoining a universal vertex $z$.

**Theorem.** For $k=4$ or $5$, suppose $J=K_1+H$ has a $k$-adjacency generator and put $s=\operatorname{adim}_k(H)$. If $H$ is nonempty, then
\[
\begin{split}
 \operatorname{adim}_4(J)-s&\le\max\{4,1+\lfloor s/2\rfloor\} &&(k=4),\\
 \operatorname{adim}_5(J)-s&\le\max\{5,3+\lfloor(s-2)/3\rfloor\} &&(k=5).
\end{split}
\tag{1}
\]
In particular $d_4=2$ and $d_5=3$ suffice in the source's question. For $s\ge8$, the source's $E_4(s)$ satisfies
\[
 E_4(s)=1+\lfloor s/2\rfloor.
\tag{2}
\]
The empty graph, if allowed among the factors, has $J$ of order one, both dimensions zero by vacuity, and satisfies the requested linear inequality.

### Separating sets and the deficit condition

For $x\in V(H)$ put $B_x=V(H)\setminus N_H(x)$, where $N_H(x)$ is the *open* neighborhood. In particular $x\in B_x$. For distinct $x,y\in H$, adding $z$ preserves their adjacency distances from all original vertices and gives equal distance one from $z$ to each. So
\[
 C_J(x,y)=C_H(x,y).
\]
For the new pairs,
\[
 C_J(z,x)=\{z\}\cup B_x.
\tag{3}
\]
The generator assumption implies $|B_x|\ge k-1$ for every $x$ and also implies that $H$ has a $k$-adjacency generator (restrict any generator for $J$ to $V(H)$). Let $S$ be a minimum such set and $s=|S|$. Then $s\ge k$. In fact $s\ge k+1$ for $k=4,5$: if $s=k\ge4$, all pairs of $S$ would have to be distinguished by every landmark in $S$. Choose one landmark; at least three of the other vertices would have to get distinct distances from it in the two-element set $\{1,2\}$, impossible. The feasibility assumption rules out nonempty graphs $H$ of order one or two in this range of $k$.

Write $A_x=S\cap B_x=S\setminus N_H(x)$. Call $x$ deficient when $|A_x|\le k-2$. By (3), retaining $S$, adding $z$, and adding enough vertices of $B_x\setminus S$ for each deficient $x$ to reach $k-1$ members of its closed nonneighborhood produces a generator for $J$. Nondeficient vertices already have enough members, and the distinguished pairs between original vertices retain all their $k$ witnesses in $S$. This is the only repair operation we need.

The key restriction on the sets $A_x$ follows from
\[
 S\cap C_H(x,y)
 = (A_x\triangle A_y)\cup(\{x,y\}\cap S).
\tag{4}
\]
For any landmark distinct from $x,y$, its two adjacency distances differ exactly when one and not the other vertex is a neighbor. At a landmark equal to an endpoint, its distance zero differs from the other adjacency distance. If $x,y$ are adjacent, the endpoints in $S$ already belong to the symmetric difference in (4). If they are nonadjacent, the endpoints in $S$ belong to **both** $A_x,A_y$ and must be added to that symmetric difference. Thus (4) has size
\[
 |A_x|+|A_y|-2|A_x\cap A_y|+t_{xy}\ \ge k,
\tag{5}
\]
where $t_{xy}=0$ for adjacent endpoints and $t_{xy}=|\{x,y\}\cap S|$ for nonadjacent endpoints. In particular $t_{xy}\le|A_x\cap A_y|$ in all cases.

### The case $k=4$

Any two different deficient vertices have $|A_x|,|A_y|\le2$. By (5) and $t_{xy}\le|A_x\cap A_y|$, the size on the left is at most $4-|A_x\cap A_y|$. Therefore if two deficient vertices exist, both sets have cardinality exactly two and are disjoint. In the absence of smaller sets, the whole family of deficient two-element sets is pairwise disjoint, with at most $\lfloor s/2\rfloor$ members. Add one vertex of $B_x\setminus S$ for each deficient $x$ (possible by $|B_x|\ge3$). This costs at most $\lfloor s/2\rfloor$ vertices. If any deficient $A_x$ has size less than two, it is the **only** deficient set, and we may add at most three vertices to meet its requirement. Adding $z$ in both cases proves the first bound of (1).

Because $s\ge5$ here, this implies the requested inequality with $d_4=2$. To see (2), for any given bound $s\ge8$ choose $r=\lfloor s/2\rfloor\ge4$. The construction $H_{4,r}$ in the source, Theorem 7.2, is feasible and satisfies $\operatorname{adim}_4(H_{4,r})\le2r$ and $\operatorname{adim}_4(K_1+H_{4,r})=3r+1$. It therefore gives excess at least $r+1$ and is among the graphs permitted in $E_4(s)$. The first inequality of (1), monotone in the basis size, bounds every such excess by $r+1$ for $s\ge8$. This proves equality and credits the source for the lower construction.

### The case $k=5$

Now a deficient vertex satisfies $|A_x|\le3$. Again $t_{xy}\le|A_x\cap A_y|$. If two deficient vertices have intersecting sets, (5) implies
\[
 5\le6-|A_x\cap A_y|,
\]
so their sets both have size three, they intersect in precisely one vertex, and $t_{xy}=1$. In particular neither two distinct deficient sets of size at most two nor one of size at most one with any other deficient set are possible (their size sum is too small). A deficient set of size two is unique among those of size below three and is disjoint from all other deficient sets.

For clarity, in the family of deficient three-element sets there are three possibilities for the endpoints of an intersecting pair. If both are outside $S$, then $t_{xy}=0$ and intersection is impossible in (5). If both are inside $S$, then either they are adjacent, in which case $t_{xy}=0$, or they are nonadjacent, in which case each of the two endpoints belongs to $A_x\cap A_y$, making intersection size at least two, also impossible. The sole possible intersection is between an outside vertex $x$ and an inside vertex $y$, in which case $t_{xy}=1$ forces the pair nonadjacent and
\[
 A_x\cap A_y=\{y\}.
\tag{6}
\]

Add every outside deficient vertex $x$ whose $A_x$ has size three to the generator itself (it lies in $B_x\setminus S$). This repairs its own deficiency. Equation (6) shows that this **same** added vertex also repairs every inside deficient three-element set intersecting $A_x$, because $x\in B_y\setminus S$. For each remaining inside deficient three-element set add any one member of $B_y\setminus S$. The $A_x$ for all outside deficient three-element sets, together with the $A_y$ for just the still-unrepaired inside deficient three-element sets, are pairwise disjoint three-element subsets of $S$. The number of added vertices is no larger than the number of these disjoint sets. Overlap between added vertices can only reduce the cost.

If there is no smaller deficient set, this costs at most $\lfloor s/3\rfloor$. If there is a unique deficient set of size two, it is disjoint from all these counted three-element sets, so the cost for the latter is at most $\lfloor(s-2)/3\rfloor$; adding up to two more vertices from its $B_x\setminus S$ repairs the small set too. If there is a deficient set of size zero or one, it is the only deficient set and up to four additional vertices suffice to meet its requirement. Including $z$ in all cases proves the second bound of (1). Since $s\ge6$, both $5\le s/3+3$ and $3+\lfloor(s-2)/3\rfloor\le s/3+3$. Thus $d_5=3$ suffices. This proves all the asserted bounds.

## 2. An explicit eleven-vertex example

This also answers the source's separate finite-order question in Remark 7.4. Define the graph $H$ on $\{0,1,\dots,10\}$ by its closed nonneighborhoods $B_i=V(H)\setminus N_H(i)$:
\[
\begin{array}{c|l}
i&B_i\\\hline
0&0,1,2\\
1&0,1,2,4,7,8,9\\
2&0,1,2,5,8,10\\
3&3,4,5\\
4&1,3,4,5,7,8,9\\
5&2,3,4,5,8,10\\
6&6,7,9\\
7&1,4,6,7,8\\
8&1,2,4,5,7,8,10\\
9&1,4,6,9,10\\
10&2,5,8,9,10
\end{array}
\]
Each list includes its own index and the membership relation is symmetric, so these lists specify an ordinary undirected simple graph.

Take $S=\{1,2,4,5,7,8,9,10\}$. The following triangular table records $|C_H(i,j)\cap S|$ for every $i<j$, obtained directly from (4):
\[
\begin{array}{c|rrrrrrrrrr}
 &1&2&3&4&5&6&7&8&9&10\\\hline
0&5&4&4&6&5&4&4&5&4&5\\
1& &7&6&4&5&4&4&5&6&5\\
2& & &5&5&4&7&5&4&5&4\\
3& & & &5&4&4&4&5&4&5\\
4& & & & &7&4&4&5&6&5\\
5& & & & & &7&5&4&5&4\\
6& & & & & & &5&7&5&5\\
7& & & & & & & &5&4&7\\
8& & & & & & & & &5&6\\
9& & & & & & & & & &7
\end{array}
\]
Every entry is at least four, so $\operatorname{adim}_4(H)\le8$. Every $B_i$ has at least three elements; the identity (3) and the verified pair separation show that the full twelve-vertex set of $J$ is a 4-adjacency generator.

In fact every generator for $J$ contains **all twelve vertices**. Give $z$ the label $11$. The three pairs $z,0$, $z,3$, and $z,6$ have distinguishing sets, respectively,
\[
 \{11,0,1,2\},\qquad\{11,3,4,5\},\qquad\{11,6,7,9\}.
\]
Their sizes are exactly four so each full set is mandatory. Also $7$ and $9$ are adjacent in $H$ and their distinguishing set is
\[
 B_7\triangle B_9=\{7,8,9,10\}.
\]
These four mandatory sets together contain every vertex. Hence
\[
 \operatorname{adim}_4(K_1+H)=12.
\]
If $\operatorname{adim}_4(H)\le7$, (1) would give $12\le7+4=11$, impossible. Thus $\operatorname{adim}_4(H)=8$ and the excess is exactly four. This proves that an eleven-vertex counterexample to the old $+3$ bound exists, as asked. The original source reports exhaustive exclusion of orders up to ten; combining that reported finite computation with the present explicit witness identifies eleven as the least possible order. Our positive existence proof itself does not require that reported exclusion. A short independent checker of the explicit graph is attached.

**Status.** Complete positive answers to the linear-constant question for both requested $k$ and the eleven-vertex existence question of Remark 7.4. The exact excess (2) covers $s\ge8$; we do not assert the as-yet-unproved values at smaller $s$. The upper-bound proof and explicit graph certificate are written mathematics independent of exhaustive search. No Lean verification or absolute novelty claim.


**Subsequent completion (27 December 2026).** The [small-excess companion proof](SingleVertexJoinSmallExcess.md) gives the exact missing values for every feasible smaller basis size, using a complete finite certificate on at most seven basis vertices. Thus all three explicitly posed questions of Remark 7.4 now have candidate answers, with the small-size result computationally checked.
