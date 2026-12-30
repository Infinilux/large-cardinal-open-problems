# Unbounded color-group stabilizers on every fixed closed PL manifold of dimension at least three

**Source and scope.** A. Agarwal, N. Chbili and R. K. Gupta, *Crystallizations Through the Lens of Involutions*, [arXiv:2612.37195v1](https://arxiv.org/pdf/2612.37195v1), §6, Question 6.4, asks among other things whether, for a fixed manifold $M$, the set of stabilizer orders $s(\Gamma)=|G_\Gamma|/|V(\Gamma)|$ of its crystallizations is unbounded. We resolve this particular subquestion in every dimension covered by the source. The other requests in Question 6.4 (classification of the exact orders, the minimum color-group order, and gem-complexity) are not resolved here.

**Theorem.** Let $M$ be a connected closed PL $n$-manifold, $n\ge2$. Then
$$
\{s(\Gamma):\Gamma\text{ is a crystallization of }M\}
$$
is unbounded **if and only if** $n\ge3$. More precisely, when $n\ge3$, there is a constant $C_M$ and, for every sufficiently large integer $m$, a crystallization $\Gamma_m$ of this same $M$ with
$$
 |V(\Gamma_m)|=4m+C_M,\qquad
 s(\Gamma_m)\ge \frac{m(m+1)}{4m+C_M}.
$$

We write $\Delta_n=\{0,\dots,n\}$. As in the source, each vertex of an $(n+1)$-colored graph is incident with exactly one edge of each color, loops are forbidden, and parallel edges of distinct colors are allowed. The color-$i$ edges specify the fixed-point-free involution $\tau_i$. The color group $G_\Gamma=\langle\tau_0,\dots,\tau_n\rangle$ acts transitively on the vertices of a connected graph. A gem represents a closed PL manifold via the colored simplex gluing, and a crystallization is a gem for which removing any one color's edges leaves a connected graph. The orbit-stabilizer theorem yields $s(\Gamma)=|G_\Gamma|/|V(\Gamma)|$, regardless of orientability.

## 1. Dimension two

If a crystallization of a connected closed surface has $2p$ graph vertices, its colored triangulation has $2p$ triangles, $3p$ edges and exactly three vertices (one per color, by contractedness). Thus $\chi(M)=3-p$; this is valid also for nonorientable surfaces. Since $M$ is fixed, $p=3-\chi(M)$ is fixed. Its color group embeds in $S_{2p}$, so the stabilizer order is at most $(2p-1)!$. In particular the set is bounded. This includes $S^2$ $(p=1)$ without exceptions.

## 2. A family of sphere crystallizations

Assume $n\ge3$. Partition the color set into two nonempty groups $I,J$ with $|I|,|J|\ge2$. For every positive integer $b$, form $L_b(I,J)$ on the vertices $0,1,\dots,2b-1$ as follows:
- every color in $I$ uses the matching $P=\{\{2t,2t+1\}:0\le t<b\}$;
- every color in $J$ uses the matching $Q=\{\{2t+1,2t+2\bmod 2b\}:0\le t<b\}$.

These matchings, counted as differently colored edges, form an alternating cycle on $2b$ vertices; for $b=1$ it is a pair of parallel edges. Every one-color deletion retains at least one color of each matching, hence remains connected.

Here is a direct proof that $L_b(I,J)$ represents the standard PL sphere $S^n$. The source paper's Lemma 3.3 applies to a connected colored graph even without first establishing that it represents a manifold: removing one of two identical color involutions gives a lower-dimensional colored graph whose represented complex has suspension PL-homeomorphic to the original represented complex. Repeatedly remove one color from a repeated matching group, keeping at least one of each matching. At each deletion the lower-dimensional graph remains connected. Eventually the graph has just two colors, one of each matching type, and its colored triangulation represents a circle, since it is a single alternating cycle (including the length-two case, where two edges make a circle). There were $n-1$ suspensions. Consequently the original represented complex is PL-homeomorphic to $\Sigma^{n-1}S^1=S^n$. Together with the connectivity of all one-color deletions, this proves that $L_b(I,J)$ is a crystallization of $S^n$.

For the remainder fix distinct colors $i,j$. Two choices of the partition are available, since the number of colors is at least four:
- Put $i,j$ together in one group (for example $I=\{i,j\}$). Then the $\{i,j\}$-colored subgraph consists of $b$ two-edge cycles: the two colors use the same matching.
- Put $i,j$ in different groups, each still of size at least two. The $\{i,j\}$-colored subgraph then has a single $2b$-cycle.

We use the term *half-length* for the number of vertices of such a two-color component divided by two. This is always a positive integer, because a two-color component is an alternating cycle, counting two parallel edges as a cycle of length two.

## 3. The colored connected-sum operation and its effects

Take any crystallization $\Gamma$ of $M$, any vertex $v\in V(\Gamma)$, and any vertex $w$ of a disjoint sphere module $L_b(I,J)$. Delete $v,w$ and their incident edges. For each color $c$, add a color-$c$ edge from the former color-$c$ neighbor of $v$ to the former color-$c$ neighbor of $w$. This is the standard graph-connected sum.

The PL connected-sum property of this construction is classical; it is stated, with the same definition, immediately before Proposition 10 of M. R. Casali, P. Cristofori, S. Dartois and L. Grasselli, *Topology in colored tensor models via crystallization theory*, [arXiv:1704.02800, immediately before Proposition 10](https://arxiv.org/pdf/1704.02800#page=18), J. Geom. Phys. 129 (2018), 142–167. Geometrically the construction removes the interiors of the two chosen top-dimensional simplices and identifies the matching boundary faces color-preservingly. The resulting gem represents a connected sum of the two represented manifolds. Since one summand is the standard PL sphere, the result is PL-homeomorphic to $M\#S^n\cong M$, whether or not $M$ is orientable. When the manifolds are oriented and the orientation is relevant, one may choose the sphere vertex of the appropriate bipartition class. Nothing in the following cycle calculations depends on that choice.

For clarity we also prove contractedness of our particular sums directly. Fix any deleted color $d$. The graph $\Gamma\setminus E_d$ is connected; after removing $v$, every component of the remaining graph contains a former neighbor of $v$ of some color other than $d$. Indeed, take a path in $\Gamma\setminus E_d$ from a vertex of that component to $v$ and inspect its last edge. In the module $L_b(I,J)\setminus E_d$, both matchings still occur, so deleting $w$ leaves a connected graph (the remaining alternating path, or a single vertex when $b=1$). In the sum each former component on the first side is joined to that connected second side by at least one of the new non-$d$ edges. Thus deleting color $d$ from the sum leaves it connected, for all $d$. The sum is therefore a crystallization of $M$, not just an arbitrary gem.

The effect on the fixed pair $i,j$ is particularly simple. Suppose the two-color component containing $v$ in $\Gamma$ has half-length $a$, and the component containing $w$ in the module has half-length $r$. Removing one vertex from each alternating cycle leaves a path on $2a-1$, respectively $2r-1$, vertices; a path may be a single isolated vertex when $a=1$ or $r=1$. Each path has its two missing colored incidences, one of color $i$ and one of color $j$. The two new edges of colors $i,j$ join the two paths into a single connected alternating cycle on
$$
  (2a-1)+(2r-1)=2(a+r-1)
$$
vertices. All two-color components avoiding the removed vertices are unchanged. In particular:
- attaching a same-group module $L_b$ leaves the selected old half-length unchanged $(r=1)$ and adds $b-1$ untouched two-edge cycles;
- attaching a split-group module $L_b$ replaces exactly the selected half-length $a$ by $a+b-1$ and changes no other two-color half-length.

In either case the total vertex count increases by $2b-2$.

## 4. Making large stabilizers without changing $M$

Choose any crystallization of $M$, whose existence is the standard crystallization theorem as recalled by the source in its preliminaries. First attach a same-group module $L_2$ for colors $i,j$. The resulting crystallization $\Gamma_0$ of $M$ has at least two distinct two-color components, since a nonempty initial graph had at least one and the operation adds one. Choose any two of those components and denote their positive half-lengths by $a,b$. Set $V_0=|V(\Gamma_0)|$.

For every integer $m\ge\max(a,b,2)$, perform these two further colored connected sums:
1. at a vertex of the first selected component, attach a split-group sphere module having $2(m-a+1)$ vertices;
2. at a vertex of the second selected component, attach a split-group sphere module having $2(m+1-b+1)$ vertices.

The first attachment does not affect the second selected component; hence the second attachment is indeed available. The final graph $\Gamma_m$ is a crystallization of exactly the same $M$. Its two-color components include one of half-length $m$ and one of half-length $m+1$, and its number of vertices is
$$
 V_0+2(m-a)+2(m+1-b)=4m+C_M,\qquad
 C_M=V_0-2a-2b+2.
$$

On a two-color alternating cycle of length $2q$, the permutation $\tau_i\tau_j$ acts as two cycles of length $q$. One can see this by numbering the vertices consecutively around the alternating cycle: the composition advances two positions on one parity class and retreats two positions on the other. For $q=1$, both permutations of the pair are the same transposition and their composition is the identity, also as stated. Thus the order of $\tau_i\tau_j$ on the whole graph is the least common multiple of the two-color half-lengths. In $\Gamma_m$ it is a multiple of
$$
 \operatorname{lcm}(m,m+1)=m(m+1).
$$
The color group contains this permutation. Its order is consequently at least $m(m+1)$, and transitivity gives
$$
 s(\Gamma_m)=\frac{|G_{\Gamma_m}|}{|V(\Gamma_m)|}
 \ge\frac{m(m+1)}{4m+C_M}\longrightarrow\infty.
$$
This proves the asserted unboundedness for every fixed connected closed PL $n$-manifold when $n\ge3$. Combined with §1, the unboundedness question is resolved. ∎

**Literature and verification scope.** The sphere-suspension and graph-connected-sum operations are previously known. The new argument is the use of two independently extensible alternating residues of relatively prime large half-length to drive the stabilizer order above a linear vertex count. The proof is mathematical, not exhaustive search. The accompanying `CrystallizationStabilizerCheck.py` only tests the exact graph operations and permutation orders in small instances. It is not used as a certificate of the PL facts.

A source check on 2026-12-27 used the author's current arXiv entry, exact-title/statement searches, the WRS paper and answer indexes, aiXiv and Hexagon searches, and the project's existing files. No earlier resolution of this particular unboundedness subquestion was located; this is not a claim of guaranteed priority.
