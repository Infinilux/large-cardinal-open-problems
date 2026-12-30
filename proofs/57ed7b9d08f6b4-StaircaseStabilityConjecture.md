# Moving the offset in the partition graph: proof of Conjecture 6.1

**Source.** Fedor B. Lyudogovskiy, [*Degree Maximizers near a Staircase in the Partition Graph*, arXiv:2612.35794v1, Conjecture 6.1 on p. 6](https://arxiv.org/pdf/2612.35794v1#page=6). We prove all four assertions of the conjecture: the two stable labelled graph ranges and both exact edge-count differences at the first boundary. The source's fixed-offset classification, Theorem 1.1 and its staircase coordinates, are used as established results and are not claimed as new.

## 1. Statement and labels

For a partition $P$ let $|P|$ be its size, $d(P)$ its number of distinct positive part sizes, and $[P]$ its ordinary Ferrers diagram. Put $D(P,Q)=|[P]\triangle[Q]|$. The partition graph on partitions of $n$ joins two diagrams if their symmetric difference has size two. Write $T_a=a(a+1)/2$ and $\delta_a=(a,a-1,\ldots,1)$, including $\delta_0=\varnothing$.

For any $q\ge1$ the source defines $\rho(q)=\lfloor\sqrt{4q+1}\rfloor-1$ and the graph $H(q)$ on
\[
 X_q=\{(U,V):|U|+|V|=q,\ d(U)+d(V)=\rho(q)\},
\]
where adjacency is $D(U,U')+D(V,V')=2$. Its Theorem 1.1 identifies this graph with the induced graph of all maximum-degree partitions of $T_s+q$ for every $s\ge q$. Thus working in $H(q)$ accounts for every maximum-degree vertex, not just a choice of staircase-shaped examples.

The two interval families in Corollary 3.2 and Conjecture 6.1 of the source have parameters as follows. For the square family $q=k^2+h$, $0\le h<k$, put
\[
 (a,b)=(k+j,k-1-j),\qquad u=h-j(j+1).
\tag{1}
\]
For the product family $q=k(k+1)+h$, $0\le h\le k$ and $k\ge1$, put
\[
 (a,b)=(k+j,k-j),\qquad u=h-j^2.
\tag{2}
\]
In each, $j$ is an integer and $a=d(U), b=d(V)$; the total residual size is $u=q-T_a-T_b$. The permitted $j$ are exactly those with $u\ge0$: within the stated interval ranges this condition ensures $a,b\ge0$. Lemma 3.1 of the source gives $u\le\min(a,b)$.

To represent *all* vertices in each profile we use precisely the source's labels from Lemmas 2.1 and 3.1:
\[
 (j,P,Q,R,S),\qquad |P|+|Q|+|R|+|S|=u,
\]
and then $U=\lambda_a(P,Q)$, $V=\lambda_b(R,S)$ in staircase coordinates. Thus the set of labels for each family with fixed $h$ is independent of $k$.

**Theorem (the full conjecture).** Within the square family for fixed $h$, the label-preserving graph isomorphism holds for all $k\ge h+2$. Within the product family it holds for all $k\ge h+1$. Write $e_\square(k,h)=|E(H(k^2+h))|$ and $e_p(k,h)=|E(H(k(k+1)+h))|$. Then
\[
\begin{split}
 e_\square(h+1,h)-e_\square(h+2,h)&=2h^2+h+1 &&(h\ge0),\\
 e_p(h,h)-e_p(h+1,h)&=4h^2-2h+2 &&(h\ge1).
\end{split}
\]

## 2. The only way in which same-profile labelled adjacency can change

We derive an adjacency criterion directly from the staircase representation. For $a\ge0$, use the source's equation (5) and the notation from its Lemma 4.2:
\[
 R_a(P)=\{(i,a+1-i+\ell):1\le i\le a,\ 1\le\ell\le P'_i\}.
\]
Here $P'$ is the conjugate partition and transposition of a set of cells is denoted by a superscript $\mathsf t$. Whenever $|P|+|Q|\le a$, the staircase coordinates give the disjoint union
\[
 [\lambda_a(P,Q)]=[\delta_a]\ \dot\cup\ R_a(P)\ \dot\cup\ R_a(Q)^{\mathsf t}.
\tag{3}
\]
This holds also at $a=0$ when both partitions are empty. The source's proof of Lemma 4.2 explicitly uses this decomposition; alternatively, each cell beyond the staircase in a row receives the arm addition recorded by the gap partition $P$, and each cell beyond the staircase in a column receives the leg addition recorded by the multiplicity partition $Q$.

Let $\mathcal L_a$ be the first exterior diagonal $\{(i,j):i,j\ge1,\ i+j=a+2\}$. It has $a+1$ cells, ordered by increasing first coordinate. Write $M(P)$ for the largest part of $P$ or zero when empty. The first exterior diagonal meets $R_a(P)$ in the initial $M(P)$ cells and meets $R_a(Q)^{\mathsf t}$ in the terminal $M(Q)$ cells; nonemptiness of $P'_i$ is exactly $i\le M(P)$. Thus the unoccupied cells of $\mathcal L_a$ in (3) form a consecutive gap of length
\[
 a+1-M(P)-M(Q)\ \ge\ a+1-(|P|+|Q|)\ \ge\ 1.
\tag{4}
\]
Every pair of labels in a fixed profile has the same two staircases.

Consider distinct vertices with the same profile, with labels $(j,P,Q,R,S)$ and $(j,P_*,Q_*,R_*,S_*)$. Define their raw label distance
\[
 \mathfrak D = D(P,P_*)+D(Q,Q_*)+D(R,R_*)+D(S,S_*).
\tag{5}
\]
Without any cancellation between an old arm addition and a new leg addition (or conversely), (3) shows that the actual distance between these two pairs of partitions equals (5). Indeed same-side arm differences are row by row exactly the differences of the conjugate diagrams $P',P_*'$, and transposition similarly preserves the leg differences. Cancellation between opposite types can only decrease the actual distance. In particular if $\mathfrak D=2$, there is actual adjacency: the distance is at most two but it cannot be zero because the labels are distinct vertices of the same total weight.

Conversely suppose there is actual adjacency but $\mathfrak D\ne2$. At least one coordinate must have a cancellation of the opposite types just described. Exchange the two coordinate partitions and/or the old and new vertices as needed; it suffices to treat
\[
 R_a(P)\cap R_a(Q_*)^{\mathsf t}\ne\varnothing.
\tag{6}
\]
A cell $(i,j_0)$ in this intersection has $i\le M(P)$, $j_0\le M(Q_*)$, and $i+j_0\ge a+2$. Therefore
\[
 a+2-M(Q_*)\le M(P).
\]
The new terminal block of occupied diagonal cells starts at first-coordinate index $a+2-M(Q_*)$. In particular it covers the **entire old gap** of length (4), which lies strictly past index $M(P)$. Every such gap cell must be an added cell. Actual adjacency of two pairs of the same total size means that over both coordinates together exactly one cell was added and exactly one was removed. Hence the old gap has length one, and
\[
 M(P)+M(Q)=a.
\]
Because $|P|+|Q|\le u\le a$, both inequalities force equality. Thus $u=a$, the other coordinate $V$ is its bare staircase $\delta_b$, and each of $P,Q$ is a single row of its respective length (possibly zero). The old $U$ consists of $\delta_a$ plus every cell of $\mathcal L_a$ except the one gap cell. The single added cell fills that gap. If the removed cell belonged to the second coordinate, the first coordinate would now have more than $a=u$ residual cells, which is impossible at this total residual size. It must therefore be a cell of the first coordinate outside its unchanged staircase, so it is one of the old occupied cells of $\mathcal L_a$. The new first coordinate is precisely $\delta_a$ plus all but one **different** cell of the exterior diagonal; the second coordinate remains $\delta_b$.

This proves that any same-profile adjacency not detected by (5) is of exactly the following exceptional form:
* One coordinate of staircase length $c$ uses the entire profile residual $u=c$; the other is bare.
* The first coordinate's extra cells are all cells of its first exterior diagonal except a single moving gap. The two vertices differ by the position of this missing cell.

Conversely, all $c+1$ possible gap positions give genuine labels (take $P=(p)$ and $Q=(c-p)$, with empty partition for zero, for $p=0,\dots,c$). Any two different positions give an actual adjacency, since precisely one cell was lost and one gained. In raw label distance, their variable coordinates differ by $2|p-p_*|$; hence the raw edges within this set form a path on $c+1$ vertices. The actual induced graph on these vertices is complete, giving exactly
\[
 \binom{c+1}{2}-c = \frac{c(c-1)}2
\tag{7}
\]
additional (nonraw) edges. There are no other same-profile additional edges. If both coordinates happen to equal the total residual, the exception uses that entire residual in only one coordinate. For positive residual these two collections of vertices are disjoint (and for zero residual neither contributes any extra edges).

## 3. Adjacency between different profiles

A partition with $a$ distinct sizes contains the staircase $\delta_a$, not just in the small-residual regime. Adding a single cell changes the number of distinct sizes by at most one: it increases a single row size by one (or adds a first row of size one), thereby adding at most one distinct size and losing at most one old size. The same holds for removal. In an adjacency of two pairs, either one coordinate moves a cell and the other is unchanged, or one coordinate gains a cell and the other loses a cell. Since the total distinct-size sum is fixed across $H(q)$, a change of profile is possible only in the latter case, with the gaining coordinate increasing its number of distinct sizes by one and the losing coordinate decreasing it by one.

Orient a different-profile edge from the smaller first-coordinate profile to the larger, so that $(a,b)$ changes to $(a+1,b-1)$. The first coordinate gains one cell and must then contain $\delta_{a+1}$. Its former staircase $\delta_a$ lacks all $a+1$ cells on the first exterior diagonal of $\delta_a$. Consequently at least $a$ of these cells already occurred before the move. Since the total profile residual is $u\le a$, equality $u=a$ is necessary. All residual cells must belong to this first exterior diagonal, missing one of its $a+1$ cells, and the second coordinate must be bare $\delta_b$. Thus the only possible cross-profile edges are formed by filling the sole missing cell in the first coordinate and simultaneously deleting one corner from $\delta_b$ in the second coordinate.

Conversely, with $u=a$ and $b\ge1$, each of the $a+1$ possible missing cells in the first coordinate provides a valid source vertex. For each of the $b$ removable corners of $\delta_b$, deleting it decreases the distinct size count by one: either the smallest row is removed or a row becomes equal to the next smaller row. Adding the missing first-coordinate cell yields $\delta_{a+1}$ and raises its count by one. The new pair belongs to $X_q$ and is adjacent to the old pair. All choices yield distinct edges, so the number of these cross-profile edges is
\[
 (a+1)b.
\tag{8}
\]
There are no cross-profile edges when $u<a$. In the orientation with the first profile increasing, only $j\mapsto j+1$ is possible, and this counts any undirected cross-profile edge once.

## 4. Stable ranges

At a fixed $h$ the same-profile raw adjacency relation in (5) depends only on the common labels, not on $k$. We show it is the entire stable graph.

In the square family, substituting (1) gives
\[
 a-u=k-h+j(j+2),\qquad b-u=k-1-h+j^2.
\]
For integral $j$, $j(j+2)\ge-1$. Thus when $k\ge h+2$, both differences are at least one. In the product family, substituting (2) gives
\[
 a-u=k-h+j(j+1),\qquad b-u=k-h+j(j-1).
\]
Both quadratic terms are nonnegative on integers, so when $k\ge h+1$ both differences are again at least one. In either stable range the same-profile exception of Part 2 and the cross-profile exception of Part 3 are excluded. Therefore the whole graph on the fixed set of labels has the rule:
\[
 \text{same }j\quad\text{and}\quad \mathfrak D=2.
\tag{9}
\]
This proves both conjectured stable isomorphisms, with exactly the labels in the original conjecture.

## 5. Edge differences at the first boundary values

The raw graph (9) also exists at the first admissible $k$ in each interval family. Every raw edge remains an actual edge by Part 2. The exhaustive characterization above means that the additional edge count is the sum of the same-profile contributions (7) and the cross-profile contributions (8); these are disjoint categories.

### Square boundary $k=h+1$, $h\ge0$

Here
\[
 a-u=(j+1)^2,\qquad b-u=j^2.
\]
The only saturated coordinates (those equal to the total residual) are the first coordinate at $j=-1$ and the second at $j=0$. Their profiles are $(h,h+1)$ and $(h+1,h)$, with residual $u=h$ at both. By (7) the additional same-profile count is $2\cdot h(h-1)/2=h(h-1)$. By (8) the only cross-profile edges, counted in increasing $j$, run from $j=-1$ to $j=0$ and contribute $(h+1)^2$. Thus
\[
 e_\square(h+1,h)-e_\square(h+2,h)
 = h(h-1)+(h+1)^2=2h^2+h+1.
\]
At $h=0$ both permitted profiles have one vertex, the clique correction is zero and there is exactly one cross-profile edge at the boundary, as required.

### Product boundary $k=h$, $h\ge1$

Here
\[
 a-u=j(j+1),\qquad b-u=j(j-1).
\]
The first coordinate is saturated only at $j=-1,0$, the second only at $j=0,1$. The three relevant profiles are
\[
 (h-1,h+1),\qquad (h,h),\qquad (h+1,h-1),
\]
with residuals $h-1,h,h-1$. All four saturated coordinates give via (7) a total of
\[
 2\frac{(h-1)(h-2)}2+2\frac{h(h-1)}2=2(h-1)^2
\]
extra same-profile edges. The two possible cross-profile transitions $-1\mapsto0$ and $0\mapsto1$ give via (8) $h(h+1)$ edges each. Consequently
\[
 e_p(h,h)-e_p(h+1,h)
 =2(h-1)^2+2h(h+1)=4h^2-2h+2 .
\]
For $h=1$, a saturated coordinate of length zero contributes no same-profile edges, so the same arithmetic remains valid. There is no product boundary at $k=h=0$ in the source's range $k\ge1$, and the stable assertion for $h=0$ already covers all admissible product indices. This completes the exact claims of Conjecture 6.1. $\square$

**Verification and attribution.** The annexed `StaircaseStabilityCheck.py` independently generates the actual partitions from the staircase labels and compares their Ferrers symmetric differences. It checks both stability and the edge-count differences for $0\le h\le5$ and two consecutive stable indices, directly confirming agreement with the theorem. The general proof does not require this computation. The label bijections and the fixed-offset result used in Section 1 are from Lyudogovskiy's preprint; the new argument addresses only the different-offset Conjecture 6.1. No earlier solution was found by targeted literature and World Research State index searches or repository checks; no absolute priority or Lean-verification claim is made.
