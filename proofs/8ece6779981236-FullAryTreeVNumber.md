# Exact v-number of full binary and d-ary trees

**Earlier solution of the binary conjecture:** Zixuan He, [WRS-P006629-v1, 10 December 2026](https://worldresearchstate.com/research/papers/WRS-P006629/v/1/), already proves the full binary-tree formula for all fields and cut primes by a support lower bound and finite-state DP. Our independent extension to all full d-ary trees is retained as a generalization, not counted as a new answer to the original binary conjecture.

Source: Deblina Dey, A. V. Jayanthan, Kamalesh Saha, [On the v-number of binomial edge ideals of some classes of graphs](https://arxiv.org/pdf/2405.15354#page=13), Conjecture 4.11(2), 2024. We prove the conjectured recurrence, and more generally the following formula over any field for the full \(d\)-ary tree \(T_n^{(d)}\) of height \(n\), \(d\ge2\) (root at level 0, leaves at level \(n\)):
\[
 \boxed{v(J_{T_n^{(d)}})=\sum_{\substack{j\ge0\\n-1-3j\ge0}}d^{\,n-1-3j}.}
\]
In particular \(v(J_{B_n})=2^{n-1}+v(J_{B_{n-3}})\) for all \(n\ge3\) with initial values \(0,1,2\). The upper bound in the binary case was already proved in the source Theorem 4.4; the new step is the matching support lower bound for every cutset. Liwski's 2026 [Combinatorial bounds for the v-number of binomial edge ideals](https://arxiv.org/pdf/2610.18213#page=18), Section 7.2, gives conditional local results for trees but not this global lower bound.

## 1. Separator and cutset preliminaries

For a finite tree \(T\), a cutset \(S\) indexing a minimal prime of \(J_T\) is exactly a vertex subset such that each of its vertices has at least two neighbors outside \(S\) (the empty set is allowed). This follows directly from the cut-point property in a forest: restoring \(s\) to \(T-S\) connects exactly the surviving neighboring components, all distinct. The standard radical primary decomposition of binomial edge ideals is \(J_T=\bigcap_S P_S\). The prime \(P_S\) kills variables \(x_s,y_s\) for \(s\in S\), and imposes all pairwise brackets on each component of \(T-S\).

As in the cycle proof, to achieve a local v-number choose a multihomogeneous separator \(f\notin P_S\) with \(f\in P_R\) for all other cutsets \(R\); such a component of a homogeneous separator exists since the primes are homogeneous for the vertex multigrading. Let \(B\) be the column support, the set of vertices with positive multidegree in \(f\). Then \(B\cap S=\varnothing\) and \(\deg f\ge|B|\). Call the remaining vertices \(U=V(T)\setminus(S\cup B)\).

**Restriction observation.** If \(R\ne S\) is another cutset disjoint from \(B\), and no component of \(T-R\) contains points of \(B\) from different components of \(T-S\), then \(f\in P_R\) implies \(f\in P_S\), impossible. To see this, apply the polynomial ring map setting all columns outside \(B\) to zero. It fixes \(f\). The generators of \(P_R\) either map to zero or to a bracket between two \(B\)-vertices in the same component of \(T-R\), hence by hypothesis in the same component of \(T-S\). Each surviving generator is thus in \(P_S\). This elementary observation will be applied to explicitly constructed \(R\).

## 2. Two necessary local support constraints for every tree

**Lemma A.** For any \(v\in U\), let \(D\) consist of its neighbors \(s\in S\) with exactly two neighbors outside \(S\). Then
\[
 |N_T(v)\setminus S|+|D|\le1.
 \tag{A}
\]
Otherwise take \(R=(S\setminus D)\cup\{v\}\). The new cut vertex \(v\) has at least two outside neighbors by the assumed violation. Every still-cut old neighbor of \(v\) had at least three outside neighbors before the change (otherwise it was in \(D\)), and loses at most one. Other old cut vertices cannot lose outside neighbors. Thus \(R\) is a cutset. All restored \(s\in D\) had exactly two outside neighbors before, one of which was \(v\); moreover distinct neighbors of \(v\) are nonadjacent in a tree. Each restored \(s\) therefore has exactly one outside neighbor in \(T-R\), so cannot connect two old components. Cutting \(v\) may split, never join, old components. The cutset \(R\ne S\) is disjoint from \(B\) and satisfies the restriction observation, a contradiction.

**Lemma B.** Every \(s\in S\) has at least two (direct) neighbors in \(B\).
Suppose instead that \(s\) has at most one \(B\)-neighbor. Define \(A\) to be the set of neighbors \(u\) of \(s\) that lie outside \(S\cup B\), and whose component of \(T-S\) contains at least one point of \(B\). Each \(u\in A\) has a neighbor \(w\) toward a \(B\)-point within that component, since \(u\notin B\). This neighbor \(w\notin A\) because \(T\) has no triangles and all vertices of \(A\) are neighbors of \(s\).

Restore \(s\) and cut all of \(A\) provisionally: \(R'=(S\setminus\{s\})\cup A\). Let \(D\subset S\setminus\{s\}\) be the old cut vertices that have fewer than two outside neighbors relative to \(R'\). Such a vertex \(t\) is necessarily adjacent to a vertex \(u\in A\) (otherwise it loses none). It is adjacent to at most one of them (two give a cycle through \(s\)), and not adjacent to \(s\) (a triangle). Consequently it originally had exactly two outside neighbors and now has exactly one. Distinct vertices of \(D\) are nonadjacent: if both touch the same \(u\) an edge between them forms a triangle; if they touch different members of \(A\), it forms a cycle through \(s\). Take \(R=R'\setminus D\). This is a cutset: old vertices kept in \(R\) have at least two outside neighbors by the definition of \(D\), and each newly cut \(u\in A\) has \(s,w\) outside \(R\). Each restored vertex of \(D\) is still of degree one in \(T-R\) (the \(D\)'s are nonadjacent), so none can merge two components containing old \(B\)-points. Only the restored \(s\) could merge old components containing \(B\); but every original neighboring component containing a point of \(B\) is blocked by cutting its neighbor in \(A\), unless that neighbor itself is a member of \(B\). There is at most one such direct \(B\)-neighbor. Thus no two different original components containing \(B\)-points become connected through \(s\). Components newly split by cutting \(A\) cannot cause merging either. This proves the restriction observation applies. Since \(R\ne S\) (we restored \(s\)) and \(R\cap B=\varnothing\), we get a contradiction.

In particular every \(S\)-vertex adjacent to an unmarked \(U\)-vertex has at least three neighbors outside \(S\): the \(U\)-vertex and at least two \(B\)-vertices from Lemma B. Hence \(D\) in (A) is always empty, and the constraints simplify to:
\[
  s\in S\Rightarrow|N_T(s)\cap B|\ge2,\qquad
  v\in U\Rightarrow|N_T(v)\setminus S|\le1 .
 \tag{3}
\]

## 3. Lower bound for the full d-ary tree

Each bottom cherry, consisting of a root at level \(n-1\) and all its \(d\) leaf children at level \(n\), must contain at least one supported vertex in \(B\). Otherwise its root is \(S\) or \(U\). In the first case at most its parent could lie in \(B\), violating (3). In the second case every child not in \(B\) is \(U\) (a leaf cannot be a cut vertex), so the root has at least \(d\ge2\) outside-\(S\) neighbors, also violating (3).

Likewise every rooted height-two block (its root and all \(d\) children and \(d^2\) grandchildren) must contain a point of \(B\). If no point in the block is supported, a root in \(S\) has at most one \(B\)-neighbor (its parent). If the root is \(U\), (3) forces some child to be \(S\) because \(d\ge2\); that child has all its children and parent in the unsupported block, hence has no \(B\)-neighbor at all, impossible.

Take all bottom cherries at depth \(n-1\), then all height-two blocks rooted at depths \(n-4,n-7,\ldots\) as long as the depth is nonnegative. These blocks are pairwise disjoint: the cherries occupy the last two levels, and successive height-two layers each occupy three separate levels immediately above them. Their total number is
\[
 \sum_{\substack{j\ge0\\n-1-3j\ge0}}d^{\,n-1-3j}.
\]
Every separator at any minimal prime has support meeting each block, so its degree is at least this number. The lower bound is entirely combinatorial and holds over any field.

## 4. Matching explicit separators

We provide an upper construction to make the generalization beyond binary trees self-contained. For height zero the graph is a single vertex and its ideal is zero, so the value is 0. For height one (a star) the root variable is a degree-one separator for the empty cutset, since the only nonempty cutset is the root. The value is 1 by the lower bound. For height two take the root as cutset, choose a bracket between two different child centers (level one), and multiply by one coordinate variable from each of the other \(d-2\) child centers. The degree is \(d\). At the chosen prime the children are in distinct star components, so the product is nonzero modulo the prime. At any other cutset either a child center is cut (its bracket or variable factor is killed) or no child center is cut and the root is restored, putting the two bracket columns in one component (leaves cannot be cut). Therefore the product is a separator and the value is \(d\).

For \(n\ge3\), identify the upper subtree \(T_{n-3}^{(d)}\) on levels \(0,\ldots,n-3\) and choose an optimal multihomogeneous separator \(f_{\rm top}\) there at cutset \(S\). Let \(S'\) be all vertices at level \(n-2\). Then \(S\cup S'\) is a cutset of the full tree: each \(S'\)-vertex has \(d\ge2\) outside children and the old outside neighbor counts for \(S\) are unchanged.

For each \(s\in S'\), take a bracket of two different children at level \(n-1\), and one \(x_i\) variable for every other child. Let \(g\) be \(f_{\rm top}\) times all these factors. The added degree is \(d|S'|=d^{n-1}\). The polynomial is nonzero modulo \(P_{S\cup S'}\) (the top part retains its separator and each bracket joins different surviving components, so none of its factors belongs to that prime). For any other cutset \(R\), if it contains a child center at level \(n-1\), that center's factor is killed. Otherwise all such centers survive; if any \(s\in S'\) is restored, its bracket is zero modulo \(P_R\) since the two child centers are joined via \(s\). The only remaining possibility is that all \(S'\) are cut, no level \(n-1\) center is cut, and \(R\) differs on the top subtree. Its restriction \(R_{\rm top}\ne S\) is a cutset of the top subtree (outside neighbor counts there remain the same with all \(S'\) cut). Hence \(f_{\rm top}\in P_{R_{\rm top}}\), and this ideal's generators within the top variables belong to \(P_R\), because full-tree components there are unaffected. Thus \(g\in P_R\) in every case, giving the upper recurrence
\[
 v(J_{T_n^{(d)}})\le d^{n-1}+v(J_{T_{n-3}^{(d)}}).
\]
Iterating with the three base cases matches the block lower bound exactly.

This proves the stated full \(d\)-ary formula and resolves the original binary conjecture. The argument uses no enumeration or unproved special cases. Independent mathematical checking completed; external review pending.
