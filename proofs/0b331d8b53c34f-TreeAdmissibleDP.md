# A linear-in-budget dynamic program for k-admissible matchings of trees

**Answer to the algorithm and implementation questions in [MathOverflow 506184](https://mathoverflow.net/questions/506184/algorithms-for-the-k-admissible-matching-number-of-trees).** For a tree \(T\) on \(n\) vertices and \(1\le k\le\nu(T)\), we give an exact \(O(nk)\)-time and \(O(n)\)-space algorithm for \(\operatorname{aim}(T,k)\). The same run computes all values up to the input \(k\). In particular the complete profile for \(1\le k\le\nu(T)\) takes \(O(n\nu(T))\) time. A pure Python implementation, a Sage adapter, and an independent exhaustive definition-level verifier accompany the proof.

There is already a useful recursive identity for the invariant on arbitrary forests in Crupi–Ficarra–Lax, *Matchings, Squarefree Powers and Betti Splittings*, [arXiv:2304.00255v2](https://arxiv.org/html/2304.00255v2), equation (3.4). Thus a recursive computation is already implicit in that literature. The contribution here is the directly local three-state dynamic program with a proved polynomial running time and a tested implementation; we do not claim to be the first to observe that the invariant is recursively computable.

## 1. Elimination of the partition variable

Let \(M\) be a matching of a finite tree \(T\). In the question, \(M\) is \(k\)-admissible if it is partitioned into \(r\) nonempty groups \(M_1,\ldots,M_r\) such that edges in different groups always form an induced matching of size two (a *gap*), and \(|M|\le r+k-1\). Erey and Hibi's original definition has an additional forest condition on each group, which is automatic in a tree.

Define \(c_T(M)\) to be the number of edges of \(T\) that are not themselves in \(M\) but have both their endpoints incident to edges of \(M\).

**Lemma.** For a nonempty matching \(M\) in a tree, \(M\) is \(k\)-admissible if and only if

\[
c_T(M)\le k-1.
\tag{1}
\]

**Proof.** Make a graph \(H_M\) whose vertices are the edges of \(M\), two adjacent if the two matching edges fail to be a gap. Because \(M\) is a matching, failure of a gap means that some edge of \(T\) joins their endpoints. There cannot be two such connecting edges between two distinct matching edges, as those connecting edges together with one or both matching edges would form a cycle in \(T\).

Equivalently \(H_M\) is obtained by taking the subgraph induced by the endpoints of \(M\) and contracting every matching edge; this is a forest because contraction of edges in a forest is still a forest. Its edge count is exactly \(c_T(M)\), and thus its number of connected components is

\[
q(M)=|M|-c_T(M).
\]

In every admissible partition, adjacent vertices of \(H_M\) must be in the same group, by the gap condition. Hence each \(H_M\)-component is contained entirely in one group, and \(r\le q(M)\). Conversely, the partition into connected components of \(H_M\) satisfies the gap condition, since no \(H_M\)-edge joins different components. Thus \(q(M)\) is the largest achievable number of parts, and the size inequality is possible if and only if

\[
|M|\le q(M)+k-1,
\]

which is exactly (1). ∎

It follows that the problem is to maximize the number of selected matching edges with a budget of at most \(k-1\) additional edges joining matched vertices. This budget is determined by individual edges of the original tree, without carrying a partition or a connectivity state. We permit the empty matching as a harmless zero-score option in the algorithm. For the original valid range \(1\le k\le\nu(T)\) a nonempty matching of size one is always feasible (indeed a matching of size \(k\) has conflict cost at most \(k-1\)), so this convention never changes the answer.

## 2. The dynamic program

Root the tree at any vertex. For each vertex \(v\), let \(T_v\) be its rooted subtree, including \(v\). Use three arrays indexed by an **exact** internal conflict budget \(b\):

* \(U_v[b]\): maximum number of matching edges chosen wholly within \(T_v\), with \(v\) unmatched;
* \(P_v[b]\): the same, with \(v\) matched to its parent;
* \(C_v[b]\): the same, with \(v\) matched to exactly one of its children.

When \(v\) is matched to its parent, this parent edge is not counted in the score below \(v\); it will be counted once, at its parent. Its role below \(v\) is only to mark \(v\) as matched. The conflict budget counts all unselected edges of the subtree whose endpoints are both marked matched, with the indicated boundary status of \(v\). The parent edge itself is not included in the budget below \(v\).

An infeasible state has score \(-\infty\). Let \(K\) be the largest \(k\) requested. Budgets are capped at \(0,\ldots,K-1\); an individual array may also be truncated to the size of its current partial subtree since it has at most one fewer internal edge than vertices.

For a child \(w\) of \(v\), let \(A\otimes_s B\) denote the max-plus convolution with budget shift \(s\), that is

\[
(A\otimes_s B)[b]=\max_{i+j+s=b}\bigl(A[i]+B[j]\bigr).
\]

Arrays are combined entrywise by maximum; entries beyond the budget cap are discarded. A constant added to an array is a score gain, not a budget shift.

Process the children of \(v\) in any order. At intermediate stages let \(U,P,C\) be the arrays for the partial subtree containing the already processed children. The boundary state \(P\) is also used as a temporary state in which \(v\) is marked matched but its selected child has **not yet been encountered**. When this temporary state is used, \(v\) is assumed to become matched in the final subtree, so the conflicts on edges joining \(v\) to already processed children are charged exactly as in the \(P\) state. We initialize

\[
U[0]=P[0]=0,\qquad C[0]=-\infty.
\]

All other entries are infeasible. Given the completed arrays \(U_w,P_w,C_w\) of the next child \(w\), replace the partial arrays by

\[
\begin{aligned}
U'&=\max\{U\otimes_0 U_w,\ U\otimes_0 C_w\},\\
P'&=\max\{P\otimes_0 U_w,\ P\otimes_1 C_w\},\\
C'&=\max\{C\otimes_0 U_w,\ C\otimes_1 C_w,\ 1+(P\otimes_0 P_w)\}.
\end{aligned}
\tag{2}
\]

Here the last displayed term is the only way to select the edge \(vw\).

To verify (2), suppose first that \(vw\) is not selected. Then the child \(w\) can be unmatched or matched to one of its own children, but cannot be matched to \(v\). If \(v\) is unmatched, the new connecting edge creates no conflict regardless of the child's state. If \(v\) is marked matched, it creates one conflict exactly when the child is also matched (state \(C_w\)). These are the first six alternatives in (2). In a partial \(C\) state \(v\) already has its selected child, so no more selections are allowed.

If \(vw\) is selected, \(v\) must not have selected an earlier child and must be in its temporary matched state \(P\); the child must be in state \(P_w\). We move to state \(C\), add one to the score for this newly selected edge, and add no conflict for the selected edge itself. Since the subtrees of distinct children have no edges between them, these are every possibility and no score or conflict is counted twice.

After all children are processed, the three arrays are exactly \(U_v,P_v,C_v\) with their stated final meanings. In particular the temporary \(P\) states that never selected a child are interpreted only as the valid boundary state of a vertex matched to its parent; they are not admitted as state \(C_v\). This guarantees the matching constraint.

The initialization is correct for a leaf, and the above verification gives induction on processed children and then induction up the entire tree. At the root \(r\) a parent match is impossible; the answer for each \(1\le k\le K\) is therefore

\[
\operatorname{aim}(T,k)
=\max_{0\le b<k}\max\{U_r[b],C_r[b]\}.
\tag{3}
\]

By (1) this is precisely the maximum cardinality of an admissible matching. Taking running maxima of the root arrays returns all requested values.

## 3. Complexity: a clipped tree-knapsack bound

The straightforward convolution bound gives \(O(nK^2)\). However, when each array is truncated to \(\min\{K,s\}\) entries for a partial subtree of \(s\) vertices, the total is \(O(nK)\).

Consider a merge between disjoint processed parts of sizes \(a\ge1\) and \(b\ge1\). In (2) a constant number of max-plus convolutions takes time \(O(\min\{K,a\}\min\{K,b\})\). Initializing the new arrays costs no more than this order, since their length is at most \(\min\{K,a+b\}\le \min\{K,a\}+\min\{K,b\}\le2\min\{K,a\}\min\{K,b\}\).

Define

\[
\Phi(s)=
\begin{cases}
s^2,&0\le s\le K,\\
2Ks-K^2,&s\ge K.
\end{cases}
\]

We claim that every merge obeys

\[
\Phi(a+b)-\Phi(a)-\Phi(b)
\ \ge\ \min\{K,a\}\min\{K,b\}.
\tag{4}
\]

If \(a,b\ge K\) the difference is \(K^2\). If \(a\ge K\ge b\), it is \(2Kb-b^2\ge Kb\) (and symmetrically if \(b\ge K\ge a\)). If \(a,b\le K\) and \(a+b\le K\), the difference is \(2ab\). In the remaining case \(a,b\le K\le a+b\) it is

\[
2ab-(a+b-K)^2\ge ab,
\]

because \(0\le a+b-K\le\min(a,b)\). This proves (4) in all cases.

Start from the \(n\) singleton vertex parts and perform the child merges in the postorder computation. Every merge combines disjoint parts, and each processed subtree is consumed as a single part when it is joined to its parent. Summing the left side of (4) telescopes to

\[
\Phi(n)-n\Phi(1)\le2Kn.
\]

Thus the total convolution work is \(O(nK)\). Building and checking the rooted tree, computing the ordinary matching number by a linear-time blocked/free tree recurrence, and extracting running maxima cost \(O(n+K)\). We can therefore compute any required \(\operatorname{aim}(T,k)\) and its preceding values in \(O(nk)\) arithmetic operations on integers of \(O(\log n)\) bits, on the usual word-RAM model. Running once with \(K=\nu(T)\) yields the full profile.

Space can be bounded by \(O(n)\) words. Keep only the arrays of completed subtrees that have not yet been merged into their parent, discarding each child's arrays as soon as the merge finishes. These retained subtrees are disjoint, and each holds only a constant number of arrays of length at most its vertex count. While creating new arrays for a merge, both the arguments and the result take at most a constant times the size of the newly merged part. The total simultaneously stored array lengths are therefore \(O(n)\), as is the tree data.

The proof also extends to a forest by computing the components separately and max-plus merging their root-score arrays without new conflict charges; the same potential bound applies. The accompanying software below implements the tree case requested on MathOverflow.

## 4. Implementation and independent verification

The executable companion is [aim_tree.py](../check/aim_tree.py), with no third-party dependencies. From Python, import its functions and give the vertex count and an edge list on vertices \(0,\ldots,n-1\):

```python
from aim_tree import aim, aim_profile

edges = [(i, i+1) for i in range(9)]        # path P_10
assert aim(10, edges, 2) == 4
assert aim_profile(10, edges) == [3,4,4,4,5]
```

(The full profile of a path can be checked directly below.) The same functions can be called for Sage graphs through the included adapter:

```python
from aim_tree import aim_sage
T = graphs.PathGraph(10)
assert aim_sage(T, 2) == 4
```

The adapter simply relabels the vertices and calls the pure Python routine using Sage's ordinary graph methods; the exact Python routine and verification were run, but the Sage adapter was not separately executed in a Sage installation during this check.

The program includes `--check N`, which independently computes the original definition for every nonisomorphic tree up to \(N\) vertices. The test does **not** use (1), or the tree recurrence, as an oracle. Instead it enumerates every nonempty matching, every set partition of its edges, and directly checks all between-part gap conditions. For a matching of size \(s\) and its largest allowable number \(r\) of parts, the literal condition \(s\le r+k-1\) determines all \(k\) for which it is admissible. This yields the reference profile.

The generator of nonisomorphic trees is also self-contained: start with one vertex, attach one leaf to every vertex of every previous tree, and deduplicate by the minimum over possible roots of the recursively sorted parenthesis codes of rooted subtrees. Every tree of order at least two loses a leaf to yield a smaller tree, so the growth is exhaustive. By induction the rooted codes classify rooted trees up to isomorphism; taking the minimum over roots gives a complete unrooted invariant. Thus deduplication neither loses an isomorphism type nor repeats it.

Actual execution with Python 3 of `python aim_tree.py --check 12` returned:

| vertices | nonisomorphic trees | nonempty matchings tested | partitions tested |
|---:|---:|---:|---:|
|1|1|0|0|
|2|1|1|1|
|3|1|2|2|
|4|2|7|8|
|5|3|17|22|
|6|6|55|86|
|7|11|160|305|
|8|23|523|1250|
|9|47|1664|5093|
|10|106|5832|23488|
|11|235|19951|107441|
|12|551|72179|532141|
|**Total**|**987**|**100391**|**669837**|

For every one of these trees the entire computed profile agreed with the independent definition-level enumeration, and each separate \(k\)-limited run agreed with the corresponding reference entry. This finite test is a sanity check of the implementation, not a substitute for the all-orders proof.

For paths \(P_n\) the conflict characterization also yields the elementary closed form

\[
\operatorname{aim}(P_n,k)=\min\left\{\left\lfloor\frac n2\right\rfloor,\left\lfloor\frac{n+k}{3}\right\rfloor\right\}.
\tag{5}
\]

Indeed \(t\) selected disjoint edges occupy \(2t\) vertices in contiguous two-vertex pairs along the path. There are \(t-1\) intervals between successive chosen pairs. At most \(n-2t\) of them can contain an unmatched vertex preventing a conflict edge. Thus every such matching has at least \(\max\{0,3t-n-1\}\) conflicts. Equality is attained by placing one unmatched vertex in as many of the \(t-1\) intervals as possible, and putting any further unmatched vertices at an end. The budget condition (1), together with \(t\le\lfloor n/2\rfloor\), gives (5). For \(P_{10}\), (5) gives \(3,4,4,4,5\), agreeing with the routine. This example is included for transparent verification, not as a claim of novelty separate from the algorithm.

## 5. Application to regularity and references

By Crupi–Ficarra–Lax, [Theorem 3.6 of arXiv:2304.00255v2](https://arxiv.org/html/2304.00255v2), for forests the Castelnuovo–Mumford regularity of the squarefree \(k\)-th power of the edge ideal is

\[
\operatorname{reg}\!\left(I(T)^{[k]}\right)
=k+\operatorname{aim}(T,k)
\quad (1\le k\le\nu(T)).
\]

Hence the algorithm immediately computes these regularity values for trees within the same running time, without constructing the generally much larger monomial ideal. The regularity identity is their established theorem, not a new result of this note.

The definition comes from Nursel Erey and Takayuki Hibi, *Squarefree Powers of Edge Ideals of Forests*, Electron. J. Combin. 28(2) (2021), #P2.32, [DOI 10.37236/10038](https://doi.org/10.37236/10038), Definitions 12–13. The original question's four conditions are exactly the restrictions of their definitions to trees.

Further related work: Marilena Crupi, Antonino Ficarra and Ernesto Lax, *Matchings, Squarefree Powers and Betti Splittings*, arXiv:2304.00255v2, equation (3.4) and Theorem 3.6; Trung Chau, Kanoy Kumar Das, Amit Roy and Kamalesh Saha, *Admissible Matchings and the Castelnuovo–Mumford Regularity of Square-Free Powers*, [arXiv:2504.11941](https://arxiv.org/abs/2504.11941), which studies the broader graph/hypergraph setting and confirms equivalence of the two admissible-matching definitions on forests.

Searches dated 2026-12-27 for the MathOverflow identifier, the authors and invariant, explicit tree algorithms and dynamic programs, WRS paper/answer indexes, and publicly indexed Hexagon/Transoperability/aixiv material found the earlier recursive identity, but no matching \(O(nk)\) dynamic program with this complexity proof and implementation. This is a constructive answer to the stated algorithm/implementation questions, not a claim of exclusive historical priority or a solution to a separate algebraic conjecture. No Lean formalization is asserted.
