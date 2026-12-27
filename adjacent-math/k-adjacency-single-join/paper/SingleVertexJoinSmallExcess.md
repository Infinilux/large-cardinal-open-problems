# The exact single-vertex-join excess E4(s)

**Source.** Murad ul Islam Khan, Sakander Hayat and Ghulam Haidar, [*The $k$-metric dimension of joins and lexicographic products of graphs*, arXiv:2612.29991v1, Remark 7.4, p. 26](https://arxiv.org/pdf/2612.29991v1#page=26), ask for the exact value of $E_4(s)$. The companion note on linear excess bounds proves $E_4(s)=1+\lfloor s/2\rfloor$ for $s\ge8$ directly. We complete the outstanding small values by an exhaustive finite certificate based on at most seven basis vertices, rather than enumerating all unlabelled graphs on up to ten vertices.

**Theorem.** In the source's convention (finite nonempty simple graphs and $E_4(s)$ defined when the family is nonempty),
\[
 E_4(s)=
 \begin{cases}
 s-4,&5\le s\le7,\\
 1+\lfloor s/2\rfloor,&s\ge8.
 \end{cases}
\]
For $0\le s<5$ the candidate family is empty. If the null graph is expressly allowed, its join has order one and the vacuous excess is zero; under that *extended* convention only, set $E_4(s)=0$ for $s<5$.

This is a combined analytic and finite exhaustive proof. The small-case enumeration is completely specified below and independently reproducible by the supplied standalone C++17 program. The source reports a much larger enumeration of all unlabelled graphs of order at most ten; we do not need to rely on that report.

## 1. Reduction to a bounded signature problem

Let $H$ be nonempty with $K_1+H=J$ admitting a 4-adjacency generator. Put $m=\operatorname{adim}_4(H)$, and take a minimum 4-adjacency basis $S$ of size $m$. By definition of $E_4(s)$, the actual $m$ is at most the argument $s$ of $E_4(s)$. As in the companion note, $m\ge5$: the join is infeasible when $|H|\le2$, and $m\ge4$ when distinct pairs exist. If $m=4$, all four landmarks would have to distinguish every pair, but any fixed landmark would have to assign three different distances to the remaining three landmarks, whose distances can only be 1 or 2.

Label the vertices of $S$ by $0,\ldots,m-1$. For any $x\in H$, let
\[
 B_x=V(H)\setminus N_H(x),\quad A_x=B_x\cap S .
\]
Here $N_H(x)$ is the open neighborhood, so $x\in B_x$. The exact set of landmark distinguishers is
\[
 (A_x\triangle A_y)\cup(\{x,y\}\cap S)
\]
for distinct $x,y\in H$: away from its endpoints a pair is distinguished precisely by adjacency to exactly one endpoint, and an endpoint always distinguishes the pair. This gives the following constraints.

* The internal sets $A_i$ for $i\in S$ contain their own indices, and their incidence matrix is symmetric. Equivalently they are obtained by choosing any of the $2^{\binom m2}$ labeled graphs on $S$, and taking the complements of their open neighborhoods in $S$.
* For each internal pair $i\ne j$, the cardinality of $(A_i\triangle A_j)\cup\{i,j\}$ is at least 4.
* The signature $A$ of an exterior vertex must satisfy $|(A_i\triangle A)\cup\{i\}|\ge4$ for every $i\in S$.
* Two distinct exterior vertices with signatures $A,A'$ must satisfy $|A\triangle A'|\ge4$. In particular their signatures cannot be equal.

For a fixed admissible labeled graph on $S$, make a compatibility graph on the subsets $A\subseteq S$ satisfying the third condition, with an edge when the fourth condition holds. Every possible exterior vertex family is a clique in this finite graph. Conversely, a clique defines all adjacencies between the basis and the exterior vertices; arbitrary edges among the exterior vertices may be chosen, and $S$ is then a 4-adjacency generator, whether or not $S$ is minimum. Hence the clique enumeration yields a complete order bound for every graph with a generator of size $m$. No assumption about the edges between exterior vertices was used.

## 2. Exact bounds for m=5,6,7

We encode all subsets by bit masks. For each $m=5,6,7$, enumerate $2^{\binom m2}$ possibilities for the complement of $H[S]$, retaining those satisfying the internal-pair condition. For each retained graph enumerate all $2^m$ subsets satisfying the mixed-pair condition. Enumerate their compatibility cliques recursively: from the empty clique, append each possible next signature in increasing numeric order which is compatible with every previous signature. This visits each clique exactly once (in its increasing order), and updates the maximum number of exterior vertices.

The certificate outputs:
\[
\begin{array}{c|r|r|r}
m&\text{admissible labeled basis graphs}&
\text{maximal exterior count}&\text{order bound for }H\\\hline
5&12&0&5\\
6&504&1&7\\
7&52128&3&10
\end{array}
\]

Since the full vertex set of a feasible joined graph is a generator, for actual $m=5$ the excess is at most $6-5=1$, and for actual $m=6$ it is at most $8-6=2$. For actual $m=7$ and $|H|\le9$, the excess is at most $10-7=3$.

There remains actual $m=7$, $|H|=10$. In this case a minimum basis and the three distinct exterior signatures occur in the $m=7$ enumeration, with exactly three possible exterior pairs. For each such signature triple, enumerate all eight choices of the induced graph on the exterior vertices. These choices and the already specified internal/mixed edges give all candidate graphs up to a relabeling that orders the exterior signatures. Test their joins for feasibility from the full distinguishing sets:
\[
 C_J(x,y)=(B_x\triangle B_y)\cup\{x,y\}\ (x,y\in H),\qquad
 C_J(z,x)=B_x\cup\{z\},
\]
where $z$ is the new universal vertex. Retain the cases in which all these sets have size at least 4.

In any such graph, a vertex is mandatory in every generator if it belongs to a pair's distinguishing set of size exactly 4. Conversely, a vertex outside the union of all size-four distinguishing sets can be deleted from the full generating set: every set containing it originally had size at least 5. Thus the full set is the unique generator exactly when this union covers every vertex. The certificate finds 5880 compatible signature triples, 44520 feasible labeled order-ten extensions (counted with basis/signature choices, not isomorphism classes), and *no* case for which the union of tight distinguishing sets covers the whole join. Consequently a vertex is always removable, so $\operatorname{adim}_4(J)\le10$ and the excess is at most 3.

For the supremum with argument $5\le s\le7$, the actual basis size $m$ lies between 5 and $s$, and the proved upper bound $m-4$ is increasing, giving $E_4(s)\le s-4$.

## 3. Explicit witnesses

The following tables list all $B_i$ for three graphs $H$, in ascending vertex order. All contain their own vertex and satisfy $j\in B_i\iff i\in B_j$, defining simple graphs unambiguously. The basis candidates are the first $m$ vertices.

| Graph | Order | $B_i$ (one mask per vertex, bits numbered from zero) | $m$ |
|---|---:|---|---:|
| $H_5$ | 5 | 25, 22, 14, 13, 19 | 5 |
| $H_6$ | 7 | 39, 23, 15, 76, 82, 97, 120 | 6 |
| $H_7$ | 9 | 433, 170, 284, 398, 149, 291, 448, 219, 365 | 7 |

For each row, direct substitution in the exact distinguishing-set formula gives minimum cardinality 4 of the sets of distinguishers within the stated basis, and $|B_i|\ge3$ for every vertex. Thus all joins are feasible and the original dimensions are at most $m$. The order bounds in Section 2 and impossibility of $m<5$ imply that these actual dimensions cannot be smaller than the listed $m$.

In $J_5$ (new vertex 5), the tight sets $C_J(0,1)=\{0,1,2,3\}$ and $C_J(z,0)=\{0,3,4,5\}$ cover every vertex.

In $J_6$ (new vertex 7), use the tight sets
\[
 C_J(0,1)=\{0,1,4,5\},\quad
 C_J(1,2)=\{1,2,3,4\},\quad
 C_J(z,3)=\{2,3,6,7\}.
\]
They cover all eight vertices.

In $J_7$ (new vertex 9), use
\[
 C_J(0,6)=\{0,4,5,6\},\quad
 C_J(3,6)=\{1,2,3,6\},\quad
 C_J(z,6)=\{6,7,8,9\}.
\]
Again they cover all vertices. Every vertex is mandatory, so the three respective joined dimensions are $6,8,10$. These realize the excesses $1,2,3$.

For $s\ge8$, the companion note gives the analytic upper bound
$\operatorname{adim}_4(J)-m\le\max\{4,1+\lfloor m/2\rfloor\}\le 1+\lfloor s/2\rfloor$.
The original paper's Theorem 7.2 provides the matching lower bound with $H_{4,r}$ and $r=\lfloor s/2\rfloor\ge4$. Hence the full formula follows.

## 4. Reproduction

The companion program `SmallExcessCompleteCheck.cpp` needs only a standard C++17 compiler. Compile without disabling assertions:
```sh
g++ -std=c++17 -O3 -Wall -Wextra SmallExcessCompleteCheck.cpp -o small-excess-check
./small-excess-check
```
Its output is:
```
basis size 5, admissible labelled basis graphs 12, maximum outside signatures 0
basis size 6, admissible labelled basis graphs 504, maximum outside signatures 1
basis size 7, admissible labelled basis graphs 52128, maximum outside signatures 3, compatible triples 5880, feasible order-ten extensions 44520, every feasible joined graph has a removable vertex
lower witness 5 -> 6
lower witness 6 -> 8
lower witness 7 -> 10
```
The checker also enumerates all subsets of each explicit witness and its join to confirm the claimed exact dimensions. Its search of labeled basis graphs, ordered cliques, and eight exterior complement-edge choices is exhaustive for the reasons in Sections 1–2; no heuristic, external graph collection, or isomorphism oracle is involved.

**Priority note.** The exact-value question is explicitly posed in Remark 7.4. The authors' reported finite enumeration and Theorem 7.2 are acknowledged above; we supply a sharper small-basis certificate and use the companion analytic upper bound. The result is not a Lean formalization or an externally peer-reviewed paper.
