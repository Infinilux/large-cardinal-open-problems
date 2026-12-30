# Takahashi's stable logics are not canonical

**Complete candidate paper proof, checked within the project and awaiting external review.** This answers the conjecture in §5 of Tenyo Takahashi, [*Elementary modal logics and circuit complexity*, arXiv:2609.10872v2](https://arxiv.org/pdf/2609.10872v2#page=13). The non-elementarity of the logics is Takahashi's Theorems 4.6 and 4.7; that result does not imply noncanonicity. We prove the conjectured noncanonicity of all his examples, including the higher pre-transitive versions. This addresses the examples in version 2, not a classification of stable logics. This does not settle the S4-stable question or produce a finitely axiomatized canonical, non-elementary logic.

**Theorem.** For all $m,n\geq 1$, Takahashi's logic
$$L_{m,n}=\mathsf K4^{m+1}_{1}+\gamma^m(F_n,\varnothing)$$
is not canonical. This is witnessed by the canonical extension of a countable modal algebra validating $L_{m,n}$.

## 1. The finite frames and the semantics of the axiom

Fix $n$. Use Takahashi's target $F_n$ (Definition 4.3) and his even-parity test frames $G_{0^k}$ (Lemma 4.4), one for each $k\geq 1$. Write $G_k=G_{0^k}$. The fixed points are the root $r$, the points $b,c$, and $a_1,\ldots,a_n$. The remaining points, called the *stock*, consist of the lower level $u_i,v_i$ and the upper level $u'_i,v'_i$ for $0\leq i\leq k$. The facts we use are:
- The root $r$ sees the entire transitive frame, including itself.
- In the stock, all points have loops. The other edges are $u_i\to u'_i$, $v_i\to v'_i$ for all $i$, $u_i\to u'_{i+1}$, $v_i\to v'_{i+1}$ for $i<k$, and the single bridge $u_0\to v'_k$. In particular there is no edge from upper to lower stock.
- Edges between fixed points are exactly as in $F_n$. Edges between any fixed point and the stock depend only on the stock level, and are exactly as in $F_n$. Specifically, $r$ and each $a_i$ see both levels, $b$ sees the upper level only, and $c$ sees no stock. Every lower stock point sees $c$ and no other fixed point; every upper stock point sees no fixed point.
- In $F_n$ the lower stock is $x,y$ and the upper stock is $x',y'$. All four are reflexive, and the only nonloop edges among the four are $x\to x'$ and $y\to y'$.

Every $G_k$ validates $L_{m,n}$. This is the even-parity direction of Takahashi's Claim 4.5; the passage preceding Theorem 4.7 explicitly transfers the test to every $m$.

We will use the stable-image test on an infinite Kripke frame, not just on finite frames. In an arbitrary $\mathsf K4^{m+1}_{1}$ frame, if a point-generated subframe has an onto relation-preserving map $f$ to $F_n$, then the axiom $\gamma^m(F_n,\varnothing)$ fails. This follows from [Takahashi, *Stable canonical rules and formulas for pre-transitive logics via definable filtration*, JLC (2026), Definition 5.3 and Theorem 5.5](https://doi.org/10.1093/logcom/exag023), or directly from the definition. Interpret each variable indexed by a subset of $F_n$ as its $f$-preimage on the generated subframe, and arbitrarily elsewhere. These preimages preserve Boolean operations, and preservation of edges gives the diamond inequality for a stable embedding. As $\Box^{\leq m}$ tests the entire generated subframe under $R^{m+1}\subseteq R$, the antecedent holds at the generating point. Surjectivity gives a witness distinguishing each pair of different subsets, falsifying each disjunct in the consequent there. No continuity is required on a bare Kripke frame, where valuations are all subsets.

## 2. A root in the canonical extension

Let $G=\bigsqcup_{k\geq 1}G_k$ with the disjoint-union relation $R$. Write $R^{-1}[A]=\{x:\exists y\in A\ (xRy)\}$. The complex algebra of $G$ validates $L_{m,n}$. For now take $B=\mathcal P(G)$, with diamond $R^{-1}$. A countable modal subalgebra will suffice, as shown in §5. Its ultrafilter frame has relation
$$P\,R_B\,Q \quad\Longleftrightarrow\quad
  \forall A\in Q\, (R^{-1}[A]\in P).$$
This frame is transitive: if $P R_B Q R_B T$, then $R^{-1}[R^{-1}[A]]\in P$ for every $A\in T$, and this set is contained in $R^{-1}[A]$ by transitivity of $R$.

Choose a nonprincipal ultrafilter $\mathcal D$ on the positive integers. Each choice of one point $w_k$ in each $G_k$ gives the ultrafilter $P_w$ on $B$ defined by
$$ A\in P_w \quad\Longleftrightarrow\quad \{k:w_k\in A\}\in\mathcal D.$$
In particular $P_r$ chooses the roots. Its generated subframe is its $R_B$-successor cone, including $P_r$ itself.

For $A\subseteq G$, let $C(A)$ be the union of the blocks $G_k$ which meet $A$. Call two ultrafilters on $B$ *base-equivalent* if they agree on all unions of blocks in $B$. Assuming $B$ is closed under $C$, the successors of $P_r$ are exactly the ultrafilters base-equivalent to $P_r$. Indeed, if $A\in Q$ and $Q$ is base-equivalent to $P_r$, then $C(A)\in Q$ and hence $C(A)\in P_r$. As each $r_k$ sees its entire block, $R^{-1}[A]$ and $C(A)$ have the same trace on the root column, so $R^{-1}[A]\in P_r$. Conversely, if $P_r R_B Q$, the same trace computation on any union of blocks belonging to $Q$ gives membership in $P_r$. Complements show that the base restrictions agree.

The cone is partitioned by the lower and upper stock sets and by the columns of fixed points (one column for each $r,b,c,a_i$). Within a fixed-point column it has exactly the corresponding $P_w$. Indeed, for an ultrafilter in that column, membership of $A$ is equivalent to membership of its intersection with the column; that in turn is equivalent to membership of the saturation of that intersection, because the column has exactly one point in each block. Thus a fixed-column ultrafilter is determined by its base. No edge forbidden by the fixed point/stock level diagram occurs in the cone: if no original edge goes from one of its named sets to another, the inverse image of the latter is disjoint from the former. This also rules out an edge from upper stock to lower stock.

## 3. The two stock tracks separate in the limit

Let $U=P_{u_0}$ and $V=P_{v_0}$ in the lower stock of the cone. In $G_k$, the distance from $u_0$ to $v_0$ in the *undirected graph on the stock* goes to infinity with $k$. The only bridge between the $u$- and $v$-tracks joins $u_0$ to $v'_k$; on the latter track every edge changes the index by at most one. Reaching $v_0$ therefore takes at least $k+1$ nonloop steps. Fixed points, which could provide shortcuts, are not in this graph.

For $j\geq0$, let $S_j$ be the union over $k$ of the radius-$j$ undirected stock balls about $u_0$ in $G_k$. Let $S$ denote the full stock. Assume $S,S_j\in B$. If $P,Q$ are stock ultrafilters and $S_j\in P$, then either $P R_B Q$ or $Q R_B P$ implies $S_{j+1}\in Q$:
- If $P R_B Q$ and otherwise $S\setminus S_{j+1}\in Q$, its inverse image under $R$ is disjoint from $S_j$, contradicting $S_j,R^{-1}[S\setminus S_{j+1}]\in P$.
- If $Q R_B P$, then $S\cap R^{-1}[S_j]\in Q$, and this set is contained in $S_{j+1}$.

The ultrafilter $U$ contains $S_0$, while $V$ contains none of the $S_j$, since $\mathcal D$ is nonprincipal. Hence $U,V$ are in different components of the symmetric closure of $R_B$ restricted to the stock of the cone. Also, $P_{u'_0}$ lies in $U$'s component and $P_{v'_0}$ lies in $V$'s component: the corresponding chosen-point edges hold in every block, so they hold for these ultrafilters by the definition of $R_B$.

## 4. The refuting stable image

Color the stock component of $U$ black and all other stock components blue. Send black lower and upper stock to $x,x'$, respectively, and blue lower and upper stock to $y,y'$, respectively. Send each distinguished fixed point identically to the corresponding fixed point of $F_n$. Both colors occur on both levels by §3, so this map from the cone of $P_r$ onto $F_n$ is surjective.

It preserves edges. Between fixed points, and between a fixed point and a stock level, this follows from the diagram in §§1–2. Every stock edge stays within a color, and is either within one level or lower-to-upper. These possibilities map to loops or to $x\to x'$ or $y\to y'$. No continuity of this coloring is claimed or needed: the relevant valuations in the ultrafilter frame can use arbitrary subsets, not just the clopens from the original algebra.

By the stable-image test, this ultrafilter frame fails $\gamma^m(F_n,\varnothing)$. Since $B$ validates $L_{m,n}$, this is exactly a failure of canonicity, in the sense of Takahashi §2.1. The same algebra and the same map work simultaneously for all $m\geq1$ at the fixed $n$.

## 5. Countable witness

Instead of the full powerset, let $B$ be the Boolean algebra of subsets of $G$ generated by the finitely many named columns, the two stock levels, and all $S_j$, closing under the two unary operations $R^{-1}$ and $C$. This is countable, since it has countably many generators and finitely many operations of finite arity. Use its modal reduct, with only the Boolean operations and $R^{-1}$. As a modal subalgebra of the original complex algebra it validates all the required $L_{m,n}$.

The arguments in §§2–4 still apply: $B$ contains the named partition and stock balls and is closed under block saturation. Chosen-point filters restrict to ultrafilters on $B$, and $U,V$ remain separated by $S_0$. This also gives failure on the usual countably generated canonical frame of the logic. The free $L_{m,n}$-algebra on countably many variables surjects onto $B$; dually, the ultrafilter frame of $B$ is isomorphic to a generated subframe of its canonical frame. A valuation refuting the axiom in that generated subframe extends to a refuting valuation on the entire frame.
