# Graph-theoretic formulas for the two v-number bounds without the noncomplete-component hypothesis

**Question answered.** Emiliano Liwski, [*Combinatorial bounds for the v-number of binomial edge ideals*, arXiv:2610.18213v1, Question 2, p. 13](https://arxiv.org/pdf/2610.18213v1#page=13), asks for explicit graph-theoretic descriptions of $v_S^-(G)$ and $v_S^+(G)$ for a fixed cutset $S$ when some components of $G-S$ are complete graphs. Theorems 4.2 and 4.7 in that paper give such descriptions under the hypothesis (H) that *all* components of $G-S$ are noncomplete.

We remove (H) for both combinatorial invariants. The formula uses connected dominating sets, subsets of the fixed cutset, and partitions of a boundary index set. In particular it makes no reference to other cutsets of $G$ that must be listed in advance, to ideals, or to matroid-dependent sets during evaluation, and permits an empty support in a complete component. It is an exact finite combinatorial formula, not a claim of a polynomial-time optimization over supports or a computation of the local algebraic v-number in all cases.

## 1. Definitions from the source

Let $G=(V,E)$ be finite, simple and connected, and write $G[X]$ for the induced graph on $X\subseteq V$, $N(x)$ for the open neighborhood of $x$. The paper calls $R\subsetneq V$ a cutset if every removed vertex $x\in R$ has neighbors in at least two distinct connected components of $G[V\setminus R]$. This convention includes $R=\varnothing$ and is not the convention of inclusion-minimal vertex separators. Write $\mathcal C(G)$ for all such cutsets.

Fix $S\in\mathcal C(G)$ and let $V_1,\ldots,V_k$ be the nonempty vertex sets of the components $G_i=G[V_i]$ of $G[V\setminus S]$. A cutset $R$ is nice with respect to $S$ if no connected component of $G[V\setminus R]$ intersects two distinct $V_i$. Let
\[
 \mathcal K=\{i\in[k]:G_i\text{ is complete}\}
\]
(include one-vertex components).

For clarity, recall the two combinatorial optimizations (Definitions 3.2–3.5 of the paper). A set $U\subseteq V\setminus S$ is a **lower transversal** when it intersects every nice cutset $R\ne S$. Then
\[
 v_S^-(G)=\min\{|U|:U\text{ is a lower transversal}\}.\tag{1}
\]
An **atom** is a singleton $\{x\}$ with $x\notin S$, or a pair $\{x,y\}$ from distinct $V_i,V_j$. These are exactly the one- and two-element independent sets of the source's rank-at-most-two matroid $M(S)$. For another cutset $R$, a singleton is dependent in $M(R)$ precisely when its vertex lies in $R$; a pair is dependent precisely when it contains a vertex of $R$ or its two endpoints become members of the same connected component of $G[V\setminus R]$. A collection $\mathcal F$ of atoms is an **upper transversal** when for every cutset $R\ne S$ at least one of its atoms becomes dependent in $M(R)$. Thus
\[
 v_S^+(G)=\min_{\mathcal F\text{ upper transversal}}
              \sum_{a\in\mathcal F}|a|.\tag{2}
\]
The support of $\mathcal F$ is $\bigcup_{a\in\mathcal F}a$. Since each atom is initially independent, (2) is equivalent to the source's weighted dependent-set transversal condition.

The goal is to replace the searches over all other cutsets $R$ in (1) and (2) with graph data confined to a boundary index set. We also eliminate the atom collections from the upper optimization.

## 2. Local support condition

Call $U\subseteq V\setminus S$ **locally admissible** if $U_i=U\cap V_i$ is a nonempty connected dominating set of $G_i$ for every $i\notin\mathcal K$. For $i\in\mathcal K$, *any* subset $U_i\subseteq V_i$ is allowed, including the empty set.

Recall that a connected dominating set in a nonempty connected graph is a nonempty connected induced set with a neighbor in the set for every vertex outside it. We first prove that local admissibility is necessary for (1), and hence also for (2).

**Separation lemma.** Suppose $D\subsetneq V$ and the components of $G[V\setminus D]$ have vertex sets $C_1,\dots,C_t$. There exists a cutset $D'\subseteq D$ such that the $C_i$ remain in mutually distinct components of $G[V\setminus D']$.

Indeed, take an inclusion-minimal subset $D'\subseteq D$ preserving those separations. If $z\in D'$, restoring $z$ must join two of the formerly separated $C_i$, by minimality. A single restored vertex can join existing components only by having neighbors in them. Thus $z$ has neighbors in two distinct components of $G[V\setminus D']$, proving the cutset property. (If $D'=\varnothing$, it holds vacuously.)

**Lemma 1.** Every lower transversal is locally admissible.

Fix $i\notin\mathcal K$. Let $T\ne\varnothing$ be any cutset of the connected graph $G_i$. Delete $D=S\cup T$ from the whole graph $G$. The resulting components are all the other $V_j$, together with the components into which $G_i-T$ splits. By the separation lemma choose $D'\subseteq S\cup T$ preserving all these separate components. Each vertex of $T$ was adjacent in $G_i$ to at least two components of $G_i-T$, so restoring even one such vertex would violate the retained separation. Therefore $T\subseteq D'$. All vertices outside $S\cup T$ survive, and their components remain separate; consequently $D'$ is nice with respect to $S$. As $T$ is nonempty, $D'\ne S$. The lower-transversal condition gives $U\cap D'\ne\varnothing$, and because $U\cap S=\varnothing$ and $D'\setminus S=T$, we get $U_i\cap T\ne\varnothing$.

For a connected noncomplete graph $H$, a subset meeting every nonempty cutset is a nonempty connected dominating set. Here is a direct proof. The empty subset cannot meet a nonempty cutset, and at least one exists by deleting all but two nonadjacent vertices and applying the separation lemma inside $H$. If a nonempty subset is disconnected, delete its complement and preserve the separation of its components by the same lemma, giving a nonempty cutset disjoint from the subset. If a nonempty subset fails to dominate a vertex, retain that vertex and the subset and likewise use their separation to obtain a nonempty disjoint cutset. Conversely, any cutset disjoint from a connected dominating set has connected complement and hence must be empty. Applying this characterization to $U_i$ proves local admissibility. Complete graphs have no nonempty cutsets, and no nonemptiness condition at all is imposed on $U_j$ for $j\in\mathcal K$. □

A useful consequence is that whenever $U$ is locally admissible and $R\cap U=\varnothing$, every noncomplete original component $G_i$ has a nonempty connected remainder in $G[V_i\setminus R]$, because that remainder contains $U_i$ and every other member has a neighbor in $U_i$. Every complete component has either a nonempty connected remainder or an empty remainder. This is the property used in the next step.

## 3. Boundary profiles, precomputed independently of the support

We give an explicit finite list $\mathcal B(S)$ of profiles $(R,\Pi)$ using only $S$, the component index set and adjacency in $G$. Although a profile determines a deleted set $R$, we do **not** search over arbitrary subsets of $V\setminus S$ or assume knowledge of any other cutsets.

1. Choose $B\subseteq S$, the old-cutset vertices that are to survive, and choose an active index set $I$ with
   \[
   [k]\setminus\mathcal K\subseteq I\subseteq[k].
   \]
   Only old complete components may vanish entirely. Let $W_1,\ldots,W_\ell$ be the connected components of $G[B]$; for $B=\varnothing$ the list of $W_j$ is empty.
2. Choose a partition $\Pi$ of the disjoint union of the two index types
   \[
   I\sqcup\{\bar 1,\ldots,\bar\ell\}.
   \]
   Write $[a]_\Pi$ for the block containing index $a$. Interpret this partition as recording which surviving old components and components of $G[B]$ lie in the same connected component of the new graph.
3. For each $i\in I$, define the **forced surviving set**
   \[
   F_i=\{x\in V_i:N(x)\cap W_j=\varnothing
               \text{ for every }j\text{ with }[i]_\Pi\ne[\bar j]_\Pi\}.
   \tag{3}
   \]
   For $i\notin I$, set $F_i=\varnothing$. Discard the profile if some active $F_i$ is empty or if $G[F_i]$ is disconnected.
4. For each block $P\in\Pi$, define the proposed surviving component
   \[
   Y_P=\bigcup_{i\in P\cap I}F_i\ \cup                \bigcup_{\bar j\in P}W_j.
   \]
   Discard a profile with an empty partition, or if any $G[Y_P]$ is disconnected. There are no edges between distinct proposed component sets: original $V_i$ have no mutual edges, the $W_j$ are components of $G[B]$, and construction (3) prevents an edge between distinct proposed blocks.
5. Put $R=V\setminus\bigcup_{P\in\Pi}Y_P$. Retain the profile if and only if
   \[
    \#\{P\in\Pi:N(x)\cap Y_P\ne\varnothing\}\ge2
      \qquad\text{for every }x\in R .
   \tag{4}
   \]
   This checks the cutset condition using only ordinary vertex neighborhoods.

The partition $\Pi$ projects to a partition $\widehat\Pi$ of $I$ by dropping the barred indices and deleting empty blocks. Call a retained profile **nice** if every block of $\widehat\Pi$ is a singleton. When $I$ is empty this holds vacuously.

**Lemma 2 (exactness of the boundary profiles).** The retained profiles are in bijection with cutsets $R$ such that each $V_i\setminus R$ is nonempty and connected when $i\notin\mathcal K$, and is either empty or connected when $i\in\mathcal K$. For the corresponding profile, niceness is exactly niceness of $R$ with respect to $S$, and $\widehat\Pi$ records precisely the merging of the surviving original components.

*Proof.* By (4) and the connectivity and no-cross-edge checks, every retained profile is a cutset, with $B=S\setminus R$ and $F_i=V_i\setminus R$. Index blocks represent exactly its surviving graph components. It therefore has the required properties.

Conversely, take any cutset $R$ with the stated properties. Recover $B=S\setminus R$, $I=\{i:V_i\setminus R\ne\varnothing\}$, and the partition $\Pi$ whose blocks specify which of the connected pieces $V_i\setminus R$ and $W_j$ belong to the same component of $G[V\setminus R]$. These pieces are connected and cover the surviving graph. Every surviving vertex in $V_i$ must belong to the set in (3), since an edge to a different component would be impossible.

The substantive point is the reverse inclusion in (3). If an active index $i$ had some removed vertex $x\in R\cap F_i$, all its neighbors surviving in $V\setminus R$ would lie in the *single* surviving component represented by $[i]_\Pi$. In fact a neighbor outside $S$ belongs to $V_i$ because the $V_j$ were different components of $G-S$; a surviving neighbor in $S$ belongs to some $W_j$, which by (3) lies in $[i]_\Pi$. So $x$ would meet at most one surviving component, contrary to the cutset property. Thus *every* vertex allowed by (3) is forced to survive, with no additional choice in $V_i$. It follows that $F_i=V_i\setminus R$ for every active $i$. For the other indices both sets are empty. All checks now follow from the original cutset and its actual connected components. Moreover all of $B,I,\Pi$ are recovered uniquely from this $R$. This proves the bijection and the assertions about merging. □

In particular, by Lemma 1 and its consequence, for **any** locally admissible support $U$, the list of retained profiles with $R\cap U=\varnothing$ is exactly the list of all cutsets disjoint from $U$. No potentially obstructing cutset is lost. An original incomplete component cannot disappear entirely, while a complete component with an empty support has both possibilities modeled by Step 1.

## 4. Exact graph-theoretic formulas

Define $\mathcal U(S)$ to be the class of locally admissible $U\subseteq V\setminus S$ such that every nice profile $(R,\Pi)\in\mathcal B(S)$ with $R\ne S$ satisfies $R\cap U\ne\varnothing$.

**Theorem (answer to Question 2, first formula).**
\[
 \boxed{\displaystyle v_S^-(G)=\min_{U\in\mathcal U(S)}|U|.}
 \tag{5}
\]

By Lemma 1, every lower transversal is locally admissible. It meets every nice profile with $R\ne S$ automatically. Conversely, any locally admissible $U$ failing to be a lower transversal has a nice cutset $R\ne S$ disjoint from it. Lemma 2 ensures that this cutset appears among the retained profiles, so $U\notin\mathcal U(S)$. This identifies $\mathcal U(S)$ with the exact class of lower transversals, proving (5).

For the upper formula let $J(U)=\{i:U_i\ne\varnothing\}$. An auxiliary simple graph $L$ on the index set $J(U)$ is **merge-detecting for $U$** if for every retained profile $(R,\Pi)$ with $R\ne S$ and $R\cap U=\varnothing$, there is an edge $ij$ of $L$ whose indices belong to the same block of $\widehat\Pi$:
\[
 \text{some }ij\in E(L)\text{ has }[i]_\Pi=[j]_\Pi.
 \tag{6}
\]
For $U\in\mathcal U(S)$, such a profile is necessarily non-nice. However it can merge components which carry no support, so the requirement that (6) use an edge on $J(U)$ is essential. If an index is not in $J(U)$, put $d_L(i)=0$.

**Theorem (answer to Question 2, second formula).**
\[
 \boxed{\displaystyle
 v_S^+(G)=
 \min_{\substack{U\in\mathcal U(S)\\L\text{ merge-detecting for }U}}
        \ \sum_{i=1}^k\max\{|U_i|,d_L(i)\}.}
 \tag{7}
\]
The minimum omits supports for which no such auxiliary graph exists. This is a combinatorial optimization on local connected dominating sets and ordinary auxiliary graphs with at most $k$ vertices, tested against the explicit boundary profiles. There are no matroid atom collections or alternative-cutset enumerations in the formula.

*Lower bound.* Take an upper transversal $\mathcal F$ in (2) and put $U=\bigcup\mathcal F$. For a nice cutset $R\ne S$, a pair atom avoiding $R$ cannot become dependent: its two endpoints belong to distinct old components, still separated by niceness. Thus the upper transversal must have an atom containing a vertex of $R$, so $R\cap U\ne\varnothing$. Hence $U$ is a lower transversal, and belongs to $\mathcal U(S)$ by (5).

Construct $L$ on $J(U)$ with an edge $ij$ whenever $\mathcal F$ has a pair atom with one endpoint in $V_i$ and one in $V_j$. Take any retained profile with $R\ne S$ disjoint from $U$. No singleton atom can become dependent in $M(R)$, and a pair can do so only by having its endpoints in the same surviving component. Since $\mathcal F$ is an upper transversal, at least one pair must do so, yielding an edge of $L$ as in (6). Therefore $L$ is merge-detecting.

The total weight $\sum_{a\in\mathcal F}|a|$ equals the total number of vertex incidences of the atoms. Within a component $V_i$ this is at least $|U_i|$ because every support vertex is used at least once. It is also at least $d_L(i)$ because each distinct edge incident with $i$ has a corresponding pair atom. Summing the larger of these two lower bounds over all $i$ proves the inequality $v_S^+(G)\ge$ the right side of (7).

*Upper bound.* Given a feasible $U,L$ in (7), choose precisely one pair atom for each edge $ij\in E(L)$, assigning its endpoint in $U_i$ separately at each incidence at $i$. Choose the assignments so that exactly $\min\{|U_i|,d_L(i)\}$ distinct vertices of $U_i$ are used by the pair incidences at $i$. This is possible by using distinct vertices until all available ones are used and thereafter repeating vertices if needed. Assignments in different components are independent. Because $L$ is simple, pair atoms for different edges cannot be identical. Then add singleton atoms for every still-unused vertex of $U_i$, for each $i$. The resulting $\mathcal F$ has support exactly $U$. The number of vertex incidences at $i$ is
\[
 d_L(i)+|U_i|-\min\{|U_i|,d_L(i)\}
 =\max\{|U_i|,d_L(i)\}.
\]

We verify it is an upper transversal. For any cutset $R\ne S$ meeting $U$, some atom contains a vertex of $R$ and is therefore dependent in $M(R)$. If instead $R$ avoids $U$, local admissibility and Lemma 2 show that $(R,\Pi)$ is one of the retained profiles. By (6) an edge $ij$ of $L$ lies in the same projected block. Its chosen pair atom has both endpoints in $U$ and thus outside $R$, in the same new surviving component; it is dependent in $M(R)$. This proves the upper-transversal condition for every $R\ne S$, giving the opposite inequality in (7). □

Feasibility of the two minima also follows directly. For any cutset $R\ne S$, if $R\setminus S$ is nonempty, a singleton atom in that difference becomes dependent. Otherwise choose $s\in S\setminus R$: it is restored, and since $S$ is a cutset it has neighbors in two distinct original components, both of which survive as $R\subseteq S$. The pair of such neighbors is a pair atom that becomes dependent. Thus the collection of all atoms is an upper transversal. The same observation shows a nice $R\ne S$ cannot be contained in $S$, so $V\setminus S$ is a lower transversal. The proof identifies exactly the original minima.

## 5. Complexity and boundary cases

The profile list can be computed **once**, independently of the supports queried afterward. The choices in Steps 1–2 number at most
\[
 2^{|S|+|\mathcal K|}\operatorname{Bell}(|S|+k),
\]
where $\operatorname{Bell}(t)$ counts partitions of a $t$-element set. The allowed-survivor calculation (3), connectivity checks, and the neighborhood test (4) are all polynomial in $|V|$ per profile (for example $O(|V|^2)$ with an adjacency matrix). Crucially, there is no $2^{|V\setminus S|}$ factor from guessing the surviving subset inside each original component: (3) forces it *exactly*. The bound on the descriptor list depends exponentially only on the number of old-cut and component indices, not their sizes. This is useful, for example, for a fixed-size $S$ with a bounded number of arbitrarily large components.

The optimization over actual support sets in (5)–(7) remains: a straightforward exact implementation tries up to $2^{|V|-|S|}$ subsets for (5), and additionally up to $2^{\binom{k}{2}}$ auxiliary graphs per support for (7). We make no universal polynomial-time or superior asymptotic-running-time claim compared with all possible algorithms for the original invariants. The resulting optimization is nonetheless explicit in terms of connected domination and a precomputable family of boundary merge constraints. In particular (7) does not require the potentially much larger family of vertex-pair atoms to be optimized directly. When $S=\varnothing$ and $G$ is noncomplete, both formulas give the connected domination number, as in the source; if $G$ is complete then $S=\varnothing$ and both formulas give zero, because the empty support has no obstructing profile and the empty auxiliary graph is allowed.

The distinction between absent and present complete components matters. Even if $U_i=\varnothing$ in a complete component, $i$ can remain active and appear in the partition $\widehat\Pi$; it is not, however, eligible to be a vertex of the merge-detecting auxiliary graph unless $U_i$ is nonempty. Conversely a complete component may be wholly deleted, a possibility handled by choosing its index inactive and imposing the cutset test (4) on each deleted vertex. The formulas therefore do not assume that a nice surviving partition always contains all originally indexed components, the point where (H) was needed in the source.

## 6. Independent exact checks

The companion script `CutsetProfileCheck.py` first evaluates (5) and (7) using Profiles Steps 1–5. Independently it enumerates cutsets from Definition 2.3 and computes the subset transversals and weighted singleton/pair transversals in the original Definitions 3.2–3.5. It also checks, for every locally admissible support, that the profiles disjoint from that support coincide with the direct list of disjoint cutsets and yield identical merging partitions; supports failing local admissibility are confirmed to miss a nice noninitial cutset.

In a run over all connected labeled simple graphs on at most five vertices, all 772 graphs and 2497 choices of $S$ passed. For the larger examples in the source's Example 4.8, the nine-cycle with $S_1=\{1,4,7\}$ and $S_2=\{1,3,8\}$ yields respectively
\[
 (v^-_{S_1},v^+_{S_1})=(6,6),\qquad
 (v^-_{S_2},v^+_{S_2})=(6,8),
\]
agreeing with the published values, both in cases where (H) fails. The checker uses zero-based versions of these labels. These finite checks are diagnostic; the lemmas and theorems above prove the formulas without order restrictions.

**Priority and scope.** The two bounds and their original transversal descriptions are credited to Liwski and the prior works cited in his paper. The novel deductions here are the support-independent forced-survivor boundary profiles and the degree/support optimization for the weighted bound. The exact question addressed is Question 2; equality of the two bounds or of either bound with the local *algebraic* v-number is not asserted in general. Searches by the source title, identifier and question through World Research State and public literature, including aiXiv and Hexagon, did not reveal a prior solution to Question 2. No Lean verification or independent expert review is claimed.
