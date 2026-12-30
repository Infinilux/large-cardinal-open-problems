# Improved lower bound for six-vertex degree-monotone saturation and a new exact residue

Source: A. Davoodi, [Degree-monotone path saturation with bounded average degree](https://arxiv.org/abs/2612.23384), §§2,4,5.2; see also I. Randjelović, [degree-monotone saturation](https://arxiv.org/abs/2612.26514), Problem 15. Write $h(n,6)$ for the minimum size of a simple graph on $n$ vertices without a nondecreasing-degree path on six vertices but in which every missing edge, when added, produces one. This is Davoodi's $\sigma_5(n)$, with paths counted by vertices. The paper establishes $h(n,6)\ge n+\lceil(n-3)/4\rceil$ and equality $h(12m,6)=15m$. We sharpen the lower bound and add a residue class:
$$h(n,6)\ge\lceil5n/4\rceil\quad(n\ge6),\qquad
h(12m+9,6)=15m+12\quad(m\ge0).$$
For $n<6$ the saturated graph must be complete. This does not solve the general exact problem.

## 1. Counting and structural reductions

Let $G$ be six-vertex-path saturated, $n>5$, $s=|E(G)|-n$, $B=\{v:d_G(v)\ge3\}$, $H=G[B]$, $b=|B|$, $\ell$ the number of leaves. We invoke Davoodi Lemma 2.2: every component meets $B$; the vertices of degree two induce disjoint singleton or two-vertex path components; $\ell\le1$. If there is a leaf, its neighbor $z$ is the unique maximum, with degree at least four, and no degree-two pair has a neighbor at $z$. Call the two-vertex degree-two components pairs and let $a$ count the singleton components. The other structural notation is
$$T=\sum_{v\in B}(d_G(v)-3)=2s+\ell-b,\quad
t=\#\{\text{tree components of }H\},\quad
r=|E(H)|-b+t\ge0.$$
Counting incidences between $B$ and the low-degree components gives $s+b-|E(H)|=s+t-r$ degree-two components (each contributes two incidences). Their total number of vertices is $2(s+t-r)-a$. Hence
$$\Delta:=4s-n=T-2t-2\ell+2r+a.$$
We prove $\Delta\ge0$. By Davoodi Lemma 4.1, at most one tree component of $H$ has total excess $T(C)=\sum_{v\in C}(d_G(v)-3)\le1$; in particular $2t\le T+2$ if there is no leaf. We use this published structural lemma and give the additional insertion arguments below.

Throughout, an insertion can create an increasing path either by using the newly inserted edge or by allowing a previously forbidden direction along an old edge. We explicitly account for both. Degrees on vertices outside the mentioned endpoints do not change. A path that uses neither type of new step was already present.

## 2. No leaf

If $\ell=0$ and $\Delta<0$, then $a\le1$. If $a=1$ there must be a tree component of excess zero: without one, at most one tree has excess one and all the others at least two, giving $T\ge2t-1$ and $\Delta\ge0$. If $a=0$ there must be a tree component of excess zero or one. We rule out both cases.

### 2.1 Excess-zero tree, with at most one singleton

All its vertices are cubic. If it has a path of four vertices, take a longest tree path of at least that order. Its endpoint has two low neighbors, at least one belonging to a degree-two pair because $a\le1$. Prepending that pair to the tree path gives the forbidden six vertices. Consequently the component is an isolated vertex, an edge, a three-vertex path, or a three-leaf star.

* For a two-vertex tree $uv$, a degree-two pair has an endpoint $p$ attached to $u$ (each of the two low neighbors of $u$ is distinct and at most one is a singleton). Add $pv$. Now the affected high component consists of only $u,v,p$, and the remaining low components are singletons or pairs. No increasing path reaching the affected high component can contain more than two low vertices followed by three high vertices. Paths in other high components cannot acquire new steps; raising a low endpoint does not give a new high connection to the mate's owner because the mate remains low. Thus the insertion fails.
* For a three-vertex tree, add the edge joining its two endpoints. The affected high component still has just three vertices and the same low-prefix bound. Insertion fails.
* For a three-leaf star with center $z$, choose a leaf $u$ and its degree-two pair endpoint $p$. Add $pz$. Now $z$ has degree four and $p$ degree three. Among cubic vertices of the affected high component the only edge is $up$; the center of degree four can occur only at the end of an increasing path. Hence at most two low and three high vertices can occur. All changed old comparisons are inside this high component or between its high vertices and low vertices; no outside high component has gained any new steps.
* If the component is a single cubic $w$, choose a pair endpoint $p$ attached to $w$. An external high vertex exists, since otherwise the degree sum (one cubic, all other vertices degree two) is odd. Take a maximum-degree vertex $v$ among external high vertices and add $pv$. Now $p$ is cubic, $v$ has degree at least four, is strictly larger than every old neighbor, and $p\to w$ was already permitted. The only new increasing direction on an old edge is $w\to p$. A new path not using $pv$ that uses that direction ends at $p$ (or would immediately revisit $w$); it has at most two low vertices followed by $w,p$. A path using $pv$ must end with $p,v$; the prefix through $w$ has at most two low vertices, and the alternative prefix through the mate of $p$ is shorter. So there are at most five vertices.

Each case contradicts saturation.

### 2.2 Excess-one tree, with no singleton

There is a unique degree-four vertex $z$ in this tree, all the others are cubic, and every low neighbor belongs to a pair.

Suppose $z$ has a pair neighbor $p$. If some cubic vertex $v$ of the tree is not adjacent to $z$, it is a local maximum; add $pv$. The increased degrees are $3,4$. No new direction appears on an old edge: the old edge $pz$ remains strictly increasing toward $z$, the pair-mate edge toward $p$ was already allowed, and $v$ is a local maximum. The new edge goes from $p$ to $v$ at the end; before $p$ only its degree-two mate can occur. This contradicts saturation. Thus the tree is a star centered at $z$ (possibly a singleton).

For a singleton $z$, choose two nonadjacent low neighbors $p,q$ (four low neighbors and pair matching ensure this). Adding $pq$ permits no new old-edge direction. A new path through it has at most a preceding mate, the two new cubic endpoints, and $z$, four vertices. For a nontrivial star choose a cubic leaf $u$ and a pair endpoint $x$ attached to $u$. Add $xz$. Now $x$ is cubic and $z$ has degree five, and the only new old-edge direction is $u\to x$. A new path avoiding $xz$ can end at $x$ with at most two low vertices and $u,x$ (the other high neighbor of $u$ is $z$, too large to enter $u$). A path using $xz$ ends there and has at most two low vertices, $u,x,z$. In either case insertion fails.

It remains that $z$ has no low neighbor, hence $d_H(z)=4$. Root the tree at $z$. Its branches have depth at most two: a deepest leaf at depth at least three has a pair neighbor, yielding a forbidden path from that pair along the branch to $z$. A depth-one leaf $u$ is impossible, because adding its pair endpoint to $z$ is exactly the same failed insertion as in the preceding star argument (it depends only on $u$ having no other high neighbor and on $z$ rising above its old neighbors).

Thus all four neighbors of $z$ are internal cubic vertices having one or two children at depth two. If one parent $v$ has two children $u,u'$, add $uu'$. Both are local maxima, so by Davoodi Lemma 2.1 no old edge gains an increasing direction and the added edge must be the last edge of a new path. A prefix ending at either child that avoids the other can come through its degree-two pair, or through $v$. It cannot enter $v$ from $z$ (degree four) or the other child, and $v$ has no low neighbors. Its length is at most three. Thus the inserted edge fails. Hence each parent has exactly one child. Choose children $u,u'$ of two different parents and add $uu'$. Again the edge must be last, and any old increasing prefix reaching one child while avoiding the other has at most two low vertices, its parent, and that child; it cannot come via $z$. Its length is at most four, not five. Insertion fails, completing the no-leaf case.

## 3. One leaf

Let the leaf be $w$ with unique high neighbor $z$. Every other high vertex has a strictly larger-degree high neighbor. Indeed, if $v\ne z$ were a local maximum, insert $wv$. The increase from one to two at $w$ creates no new old-edge comparison toward $w$ from its neighbor $z$, and the increase at $v$ creates no new comparison since it was a local maximum. The new path would have to be just $w,v$: $w$ starts and $v$ ends. Contradiction. Iterating strictly increasing neighbors reaches $z$, showing $H$ is connected, so $t$ is zero or one.

If $t=0$ and $\Delta<0$, then $T=1$, $a=r=0$ (as $T\ge1$). Thus $H$ is unicyclic, the only degree-four vertex is $z$, it has no degree-two neighbor (no pairs at $z$, no singletons), and all other high vertices must be its cubic neighbors. So $H$ is a three-leaf star plus one edge between two external vertices. The remaining cubic vertex $c$ only has $z$ as a high neighbor. Choose its pair endpoint $x$ and add $wx$. Now $x$ is cubic and $w$ has degree two. The only new old-edge comparison is $c\to x$, with $x$ ending any path that uses this step but not the new edge (the other neighbors of $x$ are its degree-two mate and $w$). Such a path has at most two low vertices, $c,x$. A path using $wx$ starts $w,x$ (cannot enter $w$ from $z$), and can continue only via $c,z$, at most four vertices. This contradicts saturation.

If $t=1$, $H$ is a tree and $r=0$; negative $\Delta$ would mean $T+a\le3$. For $T=1,2$ or for $T=3$ concentrated at $z$, the only noncubic vertex is $z$ and all cubic vertices must neighbor it, making $H$ a star. If there is a pair, it has a cubic owner $c$ (pairs cannot touch $z$); choose its endpoint $x$ and add $wx$. Exactly the same argument as above gives at most four vertices in any new path. If there is no pair, the degree-two vertices are independent. A cubic $v$ exists: otherwise $z$ is the sole high vertex, and no singleton degree-two vertex could have two distinct high neighbors; with just the leaf this is impossible. Add $wv$. The low graph remains independent, and the high graph remains a star, so every increasing path has at most one low vertex followed by at most three high vertices. Again fails.

The only remaining excess distribution is $T=3,a=0$ with $d_G(z)=5$ and a vertex $v$ of degree four, all others cubic. Strict ascent forces $v$ adjacent to $z$. The vertex $z$ has four high neighbors (one leaf, no low neighbors of degree two). Its three cubic neighbors besides $v$ are leaves of $H$: any additional high neighbor would be a cubic that must ascend directly to $z$ or $v$, producing a cycle, or would be one of the already adjacent vertices, also producing a cycle. Take any such cubic $c$ and a pair endpoint $x$. Adding $wx$ fails by the same four-vertex argument. All possible negative $\Delta$ have been excluded.

Thus $4s\ge n$ and $|E(G)|=n+s\ge\lceil5n/4\rceil$.

## 4. An exact construction on $12m+9$ vertices

The nine-vertex graph $J$ has vertices $z,a,b,c,d,x,y,u,v$ and twelve edges: the four edges from $z$ to $a,b,c,d$, the two matching edges $ad,bc$, and the two internally disjoint paths $a-x-y-b$, $c-u-v-d$. Degrees are four at $z$, three at $a,b,c,d$ and two at $x,y,u,v$. Every increasing path contains at most two low vertices, then at most two adjacent cubic vertices from the matching, then $z$. Thus it has at most five vertices.

Every absent edge produces six increasing vertices, as follows. Let the matching partner of a cubic vertex be its neighbor under $ad,bc$.
* For a missing edge between cubic vertices $s,t$, they belong to different matching edges. Both rise to degree four. Start from the low pair attached to the matching partner of $s$, follow that partner, $s,z,t$. Their degrees are $2,2,3,4,4,4$. No vertex is repeated.
* For an edge $zx$, where $x$ is a low endpoint, symmetry of $J$ reduces to the named $x$. The path $u,v,d,a,x,z$ has degrees $2,2,3,3,3,5$. The same path rotated or reflected works for any low endpoint (the symmetries exchange the two pair paths and reverse both).
* For a low endpoint $p$ joined to a cubic vertex $t$ other than its owner, $t$ rises to four and $p$ to three. Choose the cubic matching edge not containing $t$. Its ends belong to different low pairs, so at least one of those pairs avoids $p$. Follow the chosen pair into its owner on that matching edge, traverse the matching edge, then $z,t$. The degrees are $2,2,3,3,4,4$.
* For two nonadjacent low vertices $p,q$, they belong to different pairs. Let $p^*$ denote the mate of $p$ and $b_q$ the cubic owner of $q$. The path $p^*,p,q,b_q,\operatorname{match}(b_q),z$ has degrees $2,3,3,3,3,4$.

These cover all missing edges. Now take $m$ copies of Davoodi's $F_5$ (two disjoint triangles joined at corresponding vertices by three disjoint length-three paths) and one copy of $J$. The paper proves the five-vertex endpoint property of $F_5$: each vertex is the last of a five-vertex increasing path when only that endpoint's degree is raised. All original $F_5$ degrees are at most three. Edges inserted between $F_5$ copies are covered by the paper's lemma. For a cross edge from $F_5$ to $J$, if the $F_5$ endpoint has no larger original degree, follow its endpoint-property path and append the $J$ endpoint. Otherwise the $J$ endpoint is low and the $F_5$ endpoint cubic. In $J$, start at the low pair attached to the owner’s matching partner (this pair is different from the one containing the raised endpoint). Follow that partner, then the owner, then the raised endpoint. The five degrees are $2,2,3,3,3$; append the raised $F_5$ endpoint of degree four. All cross edges therefore create a six-vertex increasing path and the disjoint union is saturated. Its order and size are $12m+9$ and $15m+12=\lceil5(12m+9)/4\rceil$, attaining the lower bound.

## Status

The improved universal lower bound and the new residue class are partial progress on the full exact saturation problem. The multiple-of-twelve equality was already in Davoodi. The other residues are not settled here. This proof uses Davoodi's published structural restrictions and endpoint construction; external review and Lean formalization are pending.
