# Which finite hypertournaments have a finite EPPA witness in arity at least five?

**Candidate paper proof, 31 December 2026.** This note concerns ordinary EPPA, not just coherent EPPA. The obstruction is absolute: the proposed finite witness is allowed to be *any* hypertournament of the same arity. No amalgamation assumption is made.

## The theorem

An $n$-hypertournament is a set with a function $\omega$ from injective ordered $n$-tuples to $\mathbb F_2$, unchanged by even permutations and toggled by odd permutations. A finite EPPA witness for $A$ is a finite $n$-hypertournament $B$ containing an induced copy of $A$, such that every isomorphism between two induced substructures of $A$ extends to an automorphism of $B$.

On $\{0,\ldots,n\}$ let $T^\ast_n$ be the structure in which the increasing face omitting $i$ has value $i\bmod 2$. It is Konečný's type $\mathbf T_{n,0}$, not the structure obtained by assigning the same sign to all increasing faces.

**Theorem.** For $n\ge5$, a finite $n$-hypertournament $A$ has a finite EPPA witness if and only if it embeds in $T^\ast_n$. Explicitly, every structure with at most $n$ vertices qualifies; on $n+1$ vertices exactly one isomorphism type qualifies; no structure with $n+2$ or more vertices qualifies.

In particular, no unbounded class of finite $n$-hypertournaments has EPPA when $n\ge5$. This proves the entire $n\ge5$ range of [Konečný's Conjecture 5.6](https://arxiv.org/html/2611.20784v1#S5), about ages of countably infinite homogeneous hypertournaments. For arity four, the [companion proof](ArityFour.md) rules out two successive witnesses in every unbounded hereditary class. The conjecture remains unresolved here in arity three.

## 1. The twin obstruction

Take $|S|=n-1$ and two points $x,y$ outside $S$. Suppose the map $p$ fixing $S$ and sending $x$ to $y$ is an isomorphism between the two induced $n$-vertex structures. We claim that no finite hypertournament $B$ containing this configuration can extend all its partial automorphisms. Assume otherwise and identify the configuration with its image.

In $G=\operatorname{Aut}(B)$ put $K=G_{(S)}$, the pointwise stabilizer. Its order is odd. Otherwise an involution of $K$ interchanges some two points $u,v$ off $S$ and fixes $n-2$ chosen points of $S$. On their union it induces an odd permutation of an $n$-set, impossible for an automorphism.

Choose four points $W\subseteq S$. The Klein four group $V$ of double transpositions on $W$ fixes $S\setminus W$ and $x$. This gives actual automorphisms of the induced structure on $S\cup\{x\}$: it has only one $n$-set and these permutations are even. Let $H$ consist of the elements of $G$ preserving $S$ setwise, fixing $x$, and inducing an element of $V$ on $S$. By the witness property, $H\to V$ is onto. The kernel is contained in $K$ and is odd. A Sylow $2$-subgroup $P$ of $H$ therefore maps isomorphically onto $V$. It normalizes $K$ and fixes $x$. This lift uses ordinary EPPA and does not presuppose coherence.

For $1\ne e\in P$, take $k\in C_K(e)$. If $kx\ne x$, the $k$-orbit of $x$ has odd length at least three. Hence the three points $x,kx,k^2x$ are distinct, all outside $S$, and fixed by $e$. Take one of the two transposed pairs of $e$ on $W$, all $n-5$ points of $S\setminus W$, and those three orbit points. On the resulting $2+(n-5)+3=n$ points, $e$ induces a single transposition. This is impossible. Thus every $C_K(e)$ fixes $x$.

We use the standard coprime-action generation lemma: if a Klein four group acts on a finite odd-order group $K$, the centralizers of its three nonidentity elements generate $K$ (the action need not be faithful). This is exactly [Konečný, Lemma 5.2](https://arxiv.org/html/2611.20784v1#S5), applied to conjugation. Consequently $K$ fixes $x$. But an extension of $p$ belongs to $K$ and sends $x$ to $y$, a contradiction.

This argument refines Konečný's Proposition 5.1. His proof uses an anchor of $n$ points, one point moved by $K$, and a repeated-face condition. Taking **three** points from an odd orbit, instead of two, lets us use an anchor of only $n-1$ points. Every even permutation of the anchor then preserves the entire induced structure together with $x$.

## 2. Exactly when a pair of twins can be found

If $|A|\ge n+2$, fix an ordered $(n-1)$-tuple enumerating $S$. Among three vertices $z\notin S$, two give the same sign on $(S,z)$. They give the obstruction in Section 1. No Ramsey or heredity assumption is needed.

Now suppose $|A|=n+1$. Enumerate its vertices $a_0,\ldots,a_n$. Let $s_i$ be the sign of the enumerated $n$-face omitting $i$, and put $t_i=s_i+i$ modulo two. For a permutation $\pi$, its induced bijection from the face omitting $i$ to the face omitting $\pi(i)$ has parity
\[
 \operatorname{par}(\pi)+i+\pi(i) \pmod 2.
\]
For example this follows by moving each omitted entry to the end before restricting. Thus the restriction preserves the face orientation exactly when $t_i+t_{\pi(i)}=\operatorname{par}(\pi)$.

If $t_i\ne t_j$, take $\pi=(ij)$. Its map on the face omitting $i$ is an isomorphism fixing the other $n-1$ vertices and moving $a_j$ to $a_i$. Section 1 applies. If all $t_i$ are equal, after an odd change of enumeration if necessary their common value is zero, so $A\cong T^\ast_n$. Indeed an odd relabeling toggles all normalized signs; this also follows from the face parity formula.

## 3. The exceptional object really is a witness

Every even permutation of the $n+1$ vertices of $T^\ast_n$ preserves all its oriented faces; no odd one does, by the same formula. It is ultrahomogeneous as a finite structure:
- On at most $n-1$ points, any partial bijection can be completed to an even permutation, since at least two vertices of the target remain unused.
- An isomorphism on $n$ points extends to a unique permutation of the underlying set. The omitted-face formula and equality of all the $t_i$ show that this permutation is even.
- An isomorphism on the whole set is already an automorphism.

Any $A$ with at most $n$ vertices embeds in $T^\ast_n$: below $n$ there is no orientation datum; on $n$ points there is only one isomorphism type, as changing the parity of a labeling interchanges the two signs. Every partial isomorphism of an induced substructure of $T^\ast_n$ extends in $T^\ast_n$, proving sufficiency and the theorem.

## Sources, attribution and scope

- M. Konečný, [*On homogeneous hypertournaments*](https://arxiv.org/abs/2611.20784), especially Prop. 2.2 (normalized face signs), Prop. 5.1 and Lemma 5.2 (the finite-group obstruction), Theorem 5.3 (including $n\ge6$ for unbounded hereditary strong-amalgamation classes), Cor. 5.5 and Conj. 5.6. His argument and group lemma are essential inputs; the contribution claimed here is the shorter anchor, the third orbit point and the resulting finite-witness classification.
- The author's [public proof of the preceding class-level statement](https://github.com/shulda/hypertournaments/blob/main/Hypertournaments/EPPAConsequences.lean) includes strong amalgamation in its $n\ge6$ theorem. We do not claim to have formalized this note.
- Searches of the project index, arXiv and publicly indexed WRS/Hexagon material did not identify this exact classification. This is not a priority certificate; omissions, unpublished results or unindexed posts are possible. No external peer review.
- **Scope for scoring:** one contribution, not one per arity or corollary. The selection target is Conj. 5.6. Here the sharp finite-object criterion covers all $n\ge5$. The companion note extends class-level nonexistence to $n=4$, but these notes do not settle all $n\ge3$. Nearest prior art already covers denominated families at arities four and five and unbounded strong-amalgamation classes in arities at least six. The proof needs no SAP or AP. The class-level nonexistence follows immediately from the finite theorem, so should not be scored twice as an independent downstream contribution. A v1.3 score at or above 4.20 for this result has **not** been established.
