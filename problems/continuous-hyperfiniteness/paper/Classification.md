# A classification of continuous hyperfiniteness for countable groups

**Paper proof, 29 December 2026.** This candidate extends Kang–Jackson, *Continuous Hyperfiniteness*, arXiv:2612.23502v1 (15 December 2026), Definition 2.6, Questions 2.7–2.8, Theorem 2.20, Corollary 2.21 and Question 2.22. Source: https://arxiv.org/html/2612.23502v1. Their Theorem 2.20 excludes a finite group-clopen equivalence relation containing the constant-one configuration in its field when the group has an element of infinite order; Question 2.22 asks whether the obstruction extends to every countably infinite group.

The repository's earlier manuscript **PruferShift.md**, commit 4694361d, answered that question negatively with the Prüfer-group example and established the obstruction for non-locally-finite groups. We credit that prior work, including its non-local-finiteness argument. The present result gives an exact characterization of the groups for which the local obstruction fails, also classifying global full-shift continuous hyperfiniteness, continuous liminf, and universal continuous hyperfiniteness. This strengthens the same numbered problem rather than counting an additional independent open problem.

## Theorem

For every countable discrete group \(G\), the following are equivalent.

1. \(G\) has a finite-index central subgroup \(D\) isomorphic to a finite direct product of Prüfer groups \(C_{p^\infty}\), with possibly distinct or repeated primes. The empty product \(D=\{1\}\) is allowed.
2. For every continuous action of \(G\) on a zero-dimensional second-countable Hausdorff space, its orbit equivalence relation is continuously \(G\)-hyperfinite in the exact sense of Kang–Jackson.
3. The orbit equivalence relation of the binary full shift \(G\curvearrowright 2^G\) is continuously \(G\)-hyperfinite.
4. The orbit equivalence relation of the binary full shift is the liminf of finite \(G\)-clopen equivalence relations on their respective fields.
5. \(G\) is locally finite, and every section \(H/N\), where \(H\le G\) and \(N\trianglelefteq H\), has only finitely many nonidentity elements of prime order in total.
6. There exists a finite \(G\)-clopen equivalence relation on its field in \(2^G\) whose field contains the constant-one configuration \(\mathbf 1_G\).

Thus the literal single-relation obstruction in Question 2.22 fails precisely for the groups in (1). In the abelian case the criterion simplifies to torsion with finitely many prime-order elements, or equivalently a finite abelian group plus finitely many Prüfer factors. In particular, infinite Prüfer groups are positive examples, infinite elementary abelian groups are negative despite local finiteness, and \(\mathbb Z\) is negative. Noncentral Černikov groups, for example the infinite generalized quaternion group with its noncentral Prüfer subgroup of index two, are also negative.

The theorem concerns group-clopen finite approximation. It does not settle ordinary Borel hyperfiniteness or continuous reducibility to \(E_0\) for the other groups.

### Definitions

For an action \(G\curvearrowright X\), write \(E_G^X\) for the orbit equivalence relation. An equivalence relation \(R\) on its field in \(X\) is \(G\)-clopen when, for every \(g\in G\), the set
\[
U_g(R)=\{x\in X:x R (g\cdot x)\}
\]
is clopen. In particular its field is \(U_1(R)\). Finite means that every \(R\)-equivalence class is finite, with no uniform bound on class sizes required. A continuous \(G\)-hyperfiniteness witness is an increasing sequence of finite \(G\)-clopen relations with union \(E_G^X\); a continuous liminf witness need not be increasing, but membership in \(E_G^X\) must be equivalent to membership in all sufficiently late relations. In particular every diagonal point must eventually belong to their fields. We use left actions and the binary shift convention
\[
(g\cdot x)(h)=x(g^{-1}h).
\]

## 1. Two obstructions

### Lemma 1. If \(G\) is not locally finite, condition (6) fails.

Choose an infinite finitely generated subgroup \(H\le G\) and finite symmetric generating set \(S\subseteq H\). Suppose \(R\) is finite and \(G\)-clopen with \(\mathbf 1_G\) in its field. The set
\[
U=\bigcap_{s\in S} U_s(R)
\]
is an open neighborhood of \(\mathbf 1_G\). There is a finite \(A\subseteq G\) such that every configuration identically one on \(A\) belongs to \(U\).

Let \(\delta\in2^G\) have value zero exactly at the identity and value one elsewhere. For \(h\in H\setminus A\), the configuration \(h\cdot\delta\) has unique zero at \(h\), so belongs to \(U\). The Cayley graph of \(H\) for left multiplication by \(S\) is connected and locally finite. After removing the finite set \(A\cap H\), it has an infinite connected component: if the removed set is nonempty, every remaining component touches one of its finitely many neighbors, so there are finitely many components and one must be infinite; if it is empty the whole graph suffices.

Along any edge \(h\leftrightarrow sh\) in that infinite component,
\[
h\cdot\delta\ R\ (sh)\cdot\delta.
\]
Distinct \(h\)'s give distinct configurations. Transitivity therefore forces an infinite \(R\)-equivalence class, contradiction. \(\Box\)

### Lemma 2. If \(G\) has infinitely many nonidentity elements of prime order, condition (6) fails.

There are infinitely many distinct prime-order cyclic subgroups of \(G\), because any individual prime-order subgroup is finite. Distinct such subgroups intersect only at the identity.

Suppose \(R\) as in (6) exists. Choose a finite partial assignment \(p_0\) identically one whose cylinder is contained in the field of \(R\); this is possible since the field is clopen.

We recursively extend finite partial assignments, maintaining chosen distinct group elements \(g_0=1,g_1,\ldots,g_{j-1}\). Let \(p\) be the current finite assignment, with domain \(F\). Select a prime-order cyclic subgroup \(C\) not chosen previously such that
\[
C\cap(FF^{-1}\setminus\{1\})=\varnothing,
\]
and choose a generator \(g_j\ne1\) of \(C\). Such \(C\) exists: each nonidentity element in the finite difference set belongs to at most one prime-order subgroup. No two distinct points of \(F\) can belong to the same orbit under left multiplication by \(C\), since \(h=ck\) with \(h,k\in F\) implies \(c=hk^{-1}\in FF^{-1}\).

Consequently \(p\) extends to a configuration \(y\in2^G\) invariant under \(C\), by assigning constant bits on its left-multiplication orbits. It belongs to the field of \(R\) since it extends \(p_0\), so
\[
y\ R\ g_j\cdot y=y.
\]
By openness of \(U_{g_j}(R)\), a finite extension \(q\supseteq p\) consistent with \(y\) has its cylinder contained in \(U_{g_j}(R)\).

Extend \(q\) further, for every \(i<j\), to ensure that \(g_i\cdot x\ne g_j\cdot x\) for all eventual extensions \(x\). Choose a coordinate \(h\) such that \(g_i^{-1}h\) and \(g_j^{-1}h\) both lie outside the current finite domain. This is possible because \(G\) is infinite. The two coordinates are distinct because \(g_i\ne g_j\); assign them opposite bits. These finite extensions preserve all previously secured open conditions.

The union of the partial assignments extends to a configuration \(x\). For every \(j\ge1\) we have \(x\,R\,g_j\cdot x\), and all the \(g_j\cdot x\), including \(g_0\cdot x=x\), are pairwise distinct. This contradicts finiteness of \(R\). \(\Box\)

No commutativity or local finiteness was used in Lemma 2.

## 2. Section transfer: (6) implies (5)

Let \(H\le G\), \(N\trianglelefteq H\), and \(Q=H/N\). There is a continuous injective map \(j:2^Q\to2^G\) given by
\[
j(u)(g)=
\begin{cases}
u(gN),&g\in H,\\
1,&g\notin H.
\end{cases}
\]
It is \(H\)-equivariant when \(H\) acts on \(2^Q\) via the quotient map. Importantly, \(j(\mathbf 1_Q)=\mathbf 1_G\).

If \(R\) witnesses (6) for \(G\), restrict it to \(j[2^Q]\) and pull it back to a relation \(R'\) on \(2^Q\). It is a finite equivalence relation on its field, with \(\mathbf 1_Q\) in the field. For any \(q\in Q\), choose a lift \(h\in H\). Equivariance gives
\[
U_q(R')=j^{-1}[U_h(R)],
\]
which is clopen. If subequivalence of the orbit relation is required, intersect \(R'\) with \(E_Q^{2^Q}\); this preserves its field, finiteness and the displayed sections. Thus \(R'\) witnesses (6) for \(Q\).

Lemma 2 rules out any section \(Q\) having infinitely many prime-order elements. Lemma 1 rules out nonlocal finiteness of \(G\) itself. Together they give (5).

## 3. Algebraic classification: (5) implies (1)

First we record an elementary fact.

### Lemma 3. A torsion abelian group with only finitely many nonidentity elements of prime order is a finite direct sum of Prüfer groups and a finite abelian group; it satisfies the minimal condition on subgroups.

Decompose the group into its primary components, using the usual Bézout decomposition of elements of finite order. Only finitely many primes occur, because every nonzero \(p\)-primary component contains an element of order \(p\).

For a \(p\)-primary component \(B\), let \(r=\dim_{\mathbb F_p}B[p]\), which is finite. All \(B[p^n]\) are finite by induction: multiplication by \(p\) on \(B[p^n]\) has fibers of size at most \(|B[p]|\) and image in \(B[p^{n-1}]\). If the exponent of \(B\) is bounded, \(B\) is finite. Otherwise the tree of finite sequences \(b_1,\ldots,b_n\), where \(b_i\) has order \(p^i\) and \(p b_{i+1}=b_i\), has arbitrarily long branches and is finitely branching. König's lemma supplies an infinite such sequence. The union of its nested cyclic subgroups is a Prüfer subgroup \(P\).

The divisible subgroup \(P\) splits off from \(B\). To see this directly, use Zorn's lemma to extend the identity homomorphism on \(P\) to a homomorphism \(B\to P\). If a partial homomorphism \(f:U\to P\) is defined and \(a\notin U\), consider \(U+\mathbb Za\). If no positive multiple of \(a\) belongs to \(U\), set its image to zero. Otherwise let \(k>0\) be the least positive integer with \(ka\in U\), and choose \(d\in P\) with \(kd=f(ka)\), using divisibility. In either case extend by \(f(u+ma)=f(u)+md\), with \(d=0\) in the first case. In the second case the multiples of \(a\) in \(U\) are exactly the multiples of \(ka\), so this formula is well-defined. The resulting total homomorphism is a retraction. Hence \(B=P\oplus\ker f\), and the complement has \(p\)-rank \(r-1\). Induction on the finite integer \(r\) proves the asserted decomposition.

Every proper subgroup of a Prüfer group is finite cyclic: the cyclic subgroups of each given finite order are unique, and an unbounded collection of such orders generates the whole group. Thus a Prüfer group satisfies the descending chain condition on subgroups. Finite direct products of abelian groups with this condition also have it. Indeed, for a descending sequence of subgroups of \(A\times B\), once the projections to \(A\) and intersections with \(\{0\}\times B\) stabilize, the subgroups stabilize, as is seen by comparing elements with the same projection. Together with the finite summand this proves the last assertion. \(\Box\)

Under (5), all abelian subgroups of \(G\) are torsion by local finiteness and satisfy the finite-prime-order hypothesis of Lemma 3. Hence all abelian subgroups of \(G\) satisfy the minimal condition.

We now invoke the **classical Šunkov min-ab theorem**, stating that a locally finite group with the minimal condition on abelian subgroups is a finite extension of an abelian group. Primary source: V. P. Shunkov, *On locally finite groups with a minimality condition for abelian subgroups* (Russian), Algebra i Logika **9**(5) (1970), pp. 579–615, Theorems 5–6, printed pp. 607–608, MR0283063, https://www.mathnet.ru/eng/al1267; primary scanned text: https://www.mathnet.ru/php/getFT.phtml?jrnid=al&option_lang=rus&paperid=1267&what=fullt. Theorem 5 derives the minimal condition on all subgroups and the following theorem gives the finite extension assertion. This is an existing external theorem, not a new proof of Šunkov's result.

Choose an abelian finite-index subgroup of \(G\) and take its core, the intersection of its finitely many conjugates, to obtain an abelian normal finite-index subgroup \(C\). Lemma 3 gives \(C=D\oplus F\), where \(F\) is finite and \(D\) is a finite product of Prüfer groups. The subgroup \(D\) is characteristic in \(C\): any divisible subgroup of \(C\) has trivial image in the finite group \(F\), because an image of a divisible abelian group is divisible and a finite divisible abelian group is trivial. Thus \(D\) is the unique largest divisible subgroup of \(C\). It follows that \(D\trianglelefteq G\) and \([G:D]\) is finite.

We show that \(D\) is central. Otherwise there is \(b\in G\) whose conjugation action on \(D\) is nontrivial. By local finiteness \(b\) has finite order. Let \(H=D\langle b\rangle\) and \(M=D\cap\langle b\rangle\). The subgroup \(M\) is finite and central in \(H\), since \(D\) is abelian and \(b\) commutes with its own powers. Hence
\[
H/M=(D/M)\rtimes\langle bM\rangle
\]
is a semidirect product with finite cyclic complement. Its cyclic action on \(D/M\) is nontrivial: if conjugation by \(b\) became trivial modulo \(M\), the homomorphism \(d\mapsto bdb^{-1}d^{-1}\) from the divisible abelian group \(D\) would have finite image in \(M\), hence would be trivial, contradiction.

Quotient further by the kernel of the cyclic complement's action on \(D/M\). This kernel is central in the semidirect product, since it commutes with both factors. The resulting section \(L\) of \(G\) has the form
\[
L=(D/M)\rtimes C_d
\]
with a faithful nontrivial action of a finite cyclic group \(C_d\). Choose an element \(t\in C_d\) of prime order. It acts nontrivially. All its conjugates by \(a\in D/M\) have prime order, and these conjugates are distinguished by the values of \(a\mapsto ata^{-1}t^{-1}\). The latter is a nonzero homomorphism from a divisible abelian group to itself, so its image is an infinite group. Thus \(L\) has infinitely many prime-order elements, contradicting (5) for this section. Therefore \(D\) is central, proving (1).

## 4. Finite detectors for subgroups in positive groups

Assume (1). The group \(G\) is locally finite: any finitely generated subgroup \(H\) has finite-index intersection \(H\cap D\), finitely generated by Schreier's lemma and finite because \(D\) is torsion abelian. Thus \(H\) is finite. Fix an increasing exhaustion by finite subgroups
\[
H_0\le H_1\le H_2\le\cdots,\qquad \bigcup_n H_n=G.
\]

### Lemma 4 (finite detector). For every subgroup \(S\le G\), there exist finite sets \(A\subseteq S\) and \(W\subseteq G\setminus S\) with the following property. Whenever \(H_n\) contains \(A\cup W\) and \(K\le H_n\) contains \(S\cap H_n\), if \(K\cap W=\varnothing\), then \(K\subseteq S\).

Put \(J=S\cap D\), a central normal subgroup, and let \(\pi:G\to G/J\) be the quotient map. Denote images under \(\pi\) with bars. Then \(\bar D=D/J\) is central, finite index, torsion, and divisible abelian, with finitely many primes and finite \(p\)-ranks.

For completeness, we verify the last assertion about quotients. For a \(p\)-primary summand \(B\) of \(D\), let \(J_p=J\cap B\). The map
\[
(B/J_p)[p]\longrightarrow J_p/pJ_p,\qquad b+J_p\longmapsto pb+pJ_p
\]
is well-defined. Its kernel is the image of \(B[p]\): if \(pb=pa\) for \(a\in J_p\), then \(b-a\in B[p]\). Also
\[
\dim_{\mathbb F_p}(J_p/pJ_p)\le\dim_{\mathbb F_p}J_p[p]\le\dim_{\mathbb F_p}B[p]<\infty.
\]
Indeed, if \(k\) independent classes in \(J_p/pJ_p\) are represented by elements \(j_i\), their generated subgroup \(F\) is a finite abelian \(p\)-group. The independent images force \(\dim F/pF\ge k\), and the elementary structure theorem for finite abelian \(p\)-groups gives \(\dim F[p]=\dim F/pF\). Since \(F[p]\subseteq J_p[p]\), the inequality follows. Both kernel and image of the displayed map are therefore finite. The subgroup \(J\) decomposes into its primary components, so the assertion holds for all of the finitely many primes. Consequently \(\bar D[k]\) is finite for every positive integer \(k\) by the fiber argument for multiplication by \(p\) in Lemma 3 and primary decomposition.

For a coset \(g\bar D\) in \(\bar G=G/J\), centrality implies that the equation \((gd)^k=1\) is equivalent to \(d^k=g^{-k}\); its set of solutions is empty or a translate of the finite group \(\bar D[k]\). Since there are finitely many cosets, \(\bar G\) has finitely many elements of each given finite order. Also the set \(\mathcal P\) of primes occurring as orders of prime-order elements of \(\bar G\) is finite: such an element lies in \(\bar D\) or maps to a prime-order element of the finite group \(\bar G/\bar D\).

The subgroup \(\bar S=S/J\) is finite, since it embeds into \(G/D\). Choose \(A\) consisting of a representative in \(S\) for each element of \(\bar S\). Choose \(W\) consisting of one representative in \(G\) for each element of \(\bar G\setminus\bar S\) of \(p\)-power order at most \(p|\bar S|\), for \(p\in\mathcal P\). This set is finite by the preceding paragraph, and avoids \(S\).

Suppose \(K\) satisfies the hypotheses. Its image \(\bar K\) contains \(\bar S\) since the representatives in \(A\) lie in \(S\cap H_n\). If \(\bar K\not\subseteq\bar S\), there is a \(p\)-element \(u\in\bar K\setminus\bar S\) for some \(p\in\mathcal P\): every element of the finite group \(\bar K\) is the product of its primary power components in its own cyclic subgroup, so if all these components always belonged to \(\bar S\), the whole group would. Follow the powers of \(u\) by \(p\) until first entering \(\bar S\); the preceding power \(v\) lies outside \(\bar S\) and \(v^p\in\bar S\). In particular
\[
\operatorname{ord}(v)=p\,\operatorname{ord}(v^p)\le p|\bar S|.
\]
Some \(w\in W\) represents \(v\). Since \(v\in\bar K\), take \(k\in K\) representing \(v\). Then \(k^{-1}w\in J\cap H_n\subseteq S\cap H_n\subseteq K\), so \(w\in K\), contradiction. Thus \(\bar K\subseteq\bar S\). The kernel \(J\) lies in \(S\), so \(K\subseteq S\). \(\Box\)

## 5. Pattern-stabilizers: (1) implies (2)

Let \(G\) act continuously on a zero-dimensional second-countable Hausdorff space \(X\). Choose a countable family \((U_i)_{i\ge0}\) of clopen sets separating points, which exists by zero-dimensionality and second countability. Define a finite pattern for each \(x\in X\) by
\[
P_n(x)(i,h)=\mathbf 1_{U_i}(h\cdot x)\qquad (0\le i\le n,\ h\in H_n).
\]
Put
\[
K_n(x)=\{a\in H_n:P_n(a\cdot x)=P_n(x)\}.
\]

The group \(H_n\) acts on these finite patterns by right multiplication on the \(H_n\) coordinate, so \(K_n(x)\) is a subgroup of \(H_n\). Write \(S_x=\operatorname{Stab}_G(x)\). The following facts will be useful:

- \(S_x\cap H_n\subseteq K_n(x)\). If \(h\notin S_x\), then \(h\notin K_n(x)\) for all sufficiently large \(n\), because some clopen \(U_i\) distinguishes \(h\cdot x\) from \(x\).
- If \(m\le n\), then \(K_n(x)\cap H_m\subseteq K_m(x)\), by restricting patterns.
- If \(a\in H_n\), then \(K_n(a\cdot x)=aK_n(x)a^{-1}\), by changing coordinate \(h\) to \(ha\) in the pattern.
- If \(a\in K_n(x)\) and \(m\le n\), then \(P_m(a\cdot x)=P_m(x)\), so \(K_m(a\cdot x)=K_m(x)\), even when \(a\notin H_m\). The last equality holds because \(K_m\) is determined by the finite pattern \(P_m\).

By Lemma 4 applied to \(S_x\) and the first fact, there is an integer \(M_x\) such that
\[
K_n(x)=S_x\cap H_n\qquad(n\ge M_x).
\tag{1}
\]
Indeed, choose \(M_x\) so that every later \(H_n\) contains the finite sets \(A\cup W\) of Lemma 4 and every later \(K_n(x)\) avoids \(W\). This assertion is pointwise rather than uniform in \(x\).

For each \(r\ge0\), define \(R_r\) as the equivalence relation generated by the following moves:

- unrestricted \(H_r\)-moves \(x\mapsto a\cdot x\), where \(a\in H_r\);
- for every \(n>r\), moves of level \(n\) given by \(x\mapsto a\cdot x\) with \(a\in K_n(x)\).

These edges are symmetric: for \(a\in K_n(x)\), conjugation by \(a\) preserves \(K_n(x)\), and therefore \(a^{-1}\in K_n(a\cdot x)\). Low-level unrestricted moves are likewise symmetric. All moves stay within \(G\)-orbits. We have \(R_r\subseteq R_{r+1}\), because level \(r+1\) moves become unrestricted while all higher allowed moves remain. Also \(\bigcup_rR_r=E_G^X\), since the \(H_r\)'s exhaust \(G\).

### Finiteness of the classes

Fix \(x\in X\) and \(M\ge\max(r,M_x)\). All moves of level at most \(M\) from \(H_M\cdot x\) stay in \(H_M\cdot x\). If \(y=b\cdot x\) with \(b\in H_M\), then for every \(n>M\) the third fact above and (1) give
\[
K_n(y)=b K_n(x)b^{-1}=b(S_x\cap H_n)b^{-1}
=S_y\cap H_n.
\]
Here \(b\in H_n\), so conjugation by \(b\) preserves \(H_n\). All such higher-level moves fix \(y\). Inductively, the whole \(R_r\)-class of \(x\) stays within the finite set \(H_M\cdot x\).

### Clopenness of the sections

Fix \(g\in G\) and \(m\ge r\) with \(g\in H_m\). We claim that
\[
x\,R_r\,g\cdot x
\quad\Longleftrightarrow\quad
\text{there is an allowed path from \(x\) of levels at most \(m\) with total label exactly \(g\)}.
\tag{2}
\]

The reverse implication is immediate. For the forward one, take a finite allowed path with successive left labels \(a_1,\ldots,a_k\), so its total label is \(h=a_k\cdots a_1\) and \(h\cdot x=g\cdot x\). Append a stationary move labelled \(gh^{-1}\), which fixes the endpoint and belongs to \(K_n(h\cdot x)\) at a sufficiently large level \(n\). This produces a path of total label exactly \(g\).

Suppose the largest level \(N\) of this path exceeds \(m\). We can put all level-\(N\) moves last by the following local swap. Suppose at \(y\) a high move \(a\in K_N(y)\) is followed by a lower move \(b\) of level \(k<N\):
\[
y\longmapsto a\cdot y\longmapsto ba\cdot y.
\]
If \(b\) is constrained by \(K_k\), then \(b\in K_k(a\cdot y)=K_k(y)\) by the fourth fact; if \(b\) is unrestricted it is also allowed at \(y\). So first do \(b\). Since \(b\in H_{N-1}\subseteq H_N\), the third fact gives \(bab^{-1}\in K_N(b\cdot y)\), and then perform the high move \(bab^{-1}\). The endpoint is still \(ba\cdot y\) and the total group label of this pair is unchanged.

Repeated such swaps place all highest-level moves at the end. The remaining lower moves have product \(b_0\in H_{N-1}\) and lead to \(z=b_0\cdot x\). All subsequent level-\(N\) labels lie in the same subgroup \(K_N(z)\): moving by one of its elements preserves this subgroup by conjugation. Their product \(a_0\) belongs to \(K_N(z)\). Since
\[
a_0b_0=g\in H_m\subseteq H_{N-1},
\]
we have \(a_0\in K_N(z)\cap H_{N-1}\subseteq K_{N-1}(z)\). Replace the block of level-\(N\) moves by this single level-\((N-1)\) move (unrestricted if \(N-1=r\)). Repeating finitely many times reduces the maximum level to \(m\) while preserving the exact total label \(g\), establishing (2).

For fixed \(m,r,x\), form a graph on the *finite set of labels* \(H_m\), with edges \(h\to ah\) for \(a\in H_r\) or \(a\in K_n(h\cdot x)\) for some \(r<n\le m\). Membership of each such edge depends clopenly on \(x\): the constrained test is a finite collection of equalities of clopen \(U_i\)-membership tests at group translates. By (2), \(x\,R_r\,g\cdot x\) iff the finite graph has a path from label \(1\) to label \(g\). This reachability is a finite disjunction over simple paths of length at most \(|H_m|-1\), with the zero-length path allowed. Each path test is a finite conjunction of clopen conditions, so \(\{x:x R_r(g\cdot x)\}\) is clopen.

This proof works even for nonfree actions: different labels can represent the same point, but appending the stationary move ensures that the total group label in (2) is exact. It does not use a uniform bound on class sizes.

We have constructed finite \(G\)-clopen equivalence relations \(R_r\) on all \(X\), increasing to \(E_G^X\). This proves (2).

Finally, (2) implies (3) by choosing the binary shift; (3) implies (4) because the liminf of an increasing sequence equals its union. Condition (4) implies (6) since \((\mathbf 1_G,\mathbf 1_G)\) is an orbit pair and must eventually be in the given relations. Together with Sections 1–5, the theorem follows.

## 6. Uniform-finiteness corollary

Although the infinite groups characterized in the theorem admit finite continuous witnesses, they cannot have witnesses with each relation uniformly finite on the binary full shift.

In fact, for any infinite \(G\), suppose \(R\) is \(G\)-clopen and contains \(\mathbf 1_G\) in its field. Given a positive integer \(m\), choose distinct \(g_1,\ldots,g_m\in G\). The clopen sets \(U_{g_i}(R)\) all contain \(\mathbf 1_G\), so their intersection contains a finite cylinder around \(\mathbf 1_G\). Extend its finite data by finitely many fresh-coordinate assignments to ensure pairwise distinct translates \(g_i\cdot x\), using the same coordinate construction as Lemma 2. Then all these distinct translates belong to the same \(R\)-class. Thus no uniformly finite \(R\) can contain \(\mathbf 1_G\) in its field.

In particular, the uniformly finite continuous hyperfinite and uniformly finite continuous liminf variants of Definition 2.6 hold universally, or even for the binary full shift, exactly when \(G\) is finite. For a finite group the full orbit relation is \(G\)-clopen and uniformly bounded by \(|G|\). For any infinite group the above obstruction applies to some relation of any proposed witness, since the constant-one diagonal must be included eventually.

## 7. Source, prior results, and verification status

- Kang–Jackson original paper: https://arxiv.org/abs/2612.23502, v1, 15 December 2026; Sections 2.1–2.3, especially Question 2.22. Proposition 2.18 gives continuous hyperfiniteness for free locally finite actions; our theorem treats all actions, including arbitrary stabilizers. Corollary 2.21 supplies the previously known infinite-order obstruction. The repository's earlier Prüfer example and non-locally-finite proof are credited in the opening.
- Šunkov's primary source for the one deep existing group-theoretic theorem: https://www.mathnet.ru/eng/al1267, printed pages 607–608 of Algebra i Logika 9(5) (1970), 579–615. Its use is explicitly isolated in Section 3. All other algebraic reductions and all continuous approximation constructions above are proved.
- Public exact-phrase searches as of 29 December 2026 for continuous hyperfiniteness together with Černikov/Prüfer groups, prime-order group classification, and the arXiv identifier together with Question 2.22 and Hexagon/WRS found the Kang–Jackson source and related seminars, but no matching classification. Live private Hexagon/WRS coverage is not exhaustive, so priority remains provisional.
- Complete candidate mathematical paper proof; no Lean verification is asserted. It answers the literal Q2.22 by exact group characterization, not merely a counterexample, and strengthens the earlier repository manuscript. The repository problem count should not increase for this extension.

**Independent internal audit.** The exact full-shift definitions and source Questions 2.7–2.8, 2.22 were checked against arXiv v1. The finite-detector argument was separately reviewed, including finiteness of bounded-order elements in the central divisible quotient, transfer from the full shift to every group section using the value one off the subgroup, and exact total-label preservation in the noncommutative path reduction. No gap was identified in this mathematical review; this does not certify external priority or replace independent human review.
