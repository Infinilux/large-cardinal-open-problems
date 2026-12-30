# The boundary dimension comparison fails on the three-regular tree

**Status:** Complete paper proof, pending independent review.
**Theorem.** There is a finitely generated solvable subgroup \(G\leq\operatorname{Aut}(X)\) of the automorphism group of the three-regular tree \(X\), and a \(G\)-invariant bounded end-essential tree-decomposition \((T,\beta)\) with singleton adhesions and only one \(G\)-orbit of edges of \(T\), such that
\[
 \operatorname{asdim}_{\mathrm B}(G\curvearrowright\partial T)=0,\qquad
 \sup_{j\in V(T)}\operatorname{asdim}_{\mathrm B}(G_j\curvearrowright\partial X_j)=0,
 \qquad
 \operatorname{asdim}_{\mathrm B}(G\curvearrowright\partial X)=\infty .
\]
Here \(X_j=X[\beta(j)]\), \(G_j=\operatorname{Stab}_G(j)\), the symbols used by the source. This is a negative answer to Chris Karpinski and Bobby Miraftab, [*Hyperfiniteness of boundary actions via tree decompositions*, Question 7.1, version 2](https://arxiv.org/html/2608.14748v2#S7). The construction is not cocompact on \(X\). It strengthens the [companion counterexample to automatic dimension control in Question 7.2](https://github.com/Infinilux/xiaoti-kuangzuo/blob/09a20e64/research-audits/KarpinskiMiraftabInducedBorelAsdim.md) by realizing it inside an actual faithful boundary action satisfying the decomposition hypotheses. The finite-quotient calculation is repeated below so that the proof can be read independently.

For an action of a countable group with a proper invariant word-length function, use the Schreier extended metric \(\rho(x,y)=\min\{|g|:gx=y\}\). Borel asymptotic dimension at most \(k\) means that at every radius \(r>0\) there is a Borel equivalence partition with uniformly bounded diameters, such that each radius-\(r\) ball meets at most \(k+1\) classes. The exact finite bound for each radius may depend on the radius but not on the class or orbit. We use the same definition as [Conley–Jackson–Marks–Seward–Tucker-Drob](https://mathweb.ucsd.edu/~bseward/Files/asymdim.pdf). Equivariant Borel isomorphisms are isometries for a fixed group length, and restricting to invariant Borel subspaces cannot increase dimension.

## 1. Finite binary trees for the detecting quotients

Let \(J=\mathbb Z\wr\mathbb Z\), equipped with a finite symmetric generating set \(S\) given by the unit lamp at zero, the shift, and their inverses. For \(n\ge1\) let \(\sigma_n:J\to Q_n\) be a quotient onto a finite 2-group of the form
\[
 Q_n=(\mathbb Z/m_n\mathbb Z)\wr(\mathbb Z/L_n\mathbb Z),
\]
with \(\sigma_n\) isometric on the radius-\(n\) word ball for quotient word length. To construct it, take \(m_n,L_n\) to be suitably large powers of \(2\), sending the shift modulo \(L_n\) and each lamp function to the sums of its values by residue class modulo \(L_n\), with values reduced modulo \(m_n\). This is a surjective homomorphism, since the sums respect translation and all base lamp coordinates and the cyclic shift are obtained. All nonidentity elements in the radius-\(4n\) ball avoid its kernel: choose \(L_n\) exceeding the absolute values of their nonzero shifts and the diameters of their finite lamp supports, and \(m_n\) exceeding the absolute values of their nonzero lamps. For a shift-zero nonidentity element, distinct support positions then remain distinct and some lamp remains nonzero. This kernel avoidance gives the asserted isometry on the radius-\(n\) ball: any strictly shorter quotient connecting word between two images of such points would produce a nonidentity kernel element of length at most \(4n\).

For each \(n\), choose a descending subgroup chain of \(Q_n\) from \(Q_n\) to \(\{1\}\) with successive indices two. Such a chain exists by induction for finite 2-groups (take a maximal proper subgroup at each stage; it has index two). The successive partitions into left cosets give a finite rooted full binary tree \(B_n\), with leaf set \(Q_n\); left multiplication acts by rooted automorphisms. Put a post-leaf copy of the full infinite binary tree at each leaf, identifying the leaf with its new root. The action acts on leaves by multiplication and leaves the infinite binary suffix unchanged, using the same suffix labels at each leaf.

Take a ray \(a_1,a_2,\ldots\) with root \(a_1\). At \(a_n\) attach the root of the tree \(B_n\) by one extra edge, with the expanded post-leaf trees just described. The result \(R\) is a rooted full binary tree: each \(a_n\) has its tail child and its \(B_n\)-root child, every nonleaf in \(B_n\) has two children, and the old leaves have the children of the infinite suffix tree. Its boundary is the disjoint union
\[
 \{\infty\}\ \sqcup\ \bigsqcup_{n\ge1}(Q_n\times 2^\omega),
 \tag{1}
\]
with \(\infty\) the end of the distinguished tail ray; the \(n\)-th piece is clopen with the displayed product topology. The Borel space in (1) will carry the desired action.

## 2. The action on the global tree and its decomposition

Let
\[
 H=\bigoplus_{m\in\mathbb Z}J_m,\qquad
 G=H\rtimes\langle t\rangle,\qquad
 tJ_m t^{-1}=J_{m+1}.
\]
Use \(S_0\cup\{t,t^{-1}\}\) as generators, with \(S_0\) the copy of \(S\) in \(J_0\). The group \(G\) is finitely generated, with derived length at most three because \(J\) is metabelian and \(G/H\) is abelian. Give \(H\) the rooted action on \(R\) that fixes the \(a_n\)'s, uses \(\sigma_n(h_n)\) on \(B_n\), and fixes suffix labels. For a proper metric on \(H\) and each \(r>0\), finitely many coordinates \(I_r\) suffice to contain the supports of all elements in its radius-\(r\) ball. On the pieces \(Q_n\times 2^\omega\) with \(n\notin I_r\), each point is fixed by that ball. For \(n\in I_r\), partition the piece by \(Q_n\times\{u\}\) for each suffix \(u\). These are finite classes of uniformly bounded diameter, because only finitely many \(n\)'s occur, and at each of them the diameter is independent of \(u\) (the action on that piece fixes the suffix and is transitive on the finite quotient). Use singleton classes elsewhere, including \(\infty\). This is a Borel dimension-zero partition. The same proof works for the twist by any shift of the coordinates.

Form \(G\times_H R\) as a disjoint union of rooted copies \(R_j\), \(j\in\mathbb Z\), indexed by \(t^jH\). Use the convention \([gh,x]=[g,hx]\), with \(G\) acting by left multiplication in the first coordinate. Add an external spine, a bi-infinite path on vertices \(v_j\), and join \(v_j\) by an edge to the root of \(R_j\). The action on the spine is translation by the \(t\)-exponent, so the joining edges and the entire graph are preserved. The result \(X\) is a connected tree in which every vertex has degree three: spine vertices have the two spine neighbors and one root neighbor, and a rooted binary-tree vertex has two children and one parent (the root's parent is \(v_j\)). It is locally finite and hyperbolic.

The action is faithful. A nonzero exponent moves the spine, so consider \(1\ne h\in H\) and choose \(m\) with \(h_m\ne 1\). Since the quotients detect every fixed nonidentity element for all sufficiently large \(n\), choose \(n\) with \(\sigma_n(h_m)\ne1\). In copy \(R_{m-n}\), the action of \(h\) is that of \(t^{-(m-n)} h t^{m-n}\) in \(R\), whose coordinate \(n\) is \(h_m\); its nontrivial image moves a leaf of \(B_n\). Consequently \(G\leq\operatorname{Aut}(X)\) with the intended group structure.

Let \(T\) be the bi-infinite line on indices \(j\in\mathbb Z\), with the same translations as the spine, and put
\[
 \beta(j)=\{v_j,v_{j+1}\}\ \cup\ V(R_j).
\]
These bags cover \(X\) and its edges and satisfy the running-intersection condition: a spine vertex \(v_j\) belongs exactly to the two consecutive bags \(j-1,j\), and any other vertex belongs to exactly one bag. The decomposition is \(G\)-invariant. Each induced bag is connected, successive bags intersect in just the vertex \(v_{j+1}\), and there is one edge orbit on \(T\). Thus Definition 4.1's bounds hold directly with adhesion cardinality bound \(1\), adhesion diameter bound \(0\), and every intrinsic \(D_j=0\) (also apply the source's Lemma 4.7). At each decomposition edge, its two sides contain tails of every ray in the corresponding two spine ends: rays in either spine end eventually follow that half of the spine. This verifies end-essentiality in Definition 4.4. The action on the two endpoints \(\partial T\) fixes each. The stabilizer \(G_j=H\) acts on \(\partial X_j\) as the shifted \(H\)-action on \(\partial R\), since the two additional spine vertices contribute no ends to this bag. The first two dimensions in the theorem are therefore zero.

## 3. The dimension of the whole boundary

In the rooted copy \(R\), restrict in each \(Q_n\)-piece of (1) to one fixed suffix, for example \(0^\omega\), and discard the tail point. This is an \(H\)-invariant Borel subset identified with \(Z=\coprod_n Q_n\), whose action on \(Q_n\) is via \(\sigma_n(h_n)\). The corresponding ends in all the attached trees form a \(G\)-invariant Borel subset of \(\partial X\) equivariantly isomorphic to \(G\times_H Z\). Indeed the set of ends entering any one rooted copy is a clopen cylinder, and the correspondence inside it is given by the ray from its root; distinct fiber ends stay distinct in the ambient tree. Then use the countable disjoint union of these cylinders. In particular this correspondence preserves the full \(G\)-action metric, not just the metric of the stabilizer.

For completeness, the induced space contains the following isometric test subspaces. Send \(x\in Q_n\) to \([t^{-n},x]\), the copy of \(Q_n\) at level \(-n\) of the spine. Every \(s_0\in S_0\) acts there as \(s_n\) because \(t^n s_0t^{-n}=s_n\), so the induced distance is at most quotient word distance. Conversely, a word in \(S_0\cup\{t,t^{-1}\}\) sending one of these points to another has total shift exponent zero. Collecting the shift letters to the right shows that each \(S_0\)-letter contributes a single \(J\)-letter in the coordinate equal to the partial shift exponent preceding it. The coordinate-zero word, after conjugation by \(t^n\), is what acts on \(Q_n\) in this copy. Its length is at most the original word length. Thus no ambient shortcut shortens the quotient distance.

A finite Borel asymptotic dimension \(k\) of \(\partial X\) would therefore, for each fixed radius \(r\), provide partitions on all \(Q_n\) with one diameter bound \(D\) and at most \(k+1\) classes per \(r\)-ball. Pull the partitions back to \(J\) via \(\sigma_n\) and take a pointwise convergent subsequence in \(2^{J\times J}\). The limit is an equivalence relation, whose classes have diameter at most \(D\): a fixed equivalent pair is eventually equivalent at a stage where its two points lie in an isometric ball. Each \(r\)-ball of \(J\) meets at most \(k+1\) classes in the limit; otherwise the pairwise inequivalence of a finite set of representatives would hold at a late stage, and their images belong to one \(r\)-ball there. This proves \(\operatorname{asdim}(J)\le k\). Yet \(J\) contains \(\mathbb Z^m\) in its lamp group for each finite \(m\), and each inclusion is a coarse embedding (the restricted proper invariant metric is coarsely equivalent to a subgroup word metric). The classical \(\operatorname{asdim}\mathbb Z^m=m\) gives a contradiction, proving \(\operatorname{asdim}_{\rm B}(G\curvearrowright\partial X)=\infty\).

The example is consistent with the hyperfiniteness theorem of the source and does not require an obstruction to hyperfiniteness: the global boundary orbit relation is smooth. In fact the two spine ends are fixed, the tail ends in each copy form a single countable orbit, and the other ends are classified by the pair consisting of their finite-quotient index and their unchanged suffix. The obstruction is the lack of uniform bounded-diameter partitions in the orbit metrics, and not the Borel complexity of the abstract orbit equivalence relation.
