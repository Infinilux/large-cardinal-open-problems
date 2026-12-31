# Toward the big Ramsey spectrum of Hall's group: every noncyclic finite group has infinite degree

**Status:** candidate paper proof; no claim of peer review, Lean verification or priority.  
**Source question:** D. Mašulović and V. Toljić, [*Hall's universal group does not have finite big Ramsey degrees*, §4, Open Problems 1 and 2](https://arxiv.org/html/2607.23618v3#S4). **Scope:** this resolves the entire noncyclic part of Problem 2; the nontrivial cyclic groups in Problems 1–2 are **not** settled here.

## 1. Statement and a Ramsey transfer

Let \(H\) be the countable universal homogeneous locally finite group of Philip Hall. Its subgroups which are isomorphic to a finite group \(P\) are called copies of \(P\). Its structural big Ramsey degree is the least \(t\) such that, for every finite coloring of these copies, a subgroup \(H'\cong H\) sees at most \(t\) colors; put \(t=\infty\) if none exists. Infinite structural degree also implies infinite embedding degree.

**Theorem.** Every noncyclic finite group has infinite big Ramsey degree in \(H\). Thus among nontrivial finite groups only cyclic groups can possibly have finite degree. This is a necessary condition, not an if-and-only-if.

The inputs from earlier work are (a) the infinite big Ramsey degree of **each** single edge type in the countable universal homogeneous complete graph \(R\) with countably many edge labels, by [Hubička–Konečný–Todorcevic–Zucker, Theorem 1.1](https://arxiv.org/html/2505.22561v2#S1), and (b) the infinite degree of \(C_p^2\) in \(H\) for each prime \(p\), a special case of Mašulović–Toljić, Corollary 4.5(c). The transfer below is their Section 4 argument phrased with a complete ambient labeling.

**Transfer observation.** Suppose \(J_0,J_1,\ldots\) are pairwise nonisomorphic finite groups and, for some \(n\), a countable locally finite group contains an order-\(n\) element \(x_i\) for each vertex \(i\) of \(R\), all distinct, such that
\[
  \langle x_i,x_j\rangle\cong J_k\quad\text{whenever }R(i,j)=k.
\]
Then \(J_0\) has infinite degree in \(H\) (and similarly each \(J_k\)).

Indeed, make the set of order-\(n\) elements of \(H\) into a complete labeled graph \(\Gamma\): label a pair by \(k\) if it generates \(J_k\), and use **label 1 as the default** for all other pairs. Only label 0 is the target. Then a 0-edge of \(\Gamma\) generates exactly \(J_0\). Embed \(\Gamma\) into \(R\) by universality. Every \(H'\cong H\) contains a copy of the stipulated locally finite group; thus its order-\(n\) vertices contain an induced copy of \(R\). No single global parameter needs to lie in every \(H'\).

For any \(t\), let \(d=\binom{|J_0|}{2}\). Choose a finite coloring of 0-edges of \(R\) with more than \(dt\) colors surviving on every copy of \(R\); for unordered edges this follows also from the embedding version by the fixed finite automorphism factor. Pull it back along the embedding of \(\Gamma\). Color each subgroup of type \(J_0\) by the set of colors of its generating 0-edges; this set has size at most \(d\), and only finitely many palettes occur. On any \(H'\) at most \(t\) palettes would give at most \(dt\) colors on its 0-edges, contradicting its embedded \(R\). This proves the observation. To target another \(k\), relabel it 0 first.

Also, infinite degree passes from subgroup to finite supergroup: if \(P\le G\), color each copy of \(G\) by the palette of its \(P\)-subgroups. Every copy of \(P\) in \(H'\) extends to some copy of \(G\) there by Hall's finite extension property, and a finite \(G\) contains only a fixed finite number of copies of \(P\). This proves the assertion by the same palette bound (cf. Mašulović–Toljić, Corollary 4.4).

## 2. Folding equal-order marked generators

Say that \((P;a,b)\) is a **foldable symmetric pair** if \(P=\langle a,b\rangle\) is finite noncyclic, \(a,b\) have the same order \(n\), the exchange \(a\leftrightarrow b\) extends to an automorphism, and a homomorphism \(P\to C_n\) sends both to one generator. In particular \(a\notin\langle b\rangle\). We do *not* require a homomorphism killing \(b\) and fixing \(a\).

**Folding lemma.** If \(P\) has such a pair then \(P\) has infinite degree in \(H\).

*Proof.* Double \(P\) over \(\langle b\rangle\):
\[
       L=P_1*_{\langle c\rangle}P_2,
       \qquad (a_1,b_1)=(u,c),\quad (a_2,b_2)=(v,c).
\]
There is an involution of \(L\) interchanging the factors. The word \(uv^{-1}\) is cyclically reduced of syllable length 2, so has infinite order. There are homomorphisms \(r_1,r_2:L\to P\) with
\[
(r_1(u),r_1(v),r_1(c))=(a,b,b),\qquad
(r_2(u),r_2(v),r_2(c))=(b,a,b).
\]
One factor maps identically to \(P\), the other by the fold onto \(\langle b\rangle\).

We recall why this particular \(L\) is residually finite. Identifying the two factors identically in \(P\) defines a retraction with finite-index kernel meeting all conjugates of the factors trivially. It therefore acts freely on the Bass–Serre tree, hence is free. This kernel is finitely generated (finite index in a finitely generated group) and residually finite. A nonidentity kernel element is separated by a finite-index normal subgroup of the kernel, then by taking its finitely many \(L\)-conjugates' intersection. Elements outside the kernel are already separated by \(P\). This is the standard virtually-free argument (Serre, *Trees*, I.4, I.5).

Take finite quotients \(L_i\) of \(L\) that retain both \(r_1,r_2\) as factors and in which the orders of the image of \(uv^{-1}\) are unbounded: for any \(M\), separate \((uv^{-1})^{M!}\) from 1 and take the product with \(r_1,r_2\). Write \(u_i,v_i,c_i\) for the images. The marked groups \(\langle u_i,c_i\rangle,\langle v_i,c_i\rangle\) are each isomorphic to \((P;a,b)\): they are quotients of the factors and \(r_1,r_2\), respectively, are inverse on these images. Put \(J_i=\langle u_i,v_i\rangle\), with these ordered generators. Every \(J_i\) maps onto \(P\) via \((u_i,v_i)\mapsto(a,b)\) (and in reverse order). Select a sequence \(i=1,2,\ldots\) with \(|J_i|>|P|\) strictly increasing, using the unbounded orders. As the 0-coordinate model take \(L_0=P\), \((u_0,v_0,c_0)=(a,b,b)\), \(J_0=P\).

Enumerate the vertices of \(R\). At each unordered pair \(e=\{i,j\}\), \(i<j\), of label \(k\), assign one coordinate \(L_k\). In the product of all coordinates define \(x_i\) to be \(u_k\) at edges where \(i\) is the smaller endpoint, \(v_k\) where it is the larger, and \(c_k\) at all other edges. All have order \(n\); every two are distinct, as witnessed in their pair-coordinate.

For \(i<j\) with label \(k\), the projection of \(\langle x_i,x_j\rangle\) to its own coordinate is onto \(J_k\). In any *other* coordinate, the two entries either coincide at \(c_\ell\) or form a marked pair of the form \((u_\ell,c_\ell)\), \((v_\ell,c_\ell)\) or their reverses. Each of these is a marked homomorphic image of \((P;a,b)\), by the fold, the two isomorphic legs, and symmetry. This includes \(\ell=0\), where \((v_0,c_0)=(b,b)\). As \(J_k\) itself maps with its marked generators to \((P;a,b)\), every relation holding in its own coordinate holds in all coordinates. Consequently the projection to \(J_k\) is also injective.

Finally the subgroup generated by all \(x_i\) is locally finite, despite the unbounded sizes of the coordinate groups. For a finite list of generators, finitely many coordinates have two endpoints on the list. All remaining coordinates see either the constant tuple \(c_\ell\), or precisely one distinguished entry in a repeated \(c_\ell\) tuple. Up to marked isomorphism, these generate only finitely many groups: \(C_n\) and the two-generator legs isomorphic to \(P\), with finitely many possible marked positions (and the degenerate folded leg in \(L_0\)). Keeping one representative of each marked type leaves the generated group unchanged and embeds it in a finite product of finite groups. The transfer observation now proves the lemma. ∎

## 3. The quaternion obstruction

The pair of usual generators of \(Q_8\) cannot fold to a generator of \(C_4\), because its abelianization has exponent two. Here a central lift replaces the folding argument.

Start with the labeling of Section 2 for \(P=V_4=\langle a,b\rangle\), with \(a,b\) independent involutions. This yields a locally finite group \(U\) generated by involutions \(d_i\) so that an edge of label \(k\) gives a group \(J_k=\langle d_i,d_j\rangle\) of increasing orders, with \(J_0=V_4\) and every \(J_k\) mapping onto \(V_4\) by the two marked generators. This step could equally use the dihedral family in Mašulović–Toljić.

On \(V=\bigoplus_{i<\omega}\mathbb F_2 e_i\), use the group \(E=V\times\mathbb F_2\) with multiplication
\[
 (v,e)(w,f)=(v+w,e+f+B(v,w)),\qquad
 B(v,w)=\sum_{i\ge j}v_iw_j.
\]
The bilinear cocycle identity proves associativity; all sums are finite. Put \(z=(0,1)\), \(q_i=(e_i,0)\). Then \(q_i^2=z\), and distinct \(q_i,q_j\) anticommute modulo the central sign \(z\), i.e. \(q_iq_j=zq_jq_i\). The subgroup generated by two is \(Q_8\): it has the eight normal forms \(q_i^\alpha q_j^\beta z^\epsilon\), \(\alpha,\beta,\epsilon\in\{0,1\}\), all distinct by the coordinates and \(z\ne1\). The group \(E\) is locally finite by finite support.

In \(E\times U\) take \(x_i=(q_i,d_i)\). For a label-\(k\) edge the subgroup these two generate projects onto \(J_k\). The first component modulo \(z\) is determined by the second component via the marked map \(J_k\to V_4\cong\langle q_i,q_j\rangle/\langle z\rangle\). Its projection kernel is therefore contained in \(\langle(z,1)\rangle\), and contains \((z,1)=x_i^2\). In fact the marked group is the pullback of \(Q_8\) and \(J_k\) over \(V_4\): its order is \(2|J_k|\), equal to that of the pullback, in which it is contained. The isomorphism type therefore depends only on \(k\); at \(k=0\) it is \(Q_8\), and the types at different labels have distinct orders. All \(x_i\) have order four. The transfer observation proves \(T(Q_8,H)=\infty\).

## 4. Exhaustion of finite noncyclic groups

If a noncyclic Sylow \(p\)-subgroup contains two commuting independent elements of order \(p\), it contains \(C_p^2\). Otherwise it has a unique subgroup of order \(p\): choose an order-\(p\) subgroup in its center, and any other order-\(p\) subgroup would commute with it. The classical unique-subgroup theorem says that a finite \(p\)-group with a unique subgroup of order \(p\) is cyclic or generalized quaternion (the latter only for \(p=2\); see D. J. S. Robinson, *A Course in the Theory of Groups*, Theorem 5.4.10). Every noncyclic generalized quaternion group contains \(Q_8\). Thus the preceding obstructions cover all groups with a noncyclic Sylow subgroup.

In the remaining case all Sylow subgroups of \(G\) are cyclic. The Hölder–Burnside–Zassenhaus theorem (Robinson, Theorem 10.1.10, [text](https://eclass.uoa.gr/modules/document/file.php/MATH784/D.J.S.%20Robinson%20A%20Course%20in%20the%20Theory%20of%20Groups.pdf)) writes \(G=C_m\rtimes C_n\), \(\gcd(m,n)=1\). If the action is trivial, \(G\) is cyclic. Otherwise a generator \(t\) of the complement acts nontrivially on some order-\(p\) subgroup \(W\le C_m\): the kernel of reduction \(\mathrm{Aut}(C_{p^a})\to\mathrm{Aut}(C_p)\) is a \(p\)-group, whereas \(|t|\) is prime to \(p\). Write \(W\) additively, and let \(t\) act by \(\lambda\ne1\) in \(\mathbb F_p^\times\).

In \(P=W\rtimes\langle t\rangle\), take \(a=(0,t)\), \(b=(1,t)\). They are conjugate by translation \(h=(1-\lambda)^{-1}\in W\), have order \(n\), and generate \(P\), since \(ba^{-1}=(1,1)\) generates \(W\). Projection to \(\langle t\rangle\) is a fold. The automorphism obtained by applying negation on \(W\) (fixing \(t\)) and then conjugating by \(h\) sends \((x,t)\) to \((1-x,t)\); it exchanges \(a,b\). The folding lemma applies to \(P\), and the finite-supergroup argument applies to \(G\). This finishes the proof. ∎

## Scope and priority notes

Mašulović–Toljić already cover noncyclic abelian groups, dihedral examples and their finite supergroups, among others. Those are not new results here. The two parts not supplied by their prime-edge argument are the common-square quaternion obstruction and the foldable-pair construction covering the remaining nonabelian cyclic-Sylow groups. The general theorem rules out even the non-solvable periodic examples: for example \(\mathrm{SL}_2(5)\) has generalized quaternion Sylow 2-subgroups and cyclic odd Sylow subgroups, and is not solvable. Thus the Sylow description alone in the discussion following their Problem 2 does not justify solvability; the quaternion obstruction handles this case without that inference.

Searches for the precise Hall-group title, arXiv number, noncyclic/quaternion extension, indexed Hexagon/WRS entries and matching repository work did not reveal a prior statement of the general theorem. Searches are not exhaustive, particularly for non-indexed postings. No conclusion about \(T(C_n,H)\), \(n>1\), is inferred from the graph coding above; in a fixed cyclic group, two generators of one order are heavily dependent, and the same construction does not provide a universal edge labeling.