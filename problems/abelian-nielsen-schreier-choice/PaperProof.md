# Abelian Nielsen–Schreier implies Choice, even for congruence subgroups

**Status:** candidate paper proof, pending independent review. Lean 4.36.0 checks the proof steps of Sections 1–3 and 5–7 at the type level; run `lake build` in [lean](lean/). The choice-graph constructions in Sections 3 and 6 explicitly use decidable equality of predicates. These checks do not encode internal ZF satisfaction or reprove the cited classical subgroup and Multiple Choice theorems.

**Original conjecture:** Dhruv Kulshreshtha and Isabella Scott, *Free abelian groups and the Axiom of Choice*, [arXiv:2612.21525v1](https://arxiv.org/abs/2612.21525), Introduction, p. 3 (PDF p. 3). They conjecture that the assertion \(\mathrm{NS}_{\rm ab}\), that every subgroup of a free abelian group is free abelian, is equivalent to the Axiom of Choice over ZF. The authors establish \(\mathrm{NS}_{\rm ab}\Rightarrow \mathrm{AC}_{\rm fin}\) and the corresponding result for submodules over all PIDs, but leave the abelian case open. This note gives a short affirmative answer, with two strengthenings.

## 1. A congruence lifting lemma

All constructions below are in ZF; the lemma itself does not use Foundation. If \(S\) is any set, let \(F=\mathbb Z^{(S)}\), with its given standard basis \((e_s)_{s\in S}\). For every subgroup \(G\le F\) admitting a basis \(B\), every integer \(m\ge2\) and every \(u\in G\), define
\[
 R_m(u)=\sum_{b\in B} \bigl(c_b(u)\bmod m\bigr)b,
\]
where \(c_b(u)\in\mathbb Z\) is the uniquely determined \(B\)-coefficient of \(u\), and the residue is taken in \(\{0,\dots,m-1\}\).

This is a finite sum, independent of an ordering of \(B\). In particular:

* \(R_m(u)\in G\);
* \(u-R_m(u)\in mG\);
* \(R_m(u)=R_m(v)\) whenever \(u-v\in mG\).

These facts follow coefficient by coefficient. No choice of representatives is hidden in the definition: the representatives are the standard integer residues.

Let \((X_i)_{i\in I}\) be a set-indexed family of nonempty sets, and use the disjoint union \(S=\{(i,x):i\in I,\ x\in X_i\}\). Let \(m_i\ge2\) be prescribed integers. Take
\[
 G = \left\{u\in F:\ \forall i\in I,\quad
       \sum_{x\in X_i} u(i,x)\equiv0\pmod {m_i}\right\}.
\]
Every sum is finite. This is the kernel of the naturally defined homomorphism
\[
 F\longrightarrow\bigoplus_{i\in I} \mathbb Z/m_i,\qquad
 e_{(i,x)}\longmapsto 1_i.
\]

Suppose \(G\) is free abelian, and fix **one** basis \(B\) of \(G\). For each fixed \(i\), \(m_i e_{(i,x)}\in G\) for every \(x\in X_i\). Moreover,
\[
 m_i e_{(i,x)}-m_i e_{(i,y)}
       =m_i(e_{(i,x)}-e_{(i,y)})\in m_iG.
\]
Consequently the value \(r_i=R_{m_i}(m_i e_{(i,x)})\) is constant as \(x\) varies in the nonempty set \(X_i\). It is therefore defined uniquely, **simultaneously for every \(i\)**, by Replacement, with no choice of any \(x_i\).

Now \(m_i e_{(i,x)}-r_i\in m_iG\subseteq m_iF\), so \(r_i\in m_iF\). Since \(F\) is torsion-free there is a unique \(z_i\in F\) with \(m_i z_i=r_i\). For any \(x\in X_i\),
\[
 m_i(e_{(i,x)}-z_i)\in m_iG
 \quad\Longrightarrow\quad e_{(i,x)}-z_i\in G,
\]
again by torsion-freeness in \(F\). Evaluating the defining congruence at coordinate \(i\) yields
\[
 \boxed{\sum_{x\in X_i} z_i(i,x)\equiv1\pmod{m_i}.}
\]
In particular, the set \(C_i=\{x\in X_i:z_i(i,x)\ne0\}\) is finite and nonempty. Every \(r_i,z_i,C_i\) is uniquely defined from the single basis \(B\), the tagged family, and its prescribed moduli. This is the entire lifting lemma.

## 2. Main theorem: a fixed exponent suffices in ZF

**Theorem 1 (ZF).** Fix any integer \(m\ge2\). The following are equivalent.

1. AC.
2. Every subgroup of a free abelian group is free abelian.
3. For every set \(S\), every subgroup \(G\) of \(\mathbb Z^{(S)}\) satisfying \(m\mathbb Z^{(S)}\subseteq G\) is free abelian.
4. For every set-indexed family of nonempty sets, its congruence kernel in Section 1 with all moduli \(m_i=m\) is free abelian.

The implications \(1\Rightarrow2\Rightarrow3\Rightarrow4\) hold by the classical subgroup theorem under AC and by the definitions. For \(4\Rightarrow1\), Section 1 gives a multiple-choice function \(i\mapsto C_i\) for **any** family of nonempty sets. The classical Multiple Choice theorem says that Multiple Choice implies AC in pure ZF (see [Caicedo, Equivalents of the axiom of choice, Theorem 1](https://caicedoteaching.wordpress.com/wp-content/uploads/2009/11/502-equivalents.pdf), or Halbeisen, *Combinatorial Set Theory*, Chapter 5). Thus AC follows.

In particular **already the subgroups of free abelian groups whose quotient has exponent two suffice**. In item 4 with \(m=2\), the quotient is the free \(\mathbb F_2\)-vector space on \(I\), via the displayed homomorphism. Surjectivity uses only the existence of finitely many choices for the finitely many coordinates of an element of that direct sum, which is provable in ZF. No infinite choice is needed to establish surjectivity.

## 3. Direct proof of the full conjecture without Foundation

We can avoid using the Multiple Choice theorem (and thereby avoid Foundation) when we assume the original unrestricted \(\mathrm{NS}_{\rm ab}\). The following works in set theory with atoms as well, using the appropriate axioms of set theory without AC.

For any set \(Y\), index the family by all nonsingleton nonempty subsets \(X\subseteq Y\) and use the tagged copies of \(X\) as above. Assign moduli
\[
 m_X=\begin{cases}|X|,&2\le |X|<\omega,\\2,&X\text{ infinite}.\end{cases}
\]
This prescription is a function in the base theory. Obtain one basis of the resulting congruence kernel using \(\mathrm{NS}_{\rm ab}\) and then all the vectors \(z_X\) by Section 1.

* For infinite \(X\), \(C_X=\{x\in X:z_X(X,x)\ne0\}\) is finite nonempty.
* For finite \(X\) of size \(n\ge2\), the residues \(z_X(X,x)\bmod n\) cannot all be equal: their sum modulo \(n\) is \(1\), whereas \(n\) equal residues sum to \(0\). Let \(D_X\) be the nonempty subset of \(X\) on which this residue is least. It is **proper**.

Define a choice of an element of finite nonempty \(X\subseteq Y\) by downward recursion on its finite size: a singleton chooses its unique element, and a larger finite set chooses the element already assigned to \(D_X\). This recursion defines the function for **all** finite subsets at once; there is no need to choose an initial point or a cyclic order. For each infinite \(X\subseteq Y\), choose the element already assigned to \(C_X\). We have constructed a choice function on \(\mathcal P(Y)\setminus\{\varnothing\}\). As \(Y\) was arbitrary, unrestricted \(\mathrm{NS}_{\rm ab}\) implies AC without using Foundation, including in ZFA. Conversely under AC the usual well-ordering proof of the subgroup theorem does not require Foundation either.

This also explains why the fixed-exponent statement for pure ZF is stronger than using unrestricted kernels in the usual proof, but we do not assert that a **single** fixed exponent suffices in ZFA.

## 4. Proof audit and scope

* The key distinction from the exact augmentation kernel of Kulshreshtha–Scott §4 is to use a congruence kernel. Multiplying a standard basis vector by the modulus puts it in the subgroup, while reducing its subgroup-basis coordinates modulo the modulus gives a class independent of the chosen point.
* The division by \(m_i\) takes place in \(F\), after proving divisibility there. We never claim that \(r_i/m_i\) belongs to \(G\); in fact the final congruence shows that it does not.
* The basis of \(G\) is taken only once. The uniqueness of the residue vector and the unique division are exactly what avoids making choices across the original family.
* The ordinary nonabelian Nielsen–Schreier result was treated by M. Niemiro, [arXiv:2612.02977v1](https://arxiv.org/abs/2612.02977), December 2, 2026. That result is not claimed here. The fixed-field vector-space result of Z. Guo, [arXiv:2612.11596v1](https://arxiv.org/abs/2612.11596), is also not claimed or needed. The present proof concerns the **abelian** conjecture explicitly stated in the later December 14 paper.
* Priority check: searched the original title, the abelian Nielsen–Schreier choice conjecture, congruence/modular and multiple-choice variants, and public arXiv, Hexagon, aiXiv and WRS indexes. No exact resolution was located in these accessible searches; not an exhaustive priority certification.


## 5. Further strengthening: retracts over a fixed ring

**Theorem 2 (ZF).** Let \(R\) be a fixed commutative unital ring with a regular nonunit \(a\) (multiplication by \(a\) on \(R\) is injective, and \(aR\ne R\)). Assume only that every kernel of the form
\[
 G=\ker\left(R^{(S)}\longrightarrow (R/aR)^{(I)},\quad
          e_{(i,x)}\longmapsto 1_i\right)
\]
for an arbitrary tagged family \(S=\coprod_{i\in I}X_i\) of nonempty sets is isomorphic to a retract of a free \(R\)-module. Then AC holds. The proof needs no choice of representatives of \(R/aR\).

**Proof.** Write \(F=R^{(S)}\). Fix just one pair of \(R\)-linear maps \(s:G\to H=R^{(J)}\), \(t:H\to G\) with \(t s=\mathrm{id}_G\). For \(x\in X_i\), the standard vector \(a e_{(i,x)}\) belongs to \(G\). For fixed \(i\), let
\[
 J_i=\{j\in J:s(ae_{(i,x)})(j)\notin aR\}.
\]
This is a finite set independent of \(x\), because
\[
 s(ae_{(i,x)})-s(ae_{(i,y)})=a\,s(e_{(i,x)}-e_{(i,y)})\in aH.
\]
For a single \(x\in X_i\), decompose \(s(ae_{(i,x)})=u+av\), where \(u\) is its restriction to \(J_i\) (zero elsewhere). Such \(v\) exists with finite support because all remaining coefficients lie in \(aR\); regularity of \(a\) also makes division unique. Applying \(t\) gives
\[
 t(u)=a(e_{(i,x)}-t(v)).
\]
Set \(z=e_{(i,x)}-t(v)\in F\). The sum of its coefficients on \(X_i\) is \(1\bmod aR\), since \(t(v)\in G\). Hence its support meets the tagged block \(X_i\). Since multiplication by \(a\) on \(F\) is injective coordinatewise,
\[
 \operatorname{supp}(z)=\operatorname{supp}(t(u))
 \subseteq\bigcup_{j\in J_i}\operatorname{supp}(t(e_j)).
\]
The rightmost union is finite and independent of the auxiliary \(x\). Consequently
\[
 C_i=\{x\in X_i:(i,x)\in\bigcup_{j\in J_i}\operatorname{supp}(t(e_j))\}
\]
is uniquely specified, finite and nonempty. This produces Multiple Choice for arbitrary families, hence AC in pure ZF. \(\square\)

In particular:

1. Over ZF, already the assertion that **every exponent-two congruence subgroup of a free abelian group is a retract of some free abelian group** is equivalent to AC. This does not confuse categorical projectivity with being a retract of a free object: in ZF, free objects on arbitrary sets need not be projective. No categorical projectivity assumption is used.
2. For any fixed nonfield PID \(R\), the assertion that every submodule of a free \(R\)-module is free implies AC, and the converse holds by the ordinary well-ordering proof. Kulshreshtha–Scott §3 use the polynomial ring over a field to recover vector-space bases; the present argument works for **each** nonfield PID, without that route.
3. More generally, for a fixed nonfield integral domain \(R\), the assertion that every submodule of a free \(R\)-module is free is equivalent in ZF to **AC and \(R\) being a PID**. For the additional algebraic conclusion, every nonzero ideal of \(R\) is free; a basis of a nonzero ideal cannot contain two distinct elements \(b,c\), because \(c b-b c=0\) is a nontrivial relation. Thus each nonzero ideal is principal. Conversely use AC and the PID subgroup theorem. Fields do not have a regular nonunit, and the proof makes no claim about the weaker hypothesis concerning only subspaces of free vector spaces over a fixed field.

The same proof covers congruence kernels which merely admit \(s,t\) as above satisfying \(t s(g)-g\in aG\) for all \(g\in G\). Indeed the calculation becomes \(t(u)=a(e_{(i,x)}+w-t(v))\) for some \(w\in G\), which gives the same coefficient congruence and finite support.

**Further proof audit:** \(J_i\) records membership of coefficients in the ideal \(aR\) rather than chosen representatives modulo that ideal. The auxiliary \(u,v,z\) may depend on an individual \(x\), but only the common finite support \(J_i\) and the fixed maps \(s,t\) define \(C_i\). The proof never chooses the auxiliary \(x\) simultaneously across blocks.


**Nonregular-ring variant.** In the preceding proof, replace the hypothesis on \(a\) by the existence of \(a\in R\) such that \(a\notin a^2R\). Put \(L=aR+\operatorname{Ann}_R(a)\). This ideal is proper: \(1=ar+h\), \(ah=0\), would give \(a=a^2r\), which is excluded. Use \(G=\ker(F\to(R/L)^{(I)})\). The sets \(J_i\) are unchanged (test divisibility by \(a\), not membership in \(L\)); they are well-defined by the same equation. In decomposing the tail as \(av\), one needs only finitely many coefficient preimages under multiplication by \(a\) for the individual calculation, which exist in ZF. There is no simultaneous choice across \(I\). If \(t(u)=a z\), then outside the finite support union of the \(t(e_j)\), \(j\in J_i\), every coordinate of \(z\) is annihilated by \(a\), hence belongs to \(L\). But the sum of the coordinates of \(z\) on \(X_i\) is \(1\bmod L\), so at least one of the coordinates **inside** that finite union belongs to the block. Therefore the same \(C_i\) is nonempty.

Thus for any fixed commutative unital ring that is **not von Neumann regular** (i.e. some \(a\notin a^2R\)), the assertion that every submodule of a free \(R\)-module is a retract of a free \(R\)-module implies AC over ZF. This includes rings with zero divisors; the resulting assertion may of course already fail algebraically under AC for a particular ring. We do not assert a new implication for von Neumann regular rings.


## 6. Even pure kernels of epimorphisms between free groups suffice

**Theorem 3 (ZF).** The following are equivalent to AC:

* Every pure subgroup of a free abelian group is free abelian.
* The kernel of every surjective homomorphism between free abelian groups is free abelian.
* The kernel of every surjective homomorphism between free abelian groups is isomorphic to a retract of some free abelian group.

These are restrictions of the original assertion, not assumptions that the given surjections split.

**Proof of the nontrivial direction.** Take any family of nonempty sets, as in Section 1, and let \(q:F=\mathbb Z^{(S)}\to L=\mathbb Z^{(I)}\) send \(e_{(i,x)}\) to \(e_i\). This is surjective in ZF by finite choice. Fix \(m=2\) and consider the surjective homomorphism between free abelian groups
\[
 h:F\oplus L\to L,\qquad h(u,v)=q(u)-m v.
\]
The kernel \(P=\{(u,v):q(u)=m v\}\) is pure: if \(k(u,v)\in P\) for a nonzero integer \(k\), then \(k h(u,v)=0\) and torsion-freeness of \(L\) gives \(h(u,v)=0\). Equivalently, \((F\oplus L)/P\cong L\) is torsion-free.

Projection to the first coordinate identifies \(P\) isomorphically with the congruence kernel \(G=q^{-1}(mL)\) used in Section 1: every \(u\in G\) has a **unique** \(v\in L\) with \(q(u)=mv\); no selection is needed to define the inverse. Therefore if \(P\) is a retract of some free abelian group, \(G\) has that same property. Section 5 gives Multiple Choice and hence AC. Freeness of \(P\) implies the retract assertion. The implications in the other direction under AC are the usual subgroup theorem. \(\square\)

The same reduction holds for a fixed commutative ring \(R\) with a regular nonunit \(a\): replace \(m\) by \(a\), and \(q:R^{(S)}\to R^{(I)}\) with the standard tagged quotient. Then \(q^{-1}(aL)\cong\ker(q-a\,\mathrm{id}_L)\). Thus **over each fixed nonfield PID**, freeness, or even being a retract of a free module, of kernels of surjections between free modules is already equivalent to AC.

For the unrestricted (all kernels) assertion over \(\mathbb Z\), the Foundation-free version of Section 3 also follows: replace the uniform multiplication \(m v\) in \(h\) by the diagonal map on \(L\) multiplying coordinate \(i\) by \(m_i\). This map is injective and has image exactly the elements with coefficients divisible by their specified moduli. Hence the kernel identifies with the variable-modulus kernel in Section 1, giving the direct choice construction without Foundation. For this Foundation-free statement with the weaker retract hypothesis, in the integer case define \(r_i=t\bigl(R_{m_i}(s(m_i e_{(i,x)}))\bigr)\), where the residue operation is taken in the standard free coordinates of the surrounding group. This is independent of \(x\) and the same calculation gives \(z_i\) of Section 1. The finite-block reduction then applies unchanged.

## 7. A basis gives a canonical transversal over torsion

The residue construction is not restricted to the parity kernel. Let \(F\) be any torsion-free abelian group and \(G\leq F\) have a specified free basis \(B\). The quotient map \(\pi:F\to F/G\) admits a set-theoretic section on \(\operatorname{Tor}(F/G)\), definable from \(F,G,B\), in the absence of any choice principle.

For a nonzero torsion class \(q\) let \(m\geq2\) be its exact order and consider any \(x\) with \(\pi(x)=q\). Then \(mx\in G\). The value \(r=R_m(mx)\) does not depend on the lift: two lifts differ by an element of \(G\) and their \(m\)-multiples are congruent modulo \(mG\). Write \(mx-r=mg\) for some \(g\in G\) by the coefficient identities of Section 1. Then \(r=m(x-g)\), so in \(F\) it has the unique \(m\)-th root \(z=x-g\); uniqueness uses torsion-freeness. This root satisfies \(\pi(z)=q\) and is independent of \(x\). Use \(z=0\) for \(q=0\). Replacement by this unique rule gives the section, without choosing any family of lifts. Its image is a transversal for the torsion classes. The section need not be a homomorphism: the nontrivial torsion quotient \(\mathbb Z/2\mathbb Z\) cannot split into \(\mathbb Z\) as a subgroup.

In particular this connects the proof directly to [Kulshreshtha–Scott, Proposition 6.2](https://arxiv.org/html/2612.21525v1#S6). Over ZF, the assertion that every quotient of a free abelian group of exponent dividing \(2\) has a transversal is already equivalent to AC. The same holds with \(2\) replaced by any one fixed \(m\geq2\). For the reverse implication use the tagged kernel from Section 1 with all moduli equal to \(m\). From a transversal, the unique representative of each standard quotient generator has finite support and its coefficient sum on the corresponding tagged block is \(1\bmod m\). Its support there is therefore a finite nonempty subset. This yields Multiple Choice and hence AC over ZF. The forward implication is the ordinary use of AC on the family of cosets. This is a same-result reformulation and sharpening of the source proposition, not a second conjecture solution.
