# Tree-size Craig interpolation by increasing sets of boxes

**Written proof for review.** This strengthens the [earlier sequent argument on main](https://github.com/Infinilux/xiaoti-kuangzuo/blob/24a1c675a7b84b729bf409a3cc51bd2aeaa6074b/research-audits/TransitiveModalCraigTreeSize.md) for the same question. We give a separate semantic proof. No formal verification or priority claim is intended.

The question occurs in the last paragraph of §7 of ten Cate, Kuijer and Wolter, [*The Size of Interpolants in Modal Logics*, LICS 2026, art. 26](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.26/LIPIcs.LICS.2026.26.html#sec-7) ([extended version, arXiv:2511.04577v2](https://arxiv.org/pdf/2511.04577v2#page=24)). Their §3 distinguishes distinct subformulas from occurrences. Their Theorem 1.6 uses the former measure by default. Here the output is counted with every occurrence.

**Theorem.** Let \(L\) be K4, S4, GL or Grz and \(\varphi\to\psi\in L\). Put
\[
 m=\#\{\text{distinct boxed subformulas of }\varphi\}
   +\#\{\text{distinct boxed subformulas of }\psi\},\qquad
 r=|\operatorname{sig}(\varphi)\cap\operatorname{sig}(\psi)|.
\]
There is a Craig interpolant of modal depth at most \(m\) and tree size at most
\[
 O\big((m+1)^{m+1}2^m(r+1)2^r\big).
\]
Thus \(n\) distinct input subformulas suffice for an output tree of size \(2^{O(n\log(n+1))}\). This is a single exponential with a polynomially bounded exponent. We leave the linear-exponent bound and the separate uniform interpolation questions aside.

We use the language of §2, with \(\top,\neg,\wedge,\Box\) primitive. Write K4 for transitive frames and S4 for reflexive transitive frames. For GL take transitive frames with no infinite ascending chain, and for Grz take partial orders with no infinite strictly ascending chain. In particular every nonempty set of successors in either of the last two cases has a maximal member, in the strict order. The proof works directly with these semantics, including infinite models.

## 1. Local tests and the separator to be built

Use sides \(1,2\) with respective initial demands \(\varphi,\neg\psi\). Let \(D_i\) be the set of original boxes of side \(i\), tagged by \(i\), and \(D=D_1\sqcup D_2\). For \(b\in D\) write its formula as \(\Box A_b\). The same formula can have two tags. Write \(X_i=X\cap D_i\) for \(X\subseteq D\). Contents and other demands stay on their own side throughout.

A problem has the following data.

* A set \(S\subseteq D\) of boxes required to be true.
* In Grz only, a set \(G\subseteq D\) requiring the respective guards \(H_b=\Box(A_b\to\Box A_b)\) to be true. Else \(G=\varnothing\).
* Local demands on each side, the initial demands or sets of contents \(A_b\) and negated contents \(\neg A_b\).

Call the conjunction of all requirements of side \(i\) (including its part of \(S,G\)) \(P_i\). For a problem with no pointed model satisfying both \(P_1,P_2\), we construct a formula \(J\) in the **original common atoms**, with
\[
 P_1\models_L J,\qquad P_2\models_L\neg J. \tag{1}
\]
The root has \(S=G=\varnothing\). At the root (1) suffices.

Consider all \(X\) with \(S\subseteq X\subseteq D\), interpreted as the *exact* sets of true original boxes. For each such pair of side choices \(X_1,X_2\) we construct \(J_X\) satisfying (1) under the corresponding extra side requirements that exactly \(X_i\) of \(D_i\) hold. These extra requirements do not occur in the output. Indeed take
\[
 J=\bigvee_{S_1\subseteq X_1\subseteq D_1}
       \ \bigwedge_{S_2\subseteq X_2\subseteq D_2}J_{X_1\cup X_2}. \tag{2}
\]
A world satisfying \(P_1\) supplies a row whose every entry is true. One satisfying \(P_2\) supplies a column whose every entry is false.

For a proposed \(X\), evaluate each side's local demands propositionally, reading an original box as the bit prescribed by \(X_i\), even when testing a content. In S4 and Grz also require \(A_b\) for every \(b\in X\). In Grz require \(A_b\to\Box A_b\) for each \(b\in G\). These tests are necessary at a world of the prescribed type by reflexivity where used. No equality constraints between different tags are needed in the tests.

If the two tests cannot be satisfied by one assignment of the atoms, take for \(J_X\) the disjunction of the complete common-atom descriptions extendible to an assignment passing side 1. The two projected truth sets are disjoint because assignments agreeing on the common atoms can be united. Empty conjunctions and disjunctions mean \(\top\) and \(\bot\). This costs \(O((r+1)2^r)\) tree nodes. Henceforth fix a joint passing assignment.

## 2. Witness problems

For a missing box \(c\in D\setminus X\) consider the following new problem. It retains **only** the indicated requirements, with \(\neg A_c\) on the side of \(c\). Write \(X^-=\{A_b:b\in X\}\) with tags retained.

| Logic | New \(S\) | New \(G\) | New local demands |
| --- | --- | --- | --- |
| K4, S4 | \(X\) | \(\varnothing\) | \(X^-,\neg A_c\) |
| GL | \(X\cup\{c\}\) | \(\varnothing\) | \(X^-,\neg A_c\) |
| Grz | \(X\) | \(G\cup\{c\}\) | \(X^-,\neg A_c\) |

In Grz only consider \(c\notin G\). If \(c\in G\setminus X\), the local guard test already forces \(\neg A_c\) at the current reflexive world.

In K4 and S4 also make a **local witness test** for each missing \(c\). Ask whether any joint atom assignment passes the new problem's local tests at exactly \(X\). This imposes \(X^-\) even in K4. It imposes none of the parent's discarded local demands.

**Claim.** Some considered \(c\) has a witness problem with no joint model, and in K4 and S4 we can require in addition that its local witness test fails.

Suppose otherwise. In K4 and S4, for each missing box whose local witness test passes choose one passing assignment. For every other considered missing box take a joint model of its witness problem at a distinguished point. Restrict each model to the submodel generated by that point and take disjoint copies. Every point in every copy satisfies \(X^-\), by the local demands at the distinguished point and the boxes \(X\) there. In Grz every point in the copies also satisfies each old guard's content.

Form a new root with the fixed joint passing assignment. Give it access to all points of all the copies. Make it reflexive just in S4 and Grz. In K4 and S4 introduce one more point for each chosen local witness assignment. Make these additional points a single cluster, with all edges between them including loops, each seeing every point of the copies. The root sees the whole cluster. There are no further new edges. An empty cluster and an empty family of copies are allowed. The result is transitive, with the required reflexivity or order conditions. In GL and Grz adjoining just the new root cannot create a forbidden infinite chain.

Here is the truth check in detail. Old copies have unchanged forward relations. At the root and at every cluster point prove simultaneously, by induction on original subformulas on both sides, that evaluation agrees with the assigned atoms and prescribed box bits. For \(b\in X\) all accessible old points satisfy \(A_b\). All accessible new points pass the test for \(A_b\), including the root when reflexive, so the induction hypothesis applies. For each missing \(c\), a distinguished point of a copy or a cluster point witnesses failure by \(\neg A_c\), using the induction hypothesis in the cluster. The remaining Grz case \(c\in G\setminus X\) uses the root itself as explained above. Boolean steps are immediate. Thus even coincident formulas on different sides must receive their actual truth values. The old guards hold at the Grz root since their contents hold there by the test and in all copies. This covers guards which happen also to be original boxes. We have built a joint model of the parent, a contradiction. This proves the claim.

## 3. Lifting a separator

Choose one \(c\) from the claim for each locally compatible \(X\). Recursively obtain a separator \(I\) for that witness problem. Put
\[
 J_X=\begin{cases}
 \Diamond I & c\in D_1,\\
 \Box I & c\in D_2.
 \end{cases}
\]
To verify this, on the side **without** the chosen tag every successor satisfies that side of the witness problem. True boxes and old guards persist by transitivity and the contents of the true boxes hold there. On the side **with** the tag, a successor falsifying \(A_c\) exists by exactness of the side's box choice. In GL and Grz choose a maximal such successor \(v\). In GL it satisfies \(\Box A_c\) because all its successors are strict and satisfy \(A_c\). In Grz it satisfies \(H_c\). Indeed \(A_c\) fails at \(v\), and at every strict successor of \(v\) both \(A_c\) and \(\Box A_c\) hold. This proves the required existential assertion on that side. Applying (1) for \(I\) gives the two asserted lifts, with no new atoms.

## 4. Termination and counting occurrences

Along a path of recursive calls let \(X^1,\ldots,X^d\) be the exact sets at the **departing** nodes, one for each edge. Each omits at least its chosen \(c\). The sets are increasing by inclusion because each next \(S\) contains the departing \(X\).

* In K4 and S4 the next call cannot depart at the same \(X\). Its test there is exactly the failed local witness test in the claim. In GL the next \(S\) already adds the missing \(c\). Thus for these three logics the departing sets strictly increase and \(d\le m\).
* In Grz each edge adds a fresh member to \(G\), so again \(d\le m\), even if some \(X\)'s repeat.

These bounds justify the recursion, for instance by building the finite tree of joint impossibility problems first and extracting separators upwards. Each edge contributes one modal operator along an output path.

For fixed \(d\), at most \((d+1)^m\) nodes occur at depth \(d\). Record for each tagged box the first index in \(1,\ldots,d\) at which it belongs to the departing set, or record that it never does. This determines the whole increasing sequence. At a given node there is at most one child for a given \(X\), since we chose just one failing witness problem for that entry. Thus the sequence determines the path, including in Grz. Summing over \(0\le d\le m\) gives at most \((m+1)^{m+1}\) calls. Each contributes at most \(2^m\) entries and their Boolean assembly, with the stated propositional cost per terminal entry. Every child formula is used once at its parent, also after expanding disjunction and diamond in the primitive language. This counts the unshared formula tree and proves the theorem.
