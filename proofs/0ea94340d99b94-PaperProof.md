# Two quantifier blocks and Łoś's theorem without choice

**Source question.** Toshimichi Usuba, *Variants of Łoś's theorem*, [arXiv:2501.14990v1 (24 January 2025), Question 2.8, p. 7](https://arxiv.org/pdf/2501.14990v1#page=7), and the matching [published May 2025 RIMS Kôkyûroku 2315, DOI 10.17983/301932, p. 7 of the article PDF](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2315-07.pdf#page=7), ask whether over ZF the following principle is equivalent to Łoś's theorem: for all structures \(M\) and ultrafilters \(U\), if the ultrapower \(M^I/U\) is \(\Sigma_2\)-elementarily equivalent to \(M\), then it is elementarily equivalent to \(M\). Here the hierarchy is the ordinary first-order quantifier-alternation hierarchy, and equivalence concerns sentences, not formulas with parameters. The answer is **yes**, even for each individual ultrafilter and a fixed finite relational language. The construction applies without any change to measures on measurable cardinals.

## Theorem

In ZF, fix any ultrafilter \(U\) on a set \(I\). The following are equivalent.

1. \(U\text{-}\mathrm{AC}_I\): for every family \(\langle A_i:i\in I\rangle\) of nonempty sets, some function \(f\) on \(I\) satisfies \(\{i:f(i)\in A_i\}\in U\).
2. For every structure \(M\), if \(M\) and \(M^I/U\) agree on all \(\Sigma_2\) sentences then they are elementarily equivalent.
3. The assertion in (2) restricted to the single fixed finite relational language consisting of three unary predicates and two binary relations.

Indeed, if (1) fails, in that fixed language there is a structure \(M\) for which \(M\equiv_{\Sigma_2}M^I/U\) but a particular \(\Pi_3\) sentence distinguishes them. No completeness assumption on \(U\) is needed, and the same \(U\) is retained.

The implication (1) to (2) follows from the usual proof of Łoś's theorem using \(U\text{-}\mathrm{AC}_I\) to select existential witnesses on a member of \(U\). This is also Usuba's Theorem 1.2. The implication (2) to (3) is immediate. The rest of the note proves the converse by explicit construction.

## 1. The witness forest

Suppose (1) fails, witnessed by \(\langle A_i:i\in I\rangle\). Thus no function on \(I\) chooses an element of \(A_i\) on a member of \(U\). Since \(U\) is a proper filter, \(I\ne\varnothing\).

We use the relational language \(\mathcal L=\{G,R,L,E,F\}\), where \(G,R,L\) are unary predicates for group, root and leaf, respectively, \(E\) is the parent relation from groups to roots, and \(F\) is the parent relation from roots to leaves. There is deliberately **no predicate for being a dead or a live root**. All elements below are tagged tuples of the indicated kinds, so the three sorts are disjoint and all listed labels are unique.

The groups are \(g(i,m)\), for \(i\in I\), \(m\in\omega\). For each group \(g(i,m)\) attach exactly the following roots:

* live roots \(r(i,m,n)\), for \(n\in\omega\);
* dead roots \(d(i,m,a,n)\), for \(a\in A_i\), \(n\in\omega\).

For every live root \(r(i,m,n)\), attach leaves \(l(i,m,n,k)\) for \(k\in\omega\). Dead roots have no leaves. Define \(E\) and \(F\) by exactly these incidences, and take no other relations. This defines a set structure \(M\) in ZF by Replacement and Separation; in particular it does not choose an element of every \(A_i\). The words live and dead in the proof designate semantic properties (having a leaf, or having none), not additional language symbols.

Let \(N=M^I/U\). In ZF the quantifier-free part of Łoś's theorem is valid, simply by the definition of the quotient relations and the ultrafilter property for finite Boolean combinations. We use only this part in analyzing \(N\), not the full theorem that we are trying to characterize.

The structure \(N\) is again a three-level forest: each element is in exactly one of the three sorts, each root has exactly one group parent, and each leaf has exactly one root parent. To see existence of those parents explicitly, normalize a representative to have the appropriate sort at every coordinate, replacing exceptional coordinates by one fixed element of that sort. Then apply the definable parent map coordinatewise. There exist fixed elements of all three sorts, since \(I\ne\varnothing\); this uses only a single choice of an index. Uniqueness of the parents and absence of other incidences follow directly from quantifier-free Łoś. Both structures have infinitely many groups: already \(g(i_0,m)\), for a fixed \(i_0\in I\), give such groups in \(M\) and distinct constant classes in \(N\).

Every group of either structure has infinitely many live roots. In \(N\), if a group has a representative \(i\mapsto g(s_i,m_i)\) of group sort throughout, its roots with representatives \(i\mapsto r(s_i,m_i,n)\), for \(n\in\omega\), are pairwise distinct; and their leaf representatives are supplied by the above canonical labels. Every root of \(N\) is either represented by live roots on a member of \(U\), or by dead roots on a member of \(U\). In the former case it has infinitely many leaves, by applying the canonical leaf labels for each fixed \(k\in\omega\) on this member of \(U\) and any fixed leaf elsewhere. In the latter case it has no leaf, by quantifier-free Łoś and the definition of \(F\) in \(M\). Thus all live roots in either structure have infinitely many leaves and all dead roots none.

Every group of \(M\) has infinitely many dead roots: for a single specified \(i,m\), take any \(a\in A_i\) and vary \(n\). Likewise every constant group of \(N\) has infinitely many dead roots, by constant classes. No uniform choice of the \(a\)'s is used in either assertion. There may be nonconstant groups of \(N\) without dead roots; this will distinguish the theories at three quantifier blocks.

## 2. Exactly the same two-block sentence theory

A finite subset of a forest is parent-closed if it includes the group parent of each root and the root parent of each leaf that it contains. The parent closure of a finite subset is finite (the height is two). Call a matching between two finite parent-closed sets *marked* if it is an isomorphism of the induced \(\mathcal L\)-structures and also, externally, matches each root's live/dead status. This last mark is not part of \(\mathcal L\).

Each finite tuple of \(M\) can be matched, together with its parent closure, by its corresponding constant tuple in \(N\), with a marked matching. Every finite tuple of \(N\) can also be matched in \(M\): match its parent closure by choosing finitely many distinct groups and inside each group finitely many distinct live and dead roots according to the tuple's marks, and finally finitely many distinct leaves on the live roots as required. Every group of \(M\) has infinitely many roots of each status, and each live root has infinitely many leaves. These finite choices are valid in ZF.

**Extension observation.** Given a marked matching of finite parent-closed sets in either direction between \(M\) and \(N\), every finite tuple extending the matched parameters in one structure has a tuple in the other structure with the same quantifier-free \(\mathcal L\)-diagram over the parameters.

Proof: Take the parent closure of the parameters and the new tuple. Match any new groups to fresh groups (infinitely many are available), then match each new root to a fresh **live** root of its matched group (infinitely many are available). For an already matched root the marks agree, so if some additional leaves are specified then its counterpart is live. For a new root we have chosen it live. Match new leaves to fresh distinct leaves of their corresponding root. All new groups, roots and leaves can be chosen successively, finitely many in total. If a new root was dead in the first structure, choosing a live root in the second is harmless: the finite tuple in the first structure contained no leaf attached to that dead root, and we choose no leaf attached to the new root in the second either. Neither being live nor being dead is a quantifier-free predicate. Parent uniqueness and the use of distinct fresh elements ensure that no extra atomic incidences appear between selected elements. Thus the resulting finite parent-closed sets are isomorphic in the actual relational language, although the newly added pairs of roots need not have equal marks. This suffices for the observation. \(\square\)

Let a \(\Sigma_2\) sentence be put in prenex form
\[
  \exists \bar x\,\forall\bar y\;\psi(\bar x,\bar y)
\]
with \(\psi\) quantifier-free (either block may be empty). If it holds in one forest, choose its finite tuple of witnesses there and a marked matching in the other forest as just established. If the universal assertion failed in the other forest on any finite tuple \(\bar y\), the extension observation in the reverse direction would transfer the quantifier-free counterexample \(\neg\psi\) to the original forest. This is impossible. Hence the sentence also holds in the other forest. The argument works in both directions, so
\[
                         M\equiv_{\Sigma_2}N.
\]
All witnesses and choices in this argument are finite. We do not use any compactness, saturation, choice of infinite families of parameters, or any non-atomic case of Łoś's theorem.

## 3. A single three-block sentence distinguishes them

In the actual language of the two forests consider the sentence
\[
\Phi=\forall g\,\exists r\,\forall l\;
  \bigl(\neg G(g)\ \lor\ (R(r)\land E(g,r)\land\neg F(r,l))\bigr).
\]
This is \(\Pi_3\), and says that every group has a root without any leaves. It holds in \(M\), because every \(A_i\) is nonempty.

In \(N\), consider the group \(b=[i\mapsto g(i,0)]_U\). If it had a dead root represented by \(h:I\to M\), then the analysis in §1 gives a member of \(U\) on which \(h(i)\) is a dead root, and the atomic relation \(E(b,[h]_U)\) gives a member of \(U\) on which it belongs to the group \(g(i,0)\). On the intersection, \(h(i)=d(i,0,a_i,n_i)\) with \(a_i\in A_i\). The unique third label \(a_i\) can be extracted from the tagged tuple without any choice; use a fixed default value (e.g. the empty set) outside the intersection. The resulting function on \(I\) chooses from \(A_i\) on a member of \(U\), contradictory to the choice of the family. Thus \(b\) has no dead root and every one of its roots has a leaf. Consequently \(N\not\models\Phi\).

Together with §2 this proves (3) implies (1), by contraposition, and completes the theorem. In particular, universally quantifying over \(U\), the equivalence in Usuba's Question 2.8 follows from Usuba's already established equivalence between the universal \(U\)-choice principle and Łoś's theorem (Theorem 1.2 / *A note on Łoś's theorem without the Axiom of Choice*, Lemma 3.1).

## 4. Application at a measurable critical cardinal

The construction does not change the given measure and makes no use of its incompleteness. This is pertinent to the choiceless theory of large cardinal embeddings, where a complete measure need not satisfy Łoś's theorem. In particular, Karagila–Yuan, [*Critical embeddings*, arXiv:2401.02951v2 (30 July 2026), Theorem 3.1, pp. 5–6](https://arxiv.org/pdf/2401.02951v2#page=5), start with a measurable cardinal \(\kappa\) and construct a symmetric extension in which \(\kappa\) remains critical but \(U\text{-}\mathrm{AC}_\kappa\) fails for every measure \(U\) on \(\kappa\). In that model a critical cardinal is measurable, and a measure here means a nonprincipal \(\kappa\)-complete ultrafilter (their introduction, p. 1). Thus for every such measure there is a finite-language witness to the precise two-block/three-block distinction above. Their Remark 3.2 moreover allows the countermodel to retain \(\mathrm{DC}_{<\eta}\) for a chosen regular \(\eta<\kappa\), in particular countable choice. This is a relative large-cardinal example of the new distinction, using their published construction as input; no new preservation claim for their symmetric system is made.

## Literature scope

The fixed-ultrafilter choice characterization and earlier equivalence variants are Usuba's Theorems 1.2–1.4 and the 2024 note, not results claimed here. Our contribution is the two-block conditional equivalence of Question 2.8, in the stronger fixed-ultrafilter finite-language form, witnessed at a complete measure as above. The RIMS article PDF retains the same question. Bounded independent literature searches of the exact paper title, arXiv identifier, question number and the two-block ultrapower equivalence terminology did not reveal a matching solution. Four direct Hexagon work-index queries (paper title, identifier 2501.14990, Sigma2 ultrapower Usuba, and Usuba Question 2.8) returned zero matches. The repository tree as of bbea8803d45d8498b4abc9a0510292b0d69a22d7 shows separate prior work on failure of Łoś under determinacy, not this characterization. These are bounded searches; this does not certify worldwide priority. Not formally verified in Lean or externally peer-reviewed.

## 5. A sharp hierarchy at every finite quantifier depth

The same idea gives a stronger conclusion. For every \(n\ge 2\) and every fixed ultrafilter \(U\) failing \(U\text{-}\mathrm{AC}_I\), there is a structure \(M_n\) in the fixed relational language \(\{G,P\}\) (\(G\) unary, \(P\) binary) such that
\[
        M_n\equiv_{\Sigma_n} M_n^I/U,
        \qquad M_n\not\equiv_{\Pi_{n+1}}M_n^I/U.
\]
In particular, replacing the two-block hypothesis in Question 2.8 by any fixed finite number of quantifier blocks still gives exactly the same choice principle.

Here are the details. All structures are forests of height at most \(n\), with \(G\) selecting the top roots and \(P(x,y)\) meaning that \(y\) is an immediate child of \(x\). Define two canonical rooted trees of each positive height parameter \(k\), denoted \(A^k,B^k\). Type \(A^1\) is a root with countably many children that are leaves, and type \(B^1\) is a root with no children. For \(k>1\), type \(A^k\) has countably many children of each of the types \(A^{k-1},B^{k-1}\) (attach a full copy of the corresponding canonical tree below each child), whereas type \(B^k\) has countably many children of type \(A^{k-1}\) only. This finite recursive definition supplies an explicit natural-number label for each child of a specified type and node. It also has terminal nodes at height parameter 0. We freely use the same type names for trees in which each specified multiplicity is infinite instead of necessarily countably infinite. Formally the type of a node with height parameter 0 is terminal, and the positive-height type is determined recursively by the types and the specified presence or absence of child families just described. These are metatheoretic labels, not unary predicates in the language.

Let \(\alpha_1(x)=\exists y\,P(x,y)\), \(\beta_1=\neg\alpha_1\), and for \(k>1\) put
\[
 \alpha_k(x)=\exists y\,(P(x,y)\land\beta_{k-1}(y)),
 \qquad \beta_k(x)=\neg\alpha_k(x).
\]
Induction gives a \(\Sigma_k\) formula \(\alpha_k\) true at roots of type \(A^k\) and false at roots of type \(B^k\); \(\beta_k\) is \(\Pi_k\) and has the reverse truth values. The assertion here concerns nodes of the indicated height parameter, as is sufficient at every recursive step.

For the same family \(\langle A_i:i\in I\rangle\) without a choice function modulo \(U\), construct \(M_n\) with top roots \(g(i,m)\), for \(i\in I,m\in\omega\). Each top root has canonical children of type \(A^{n-1}\) indexed by \(\omega\) and rare children of type \(B^{n-1}\) indexed by \(A_i\times\omega\). Below each child attach the complete corresponding canonical tree; its nodes are tagged by the top root and child labels followed by the finite path of child labels. Every top root of \(M_n\) is therefore of type \(A^n\). The finite nature and explicit canonical labels of the attached trees guarantee that no choice is used in forming this structure.

Let \(N_n=M_n^I/U\). Again only quantifier-free Łoś is needed. For each element, its depth below a top root is a uniquely determined number in \(\{0,\ldots,n\}\): take the unique such depth on a member of \(U\), since this is a finite partition. Each non-top node has exactly one parent, obtained by applying the explicit definable parent map coordinatewise after normalizing the representative. A representative of depth \(d>0\) can also be normalized to depth \(d\) throughout, using an arbitrary fixed node of that depth elsewhere. If the original representative has depth \(d\) on a nonempty subset, there certainly is a node of that depth. For every positive-height node below a top root, its type is determined by the unique one of the finite alternatives \(A^k,B^k\) that holds at its representative nodes on a member of \(U\), where \(k=n-d\). This really is its type in the forest \(N_n\): by downward induction on remaining height, every child of that node has an allowed type (because the incident parent and child labels are in the required relation on a member of \(U\)); for each allowed type there are infinitely many distinct children, from their explicit coordinatewise natural-number labels, on that same member of \(U\) with a fixed default element elsewhere. Type \(B^1\) admits no child by the same atomic incidence test. A terminal node at depth \(n\) has no child because no such incidence occurs at that depth in \(M_n\). Thus there is no loss of a prescribed child family below the top roots. This verifies the recursive type assertion without transferring the higher-quantifier formulas \(\alpha_k,\beta_k\).

At the top of \(N_n\), every group always has infinitely many canonical \(A^{n-1}\) children by the same explicit labels. If it has any rare \(B^{n-1}\) child, then it has infinitely many, since that child's \(A_i\)-label on the member of \(U\) where it has the prescribed top parent can be copied into every natural-number-indexed rare child there. Consequently every top root of \(N_n\) is of type \(A^n\) or \(B^n\), and there are infinitely many constant top roots of type \(A^n\). The particular top root \([i\mapsto g(i,0)]_U\) is of type \(B^n\): a rare child over this root would, by extraction of its \(A_i\)-label on the member of \(U\) where the parent group and child type agree, choose from \(A_i\) modulo \(U\). Thus the \(\Pi_{n+1}\) sentence
\[
                \forall x\,(G(x)\longrightarrow\alpha_n(x))
\]
is true in \(M_n\) and false in \(N_n\). Here \(\alpha_n\), a formula with a root parameter, is evaluated by the actual recursive types just verified, and has \(n\) alternating quantifier blocks beginning existentially.

It remains to check agreement on **all** \(\Sigma_n\) sentences. We use an elementary alternating-block matching argument, supplying its proof to avoid any appeal to saturation or choice. Consider \(n\) blocks of moves; in each block a finite tuple is selected in one forest, and a matching finite tuple must be found in the other. The selecting side alternates between blocks; either forest may start. Maintain an isomorphism on the finite parent closures of all selected elements, including all finitely many ancestors up to the top. It must preserve the depth of each node, and it may match nodes of unequal types, but only a pair \(A^k,B^k\) with the same height parameter \(k\). For any such mismatch, with \(r\) blocks remaining **including the current block**, maintain the following invariant:

* if the currently selecting side is the poor side (the node of type \(B^k\)), then \(r\le k\);
* if the currently selecting side is the rich side (the node of type \(A^k\)), then \(r<k\).

Start with empty matched subsets. For a block, process the parent closure of its new tuple from top to bottom. Match a new top root of type \(A^n\) to a fresh top root of that same type, possible in either forest. If the selected top root has type \(B^n\) in \(N_n\), match it to a fresh \(A^n\) in \(M_n\); the current side is poor at this mismatch and \(r\le n\). Match fresh children of a same-type pair to fresh children of the same type. For existing mismatched parents, there are two cases. If the selecting side is poor \(B^k\), every child selected (if any) has type \(A^{k-1}\) and can be matched to an available child of the same type on the rich side. If the selecting side is rich \(A^k\), the invariant forces \(k\ge2\), since \(r\ge1\). Its new \(A^{k-1}\) children match identically, while any new \(B^{k-1}\) child must be matched to an available \(A^{k-1}\) child on the other side. This creates a mismatch of height parameter \(k-1\) at which the selecting side is now **poor**, and \(r<k\) gives \(r\le k-1\). Thus processing further descendants in the same block preserves the invariant. At height parameter 1, a rich parent has infinitely many terminal children if its type is matched; a poor parent has none. A mismatched rich parent of height parameter 1 cannot occur on the currently selecting side, by the invariant, so there is no obstruction. Each prescribed family of children is infinite; only finitely many vertices are being matched, so fresh distinct children remain available whenever needed. The matching preserves child-parent incidence and does not create unwanted incidences, since ancestors were included and every non-top node has a unique parent. Terminal nodes cause no further requirements. This completes each block. On a change of selecting side, \(r\) decreases by one, and the two invariant inequalities imply their required counterparts with sides interchanged. Induction completes all \(n\) blocks.

To see why this proves the sentence assertion, write a \(\Sigma_n\) sentence in prenex form with at most \(n\) alternating blocks starting existentially and a quantifier-free matrix (pad with empty blocks if necessary). If it were true in one forest and false in the other, choose finite witnesses for true existential blocks in the former and finite witnesses against false universal blocks in the latter; the other side's tuples are supplied by the matching construction. After each block the two resulting residual quantified assertions retain opposite truth values. At the last block this would produce opposite truth values of the quantifier-free matrix on matched tuples, contradicting its preservation by the finite isomorphism. This is a finite inductive argument, requiring only the finite choices made in each block. It works whichever forest has the true sentence. Hence \(M_n\equiv_{\Sigma_n}N_n\), completing the asserted hierarchy.

This strengthens the fixed-ultrafilter form of Question 2.8 without adding a new numbered problem. It likewise applies to the same complete measures in the Karagila–Yuan model in §4. A bounded search for quantifier-alternation ultrapower/Łoś-theorem results without choice did not find this finite-depth conclusion; the novelty claim remains bounded.
