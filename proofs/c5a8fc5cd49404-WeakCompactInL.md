# A weakly compact cardinal in L from local infinitary compactness

**Supplement strengthening the candidate affirmative answer to Feller–Holy, Question 29(4).** Source: *Large cardinal characterizations via compactness for list colourings*, [arXiv:2608.20883v1, Definition 1, Question 29, fourth bullet](https://arxiv.org/pdf/2608.20883v1#page=18). The previous manuscript [InaccessibleInL.md](InaccessibleInL.md) derives an inaccessible cardinal in \(L\). We improve its lower bound to a weakly compact cardinal in \(L\). Together with the immediate upper bound from weak compactness, this gives exact equiconsistency, answering the same original bullet more strongly rather than counting a new question. The arbitrary-cardinal versus least-cardinal qualifications in the earlier manuscript remain unchanged.

## Theorem

Suppose \(\kappa\) is \((\omega_1,\kappa)\)-compact in the sense of Feller–Holy's Definition 1. Then there is an uncountable regular cardinal \(\gamma\leq\kappa\) of the ambient universe such that

\[
L\models\text{“}\gamma\text{ is weakly compact.”}
\]

Conversely, if \(\kappa\) is weakly compact, then \(\kappa\) is strongly inaccessible and \(\kappa^{<\kappa}=\kappa\). Thus there are at most \(\kappa\) many \(L_{\kappa,\omega}\) sentences over a vocabulary of size at most \(\kappa\) (each has syntax size less than \(\kappa\)). The standard weak compactness of \(L_{\kappa,\kappa}\) for \(\kappa\)-sized theories therefore proves that \(\kappa\) is \((\kappa,\kappa)\)-compact in the source’s terminology. Restricting the logic to \(L_{\omega_1,\omega}\) shows it is \((\omega_1,\kappa)\)-compact. Thus ZFC with the existence assertion in Question 29(4) is **equiconsistent with ZFC plus the existence of a weakly compact cardinal**: the upper implication is outright, and the lower consistency interpretation is the inner model \(L\). This does not claim equivalence of the two properties in the same ambient universe, or that the original \(\kappa\) is itself weakly compact.

## Proof

Assume to the contrary that **none** of the uncountable regular ambient cardinals \(\xi\leq\kappa\) that are strongly inaccessible in \(L\) is weakly compact in \(L\). For each such \(\xi\), choose in \(L\) a \(\xi\)-Aronszajn tree \(T_\xi\): at a strongly inaccessible cardinal, the tree property is equivalent to weak compactness. The tree has height \(\xi\), each level has size less than \(\xi\) in \(L\), and it has no branch cofinal in height \(\xi\) in \(L\). Since \(L\) satisfies choice, its nodes may be identified with ordinals below \(\xi\), and we use a code

\[
(A_\xi,R_\xi,h_\xi)
\]

where \(A_\xi\subseteq\xi\) is the node set, \(R_\xi\subseteq A_\xi\times A_\xi\) is the strict tree order, and \(h_\xi:A_\xi\to\xi\) is the height function. All three are constructible sets of ordinals or finite tuples of ordinals (with the function represented by its graph). There are at most \(\kappa\) many such triples to be selected; this selection is made in the ambient ZFC universe, or by the canonical constructible well-order.

Apply the previous manuscript's local ultrapower construction, with the extra requirement that the small elementary submodel \(M\prec H(\theta)\) of size \(\kappa\) contains **each of the three sets** in each selected tree code as an element. This can be done together with all its original requirements: these additional parameters are at most \(\kappa\) many, and take \(\theta\) regular exceeding \(2^{\kappa^{<\kappa}}\) and large enough for all the relevant constructible levels. In particular each chosen constructible code belongs to \(H(\theta)\), and \(H(\theta)\) recognizes its constructibility. For a direct justification, each code is a subset of \(\xi\) or of a finite Cartesian power of \(\xi\), so using a constructible bijection for ordinal products, condensation in \(L\) places it before some constructible level of index less than \(\kappa^{+L}+\omega\). Alternatively choose \(\theta\) above all the constructibility ranks of these at most \(\kappa\) many particular codes. Every \(L_\eta\) of index \(\eta<\theta\) is computed correctly in \(H(\theta)\): the levels and the construction sequence have hereditary size less than \(\theta\), and the \(\operatorname{Def}\) operation uses absolute set-structure satisfaction.

Let

\[
j:W\longrightarrow N
\]

be the actual elementary embedding between the transitive collapses of \(M\) and its local ultrapower obtained in the previous manuscript's Sections 1–3. Recall the precise facts established there:
- \(W,N\) are transitive set models of ZFC without power set, with collection;
- \(\kappa+1\subseteq W\), the collapse of \(M\) fixes all these ordinals and all elements of \(L_\kappa\), and \(j\) has critical point \(\omega_1\leq\gamma\leq\kappa\);
- that \(\gamma\) is regular in the ambient universe and strongly inaccessible in \(L\);
- both transitive models compute their constructible hierarchy correctly at the indices they possess.

These facts hold unchanged with the larger parameter requirement: the fine M-ultrafilter argument only uses \(|M|=\kappa\), elementary submodelhood, and the displayed original parameters. External countable completeness of that local ultrafilter is what gives an actual well-founded target. No closure of \(M\) under countable sequences is assumed.

Our contrary hypothesis now provides the selected constructible Aronszajn-tree code for \(\xi=\gamma\); denote it simply by \((A,R,h)\). All three sets belong to \(W\) and are unchanged by the collapse: each ordinal below \(\gamma\) belongs to \(M\) and is fixed by the collapse, as are their finite ordered tuples, so each element of each coded set is present in \(M\) and fixed. Also, \(M\)'s assertion that the code is constructible passes to \(W\); by elementarity,

\[
N\models\text{“}(j(A),j(R),j(h))\text{ is a constructible tree code.”}
\]

Consequently \(j(A),j(R),j(h)\) really belong to \(L\). Indeed, for a transitive set model of collection and separation, every constructible level it computes is the actual corresponding level, by induction and absoluteness of set-structure satisfaction. Thus its assertion that a set is constructible implies actual membership in \(L\); global power set is not needed for computing \(\operatorname{Def}(X)\).

In \(W\) the coded tree has height \(\gamma\) and each level is nonempty and has size less than \(\gamma\). For clarity, these tree assertions and the required enumeration witnesses hold in \(H(\theta)\): all nodes, relations, predecessor-chain order isomorphisms and enumerations of the levels have hereditary size at most \(\kappa\). Hence the assertions hold in \(M\) and its transitive collapse. As \(j\) is elementary,

\[
N\models\text{“}(j(A),j(R))\text{ is a tree of height }j(\gamma)
   \text{ with height function }j(h).”}
\]

The ordinal \(\gamma<j(\gamma)\) belongs to the transitive target. Choose a node \(v\in j(A)\) on its level \(\gamma\), which exists in \(N\). It is an ordinal, since \(j(A)\subseteq j(\gamma)\).

We verify that every level **strictly below** \(\gamma\) of the image tree is exactly the original level. Fix \(\alpha<\gamma\) and write

\[
A_\alpha=\{s\in A:h(s)=\alpha\}.
\]

This set belongs to \(W\) by separation. In \(N\), its image \(j(A_\alpha)\) is the image tree's level \(\alpha\), because \(j(\alpha)=\alpha\). Choose in \(W\) a surjection \(g:\delta\twoheadrightarrow A_\alpha\) for some ordinal \(\delta<\gamma\). Such a map exists in \(H(\theta)\), since the original tree's levels have size less than \(\gamma\) in \(L\), and hence in the ambient universe; all the parameters needed to express the existence of this surjection are in \(M\), so a witness and its ordinal length may be chosen in \(M\) by elementarity and passed to the collapse. The length is indeed an actual ordinal less than \(\gamma\) because \(W\) is transitive. Then \(j(g):\delta\twoheadrightarrow j(A_\alpha)\) in \(N\), and for every \(i<\delta\),

\[
j(g)(i)=j(g(i))=g(i),
\]

since \(g(i)\) is an ordinal below \(\gamma\). It follows that \(j(A_\alpha)=A_\alpha\), with both sides understood as the same actual set of ordinals. Also \(j(R)\) restricted to any two original nodes agrees with \(R\), by elementarity of \(j\) and the fact that \(j\) fixes each original node.

Now in \(L\) form

\[
B=\{s\in j(A):s\,j(R)\,v\}.
\]

All the parameters are in \(L\) (in particular \(v\) is an ordinal), so \(B\in L\). The target \(N\) has a predecessor-chain enumeration of \(v\) of order type \(\gamma\), by its tree assertion and the choice of the node's height. Because the target is transitive, that chain and its order type are actual. In particular \(B\) contains exactly one predecessor on each image level \(\alpha<\gamma\), and no predecessors on other levels. The paragraph above identifies these levels with the levels of the original tree, and identifies the relations there. Thus \(B\subseteq A\) is a chain in \((A,R)\) meeting every level below \(\gamma\). This is a cofinal branch in the selected original tree, and is a set of \(L\), contrary to its choice.

We conclude that at least one uncountable regular ambient cardinal \(\gamma\leq\kappa\) is weakly compact in \(L\). \(\square\)

## Scope and references

- The well-foundedness, critical point, and constructible-strong-limit arguments are taken from the immediately preceding candidate proof [InaccessibleInL.md](InaccessibleInL.md); the additional tree-code parameters and the fixed-level argument are the strengthening here.
- The standard tree characterization of weak compactness is that a strongly inaccessible cardinal with the tree property is weakly compact, applied **inside \(L\)**. The branch obtained must therefore belong to \(L\), and it does; existence of an ambient branch alone would not suffice.
- Interpreting \(L\) gives the lower consistency direction, and the standard weak compactness characterization and the syntax-size bound give the opposite direction, hence the stated exact equiconsistency. Neither the first bullet about \(\aleph_{\omega_1}\) nor the least-cardinal versions of the second and third bullets is resolved by this strengthening alone. A weakly compact cardinal in \(L\) also gives inaccessible cardinals below it there, so its constructible initial segment is a transitive set model of ZFC with an inaccessible, yielding that weaker relative consistency assertion internally.
- Bounded searches by the original question number and authors and the local infinitary compactness/constructible weak compactness terminology did not locate a matching theorem for this local language-bounded hypothesis. The standard global compactness result for \(L_{\omega_1,\omega}\) concerns arbitrary signatures and is stronger, yielding a measurable via global countably complete ultrafilters; that does not establish the present result for the local property. This supplement is a candidate strengthening of the existing answer and should not alter the number of original questions counted.


For a [further conditional strengthening](LocalCompactGCHLower.md), if $2^{<\kappa}\leq\kappa$, an ambient weakly compact cardinal at most $\kappa$ exists. Under global GCH the least local compactness threshold is the least weakly compact cardinal. This conditional result is not counted separately.
