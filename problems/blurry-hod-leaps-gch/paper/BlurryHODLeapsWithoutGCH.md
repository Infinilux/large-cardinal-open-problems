# Two consecutive blurry-HOD leaps at the first failure of GCH

**Question.** Gunter Fuchs, *Blurry Definability*, Mathematics 10 (2022), 452, [DOI:10.3390/math10030452](https://doi.org/10.3390/math10030452), Section 4, paragraph on the effect of Cohen forcing: can there be a failure of GCH at a cardinal \(\kappa\) while \(\kappa^{++}\), or even \(\kappa^+\), is a leap?

**Answer.** Both can occur simultaneously, and \(\kappa\) can be the first failure of GCH. More precisely, over a constructible ground, for any uncountable regular cardinal \(\kappa\) which is not weakly compact in that ground, there is a cardinal- and cofinality-preserving set-forcing extension satisfying
\[
 2^\alpha=\alpha^+\quad(\text{infinite cardinals }\alpha<\kappa),\qquad
 2^\kappa=\kappa^{++},\qquad
 \kappa^+,\ \kappa^{++}\text{ are leaps}.
\]
In particular, take \(\kappa=\aleph_1\); this requires no large-cardinal consistency assumption. The construction works for every uncountable successor cardinal of the constructible ground. We make no claim that this realizes the same configuration for the ground's weakly compact cardinals.

The proof combines the known Brodsky–Rinot coherent Souslin-tree existence theorem with standard forcing preservation and the branch argument underlying Fuchs's own Theorem 13. The order in which the forcings are analyzed is important: it allows both leaps to be established in the *same* final universe without assuming forward absoluteness of membership in blurry HOD.

## 1. Definitions and the supplied trees

Write \(H_{<\delta}\) for Fuchs's \(<\delta\text{-HOD}\). For a cardinal \(\delta>1\), a set is \(<\delta\text{-OD}\) if it is an element of an ordinal-definable set of cardinality strictly less than \(\delta\); it is in \(H_{<\delta}\) if every member of the transitive closure of its singleton is \(<\delta\text{-OD}\). For \(\lambda>2\), Definition 6 of the source says that the cardinal \(\lambda\) is a leap if
\[
 H_{<\eta}\subsetneq H_{<\lambda}\quad\text{for every cardinal }\eta<\lambda
\]
(with the trivial initial levels understood as in the source). The hierarchy is increasing. Thus for a successor cardinal \(\delta^+\), it suffices to present one set in \(H_{<\delta^+}\setminus H_{<\delta}\), with both classes computed in the very same universe.

We use the following established existence theorem: in \(L\), every uncountable regular cardinal \(\delta\) which is not weakly compact has a normal, splitting, uniformly coherent, streamlined \(\delta\)-Souslin tree. These are trees of ordinal-valued functions of length less than \(\delta\), closed under restrictions, with fewer than \(\delta\) nodes at each level and no antichain of size \(\delta\). Normality gives extensions to all higher levels, and splitting gives at least two immediate successors at each node. Uniform homogeneity means that if \(t,u\) are nodes and \(\operatorname{dom}(t)\le\operatorname{dom}(u)\), replacing the initial segment of \(u\) by \(t\) gives a node again. Coherence means that any two nodes agree at all but finitely many common coordinates.

For precise references, see A. M. Brodsky and A. Rinot, *A microscopic approach to Souslin-tree construction, Part II*, Ann. Pure Appl. Logic 172 (2021), 102904, [arXiv:2003.08146](https://arxiv.org/abs/2003.08146), Theorems 6.1(21) and 6.35 (and Definition 6.2 for prolific, which implies splitting). The passage following Theorem 13 and preceding Corollary 7 in Fuchs's 2022 article explicitly derives the stated existence result from those two theorems, taking \(\chi=\omega\) in the first. Thus this is an available theorem, not an assumption of the construction.

Fix \(L\), let \(\kappa\) be as specified in the answer, and let
\[
 T=T_\kappa,\qquad U=T_{\kappa^+}
\]
be the \(<_L\)-least such normal splitting uniformly coherent trees at the two indicated heights. The second height is a successor cardinal, so it is also not weakly compact in \(L\). Both trees are sets in \(L\) and are ordinal definable in every forcing extension of \(L\): define \(T_\delta\) as the \(<_L\)-least tree satisfying the stated formula **in \(L\)**, with ordinal parameter \(\delta\). It is essential to relativize this definition to \(L\), not to recompute the least Souslin tree in the final universe where the original tree has a branch.

The sets of nodes do not change under forcing. The size of each level, normality, splitting, uniform homogeneity, and coherence therefore remain valid in cardinal-preserving extensions: the structural properties quantify only over the fixed nodes, their ordinal domains, and the specified operations. What we must separately preserve until employing each tree as a forcing is its Souslin property and the absence of a cofinal branch.

## 2. First forcing: change the continuum function at \(\kappa\)

Let \(\mu=\kappa^{++}\) in \(L\), and first force with
\[
 \mathbb C=\operatorname{Fn}_{<\kappa}(\mu\times\kappa,2),
\]
ordered by reverse inclusion. Let \(K\) be generic and \(W=L[K]\).

In \(L\), GCH gives \(\kappa^{<\kappa}=\kappa\) and \(\mu^\kappa=\mu\) (the latter follows from \(\mu=2^{\kappa^+}\)). The forcing has size \(\mu\), is \(<\kappa\)-closed, and is \(\kappa^+\)-Knaster: from any \(\kappa^+\) many conditions one can select \(\kappa^+\) with pairwise compatible conditions. Indeed, the generalized \(\Delta\)-system lemma under \(\kappa^{<\kappa}=\kappa\) gives such a subfamily of the condition domains with common intersection; there are at most \(2^{<\kappa}\le\kappa\) assignments of values on that intersection, so one can further retain \(\kappa^+\) conditions with identical assignments there.

For completeness, the version of the \(\Delta\)-system lemma used here follows by taking a continuous increasing chain \(\langle M_i:i<\kappa^+\rangle\) of elementary submodels of a sufficiently large \(H(\theta)\), each of size \(\kappa\), each containing every ordinal below \(\kappa\), the indexed family of domains \(\langle D_i:i<\kappa^+\rangle\), and with \(i\in M_{i+1}\). Then \(D_i\subseteq M_{i+1}\) since \(|D_i|<\kappa\). For \(i\) of cofinality \(\kappa\), the small set \(D_i\cap M_i\) is contained in some \(M_j\) with \(j<i\). Fodor's lemma gives a stationary set of such \(i\) and a fixed \(j\). There are at most \(\kappa^{<\kappa}=\kappa\) possible sets \(D_i\cap M_i\) inside \(M_j\), so on a subfamily of size \(\kappa^+\) these are a single fixed root \(R\). For two indices \(i<i'\) in this subfamily, \(D_i\subseteq M_{i+1}\subseteq M_{i'}\) entails \(D_i\cap D_{i'}\subseteq R\), and both contain \(R\). This proves the required conclusion.

The closure and \(\kappa^+\)-chain condition preserve all cardinals and cofinalities, and the closure adds no subsets of any ordinal of cardinality less than \(\kappa\). The coordinate generics give \(\mu\) pairwise distinct subsets of \(\kappa\), so \(2^\kappa\ge\mu\) in \(W\). On the other hand, a nice name for a subset of \(\kappa\) uses, for each ordinal \(\xi<\kappa\), an antichain of size at most \(\kappa\) in \(\mathbb C\). There are at most \(\mu^\kappa=\mu\) such antichains and at most \(\mu^\kappa=\mu\) such names. Thus \(W\models 2^\kappa=\kappa^{++}\), with GCH still true at all smaller infinite cardinals.

We show that both trees are still Souslin in \(W\).

* For \(T\), a \(<\kappa\)-closed forcing cannot introduce a \(\kappa\)-sequence enumerating an antichain in the ground tree. Suppose some condition forces such a sequence. Recursively, for \(i<\kappa\), extend the conditions chosen previously to decide the \(i\)-th node as a particular ground node. At each limit stage less than \(\kappa\), closure provides a lower bound. Since nodes decided at any two stages have a common stronger condition (take the later one), the decisions give \(\kappa\) pairwise incompatible ground nodes, impossible. The same argument works for a cofinal increasing sequence of nodes, if needed. Hence \(T\) remains \(\kappa\)-Souslin and has no cofinal branch in \(W\).
* For \(U\), suppose a condition \(p\) forces that \(\langle\dot t_i:i<\kappa^+\rangle\) enumerates an antichain of size \(\kappa^+\). In the ground choose \(p_i\le p\) deciding \(\dot t_i=t_i\in U\); the \(\kappa^+\)-Knaster property gives a subfamily of size \(\kappa^+\) of pairwise compatible \(p_i\)'s (if there are fewer than \(\kappa^+\) distinct conditions, a single one repeats \(\kappa^+\) often). Any two of the corresponding decided nodes are distinct and incompatible, because a common stronger condition forces that they occur in the alleged injectively enumerated antichain. This produces a ground antichain of size \(\kappa^+\), which is impossible. Thus \(U\) remains \(\kappa^+\)-Souslin. It has no cofinal branch: in a splitting tree, a cofinal branch yields an antichain of the same height by taking one off-branch immediate successor at every level.

The structural properties discussed in Section 1 are also retained. In particular the preserved trees are suitable for Fuchs's uniformly coherent tree argument.

## 3. Second forcing: the two trees, analyzed in both orders

In \(W\), force with the product \(T\times U\). Write \(g\subseteq T\) and \(h\subseteq U\) for its generic filters. We shall use both equalities
\[
 M=W[g][h]=W[h][g].
\]
They hold for set-forcing products of the fixed ground posets; each factor is generic over the extension by the other. Let the cofinal branches be \(b=\bigcup g\) and \(c=\bigcup h\), respectively.

Recall that a normal \(\delta\)-Souslin tree is \(<\delta\)-distributive and \(\delta\)-c.c. For distributivity, below any condition and any list of fewer than \(\delta\) dense open subsets, choose maximal antichains refining those dense sets. Their sizes are all less than \(\delta\), so all their node heights are bounded below \(\delta\), by regularity. An extension of the condition to a higher level then lies above a member of each antichain (compatibility of nodes in a tree means comparability), and hence meets all the dense sets. This also proves that forcing with the tree adds no sequences of ground elements of length less than \(\delta\). These two facts imply preservation of all cardinals and cofinalities.

First analyze the order \(T,U\). Forcing with \(T\) has size \(\kappa<\kappa^+\) in \(W\), and leaves \(\kappa^+\) regular. It preserves the Souslin property of \(U\): if a \(T\)-condition forces a \(\kappa^+\)-long injective enumeration of an antichain in \(U\), choose in \(W\) a deciding stronger condition and a decided ground node for each index. Because there are only \(\kappa\) conditions and \(\kappa^+\) is regular, some condition is used for \(\kappa^+\) many indices. Their decided nodes form a \(\kappa^+\)-sized antichain in \(W\), a contradiction. This is precisely the argument of Fuchs's Remark 5. Consequently the second forcing \(U\) is still \(<\kappa^+\)-distributive and \(\kappa^+\)-c.c., and its branch \(c\) is new over \(W[g]\).

Now analyze the order \(U,T\). In \(W\), \(U\) is \(<\kappa^+\)-distributive. Therefore forcing with it does not add a \(\kappa\)-sequence of ground elements, so it cannot create a \(\kappa\)-antichain or a cofinal branch in \(T\): an alleged witness can be enumerated by a sequence of \(\kappa\) many ground nodes. Thus \(T\) remains \(\kappa\)-Souslin in \(W[h]\); its branch \(b\) is new over \(W[h]\).

Every forcing in either analysis preserves cardinals and cofinalities. In the first order, the tree forcing \(T\) adds no subsets to any smaller cardinal than \(\kappa\), and does not increase the value of \(2^\kappa\): in \(W\), a forcing of size \(\kappa\) has at most \((2^\kappa)^\kappa=2^\kappa\) nice names for subsets of \(\kappa\). The forcing \(U\) adds no subsets of \(\kappa\) at all. We conclude that in \(M\), GCH first fails at \(\kappa\), where \(2^\kappa=\kappa^{++}\).

## 4. The exact thresholds of both branches

We first recall the relevant **published** theorem. Fuchs's Theorem 13 states for any regular uncountable \(\delta\) and uniformly coherent streamlined \(\delta\)-Souslin tree \(R\) in a ZFC ground \(V_0\), with \(r\) generic over it:

1. \(H_{<\delta}^{V_0[r]}\subseteq V_0\).
2. If \(R\in H_{<\delta^+}^{V_0[r]}\), then the generic filter is in \(H_{<\delta^+}^{V_0[r]}\).
3. If \(\eta\le\delta\) is a cardinal and \(R\) is \(<\eta\text{-OD}\) in the ground, then \(H_{<\eta}^{V_0[r]}\subseteq H_{<\eta}^{V_0}\).

All thresholds are strict cardinal bounds. We do not need to apply part (3) to a succession of different universes. By Section 3, \(M\) can be presented as the \(T\)-generic extension of \(W[h]\), and also as the \(U\)-generic extension of \(W[g]\); the requisite tree assumptions have already been verified in each of these grounds. Both trees lie in \(L\), which is contained in every blurry-HOD level \(H_{<\eta}\) for \(\eta>1\). Thus parts (1) and (2) already prove the respective exact bounds for the generic filters. The branches are definably interconvertible with the filters using the fixed trees (or take their union), and the blurry-HOD classes are inner models by Fuchs's results. Therefore they give
\[
 b\in H_{<\kappa^+}^M\setminus H_{<\kappa}^M,\qquad
 c\in H_{<\kappa^{++}}^M\setminus H_{<\kappa^+}^M.
\]

Here is also a self-contained justification of this specific branch conclusion. It makes the role of the exact final universe transparent and avoids using the general inclusion theorems for arbitrary names.

**Branch claim.** Let \(V_0\) be a ZFC ground, \(\delta\) regular uncountable there, and \(R\in V_0\) a normal splitting uniformly coherent streamlined \(\delta\)-Souslin tree. Let \(r\) be a generic branch over \(V_0\), and suppose \(R\) is OD in \(V_0[r]\). Then in \(V_0[r]\) the branch \(r\) is in \(H_{<\delta^+}\) but not even in \(<\delta\text{-OD}\).

Indeed, all cofinal branches through \(R\) differ from \(r\) on finitely many coordinates. Otherwise a countable set of differing coordinates would have supremum below \(\delta\) in the extension, violating coherence of the two branch restrictions at some level above that supremum. Thus the set of all cofinal branches has size at most \(\delta\): each branch is uniquely specified by its finite set of changed coordinates and the new values in \(\delta\) there. This set of branches is OD, since the tree is OD in the extension. The branch \(r\) is a function between ordinals, so all proper members of its transitive closure are hereditarily OD. This yields \(r\in H_{<\delta^+}\).

For the lower bound, let \(A=\{x:\varphi(x,\vec\gamma)\}\) be any OD set containing \(r\) in \(V_0[r]\), where \(\vec\gamma\) is a finite tuple of ordinals. By the forcing theorem there is a node \(p\) on the generic branch forcing \(\varphi(\dot r,\check{\vec\gamma})\). For each \(\beta\) satisfying \(\operatorname{dom}(p)\le\beta<\delta\), choose an immediate successor \(q_\beta\) of \(r\restriction\beta\) other than \(r\restriction(\beta+1)\), using splitting. The branch
\[
 r_\beta=q_\beta\cup\bigl(r\restriction[\beta+1,\delta)\bigr)
\]
is a cofinal branch through the same \(R\), by uniform homogeneity and closure under restrictions. It differs from \(r\) exactly at coordinate \(\beta\). The two nodes \(q_\beta\) and \(r\restriction(\beta+1)\) are elements of the ground tree. Consequently \(V_0[r_\beta]=V_0[r]\), since replacing each of those two initial segments by the other recovers the branches from one another using ground parameters.

Further, \(r_\beta\) is \(R\)-generic over \(V_0\). Every maximal antichain from \(V_0\) has size less than \(\delta\), hence heights bounded below \(\delta\). A node on the cofinal branch above this bound is compatible with, and so extends, a member of that antichain. Hence this branch meets all the ground maximal antichains. And its filter contains \(p\), because the change was made at or above the first coordinate not fixed by \(p\). It follows from the forcing theorem that \(V_0[r_\beta]\models\varphi(r_\beta,\vec\gamma)\). Since this is exactly \(V_0[r]\), the set \(A\) contains every \(r_\beta\). The \(\delta\) many branches are pairwise distinct by their single differing coordinates. Hence \(|A|\ge\delta\), proving that \(r\) is not \(<\delta\text{-OD}\) in this very universe. This proves the branch claim.

Apply this claim to \(R=T\), \(V_0=W[h]\), \(r=b\), and then to \(R=U\), \(V_0=W[g]\), \(r=c\). Section 3 checks their forcing hypotheses, and Section 1 checks that both trees are OD in the common final extension \(M\). The two displayed strict differences follow again. By Definition 6 and monotonicity of the hierarchy, these differences prove that \(\kappa^+\) and \(\kappa^{++}\) are both leaps in \(M\).

This completes the construction, including the stronger requirement that \(\kappa\) be the first point of failure of GCH.

## Literature and priority note

The proof uses established tools, principally the 2021 Brodsky–Rinot tree existence result and the branch reasoning in Fuchs's 2022 Theorem 13. It is offered as a concrete answer to the 2022 question by combining those tools, not as a claim to a new general Souslin-tree theorem. Fuchs subsequently published *More on Blurry HOD*, J. Symbolic Logic 90 (2025), 822–853, [DOI:10.1017/jsl.2023.91](https://doi.org/10.1017/jsl.2023.91), and *On the consistency strength of critical leaps*, Arch. Math. Logic 64 (2025), 515–528, [DOI:10.1007/s00153-024-00951-4](https://doi.org/10.1007/s00153-024-00951-4). The accessible abstracts, author's publication list, and indexed literature did not identify the simultaneous construction with first GCH failure proved here. The full text of the former follow-up was not accessible in the sources checked. Absolute priority relative to that article is therefore not claimed.

Direct Hexagon catalog checks on 2026-12-27 (`blurry HOD`, `blurry definability`, `GCH leap`, and `Gunter Fuchs`) returned zero matching works. The 2022 question and Theorem 13 were directly rechecked against the publisher's full text. This is an AI-assisted literature-based candidate answer awaiting independent human review; the unavailable 2025 follow-up remains an explicit priority-check limitation.
