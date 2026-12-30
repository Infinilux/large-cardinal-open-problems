# Level-by-level virtual Magidor supercompactness does not imply virtual strongness

**Problem.** Victoria Gitman and Dan Saattrup Nielsen, *The Virtual Large Cardinal Hierarchy*, arXiv:2109.06079v1, Question 6.1 (also Nielsen, *Virtual Set Theory*, Question 5.1). The question asks whether virtual \(\theta\)-strongness, virtual \(\theta\)-supercompactness and virtual \(\theta\)-supercompactness à la Magidor coincide for each regular \(\theta\). The paper proves global equivalence (Theorem 3.4), and Remark 3.5 derives local implications after increasing the source height. We show that this distinction between global and level-by-level is essential.

**Result (ZF + Choice).** Suppose there exists any cardinal that is virtually \(\theta\)-supercompact à la Magidor for some regular uncountable \(\theta\). Let \(\kappa_0\) be the least such cardinal, allowing \(\theta\) to vary. Then for every regular \(\theta>\kappa_0\) at which \(\kappa_0\) has this local Magidor property, \(\kappa_0\) is not virtually \(\theta\)-strong and hence not virtually \(\theta\)-supercompact. In particular the three notions are not level-by-level equivalent. Existence of an ordinary remarkable cardinal suffices for the hypothesis by the source's Theorem 3.4. The result answers Question 6.1 negatively, without claiming a separation between each pair of the three notions.

## 1. Exact definitions

All structures \(H_\theta\) are those of the ground universe \(V\), as specified by the source. A generic embedding is one that exists in some set-forcing extension of \(V\).

By Definition 3.3, a cardinal \(\kappa<\theta\) is virtually \(\theta\)-supercompact à la Magidor if for some \(\bar\kappa<\bar\theta<\kappa\) there is a generic elementary embedding
\[
 s:H_{\bar\theta}^V\longrightarrow H_\theta^V,\qquad
 \operatorname{crit}(s)=\bar\kappa,\quad s(\bar\kappa)=\kappa.
\tag{M}
\]
Here \(\theta\) is regular uncountable. This is the stated local definition with no additional parameter-in-range requirement. The proof below would also work for the variant requiring arbitrary parameters in the range, by applying its absoluteness step to each parameter separately.

By Definition 3.1, virtual \(\theta\)-strongness is witnessed by a generic elementary embedding
\[
 j:H_\theta^V\longrightarrow N,\qquad
 \operatorname{crit}(j)=\kappa,\quad j(\kappa)>\theta,\quad
 H_\theta^N=H_\theta^V,\quad N\subseteq V,
\tag{S}
\]
where \(N\) is transitive. Importantly, the source's local definition permits \(N\subseteq V\) rather than requiring \(N\in V\). The argument handles exactly this weaker condition. The virtual \(\theta\)-supercompactness requirement instead uses closure under ground-model sequences of length less than \(\theta\), which implies the hereditary-structure agreement of (S), as used in the paper in Theorem 3.4.

The existence of \(s\) in (M) is first-order expressible in ZFC or the relevant set-theoretic structures: the source and target hereditary sets are specified, and forcing existence of an elementary embedding is a set statement using their usual satisfaction relations. Equivalently, one may use the collapse of the source to be countable as the forcing, by the paper's Proposition 2.2. Thus it makes sense in \(V\) to choose the least cardinal \(\kappa_0\) that has (M) at some regular \(\theta\).

## 2. The elementary rank-initial segment of the target

Choose \(\kappa=\kappa_0\) and any witness height \(\theta\) for (M). Assume for contradiction that there is also an embedding (S).

Proposition 3.2 of the source proves that a virtually \(\theta\)-measurable cardinal is a 1-iterable limit of 1-iterable cardinals, in particular inaccessible. The embedding (S) is in particular a virtually \(\theta\)-measurable embedding. Hence \(\kappa\) is inaccessible in \(V\). We have \(H_\kappa^V=V_\kappa^V\models\mathrm{ZFC}\), and \(H_\kappa^V\in H_\theta^V\), since its cardinality is \(\kappa<\theta\).

In the extension containing \(j\), define
\[
 M=j(H_\kappa^V)\in N.
\]
Elementarity and transitivity give
\[
 M=H_{j(\kappa)}^N,\qquad
 j_0=j\upharpoonright H_\kappa^V:H_\kappa^V\longrightarrow M
 \text{ elementary}.
\tag{1}
\]
Indeed the defining assertion for the hereditary set \(H_\kappa\) is true in \(H_\theta\), which is correct about that set because \(\kappa<\theta\); the transferred assertion therefore defines the target's hereditary set. Relativizing each ordinary formula to the indicated set gives the restriction in (1). In particular \(M\) is a transitive set model of the whole ZFC scheme, by elementary equivalence with \(H_\kappa^V\). We do not need \(N\) itself to satisfy powerset; it is only the elementary image of a regular-cardinal \(H_\theta\), a model of ZFC minus powerset with Collection. Also \(M\in V\) as an actual set, since \(M\in N\subseteq V\).

Because \(\theta<j(\kappa)\) and \(j(\kappa)\) is inaccessible according to \(N\), the ordinal \(\theta\) belongs to \(M=H_{j(\kappa)}^N\). Since \(M\subseteq V\) and \(\theta\) is regular uncountable in \(V\), \(M\) also regards \(\theta\) as regular uncountable: a counterexample to cardinality, regularity or uncountability in this transitive model would still be a counterexample in \(V\).

We claim, crucially,
\[
 H_\theta^M=H_\theta^N=H_\theta^V,\qquad H_\theta^V\in M.
\tag{2}
\]
For the first equality, if \(x\in H_\theta^N\), an \(N\)-bijection of its transitive closure with an ordinal below \(\theta\), and the transitive closure itself, both have hereditary size below \(j(\kappa)\) in \(N\). Consequently \(x\) and these witnesses belong to \(M\). They verify \(x\in H_\theta^M\). Conversely hereditary-size witnesses in the transitive \(M\subseteq N\) remain witnesses in \(N\). This proves equality. The second equality is the hypothesis (S). Finally \(H_\theta^M\) is a set in \(M\) because \(M\models\mathrm{ZFC}\) and contains \(\theta\). This proves (2), and avoids the invalid inference that \(H_\theta\subseteq N\) alone implies \(H_\theta\in N\).

For every cardinal \(\eta<\theta\), the same hereditary-size computation now gives \(H_\eta^M=H_\eta^V\). Indeed all actual size witnesses of size below \(\eta\) belong to \(H_\theta^V\subseteq M\), and witnesses in \(M\) are actual witnesses. In particular this applies to the source height \(\bar\theta<\kappa<\theta\) of the given witness (M). All the ordinal parameters of (M) belong to \(M\).

## 3. Recover the original local Magidor property inside \(M\)

The embedding \(s\) in (M) exists in a forcing extension of \(V\), and its source and target sets \(H_{\bar\theta}^V,H_\theta^V\) belong to the ground set model \(M\in V\), by (2). We need to ensure that \(M\), not only the ambient universe, sees its generic existence.

Let \(Q=\operatorname{Coll}(\omega,H_{\bar\theta}^V)^M\). This is genuine set forcing in \(M\), formed from finite ordinal-indexed sequences of elements of that ground structure. Work in a further set-forcing extension of \(V\) containing a witness \(s\) for (M) and a \(Q\)-generic filter \(h\) over \(V\) (one may take the product of forcings forcing the existence of \(s\) and \(Q\)). Since \(M\subseteq V\), \(h\) is \(M\)-generic as well. Now \(M[h]\) is transitive and satisfies ZFC; the source structure \(H_{\bar\theta}^V\) is countable there, and the target structure \(H_\theta^V\) belongs to it.

Apply the paper's Countable Embedding Absoluteness Lemma 2.1. The external \(s\) yields an elementary embedding
\[
 s^*:H_{\bar\theta}^V\to H_\theta^V
\]
in \(M[h]\) with the same critical point and the marked image \(s^*(\bar\kappa)=\kappa\). One precise verification of this use of the lemma is to enumerate the countable source in \(M[h]\) and form the set tree of finite partial elementary maps, imposing the critical-point fixed-ordinal constraints as their arguments enter the domain and the marked moved value. The external \(s\) gives a branch. If the tree were well-founded in \(M[h]\), a rank function belonging to that model would prohibit the external branch. Therefore it has a branch in \(M[h]\), yielding the embedding with the stipulated constraints. All ordinary satisfaction checks on the two set structures are absolute.

As \(M\models\mathrm{ZFC}\), the forcing theorem in \(M\) implies that there is a condition \(q\in Q\) in \(M\) forcing existence of \(s^*\) with the required domain, target, critical point and marked image. If the generic-existence convention is top-condition forcing, restrict to \(Q\upharpoonright q\) or apply homogeneity of the collapse; either gives the same generic existence. Consequently **\(M\) itself satisfies (M) at the pair \((\kappa,\theta)\)**, with its genuine hereditary structures equal to the ground structures as just checked. No assertion of global correctness of \(M\) for forcing existence has been assumed; this is a bounded application of the countable-source tree argument.

## 4. Minimality contradiction

It follows that
\[
 M\models\text{“some cardinal \(\mu\) is virtually
 \(\eta\)-supercompact à la Magidor for some regular uncountable
 \(\eta>\mu\).”}
\tag{3}
\]
This is an ordinary first-order assertion: there exist the two cardinal parameters, a set forcing, and a forcing statement about an elementary embedding between the two specified set structures. Its witness in \(M\) is \(\mu=\kappa,\eta=\theta\), by §3.

But \(H_\kappa^V\prec M\) via (1), so \(H_\kappa^V\) satisfies (3). Let \(\mu'<\eta'<\kappa\) be its witnessing cardinal parameters. As \(\kappa\) is inaccessible, \(H_\kappa^V=V_\kappa^V\) computes these cardinalities, regularities and hereditary structures correctly: all relevant counterexample functions and hereditary-size witnesses for smaller cardinals have rank and cardinality below \(\kappa\). Its witnessing forcing is a set in \(V_\kappa^V\). Force in \(V\) with that poset below the witnessing condition if necessary. The resulting generic filter is also generic over \(V_\kappa^V\), and the latter's generic extension contains the claimed embedding by its forcing assertion. This is a genuine elementary embedding between the actual \(V\)-ground hereditary sets, by absoluteness of first-order satisfaction on set structures. Fixed ordinal and moved-point requirements are likewise absolute. Thus \(\mu'\) really has property (M) at \(\eta'\) in \(V\), not merely within a truncation.

Since \(\mu'<\kappa=\kappa_0\), this contradicts the choice of \(\kappa_0\). Hence the virtual \(\theta\)-strong embedding (S) cannot exist. A virtual \(\theta\)-supercompactness embedding would yield one by its stronger closure property; it cannot exist either. This proves the theorem.

In particular one can take \(\theta=\kappa_0^+\): any local Magidor witness at a larger regular \(\theta\) restricts to such a witness at \(\kappa_0^+\). If \(\theta>\kappa_0^+\), the target hereditary structure contains the successor cardinal \(\kappa_0^+\), definable from \(\kappa_0=s(\bar\kappa)\). By elementarity its preimage is the successor cardinal \(\bar\kappa^+<\bar\theta<\kappa_0\); the two larger hereditary structures are correct about these successor cardinals and the corresponding smaller hereditary sets. Relativizing every formula to the first-order definable hereditary-cardinality domains gives \(H_{\bar\kappa^+}\to H_{\kappa_0^+}\) with the same critical point and moved value; the smaller hereditary structures need not themselves be elements of the larger H-structures. If \(\theta=\kappa_0^+\), no restriction is needed. Thus a separation occurs already at the successor-cardinal height of the least local Magidor cardinal.

## Relation to prior results and scope

The argument is a direct application of the source's countable-embedding absoluteness and its firstness method (compare Corollary 3.11 for virtually rank-into-rank versus virtual strongness). What is new here is using the internal set \(M=H_{j(\kappa)}^N\), an elementary extension of the inaccessible rank \(H_\kappa^V\), to reflect **local Magidor generic existence** and contradict the least local Magidor cardinal. It does not require the stronger level-shifting hypothesis \((2^{<\theta})^+\)-virtual strongness used for the global equivalence. Nor does it contradict that global equivalence: the least cardinal with some local Magidor witness need not be remarkable at all heights. We prove a counterexample to the proposed equivalence of all three, not a separation or equivalence of virtual \(\theta\)-strongness and virtual \(\theta\)-supercompactness by themselves.

## References and priority

* V. Gitman and D. S. Nielsen, *The Virtual Large Cardinal Hierarchy*, [arXiv:2109.06079](https://arxiv.org/abs/2109.06079), source PDF [authors' copy](https://victoriagitman.github.io/files/VirtualHierarchy.pdf). Definitions 3.1 and 3.3, Proposition 3.2, Theorem 3.4 and Remark 3.5, Lemma 2.1 and Proposition 2.2, Corollary 3.11, and Question 6.1. We use the wording in the current author PDF/arXiv version, including the local convention \(N\subseteq V\).
* D. S. Nielsen, *Virtual Set Theory*, PhD thesis, University of Bristol, Question 5.1, asks the corresponding level-by-level question.

Public web searches for exact Question 6.1 and the level-by-level virtual Magidor/strong distinction found the original paper and thesis, not a located resolution. Repository commit searches for Gitman Nielsen, virtual hierarchy, Magidor-supercompact, virtually strong and arXiv:2109.06079 returned no matching contributions. Direct live Hexagon search was not exhaustive; priority remains provisional. Status: AI-assisted detailed paper-proof candidate pending independent verification, not Lean-verified or peer-reviewed.

**Second audit (2026-12-29).** Checked exact arXiv v1 and author PDF Question 6.1, Definitions 3.1/3.3, Proposition 3.2, Theorem 3.4 and the firstness precedent in Corollary 3.11. In particular the proof uses a true ZFC set model M=j(Hκ) even when N is merely a transitive subset of the ground, Hθ agreement puts the actual smaller hereditary structures and their witnesses inside M, and the generic embedding is recovered inside its collapse by countable-source absoluteness. The final successor-height restriction uses definable subdomains rather than assuming they belong as elements to their containing H-structures. Targeted public, author/thesis and repository searches found no exact resolution; full live catalog priority remains unverified. This is a candidate written proof, not Lean verification or peer review.
