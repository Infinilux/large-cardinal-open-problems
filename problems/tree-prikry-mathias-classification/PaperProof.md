# A two-pruning characterization of Mathias genericity for trees of filters

**Source question.** Tom Benhamou, *Prikry forcing and tree Prikry forcing of various filters*, Archive for Mathematical Logic 58 (2019), 787–817, DOI [10.1007/s00153-019-00660-3](https://doi.org/10.1007/s00153-019-00660-3), Question 5.2, p. 816 ([author's copy, p. 30 of the PDF](https://sites.math.rutgers.edu/~tb822/Prikry_forcing_and_Tree_Prikry.pdf#page=30); [arXiv:1801.04424v2](https://arxiv.org/abs/1801.04424)). The question seeks a combinatorial characterization of the trees of filters for which Tree-Prikry sequences satisfy a Mathias criterion, including the cases of a κ-indexed family, an ω-indexed family, and a single filter.

**Result.** Under the standing final-segment hypothesis of the source's Section 4 (stated explicitly immediately before Theorem 4.7), there is an exact necessary and sufficient condition. First prune the ultrafilter nodes by *filter membership*, obtaining a set G of nodes which support a fat tree made entirely of ultrafilter nodes. Then prune the complement of G by *filter positivity*. The Mathias characterization holds exactly when the second pruning leaves the empty set. This is a test solely of the specified tree of filters, not of forcing extensions or names for dense sets. In the ω-sequence case it reduces to “all but finitely many filters are ultrafilters,” and in the single-filter case to “the filter is an ultrafilter.” In the κ-sequence case both prunings can be done on κ itself.

**Status.** Candidate paper proof in ZFC, using Benhamou's already proved Corollary 4.19 for the all-ultrafilter case. Not formally checked or peer reviewed. Literature searches to 28 December 2026 (including the 2019 published text, the author's publication list and later Prikry work, WRS indexes and publicly indexed Hexagon, aiXiv and Transoperability results) located the all-ultrafilter theorem and the adjacent result on adding reals at dense non-ultrafilter nodes, but not the characterization below. The direct Hexagon service was not completely searchable. Accordingly this is a proposed answer to the printed question, not a verified priority claim.

## 1. Setup and exact criterion to be characterized

Work in a ground model V of ZFC, with the ordinal κ as in the source's Section 4. All filters below are proper, are subsets of the ground model power set of κ, and contain every final segment of κ. In particular, no bounded subset of κ is positive for any of them. Write

\[
S=[\kappa]^{<\omega}
\]

for the tree of finite strictly increasing ordinal sequences, including the empty sequence, ordered by initial segment. Thus all its nodes belong to V, including when used in an outer model. For s in S put \(I_s=\{\xi<\kappa:s^\frown\langle\xi\rangle\in S\}\), which is a final segment (all of κ for the empty node). A tree of filters is \(\mathcal F=\langle F_s:s\in S\rangle\). For \(X\subseteq S\) let

\[
X_s=\{\xi\in I_s:s^\frown\langle\xi\rangle\in X\}.
\]

A set A of ordinals is \(F_s\)-positive if \(A\cap Z\ne\varnothing\) for every \(Z\in F_s\); equivalently \(\kappa\setminus A\notin F_s\). The notation is \(A\in F_s^+\). This is deliberately distinct from \(A\in F_s\).

A fat tree T with trunk s contains all initial segments of s and only comparable nodes; for every \(t\in T\) extending s its immediate-successor set belongs to \(F_t\). Write \(R(s)\) for the full tree with trunk s and \(T\upharpoonright t\) for the cone of an existing node t extending the trunk, together with its predecessors. The latter is again fat, now with trunk t. These are the source's Definitions 4.1–4.4. We use the customary order in which \(q\le p\) means q is stronger: the new trunk is a node of the old tree extending its trunk, and the new tree is a subset of the old tree. (The source uses the opposite inequality.)

For any strictly increasing cofinal sequence \(C\in[\kappa]^\omega\) in an outer model, the **Mathias test** is

\[
\tag{M}
\forall\langle A_s:s\in S\rangle\in V\
\left[
 (\forall s\in S\ A_s\in F_s)
 \Longrightarrow
 (\exists n<\omega)(\forall m\ge n)\
 C(m)\in A_{C\upharpoonright m}
\right].
\]

The Mathias characterization for \(\mathcal F\) means that every such C in any outer model is Tree-Prikry-generic over V if and only if it satisfies (M). No restriction to a particular forcing extension is imposed.

This is precisely the successor-assignment criterion of Benhamou's Corollary 4.19 (pp. 812–813). Its alternative formulation in Theorem 4.18 quantifies over assignments of fat trees \(T(s)\) with trunk s and asks that \(C\) be a branch of \(T(C\upharpoonright m)\) for all sufficiently large m. The formulations are equivalent **for arbitrary proper filters**, not only ultrafilters: given a tree assignment, for each t intersect the finitely many successor sets in \(T(t\upharpoonright j)\) for which \(j\le|t|\) and \(t\in T(t\upharpoonright j)\). These belong to \(F_t\), so (M) applied to their intersection gives, by induction from any sufficiently late \(C\upharpoonright m\), that the whole C follows the assigned tree. Conversely assign to each s the fat tree which uses the sets \(A_t\cap I_t\) at every t extending s.

For clarity, two basic facts about arbitrary filter trees will be used:

* A generic filter determines a strictly increasing cofinal branch: conditions with long trunks, and conditions with last trunk entry above a prescribed ordinal, are dense. Every finite stem is allowed because its full cone is fat. For every ground-model assignment of constraints \(A_s\in F_s\), one may intersect the successor sets in any condition with the assignment, preserving the trunk and fatness. Density then gives (M). This is also Lemma 4.13 of the source.
* The canonical branch filter \(H^\mathcal F_C\) consists of all ground-model conditions \((s,T)\) with \(s\) an initial segment of C and C a branch of T. It is a filter: given two such conditions, use the longer trunk and intersect their two cones; the filter intersection property verifies fatness. If C is obtained from a generic filter H, then \(H=H^\mathcal F_C\). Indeed every member of H is in \(H^\mathcal F_C\). For any \(p\in H^\mathcal F_C\), every member of H is compatible with p, by the same cone intersection argument. The ground-model dense set of conditions either incompatible with p or stronger than p now gives \(p\in H\). This proves the assertion also appearing as Lemma 4.16 in the source.

There is no requirement on nodes strictly before a condition's trunk. This fact is important: we need not change an original finite initial segment when passing to a good cone.

## 2. The two prunings

All set constructions hereafter are in V.

Let \(\mathcal U=\{s\in S:F_s\text{ is an ultrafilter in }V\}\). Define G to be the union of all \(X\subseteq\mathcal U\) such that

\[
\tag{1}
s\in X\ \Longrightarrow\ X_s\in F_s.
\]

The union is again such a set: for a given s in the union, a witnessing X gives a subset of the union's successor set in \(F_s\). In particular \(G\subseteq\mathcal U\) and \(G_s\in F_s\) for each \(s\in G\). This is equivalently the greatest fixed point of the membership pruning: starting from \(\mathcal U\), at successor stages delete nodes whose remaining successor set does not belong to their filter, and take intersections at limit stages. The decreasing sequence stabilizes before \(|S|^+\) because each proper successor decrease deletes a new node. Every set satisfying (1) survives every stage by induction; the final set satisfies (1).

Here is a useful exact meaning of G:

**Lemma 1.** \(s\in G\) if and only if there is a fat tree with trunk s all of whose nodes at or above its trunk lie in \(\mathcal U\).

*Proof.* For a tree as stated, the subset X consisting of its nodes at or above its trunk satisfies (1), since its successor sets equal those of the given tree at such nodes. Conversely, for \(s\in G\) take the tree containing all predecessors of s and all extensions t of s such that every node on the interval from s to t belongs to G. At or above s its successors are exactly \(G_t\), whose membership in \(F_t\) proves fatness. Denote this tree by \(T_G(s)\). ∎

Put \(B=S\setminus G\). Let K be the greatest \(X\subseteq B\) satisfying

\[
\tag{2}
s\in X\ \Longrightarrow\ X_s\in F_s^+.
\]

Again take the union of all such sets; positivity is upward closed, so the union satisfies (2). Equivalently, compute the following decreasing sequence:

\[
B^0=B,\qquad
B^{\alpha+1}=\{s\in B^\alpha:(B^\alpha)_s\in F_s^+\},\qquad
B^\lambda=\bigcap_{\alpha<\lambda}B^\alpha.
\]

It stabilizes before \(|S|^+\), at exactly K. As above, any X satisfying (2) is contained in every stage, and the stabilized set itself satisfies (2).

**Theorem.** The Mathias characterization for \(\mathcal F\) holds if and only if \(K=\varnothing\).

Thus a combinatorial reformulation of the obstruction is a positive-successor tree of bad nodes: a nonempty subset X of B closed under the requirement that each node have a positive set of immediate successors in X. Note that this is not required to be a fat tree for \(\mathcal F\).

## 3. Sufficiency

Suppose \(K=\varnothing\). Define \(r(s)\) for each \(s\in B\) as the unique ordinal α such that \(s\in B^\alpha\setminus B^{\alpha+1}\). Every such s is deleted at a successor stage since limit stages are intersections. As \((B^{r(s)})_s\notin F_s^+\), choose \(D_s\in F_s\) disjoint from \((B^{r(s)})_s\). For \(s\in G\), set \(D_s=G_s\). (One may intersect all \(D_s\) with \(I_s\).) This is one ground-model assignment, chosen by Choice in V.

Let C be any strictly increasing cofinal sequence satisfying (M). For all \(m\) sufficiently large, with \(s_m=C\upharpoonright m\),

\[
C(m)\in D_{s_m}.
\]

If \(s_m\in G\), this implies \(s_{m+1}\in G\). If \(s_m,s_{m+1}\in B\), disjointness from \((B^{r(s_m)})_{s_m}\) implies \(s_{m+1}\notin B^{r(s_m)}\), hence

\[
r(s_{m+1})<r(s_m).
\]

An infinite tail in B would give a strictly decreasing ω-sequence of ordinals, impossible in any outer model. Consequently there is \(n<\omega\) with \(s_m\in G\) for every \(m\ge n\).

In V, choose an ultrafilter \(U_s\supseteq F_s\) at every node. The ultrafilter lemma and Choice are being used only in the ZFC ground model; all final segments remain members, and at \(s\in G\) we have \(U_s=F_s\). For every assignment \(A_s\in U_s\) in V, replace its values off G with κ. This produces an assignment for \(\mathcal F\). Since all sufficiently late \(s_m\) are in G, (M) for \(\mathcal F\) proves (M) for \(\mathcal U'=\langle U_s:s\in S\rangle\). Here \(\mathcal U'\) is a *tree of ultrafilters*, not the earlier set of ultrafilter nodes. Benhamou's established Corollary 4.19 applies, with the same ground model and the same sequence C, and gives that C is Tree-Prikry-generic for \(\mathcal U'\).

It remains to return to the original forcing. Let \(s=C\upharpoonright n\) as above and \(p=(s,T_G(s))\). Lemma 1 gives a fat tree for \(\mathcal F\); it is also fat for \(\mathcal U'\). The sequence C belongs to its branches, so \(p\in H_C^{\mathcal U'}\) by the canonical branch-filter fact. The two forcing cones of conditions stronger than p are **literally equal**, with the same order. To see this, every such condition has trunk extending s and tree contained in \(T_G(s)\). Every successor set tested for that condition is at a node of G, where the filters agree. No membership test is made below its trunk. Thus the same condition is legal in both posets.

The restriction \(H_C^{\mathcal U'}\) to that common cone is generic for the cone. Its upward closure in \(P_T(\mathcal F)\) is generic for the latter forcing: every ground-model dense open subset of \(P_T(\mathcal F)\) restricts to a dense open subset of the cone. The branches and arbitrarily long trunks in this cone are unchanged, so the upward-closed filter has the original C as its stem union. This proves the sufficiency. Together with the generic necessity in §1 we obtain the characterization when K is empty.

## 4. Necessity

Suppose \(K\ne\varnothing\), and fix \(s_*\in K\). For each \(s\in K\), the family \(F_s\cup\{K_s\}\) has the finite intersection property, by (2). In V choose an ultrafilter \(U_s\) extending it. At nodes outside K choose any ultrafilter extensions of \(F_s\). Every \(U_s\) still contains the final segments. If \(s\in K\setminus\mathcal U\), the original \(F_s\) is not an ultrafilter, so choose in V

\[
A_s\in U_s\setminus F_s.
\]

Then \(\kappa\setminus A_s\in F_s^+\): otherwise some \(F_s\)-set would be contained in \(A_s\), contradicting \(A_s\notin F_s\). For \(s\in K\cap\mathcal U\), put \(A_s=\kappa\).

Construct a fat tree T for the ultrafilter tree \(\mathcal U'\) with trunk \(s_*\) by using precisely the successor sets \(K_s\cap A_s\) at each reached node s at or above \(s_*\). These are in \(U_s\), since \(K_s,A_s\in U_s\); consequently the construction stays inside K, with a legitimate continuation at every node. Take a \(P_T(\mathcal U')\)-generic filter over V containing this condition and call its stem union C. This can be done in a set-forcing extension of V. Its branch is cofinal and every assignment of \(F_s\)-sets from V is an assignment of \(U_s\)-sets. Thus §1 implies (M) for the original \(\mathcal F\). Moreover, all C's initial segments extending \(s_*\) lie in K, and at every visited node of \(K\setminus\mathcal U\), the next entry of C belongs to \(A_s\).

Now work in the original forcing \(P_T(\mathcal F)\) below \(p_*=(s_*,R(s_*))\) (this is a legitimate condition because every final segment belongs to the appropriate filter). Define D to consist of those conditions in this cone whose trunk t has at least one of the following properties:

* Some prefix of t extending \(s_*\) belongs to \(S\setminus K\).
* For some \(j\) with \(|s_*|\le j<|t|\), the prefix \(a=t\upharpoonright j\) is in \(K\setminus\mathcal U\) and \(t(j)\notin A_a\).

This is a ground-model set, and is open towards stronger conditions because a witnessing prefix or step persists under further stem extension.

**Density.** Let \(q=(t,R)\le p_*\). If \(q\in D\), there is nothing to prove. Otherwise \(t\in K\subseteq B\). By Lemma 1, R (or its cone with trunk t) cannot have only ultrafilter nodes at or above t, since that would imply \(t\in G\). Choose \(a\in R\) extending t such that \(a\notin\mathcal U\). If the path from t to a exits K, extend the trunk to a, taking the cone of R there. The resulting condition satisfies the first alternative. Otherwise \(a\in K\setminus\mathcal U\), and the successor set of R at a belongs to \(F_a\). Its intersection with \(\kappa\setminus A_a\) is nonempty by positivity of the latter. Pick \(\xi\) in this intersection. Extend the trunk to \(a^\frown\langle\xi\rangle\), again taking its cone in R. The resulting condition satisfies the second alternative. All these extensions are conditions in the original forcing. This proves density below every condition of the cone.

No initial segment of C extending \(s_*\) witnesses either alternative, by construction of T. Therefore \(H_C^\mathcal F\cap D=\varnothing\), although \(p_*\in H_C^\mathcal F\). If C were original Tree-Prikry-generic, its generic filter would have to equal \(H_C^\mathcal F\) and its restriction to the cone would meet D. Contradiction. We have produced a Mathias-satisfying sequence in a set-forcing extension which is not generic for the specified original filter tree. This proves necessity and the theorem.

## 5. The three special cases in Question 5.2

### 5.1. Single filter

Suppose \(F_s=F\) at every node. If F is an ultrafilter, all nodes lie in G: S itself satisfies (1). Then \(B=K=\varnothing\).

If F is not an ultrafilter, \(G=\varnothing\), and \(B=S\) itself satisfies (2), since the set of all successors at each node is a final segment in F. Hence \(K=S\).

Thus for a single filter, Tree-Prikry forcing has the Mathias characterization exactly when that filter is an ultrafilter. This is a statement about Tree-Prikry forcing, not about when ordinary (non-tree) Prikry forcing has its distinct criterion.

### 5.2. Filters indexed by the length of the stem

Suppose \(F_s=W_{|s|}\) for a sequence \(\langle W_i:i<\omega\rangle\). If all \(W_i\) with \(i\ge n\) are ultrafilters, the set of all nodes of length at least n satisfies (1). Therefore every bad node has length less than n. A nonempty K satisfying (2) would contain a node of largest occurring length and then have a successor in K (positive implies nonempty), a contradiction.

Conversely, if non-ultrafilters occur at infinitely many indices, every fat tree with any trunk has nodes of every larger finite length, since proper filters give nonempty successor sets. In particular it has a non-ultrafilter node at or above the trunk. Lemma 1 gives \(G=\varnothing\); hence \(K=S\) exactly as in §5.1.

This proves the exact criterion: only finitely many members of the ω-sequence are non-ultrafilters.

### 5.3. Filters indexed by the last entry of the stem

Suppose \(F_s=W_{\max(s)}\) for every nonempty s, for a sequence \(\langle W_\alpha:\alpha<\kappa\rangle\); assign any final-segment filter to the empty node. Define \(G^{\rm ord}\) to be the greatest subset of \(\{\alpha<\kappa:W_\alpha\text{ is an ultrafilter}\}\) such that

\[
\tag{3}
\alpha\in G^{\rm ord}\ \Longrightarrow\
G^{\rm ord}\setminus(\alpha+1)\in W_\alpha.
\]

Define \(B^{\rm ord}=\kappa\setminus G^{\rm ord}\), and let \(K^{\rm ord}\) be the greatest subset of \(B^{\rm ord}\) such that

\[
\tag{4}
\alpha\in K^{\rm ord}\ \Longrightarrow\
K^{\rm ord}\setminus(\alpha+1)\in W_\alpha^+.
\]

Both sets are computed by the same decreasing prunings, now on κ.

We verify these are the required projections. The set of nonempty stems ending in a member of \(G^{\rm ord}\) satisfies (1), by (3). Conversely the set of last entries of nonempty stems in G satisfies (3): for each such entry α choose a witnessing stem s in G, and \(G_s\in W_\alpha\) is a subset of its last-entry successor set. By the defining greatest-set properties, a nonempty s lies in G exactly when its last entry belongs to \(G^{\rm ord}\). Now apply the identical argument with positivity and (4), first lifting \(K^{\rm ord}\) to stems and then projecting the nonempty stems in K. This is legitimate because the description of B at nonempty stems was just proved. Hence a nonempty s lies in K exactly when its last entry is in \(K^{\rm ord}\).

If the empty stem belongs to K it has a positive, and thus nonempty, set of successors in K; so K is nonempty exactly when its nonempty-stem part is nonempty. Each ordinal is the last entry of a one-element stem. It follows that the exact criterion in this case is \(K^{\rm ord}=\varnothing\), independently of the empty-stem filter.

For example, let all Wα on a final segment be ultrafilters and make any number of earlier filters non-ultrafilters. Then \(G^{\rm ord}\) includes that final segment, its complement is bounded, and \(K^{\rm ord}=\varnothing\) because all filters contain the final segments. Thus the last-entry case does not require all Wα to be ultrafilters, nor even that there be finitely many non-ultrafilters.

### 5.4. Relation to the source's simplified tests

The characterization proved here refers to the full per-node assignment test (M), i.e. the source's general Corollary 4.19. When the filters depend only on the last ordinal and are κ-complete, one can replace (M) by the per-ordinal assignment test of Corollary 4.20: intersect at a fixed α the fewer than κ many assigned sets corresponding to finite stems ending in α. This equivalence requires the stated completeness but not ultrafilterhood, so the ordinal-pruning criterion applies to that simplified test in the κ-complete case as well.

For the ω-sequence and single-filter cases, the further simplified tests in the source's Corollaries 4.21–4.22 impose an ultrapower-projection growth requirement. For these ultrapower formulations take κ uncountable, as in the measurable-cardinal setting: the final-segment hypothesis and κ-completeness then give a well-founded ultrapower with critical point κ. (For κ=ω the main two-pruning theorem still applies, but κ-completeness alone does not ensure a well-founded ultrapower.) If an ω-sequence consists of κ-complete ultrafilters from some index \(n_0\) onwards (and arbitrary final-segment filters at earlier indices), the same simplified test works, using the growth requirement only eventually at indices \(i\ge n_0\). Indeed, for each such i fix \(\pi_i:\kappa\to\kappa\) representing κ in the well-founded ultrapower by \(W_i\). For a given per-node assignment \(A_s\), put

\[
Z_i=\{\nu<\kappa:(\forall s\in[\pi_i(\nu)]^i)\ \nu\in A_s\}
\quad (i\ge n_0).
\]

Then \(Z_i\in W_i\): in the ultrapower the finite i-element sequences below \([\pi_i]_{W_i}=\kappa\) are precisely ground-model sequences \(s\in[\kappa]^i\), each fixed by the ultrapower embedding, and \([\mathrm{id}]_{W_i}\in j_{W_i}(A_s)\) since \(A_s\in W_i\). Łoś's theorem gives the displayed membership. This is the source's diagonal-intersection argument. If C is eventually in each assigned \(Z_i\) (use κ at earlier i) and eventually \(\pi_i(C(i))>C(i-1)\), it passes the original per-node test because \(C\upharpoonright i\in[\pi_i(C(i))]^i\) at every sufficiently late i. Conversely, the per-node test includes every per-level assignment and, for sufficiently late levels, includes the assignment \(\{\nu:\pi_{|s|}(\nu)>\max(s)\}\in W_{|s|}\) at each nonempty s; this is in the ultrafilter because \([\pi_{|s|}]_{W_{|s|}}=\kappa\). Use κ at other nodes. Hence the tests are equivalent in this eventual-ultrafilter case, preserving the actual finite initial segment. For a constant κ-complete ultrafilter the per-level membership part is equivalent to the one-filter almost-containment part by taking the countable intersection.

These last equivalences are not statements about ultrapowers of non-ultrafilters. In general, we have not replaced the full test by mere almost containment in the members of an arbitrary nonnormal filter; the source itself explains why this would be a different, insufficient test. The theorem above answers the general tree version and its three kinds of specializations without any completeness assumptions.

## 6. Scope

The standing final-segment hypothesis matters, both to allow every finite trunk and to ensure cofinal generic branches. The source explicitly adopts it before Theorem 4.7 and includes it in Lemma 4.13, Theorem 4.18 and Corollary 4.19, whose criterion Question 5.2 asks to extend. Filters allowing bounded successor sets would require a different, potentially noncofinal formulation; no such variant is asserted here.

The only substantive previously published genericity result used is Benhamou's all-ultrafilter Corollary 4.19. The two different prunings and the obstruction in §4 extend that result to the question about general trees of filters. In particular, the source's Proposition 4.11(2) already uses dense non-ultrafilter nodes to yield a new real; the density mechanism in §4 is related, but here it is localized to a persistent *positive* bad tree for a different purpose. Step §4 constructs a branch generic for a selected ultrafilter extension of the input, still passing every original Mathias test, but missing an actual original dense open set. No cardinal-preservation characterization or intermediate-model classification (Questions 5.1, 5.3, 5.4) is claimed.
