# Exact consistency strength of failure of splitting reduction at uncountable cofinality

**Candidate paper proof; independently checked internally. No external peer review or Lean verification.**

## 1. Source, question, and theorem

Andrés F. Uribe-Zapata, *Splitting Number at Singular Cardinals*, [arXiv:2611.15620v2, Question 3.25, printed/PDF p.16](https://arxiv.org/pdf/2611.15620v2#page=16), asks the exact consistency strength of the following assertion, over ZFC:
```
There exists a cardinal K with cf(K)>ω and s_K<s_cf(K).
```
Here s_τ is the least size of a family of τ-sized subsets of τ splitting every τ-sized subset of τ into two parts of size τ. The original paper proves in Corollaries 3.19 and 3.21 that this assertion implies consistency of a model with a measurable cardinal of Mitchell order at least its double successor, equivalently the consistency of the negation of SCH. It gives an upper bound from GCH and a measurable μ with o(μ)≥K^{++} for a singular cardinal K of cofinality μ (Corollary 3.24). For the existential question this is much stronger than μ having Mitchell order μ^{++}; the first singular cardinal of cofinality μ lies far beyond μ^{++}.

**Theorem.** In the GCH ground with a measurable μ and the coherent length-μ^{++} sequence used in the original Ben-Neria–Gitik construction (consistently from o(μ)=μ^{++}), there is a cardinal-preserving forcing extension in which μ is regular, K=μ^{+μ} has cofinality μ, and
```
s_K = μ^+ < μ^{++} ≤ s_μ.
(1)
```
Consequently, the theory in Question 3.25 is equiconsistent with the existence of a measurable cardinal of Mitchell order μ^{++}, and with ZFC+¬SCH.

More generally, for any prescribed set of singular ground cardinals of cofinality μ, bounded by a ground cardinal L, the construction yields (1) simultaneously at all of those cardinals. There is no claim that their strong limit property is preserved; indeed, the preparatory forcing is specifically chosen to introduce a wide Cohen matrix on μ^+. The equality s_μ=μ^{++} is **not** needed or claimed after this preparation.

The key new point is to put a high-width Cohen matrix on μ^+ *before* the optimal-strength splitting construction at μ. The matrix remains a ground poset and the lower-bound proof for the splitting number at μ survives, because the matrix forcing adds no μ-sequences. The two forcing factors commute. The rows of the matrix split all K-sized sets in the joint extension, by a support argument for the small side of the alleged monochromatic rectangle.

## 2. The preparation and its arithmetic

Work in the starting configuration of [BNG] §2, p.4, at λ=μ^{++}. Specifically choose the GCH ground V and the normal-measure/short-extender sequence used there, with μ measurable and o(μ)=λ. We take the whole coherence requirement explicitly: the derived extender sequence E=⟨E_ξ:ξ<λ⟩ satisfies E↾ξ∈Ult(V,E_ξ) for every ξ<λ, not merely the pairwise Mitchell relations among its normal measures. This is the original BNG starting configuration in the canonical coherent measure-sequence ground at the stated consistency strength. No deduction of whole-sequence membership from elementwise membership is being made here. Put K=μ^{+μ}, the limit of the μ-length sequence of successive cardinals above μ, and let L=K (or take L to be a cardinal bounding any other prescribed singular cardinals of cofinality μ).

Let
```
Q = Add(μ^+,L)^V
```
be the partial functions from L×μ^+ to 2 whose domains have ground cardinality ≤μ, with reverse inclusion. This forcing is <μ^+-closed and μ^{++}-cc. Closure is just union of <μ^+ many compatible domains of size ≤μ. The chain condition follows from the Δ-system lemma using (μ^+)^{≤μ}=μ^+ in V: in a family of μ^{++} conditions one can find μ^{++} with domains forming a Δ-system and agreeing on its root. In particular Q preserves all cardinals. It also preserves cofinalities (the closure controls cofinalities ≤μ, the chain condition those ≥μ^{++}, and a decrease of any cofinality into μ would already be prevented by closure; at μ^+ use both). Write H⊂Q generic, W=V[H].

We will need the following explicit consequences of closure in W:
* no new sequences of length ≤μ of ground ordinals, or of elements of any fixed ground set;
* consequently P(μ) and V_μ are unchanged, μ is still inaccessible, μ^{<μ}=μ, 2^μ=μ^+, and (μ^+)^μ=μ^+;
* λ=μ^{++} is regular and remains μ-closed, in the cardinal-arithmetic sense that θ^μ<λ for every cardinal θ<λ. Moreover λ^μ=λ.

These are exactly the arithmetic hypotheses at and immediately below λ used for the elementary hulls and local repeat points of the Ben-Neria–Gitik splitting-number construction at λ. In contrast 2^{μ^+} need not be λ in W, and we will not use that identity.

### 2.1. The given sequence of normal measures remains Mitchell increasing

We spell out this often useful preservation fact. Each ground U_ξ is an ultrafilter on the unchanged powerset of μ in W. Normality, μ-completeness and nonprincipality are unchanged, since all μ-sequences of subsets of μ and all functions μ→μ are the old ones.

For a ground normal U on μ, compare
```
j_U^V:V→N^V,qquad j_U^W:W→N^W.
```
The old representatives form a membership-closed substructure of the new ultrapower. Indeed, if [f]_{U}^W belongs to [g]_{U}^W for a ground representative g, then on a U-large set f(i) belongs to g(i). Modify f on the complement to have fixed ground value. Its range now lies in the ground set ∪ran(g) together with this value; the modified μ-sequence is ground by Q's closure. The original equivalence class therefore has a ground representative. Equality and membership among ground representatives are calculated by the very same U, and the ultrapowers are well founded in W. (Countable completeness is preserved, as observed above.) Hence the transitive old ultrapower is a transitive subclass of the new and
```
j_U^W ↾ V = j_U^V,  N^V⊆N^W.
(2)
```
This is equality of the values on ground sets, not a claim that V is elementary in W. The latter would be false. It follows that U_ζ∈N_ξ^W whenever ζ<ξ, so the sequence is still Mitchell increasing in W.

Use the already chosen coherent derived extenders E_ξ of Ben-Neria–Gitik [BNG, §2, p.4], derived from j_{U_ξ} with length κ+σ(E_ξ), where κ=μ and σ(E_ξ)=ξ+1 in their first nontrivial case λ=μ^{++}. As there, each length is <λ and large enough for the indicated sequence construction. All subsets of μ^n, for finite n, are unchanged and (2) fixes the values of the ground embeddings. Thus these derived extenders are the same sets in W. The old extender ultrapowers likewise embed as transitive subclasses of the new: the preceding membership argument works with representatives of finite support and ground functions on μ^n, by bringing two supports to their union and modifying the function on a measure-one set. Alternatively, here the derived extenders have just the original normal-measure generator μ, so their ultrapowers are the corresponding normal ultrapowers (as explained in [BNG, pp.3–4]). In particular their j_E(μ) values and all ground objects used in the forcing definition are unchanged. Crucially, each *entire* initial sequence ⟨E_ζ:ζ<ξ⟩ belongs to the old ultrapower by the assumed original BNG coherence; transitive inclusion (2) therefore puts that entire sequence into the new ultrapower as well. This verifies the Mitchell-increasing sequence required by [BNG].

All relevant ultrapowers in W have μ-sequence closure: they are the ultrapowers by the normal measures from which these extenders were derived. Directly, the usual normal seed [id]_U=μ allows the construction of any μ-sequence of represented values from the image of the sequence of representing functions. The ultrapower therefore computes P(μ), cardinality μ of V_μ, and μ^+ correctly.

## 3. The BNG lower-bound forcing is the very same poset in V and W

References:
* O. Ben-Neria and M. Gitik, *On the splitting number at regular cardinals*, JSL 80 (2015), 1348–1360, [authors' PDF, §2](https://math.huji.ac.il/~omerbn/SN.pdf#page=4), or [arXiv:1408.2839](https://arxiv.org/abs/1408.2839). We cite the author PDF's numbering: Theorem 1, Lemmas 3 and 5, Proposition 6, Lemma 7, Propositions 9 and 10, Theorem 11; published Theorem 1.1 corresponds to its Theorem 1.
* C. Merimovich, *Extender based Magidor-Radin forcing*, Israel J. Math. 182 (2011), 439–480, [author PDF](https://www.carmimerimovich.net/publications/2011-Extender_based_Magidor-Radin_forcing.pdf), especially Definitions 4.1–4.5, Claim 4.6, Prikry-property argument §4, Corollaries 4.14–4.15 and 5.4.

Let E=⟨E_ξ:ξ<λ⟩ be the preceding sequence and R=P_{E,λ} the Merimovich extender-based Magidor–Radin poset used by [BNG]. There are two separate claims.

**(a) The poset R, including its ordering, is a ground set and is unchanged in W.** The coordinates of its highest part are labels ᾱ made from α<λ and the relevant suffix of the fixed extender sequence E; cf. Merimovich Definition 4.2. All labels are the same by (2), including j_E(μ). The top function of a condition has domain of size ≤μ in this fixed label set and values finite sequences of lower extender sequences in V_μ. Definition 4.3's objects on such a domain have size <μ (in any event ≤μ) and take values among the fixed lower sequences. Hence all top functions and all objects are ground, since Q has added no μ-sequences of ground objects. For each fixed domain d of size ≤μ, the collection OB(d) has cardinality at most μ. In the Merimovich/BNG definition, the size restriction on a one-step object bounds its domain size by its critical coordinate below μ. The number of <μ-sized subdomains and maps from them into V_μ is μ^{<μ}=μ. The set of finite sequences of such objects also has size μ. Thus all trees (subsets of this set) are the same in V and W. Their measure-one membership is computed from the indicated master seed mc_ξ(d) and the ultrapower by E_ξ (Merimovich §4 and [BNG] p.8). The seeds and images of each ground set are unchanged by (2). Lower factors and finite sequences of lower factors are in V_μ and unchanged. These observations verify both the condition definition and every order/Prikry extension test, by Definitions 4.1–4.5. Consequently
```
R^W = R^V as partial orders.
(3)
```

**(b) In W, forcing with R preserves cardinals, keeps μ regular, and forces s_μ≥λ.** For preservation use the actual Merimovich properties of the extender-based forcing: Claim 4.6 gives the μ^{++}-cc, Corollary 4.15 preserves cardinals, and Corollary 5.4 preserves regularity since cf(o(E))=λ>μ. These arguments are formulated for a Mitchell-increasing sequence of short extenders. The necessary size/chain-condition calculation at μ is unchanged: μ^{<μ}=μ and (μ^+)^μ=μ^+ give the μ^{++}-cc for the Cohen (function) parts by Δ-systems, since the lower part has size <μ and there are ≤μ^+ possible root-value assignments. Merimovich's direct-extension closure and Prikry arguments use precisely the extenders and their finite-support operations; all those data are still valid in W. No assumption on 2^{μ^+} is used for the cited cardinal and cofinality preservation assertions. In particular the poset has the μ^{++}-cc in W, not only in its original ground.

We detail why the needed *lower bound* of [BNG, §2] is unchanged. That proof begins with GCH, but the following three arithmetic/closure facts, all verified in §2, are the ones used in the lower-bound construction:
```
μ^{<μ}=μ,  2^μ=μ^+,
λ=μ^{++} is regular, and for every cardinal θ<λ, θ^μ<λ.
(4)
```
The full sequence of extenders remains Mitchell increasing, and the ultrapowers agree on the lower forcing, as just verified. Here is the dependency-by-dependency check.

* **Capture of a small family.** In W, suppose that R forces a family of <λ subsets of μ. Choose a name enumeration of length <λ of nice names for these subsets. R has the μ^{++}-cc, so each such name contains at most μ^+ many conditions. By (4) we can choose a fresh elementary substructure N≺H_Θ^W with |N|<λ, N^μ⊆N, μ^+⊆N, N∩λ=δ<λ an ordinal, containing the forcing, extender sequence and the enumeration of names individually (and all conditions used in those names). Indeed, the initial parameter set has size ≤μ^+ and the usual μ^+-length closure hull still has size μ^+, since (μ^+)^μ=μ^+. This is the step of [BNG, pp.5–6] citing GCH and λ being μ-closed. There is no need to use the old ground hull N, which might not be elementary in the new H_Θ.
* **Complete subforcing and local repeat point.** [BNG, Lemma 3] the condition-restriction argument uses precisely μ-closure of N and the fixed description of R: restricting to N's coordinates and projecting the measure-one trees is a reduction. [BNG, Lemma 5] local repeat points follow because a domain of size ≤μ has only μ many objects, hence at most 2^μ=μ^+ distinct subsets of its object space, and λ is regular >μ^+. The intersection of the full sequence of domain measures stabilizes before some ordinal <λ (one may assign the first rejecting measure to each rejected subset). By elementarity this stabilization occurs below δ=N∩λ. The μ-closure and the local repeat property are exactly what Proposition 6 uses to identify R∩N with the forcing on E↾δ with coordinate bound δ; the coordinate translation and equality of domain-filter intersections are unchanged.
* **Extending the normal measure in the subextension.** Lemma 7 and Proposition 9 of [BNG] use the master point mc_δ(d) in the ultrapower, the identification of the lower forcing there with the normalized subforcing, and direct-extension closure/Prikry property. The master-point and measure computations hold in W by (2) and (3), not merely in V. More explicitly, the ultrapower by E_δ in W contains E↾δ, all ordinals, V_μ, and all μ-sequences of its own elements. Thus every condition of the restricted forcing on E↾δ with domains of size ≤μ, its associated labels and trees belongs to this ultrapower; the condition tests agree because the extenders and the relevant low-rank sets are the same. This verifies the equality of the restricted forcing as computed in W and in that ultrapower used before Lemma 7. The auxiliary elementary model N* of size μ closed under <μ sequences exists by μ^{<μ}=μ; meeting its μ many dense sets in the direct function order uses the same μ^+-closure. The proof of Proposition 9 uses direct thinning and diagonal intersection of μ many measure-one sets; again only these closure and master-seed facts are required. Consequently there is the normal ultrafilter U_δ^* on μ in W[G∩N] extending the coordinate-μ ground measure, as in Proposition 9.
* **Generating set.** Proposition 10 defines its set k_δ from the δ-coordinate generic and the extender order of club points. Its argument reduces the δ-coordinate measure-one level of a tree using the master point and the property of the restricted normal measure, leaving all other coordinate measures large. It is a calculation with the same extenders, trees, projection and direct-extension order, and is independent of cardinal arithmetic above μ. It gives k_δ∈[μ]^μ in W[G] almost contained in every member of U_δ^* in W[G∩N].

This is precisely the lower-bound part of the proof of [BNG, Theorem 11]. Every set in the proposed family belongs to W[G∩N]; its membership or its complement belongs to U_δ^*, so none splits the μ-sized generic generating set k_δ. Since the argument applies to any family of size <λ, R forces s_μ≥λ in W.

We deliberately do **not** apply the upper-bound line of Theorem 11 (counting all subsets of μ in the extension). That line can require additional power arithmetic at μ^+, which our Q need not preserve. The preceding lower-bound argument, sufficient for the present question, does not count *all* nice names. It only puts the already specified <λ many names into a μ-closed elementary hull.

It follows from (3) that the two-step forcing used here is a product of ground posets:
```
Q * (ground R) is forcing equivalent to Q × R.
(5)
```
The product has the μ^{++}-cc in V because Q has this cc and forces it for R. The full extension W[G]=V[H][G] preserves cardinals, μ remains regular, and s_μ≥μ^{++}. In particular cf(K)=μ is preserved for any singular ground K of cofinality μ: its old μ-sequence is still cofinal, and decreasing its cofinality below μ would also give a shorter cofinal sequence in the regular cardinal μ by taking indices in that old sequence.

## 4. The Cohen matrix supplies a splitting family of size μ^+ on K

Let C_α:μ^+→2 for α<L be the Cohen columns added by Q. For the prescribed singular K≤L of cofinality μ, define
```
S_i = {α<K : C_α(i)=1},  i<μ^+.
(6)
```
We show that the family of rows, after discarding the ones of size <K, splits all K-sized subsets of K in the full product extension.

Suppose towards contradiction that A⊆K has cardinality K and is split by no row. For each i<μ^+, choose b_i∈2 so that
```
|{α∈A : C_α(i)≠b_i}|<K.
```
There is a side of size K since the union of two sets of size <K has size <K; absence of splitting makes the other small. Fix an increasing cofinal sequence of cardinals ⟨K_ξ:ξ<μ⟩ in K. By regularity of μ^+>μ there are I⊆μ^+ of size μ^+ and a single ξ*<μ such that, for every i∈I, the respective exception set has size ≤K_{ξ*}. Remove the union of these exceptions from A. Its size is at most μ^+·K_{ξ*}<K. The remaining B has size K and
```
C_α↾I = b↾I for all α∈B.
(7)
```

We now use only the product structure (5) and its chain condition, not a closure claim about Q over the Radin extension.

Take ground nice Q×R names for I and for the bit-pattern b↾I (both encoded by subsets of μ^+). Each name uses at most μ^+ many conditions: one antichain per ordinal below μ^+, and each antichain has size ≤μ^+ by the μ^{++}-cc. Each condition's Q part involves at most μ Cohen columns. Hence there is a set J⊂L in V of cardinality at most μ^+ containing all columns mentioned by both names. The names are names for the product of R with Q_J, where Q_J is the restriction of Q to columns in J. For any ground partition of the column set, Q factors into the product of the corresponding restrictions (union of the two ≤μ supports has size ≤μ), so evaluating these names gives
```
I,b↾I ∈ V[G][H↾J].
(8)
```
No claim about the support of A or B is made or needed.

Choose α∈B\J, possible since |B|=K>μ^+. The single Cohen column at α is generic for the **ground** poset Add(μ^+,1)^V over V[G][H↾J], by factoring the ground product (5) along J, {α} and the remaining columns. In the model of (8), the set of conditions of this one-column poset which disagree with b↾I at some point of I is dense. In fact any ground partial condition has domain size at most μ, and I has size μ^+ (also in this intermediate model, since both adjacent cardinals are preserved in the full extension). Choose i∈I outside the partial domain and append the value 1-b_i. The resulting condition is a ground condition: the original condition, the ordinal i and the bit are all ground objects, even though the choice of i used parameters from the intermediate extension. Thus the generic C_α must disagree with b on I, contrary to (7).

This proves that (6) is a splitting family after the harmless deletion of rows not of size K, so s_K≤μ^+. Because μ remains weakly compact, Uribe-Zapata's Theorem 3.15 (the generalized splitting/weak compactness characterization) gives s_K>cf(K)=μ. To justify the use of weak compactness: we proved s_μ≥μ^{++}>μ, for μ regular, and Suzuki's theorem (as quoted in [BNG, p.1] and Uribe-Zapata) says that for a regular uncountable μ, s_μ≥μ^+ iff μ is weakly compact. Thus s_K=μ^+ and the desired strict inequality (1) holds. The same proof works for every prescribed singular K≤L of cofinality μ, using the initial K columns of the one matrix.

## 5. Exact strength and priority

Uribe-Zapata Corollary 3.21 already establishes the opposite consistency implication by the Zapletal lower bound for large regular-cardinal splitting: a violation s_K<s_cf(K) of uncountable cofinality requires s_cf(K)>cf(K)^+, and hence consistency of a measurable cardinal of Mitchell order at least its double successor. The classical Gitik equiconsistency result identifies this large-cardinal hypothesis (in the GCH measure/core model formulation) with consistency of the failure of the singular cardinal hypothesis. Our construction proves the missing optimal upper bound. It does not merely improve the upper bound from a larger finite extender length: it reaches the exact lower bound of the source. We use the original optimal-strength BNG forcing rather than a stronger supercompact hypothesis, and the fresh Cohen component is entirely at the successor of its critical cardinal.

The original problem is Question 3.25 in the currently retrieved v2 (13 November 2026; the abstract and text also state the still larger known sufficient order). Searches for the exact title, question number and reduction-to-cofinality phrasing found the source and related splitting papers but no matching optimal upper-bound proof. The force-at-μ argument is explicitly credited to the original 2015 Ben-Neria–Gitik construction and Merimovich's forcing. The elementary Cohen-matrix rectangle argument is standard in spirit; the proposed advance is its placement at μ^+ before the optimal-strength extender forcing, with the latter's lower-bound proof verified after the arithmetic preparation. No claim of independent human peer review or exhaustive worldwide priority is made.

**Scope:** one complete candidate answer to Question 3.25, not Questions 4.5, 4.11 or 4.12 about cofinalities and towers. No assertion that the large-cardinal ground μ remains measurable in the final extension, no claim of GCH at μ^+, and no assertion of s_μ=μ^{++} after the Cohen preparation.

Additional bounded literature check: exact arXiv identifier and author-name searches in the public Hexagon Math indexed-works API returned zero matches; the exact-title query timed out and is not treated as evidence. This does not establish exhaustive priority.
