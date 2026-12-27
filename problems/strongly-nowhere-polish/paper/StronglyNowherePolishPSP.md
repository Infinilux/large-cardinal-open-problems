# Strongly nowhere Polish spaces and the coanalytic perfect-set property

A response to the property question (Question 5) in Lorenzo's [MathOverflow 419266](https://mathoverflow.net/questions/419266/separable-metrizable-spaces-far-from-being-completely-metrizable). The quantification over **every** compatible metric can be tested in just one fixed completion using its Fσ subsets disjoint from the space. The strong and ordinary nowhere-Polish properties coincide for coanalytic spaces in ZFC. For analytic spaces their universal equivalence is precisely the boldface coanalytic perfect-set property. Thus the definable-space question has an exact set-theoretic boundary, with the usual consistency strength of one inaccessible cardinal.

The elementary examples in original Questions 2–4 had already received correct suggestions in the comments by Will Brian and YCor. They are included only for completeness and comparison, not claimed as new. We do not settle the historical nomenclature/reference question (Question 1).

## Definitions and the quantifier over completions

A separable metrizable space X is *nowhere Polish* here when none of its nonempty relatively open subspaces is Polish (completely metrizable and separable). The original definition calls X *strongly nowhere Polish* if, for every compatible metric d on X, every nonempty open subset U of its metric completion Y_d contains a subspace homeomorphic to 2^ω disjoint from X.

Equivalently, when using this definition one can quantify over all Polish spaces in which a homeomorphic image of X is dense: any compatible complete metric of the ambient Polish space restricts to a compatible metric on the image, and its completion is the ambient space. We always identify X with this dense image. The original definition does *not* require that the complement of an arbitrary nondense embedding have any particular property.

In a Hausdorff space a homeomorphic copy of the Cantor space is compact and closed. Accordingly it is harmless to use “Cantor set” throughout.

## 1. A one-completion criterion

**Theorem 1.** Fix any metric completion Y of X with respect to one compatible metric. Then X is strongly nowhere Polish if and only if

> For every Fσ set F⊆Y\X and every nonempty open U⊆Y, the set (U\X)\F contains a Cantor set.

**Necessity.** Given F as stated, the set G=Y\F is a Gδ subset of the Polish space Y, hence Polish. It contains X. The space X remains dense in G: every nonempty relatively open subset of G has the form G∩V for some nonempty open V in Y and meets X, since X is dense in Y and is contained in G. Choose a compatible complete metric on G and restrict it to X. Its completion is G, as X is dense. In particular the nonempty open-in-G set U∩G (nonempty by density of X in Y) contains a Cantor set disjoint from X by the hypothesized strong property. This is precisely a Cantor set contained in (U\X)\F.

**Sufficiency.** Let Z be the completion with respect to any other compatible metric, with the corresponding dense copy X' of X. The identification h:X→X' is a homeomorphism. The standard Lavrentiev extension theorem for subspaces of Polish spaces extends it to a homeomorphism

$$
\widetilde h:G\longrightarrow H,
$$

where G⊆Y and H⊆Z are Gδ supersets of X and X' respectively. Put F=Y\G, an Fσ set disjoint from X. Given a nonempty open V⊆Z, V∩H is nonempty since X' is dense in Z. Its inverse image is a nonempty relatively open subset of G, so equals U∩G for some nonempty open U⊆Y. By the stated test there is a Cantor set K⊆(U\X)\F=(U∩G)\X. Its image under the extended homeomorphism is a Cantor set contained in (V∩H)\X'⊆V\X'. This works for every compatible metric and open V, as required. □

Thus the property can be studied as a local perfect-set largeness condition on the remainder of a single completion, even after removal of an arbitrary Fσ subset of that remainder.

## 2. Relation with nowhere Polishness and the Borel/coanalytic case

In any completion Y of X, a nonempty open U⊆Y meets X. The standard completely-metrizable subspace theorem says that a subspace of a Polish space is Polish if and only if it is Gδ in that Polish space. In particular, applied in U,

$$
U\cap X\text{ is Polish}\quad\Longleftrightarrow\quad
U\setminus X\text{ is Fσ in }U.
$$

Every relatively open subset of X is of the form U∩X, so X is nowhere Polish exactly when no nonempty open U of Y has Fσ remainder U\X. This characterization works in **each** metric completion.

Strongly nowhere Polish implies nowhere Polish, by Theorem 1. If some nonempty open U⊆Y has U\X Fσ in U, that remainder is also Fσ in Y (relatively closed sets in U are intersections of closed-in-Y sets with U, and U is Fσ in the metrizable Y). Put F=U\X in the test to obtain the empty set, a contradiction.

A space will be called coanalytic when it is homeomorphic to a coanalytic subspace of a Polish space. It is then coanalytic in all its Polish completions: use Lavrentiev to extend the homeomorphism to Gδ supersets, and transfer coanalyticity by the extended homeomorphism. Coanalyticity relative to a Borel subspace of a Polish space is coanalyticity in the whole ambient space, since the complement is the union of an analytic set with a Borel set. The same argument applies to analytic spaces. In particular, any Borel subspace of a Polish space is coanalytic in this terminology.

**Theorem 2 (ZFC).** A coanalytic separable metrizable space is strongly nowhere Polish if and only if it is nowhere Polish.

Only the reverse direction is needed. In any metric completion Y and nonempty open U, its remainder U\X is analytic. If it were countable then it would be Fσ in U, contradicting nowhere Polishness by the preceding characterization. As an uncountable analytic subset of a Polish space it contains a Cantor set, by the ordinary analytic perfect-set theorem. Since Y and U were arbitrary this proves strong nowhere Polishness. □

This also gives the equivalence for all Borel spaces, not just the Fσ (e.g. σ-compact) examples in the comments.

One further sufficient criterion uses no definability assumption at all: if every nonempty relatively open subset V of X contains a copy Q_V of the rational space that is closed in V, then X is strongly nowhere Polish. In a completion Y, take V=U∩X for any given nonempty open U⊆Y and a closed-in-V copy Q_V. Its closure P in U has no isolated points, because Q_V is dense in that relative closure and has no isolated points. The set P is a Polish space, being closed in the Polish space U. Since Q_V was closed in U∩X, P∩X=Q_V. The countable set Q_V is meager in perfect P; a Cantor fusion avoiding its successive points constructs a Cantor subset of P\Q_V. This is contained in U\X. This argument applies to every completion.

## 3. The exact boundary for analytic spaces

Let PSP(Π¹₁) be the **boldface** coanalytic perfect-set property: every uncountable coanalytic subset of the Cantor space contains a Cantor set. The equivalent formulation for arbitrary Polish spaces follows by standard Borel isomorphisms: if an uncountable coanalytic set is transported to the Cantor space, its Cantor subset pulls back to an uncountable Borel subset of the original space by the Lusin–Souslin theorem, and the Borel perfect-set theorem gives a Cantor subset there.

**Theorem 3 (ZFC).** The following are equivalent:

1. PSP(Π¹₁).
2. Every analytic separable metrizable space which is nowhere Polish is strongly nowhere Polish.
3. Every analytic subspace of the Cantor space which is nowhere Polish is strongly nowhere Polish.

*1 ⇒ 2.* In any Polish completion of an analytic space X, X is analytic (also directly because it is a continuous image of Baire space, and its inclusion into the completion is continuous). Thus U\X is coanalytic for every nonempty open U. Under nowhere Polishness the remainder is uncountable by the Fσ criterion above. Hypothesis 1 then supplies a Cantor set in it.

*2 ⇒ 3.* Every analytic subspace of the Cantor space is an instance of 2.

*3 ⇒ 1.* Suppose that PSP(Π¹₁) fails. There is an uncountable coanalytic thin set S⊆2^ω, where thin means containing no Cantor set. For a finite binary string s, let s⌢S be the image of S under prefix concatenation into the clopen cylinder [s]. Define

$$
R=\bigcup_{s\in 2^{<\omega}} s\mathbin{\frown}S,
\qquad X=2^\omega\setminus R.
$$

Each s⌢S is coanalytic (homeomorphically placed in a clopen subspace), so their countable union R is coanalytic. In every cylinder R has uncountably many points, since it contains that cylinder's copy of S.

We claim R is still thin. If a Cantor set K were contained in R, then for each s the set K∩(s⌢S) would be coanalytic relative to K, and therefore have the Baire property relative to K. If it were nonmeager, it would be comeager in a nonempty relatively open subset of K modulo a meager error. A nonempty relatively open subset of a Cantor space minus a meager set contains a Cantor set, by the usual binary nested-open-set fusion avoiding each closed nowhere dense exceptional set in a countable cover of the error. This would give a Cantor subset of s⌢S, contrary to thinness of S. Hence each K∩(s⌢S) is meager in K. Their countable union cannot cover the Baire space K, contradiction.

It follows that X is dense in the Cantor space: if some cylinder missed X, that cylinder itself would be a Cantor set lying in R. In particular 2^ω is a completion of X for the restricted usual complete metric. The set X is analytic, as the complement of coanalytic R. It is nowhere Polish: any nonempty relatively open subset of X is X∩U for a nonempty ambient open U. If X∩U were Polish, the remainder R∩U would be Fσ in U. But R∩U is uncountable, as it contains the uncountable intersection with some cylinder contained in U. An uncountable Borel subset of the Polish space U contains a Cantor set, contradicting thinness of R.

Finally X is not strongly nowhere Polish, since in this one usual completion its entire remainder R contains no Cantor set. This violates 3. □

### Set-theoretic consequence

The classical results of Kechris, Guaspari and Sacks give an uncountable thin effective coanalytic set in V=L (the largest thin effective Π¹₁ set, of cardinality |ω₁^L|); hence Theorem 3 gives an analytic counterexample in that model. In the other direction the **boldface** coanalytic perfect-set property is equiconsistent, over ZFC, with existence of an inaccessible cardinal. These standard facts are explicitly recalled in Olivier Finkel, [*The complexity of infinite computations in models of set theory*](https://lmcs.episciences.org/1205/pdf), Theorem 4.6 and the paragraph after Corollary 4.7 (printed p. 12), citing Kanamori's *The Higher Infinite*. Consequently the universal equivalence in Theorem 3 has precisely that consistency strength. We invoke these established descriptive-set-theoretic strength results, not a new large-cardinal proof.

## 4. The elementary examples, with provenance

* **Question 2.** Yes for the rational space Q. It is countable, crowded, and every nonempty open subspace is meager in itself (a countable union of closed nowhere dense singletons), hence not Polish by the Baire category theorem. It is Borel as a subspace of R, so Theorem 2 gives the strong property. This agrees with Will Brian's comment, which used the σ-compactness argument directly.
* **Question 3.** An uncountable example is Q×2^ω. It is Borel in R×2^ω and all its nonempty open subsets are meager in themselves: use the countably many closed nowhere dense slices {q}×2^ω, and restrict to the open subset. Theorem 2 again proves even the strong property. Will Brian's earlier comment supplied the closely related σ-compact meager dense example Q+C⊂R, using rational translates of the Cantor set C; neither existence of such examples nor the countable example is new here.
* **Question 4.** The disjoint topological sum Q⊔{p}, with p an isolated point, is not Polish (the closed-and-open rational subspace cannot be Polish) but fails the strong property in any completion because the isolated-point singleton remains open. This is exactly YCor's earlier example. A stronger distinction in ZFC is to take a Bernstein subset X of the Cantor space. Both X and its complement meet every Cantor set and contain none: such a partition is constructed by well-ordering the Cantor subsets and picking two previously unused points from each, placing one on each side. Each Cantor subset has continuum many points, and there are at most continuum many compact subsets of a second countable space, so fewer than continuum points have been used at each stage. Every nonempty relative ambient open cylinder has uncountably many points of X (otherwise one could choose a Cantor subset of the cylinder avoiding its countable intersection with X). Thus X is dense and nowhere Polish, since an uncountable Polish subspace would contain a Cantor set. Yet its remainder in its usual Cantor completion has no Cantor subset, so it is not strongly nowhere Polish.

These results answer the concrete example questions (with the above priority qualifications) and provide the equivalence, completion test and definability/consistency boundary as answers to the original broad Question 5 on additional properties.

## 5. Source check and scope

The Stack Exchange API for the original question reports no answers, but four comments. The prior examples and their authors are distinguished above. Searches by the coined expression “strongly nowhere Polish”, the original question ID, analytic/coanalytic variants and perfect-set wording, plus WRS and repository checks, found no earlier statement of Theorem 1 or the exact PSP equivalence of Theorem 3. The exact Left to Solve problem page is absent. Similar concepts in the literature on completely Baire spaces, Hurewicz-type criteria, and perfect-set properties of definable sets are related, and we use the standard descriptive-space theorems rather than claiming those are new. We found no definitive historical nomenclature answer and do not claim absolute novelty. This is a paper proof, not a Lean certificate.

**Independent review (28 December 2026).** Checked the literal quantification over every compatible metric completion in MO419266, the cited Q2–4 comments, the single-completion Fσ criterion, the Lavrentiev transfer, the coanalytic case and the thin-set localization using relative Baire property. The inaccessible-cardinal consistency comparison is the classical cited equivalence for boldface coanalytic PSP. Direct Hexagon queries `419266`, `strongly nowhere Polish`, `nowhere Polish perfect set property` and `Polish completion Cantor remainder` returned no matching works. This is a new candidate property analysis responding to broad Q5, not a claim that all questions or a new exact independent conjecture were resolved. AI-reviewed paper proof, no Lean or human peer review.
