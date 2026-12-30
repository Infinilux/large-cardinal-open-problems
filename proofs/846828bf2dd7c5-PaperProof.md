# Canonical-function strong stationarity above the local cardinal

**Independently reviewed candidate complete paper proof of Q5.7; not a proof of the stronger topology question.** Cody–Lambie-Hanson–Zhang, *Two-cardinal derived topologies, indescribability and Ramseyness*, JSL 91(3) (2026), 1260–1288, [DOI 10.1017/jsl.2024.16](https://doi.org/10.1017/jsl.2024.16), Question 5.7 ([published p. 1286](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/5813C8CD4966F21CAA45D9D2763D769B/S0022481224000161a.pdf/two-cardinal-derived-topologies-indescribability-and-ramseyness.pdf#page=27), [arXiv:2401.00266](https://arxiv.org/abs/2401.00266), §5). The precise target is a natural canonical-function modification of ξ-strong and/or ξ-s-strong stationarity allowing a point x∈PκX to have rank ξ>κ_x. The more ambitious Q5.8 separately asks for an extended correspondence with the higher derived topologies and indescribability. We solve the former and do not claim the latter. Importance: 4.2/5, a canonical extension of the two-cardinal reflection hierarchy, preserving every original low-rank notion.

## 1. The original definition on a marked space

It is helpful to preserve the original definition even at non-good points. Let Y be a set of ordinals with a distinguished subset D⊆Y, and put δ=|D|, λ=|Y|. In the authors' application, Y=x, D=x∩κ, δ=κ_x. For z⊆Y let δ_z=|z∩D|. Work in PδY={z⊆Y:|z|<δ}; put z≺w precisely when z⊆w and |z|<δ_w. Upon passing to y∈PδY, the new marked space is (y,D∩y), and the value δ_z computed there for z⊆y is unchanged. Thus recursively interpreting the source Definition 3.7 on these marked spaces gives exactly its original two-cardinal definition, including local points not satisfying x∩κ=κ_x.

For r=1 or r=2 let O^r_ξ(A;Y,D) mean respectively the original ξ-strong stationarity or original ξ-s-strong stationarity of A⊆PδY. Explicitly:

* O^r_0(A;Y,D) means A is cofinal in PδY for ≺; for each z∈PδY some w∈A satisfies z≺w.
* For ξ>0, require δ to be a limit cardinal and, whenever η<ξ and S_1,...,S_r⊆PδY are all O^r_η-positive, some y∈A has each S_i∩P_{δ_y}y satisfying O^r_η(-;y,D∩y).

This is the *published* Definition 3.7(1),(3), JSL 91(3) pp. 1266–1267, with the distinguished part D written explicitly. In particular the published simultaneous-reflection definition (3) requires κ_x to be a **limit cardinal** just as (1) does; the earlier arXiv PDF used “limit ordinal” in (3). We use the corrected formal journal version, so our lower ranks reproduce that version literally. The source's Proposition 3.8 shows that for the original one-set reflection predicate O^1_{δ+1}(PδY;Y,D) cannot hold. The same minimal-cardinal argument applies to O^2 by choosing the two sets equal. These original predicates are **not** being reinterpreted or weakened below rank δ.

## 2. The same canonical functions as the source

Fix a bijection e:Y→λ. For each λ<η<λ^+, fix a bijection b_η:λ→η. This is a canonical system on Y. For all y⊆Y and η<λ^+, recursively set

    F^Y_η(y) = otp(e``y∩η)                     (η<λ),
    F^Y_λ(y) = otp(e``y),
    F^Y_η(y) = sup{ F^Y_{b_η(ρ)}(y)+1 : ρ∈e``y }   (λ<η<λ^+).

This is exactly the canonical-function recipe of the published source §4, pp. 1279–1280 (following Foreman, reference [18]), transported via the bijection e from the cardinal λ to Y. The printed formulas cover η<λ and λ<η<λ⁺; our middle case fills the omitted endpoint at η=λ by the natural order type of e``y. It gives the required seed identity there as well. Crucially we use canonical functions, not simply an arbitrary rank assignment. For every infinite y, all these values are strictly below |y|^+: induction gives this for η≤λ by cardinality of e``y, while at higher η the supremum of at most |y| ordinals below the regular successor cardinal |y|^+ remains below it. This is the bound needed in the recursion: the high-rank clause below only admits targets with infinite local marked cardinal. We do not need, and do not assert, a corresponding rank bound for finite y.

For independent verification of the canonical recipe, suppose j:V→M is a set-theoretic elementary embedding with critical point δ and j``Y, j``λ in M. At a seed y=j``Y, the transported system j(F^Y) satisfies

    j(F^Y)_j(η)(j``Y) = η                         (η<λ^+),

whenever the target computes these ordinal functions as in the defining recipe. Indeed j(e)``(j``Y)=j``λ. For η≤λ, the trace is j``η, whose order type is η. For η>λ, the indices in the defining supremum are exactly the members of j``η; by induction the values there are ξ for ξ<η and their successors have supremum η. No equality of (λ^+)^M with λ^+ is needed for this calculation, since every j(η) is within the j-image system and each ordinal order type itself is absolute.

## 3. Definition of the extended ranks (one-set and pairwise)

For r∈{1,2}, A⊆PδY and ξ<λ^+, define H^r_ξ(A;Y,D) by recursion on the lexicographic pair (δ,ξ), with smaller δ taking priority.

1. If ξ≤δ, set H^r_ξ(A;Y,D) := O^r_ξ(A;Y,D) without change.
2. If δ<ξ<λ^+, first require δ to be an infinite limit cardinal and O^r_δ(A;Y,D). In addition, for **every** η in [δ,ξ), every canonical system on Y as above, and every r-tuple S_1,...,S_r⊆PδY satisfying H^r_η(-;Y,D), require a point y∈A such that δ_y is infinite and each S_i∩P_{δ_y}y satisfies

       H^r_{F^Y_η(y)}(-; y,D∩y).

This is the original reflection clause extended by canonical restriction of the rank when the original local-cardinal ceiling is crossed. We leave the reflection demands at all original ordinals η<δ exactly where they were, via O^r_δ. The demand δ_y infinite is harmless in all supercompact examples below, and avoids vacuous finite-space high ranks. Equivalently, finite local targets may simply be disallowed in the high-rank clause. Since allowed targets are infinite, the cardinality calculation of Section 2 ensures F^Y_η(y)<|y|^+.

The recursion is well founded. At fixed (Y,D), all same-space antecedents have η<ξ. For every y∈PδY, δ_y≤|y|<δ, so the local-rank test is already defined regardless of the value F^Y_η(y). If desired, construct the entire recursion on the set of marked subspaces (Y',D') of (Y,D), Y'⊆Y, D'=D∩Y', together with rank indices less than (|Y'|)^+ and their relevant subsets A. There is no appeal to a proper-class truth predicate or circular definition.

**Basic structural properties.** H^r is increasing in the set A: enlarging A does not affect any antecedent and can only introduce additional witnesses. Ranks are decreasing in strength: for ζ≤ξ, H^r_ξ(A;Y,D) implies H^r_ζ(A;Y,D). At ξ≤δ this is the original monotone hierarchy; across the new range it follows from preservation of O^r_δ and inclusion of lower-rank reflection requirements. For every ξ≤δ the original and extended notions are exactly equal. Quantifying all canonical systems explicitly makes H independent of arbitrary numbering choices, rather than choosing convenient representatives to produce an example. Equivalently, each high-rank positive set satisfies the displayed reflection condition for every choice of the usual canonical functions.

We will use the following invariance property. If h:Y→Y' is a bijection carrying D onto D', then H^r_ξ(A;Y,D) holds iff H^r_ξ(h_*A;Y',D') does, where h_*A={h``z:z∈A}. This follows by induction on (δ,ξ). The strong subset order and marked local cardinals are preserved by h, so original predicates are invariant. For high ranks, pull each canonical system on Y' back along h, using e∘h (or the reverse composition in the other direction) and keeping the b_η; all F^Y_η(y) are exactly the same as the corresponding values on h``y, by recursion on η. Antecedents and local restrictions correspond and the induction applies. Thus the construction is invariant under the isomorphisms relevant to the original combinatorial hierarchy; it does not depend on the ambient ordinal labels of Y.

## 4. Nontriviality through supercompactness

**Theorem.** Suppose δ is supercompact, D⊆Y has cardinality δ and |Y|=λ≥δ. Then for each r=1,2, PδY satisfies H^r_ξ for every ξ<λ^+. In fact the same conclusion holds for any A belonging to a sufficiently closed normal fine supercompactness measure on the marked space PδY.

*Proof.* Fix θ>(2^λ) regular and choose a θ-supercompactness embedding j:V→M, crit(j)=δ, j(δ)>θ, M^θ∩V⊆M, M transitive. We identify j``Y with its actual set of ordinals; it belongs to M because λ<θ and M is θ-sequence closed. Likewise j``D is in M. Let y=j``Y and consider the target marked space (j(Y),j(D)). Then

    y∈P_{j(δ)}^M j(Y),
    y∩j(D)=j``D,
    |y∩j(D)|^M=δ,
    |y|^M=λ.

The first assertion follows from θ-closure and λ<j(δ). The second follows from injectivity of j. The two cardinalities agree between M and V because M has all the indicated sequences and all bijections of size ≤θ between its sets. Thus the smaller marked space at the seed is (y,j``D), with exactly the same local cardinal δ as the original space. If desired, derive the normal fine ultrafilter U on PδY by A∈U iff j``Y∈j(A); for the main theorem A=PδY already has this property. Fix any A with j``Y∈j(A).

Before using reflection, record two precise facts about the restriction at the seed. First, for any S⊆PδY,

    j(S)∩P_δ(y) = {j``z:z∈S}.

Indeed, any z'⊆y of size <δ is the image j``z of its preimage z⊆Y of size <δ. Because |z|<crit(j), j(z)=j``z. The elementarity of j then gives z∈S iff z'∈j(S). Conversely every such j``z is in M and is an element of Pδ(y). Second, M agrees with V on every H^r predicate calculated inside the seed's marked space, including all its subspaces, ranks ≤λ^+, and all relevant S,T and canonical systems. To justify this carefully: the sets of points in a subspace of y have cardinality at most 2^λ, so all their subsets have size ≤2^λ. Every surjection/bijection used in a canonical system has graph size ≤λ, and the whole system has ≤λ^+ many graphs and size at most λ^+ times λ≤2^λ. Its defining ordinal computations, including all the F-values on points, use only quantities of cardinality ≤2^λ (there are ≤2^λ points and ≤λ^+ indices). All component elements belong to M and θ-closure supplies every such subset and function. In particular M and V agree on the cardinalities of the subspaces and relevant successor cardinals, the strong order, all local sets quantified in the predicates, the permitted canonical systems, and their ordinal values. The recursive clauses therefore compute identical truth values by induction on (local cardinal,rank). There is no reliance on M's correctness about arbitrary higher second-order statements.

Fix r. In fact the argument is uniform for every A∈U. By fineness of U (which follows because every j(a), a∈Y, is in the seed) and δ-completeness, A is ≺-cofinal: for any z∈PδY choose D_0⊆D of cardinality >|z| and <δ, then the set of points containing z∪D_0 belongs to U and meets A. Such a D_0 exists since δ supercompact is inaccessible. Thus O^r_0(A;Y,D) holds. For any 0<ξ≤δ and any lower η<ξ with S_i original η-positive, transport those predicates to the seed using the bijection j|Y between the marked spaces and the two facts above. The target thus has y∈j(A) witnessing original j(η)=η reflection for j(S_i). By elementarity, an original reflection witness exists in V. This proves O^r_ξ(A;Y,D) for all ξ≤δ; δ is a limit cardinal as required.

Now fix δ<ξ<λ^+. We already have O^r_δ(A;Y,D). Let η∈[δ,ξ), choose any canonical system F^Y on Y, and let S_i satisfy H^r_η(-;Y,D) in V. By invariance under j|Y, and by the target's full correctness on the seed established above, each

    j(S_i)∩Pδ(y)

satisfies H^r_η(-; y,j``D) in M. But j(F^Y)_{j(η)}(y)=η by the exact canonical-function calculation of Section 2. As |y∩j(D)|=δ is infinite, the one point y=j``Y in j(A) therefore witnesses the high-rank reflection clause for the images of our chosen η, F^Y, S_i. By elementarity, there is a point z∈A satisfying the required H^r_{F^Y_η(z)} predicates in V. Since η, F^Y and S_i were arbitrary, H^r_ξ(A;Y,D) follows. □

This proof does not presume that arbitrary S_i are measure-one: only A is used to place the seed in the image of A. Precisely those S_i supplied by the reflection clause are transported by the explicit marked-space isomorphism and closure argument.

**Concrete local instance for Q5.7.** Assume a supercompact δ, choose λ=δ^+, a regular ambient κ>λ, and take X=κ∪[κ,κ+λ) (ordinals). Put x=δ∪[κ,κ+λ). Then x∈PκX, x∩κ=δ, κ_x=δ and |x|=λ>δ. Its marked space is (x,x∩κ). The theorem gives the modified ξ-(s-)strong stationarity of x for every ξ<|x|^+, in particular for ξ=δ+1>κ_x. This is a genuinely two-cardinal instance, not merely the already-known one-cardinal construction. It refutes the analogue of Proposition 3.8 for the modified notions and proves the requested consistency relative to a standard large cardinal.

## 5. Scope and audit

The original Question 5.7 explicitly asks for a canonical-function modification permitting rank above κ_x; the published source preceding the question distinguishes this from Question 5.8, which asks for the simultaneous extension of derived topology and indescribability correspondence. Our definition preserves the complete original hierarchy at and below δ, keeps the same reflection rule for old ranks, preserves ordinal-rank monotonicity and upward closure, and extends the high reflection rule by the standard canonical functions of the source itself. The independent-choice quantifier and marked-space invariance are designed to preclude artificial point-specific ranks. Nontriviality is not just witnessed by the full underlying set: every measure-one set for the indicated sufficiently closed normal fine measure satisfies all extended ranks. We do not yet prove the corresponding higher derived topology characterization, preservation by traces of the extended ranks, normality of the new ideals, exact consistency strength, or simultaneous indescribability extension; those facts and the remaining Question 5.8 are left open.

Credit: the original ordinal (one-cardinal) idea comes from Brent Cody, *Higher indescribability and derived topologies*, [arXiv:2102.09598](https://arxiv.org/abs/2102.09598); the canonical function system is precisely the cited Foreman recipe in Cody–Lambie-Hanson–Zhang §4. The new result is the two-cardinal marked-space reflection construction beyond the local cardinal with all standard canonical representatives and the supercompact-seed argument. The latest arXiv and 2026 journal versions still explicitly ask Q5.7. Searches for exact article title, question number, arXiv identifier, and two-cardinal canonical-function extension of strong stationarity yielded the original source and existing ordinal case, not a matching two-cardinal extension. Three GitHub code-search calls on the user's project (`2401.00266`, `Two-cardinal derived topologies`, `canonical functions 5.7 strong stationarity`) returned no matches before this draft. Direct Hexagon searches for `2401.00266`, `two-cardinal derived topologies`, `strong stationarity`, and `canonical functions` each returned no indexed matches. Bounded novelty assessment is not a priority guarantee; independent mathematical review passed before release.

Additional prior credit: Catalina Torres, [arXiv:2402.00805](https://arxiv.org/abs/2402.00805), Theorem 5.7 and Corollary 11, previously gives finite-level two-cardinal simultaneous/one-set implications from local supercompactness. The source acknowledges related simultaneous work. That does not extend ranks beyond the local cardinal using canonical functions. Related Torres–Sakai 2026 workshop results concern strong compactness versus finite-level reflection, not the extended rank. Direct Hexagon queries for 2401.00266, two-cardinal derived topologies, canonical strong stationarity and two-cardinal canonical functions yielded zero matching works; fresh repository search at 7e9177b showed no matching source/title. Mathematical audit passed the exact journal Def. 3.7, canonical functions, well-founded recursion, seed closure and reflection arguments. The proof is relative to the existence of a supercompact cardinal for the nontriviality example and is not externally peer-reviewed or Lean-verified.


**Subsequent separate result:** A [candidate proof of Q5.8](../two-cardinal-higher-diagonal-derived-topologies/PaperProof.md) now gives the requested coupled higher topology and indescribability extension, using coherent partial-surjection representatives. It is a distinct modification of the high hierarchy, not a claim that the exact all-representative formulation in this Q5.7 proof also yields Q5.8.
