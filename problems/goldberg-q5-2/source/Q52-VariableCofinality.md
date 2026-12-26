# Q5.2: variable cofinalities, ordinal assignment and lifting obstruction

**Status.** This is a different potential negative route from the fixed-length box-filter preservation in [Q52-PrikryPreservation.md](Q52-PrikryPreservation.md). The necessary ordinal conditions are rigorous, with two new internal Lean results; the required forcing and lift have not been constructed. No countermodel of ZF + rank Berkeley alone is claimed.

## 1. The necessary condition when the new cofinality is moved

Suppose V⊆W are transitive ZF universes with the same ordinals, j is an elementary ground rank embedding, and J is a proposed elementary lift on tall enough ranks of W, agreeing with j on the old ordinals. Let δ and j(δ) be ground-regular, with δ<j(δ), and suppose W has made δ singular. Write β=cf^W(δ)<δ and fix an actual increasing cofinal f:β→δ in W. The lift must satisfy

    cf^W(j(δ))=j(β),    J(f)(j(i))=j(f(i))   for i<β.

By ground regularity and the increasing order type δ of j[δ], there is a ground bound c<j(δ) for j[δ]. Thus the values on all the old image indices j(i) in J(f) are bounded by c. If j[β] were cofinal in j(β), monotonicity of J(f) would force *all* its values to be bounded there, contradicting cofinality. Consequently the proposed lift must satisfy

    sup j[β] < j(β).

In particular β must itself move. Fixed β is impossible, including β=ω or any fixed uncountable cofinality. Conversely this necessary discontinuity alone is not a lifting theorem.

The commuting-square combinatorial core is now checked in Lean 4.36.0 in [Q52RegularStructure.lean](Goldberg/Q52RegularStructure.lean): cofinal_bottom_of_commuting_square and not_cofinal_index_of_bounded_commuting_square, commit [53591ea](https://github.com/Infinilux/goldberg-q5-1/commit/53591ea9cb93c0e3d454fd187e161fedf0bf5d6d). Each has only standard kernel axioms. The statements concern actual internal sequences and maps in one model of ZF; no forcing or outer-model embedding is hidden in the Lean assumptions.

## 2. A canonical planned assignment does exist at all short indices

Let (δ_i) be an actual strictly increasing set-sequence of weakly Mahlo targets strictly above λ. Suppose every index i is below its own target δ_i. This includes the first λ targets, if there are that many. At each such i, regularity of δ_i bounds all earlier targets below δ_i, since the earlier enumeration has domain i<δ_i. As δ_i is weakly Mahlo, its regulars are unbounded. Define

    β_i = the least regular cardinal greater than λ and every δ_k (k<i), with β_i<δ_i.

It exists by the preceding bound and a club tail. This is a definition by a unique least ordinal, so Replacement produces one internal sequence B, not individual external choices. The sequence is strictly increasing, and every interval (β_i,δ_i] is disjoint from the earlier ones. If the target sequence contains precisely the successive weak Mahlos, no β_i is itself a weak Mahlo. When the target sequence is ordinal-definable and fixed by an embedding, B is fixed as the unique least-point assignment of that sequence. A moved index i then moves β_i: if its image β_(j(i)) were equal to β_i, strict increase would contradict i<j(i). Both are regular in the ground, so β_i meets the necessary discontinuity condition in §1.

This stronger gap assignment has been fully verified in Lean: regular_gap_above_initial_targets and uniform_regular_gap_assignment, commit [ff950a4](https://github.com/Infinilux/goldberg-q5-1/commit/ff950a402a7cd73a70e6644663caa597a6223ef7). All bounds, least choices, and the strictly increasing *whole function* B are internal to ZF, with standard kernel axioms only.

Failure of the hypothesis is real: if the enumeration of the weak Mahlos above λ reaches δ_i=i, the number of its earlier targets is no longer smaller than δ_i. In fact the simpler assignment “the i-th regular cardinal above λ” must then equal δ_i: regulars in (λ,δ_i) are unbounded and have increasing order type δ_i by regularity (and δ_i itself is regular). Thus this simpler assignment gives no smaller cofinality at such a target. Neither version handles an arbitrary class of targets.

## 3. A uniform regressive assignment can encounter a stationary obstruction

Suppose a ground set Δ of targets with a ground-definable planned actual cofinality assignment F:Δ→Ord, F(δ)<δ, is to be preserved by a sufficiently rich family of natural lifts of rank Berkeley embeddings. Assume the construction supplies such lifts at arbitrary high ranks and critical thresholds while fixing any prescribed finite tuple of ordinals, in particular the ordinal parameters defining Δ,F and λ. Assume also that the proposed extension realizes cf^W(δ)=F(δ) for every target.

For any value β used by F, a lift fixing β must fix the fiber Δ_β={δ∈Δ:F(δ)=β} setwise. If its increasing order type is at least λ, the embedding with critical point κ<λ moves the coordinate at index κ, while its new cofinality β is fixed. This contradicts §1. Thus each fiber must have order type <λ for that proposed rich family of lifts.

Now suppose that in the original ground a regular δ*>λ has Δ∩δ* stationary in it. No *ground* regressive function F on this stationary set can have all fibers of order type <λ. Indeed, regularity of δ* bounds each such fiber within δ*, so define by Replacement

    g(β)=sup{δ∈Δ∩δ*:F(δ)=β}+1    for β<δ*,

using 0 for an empty fiber. Every value is <δ*. The closure points of g form an ordinary club in δ* (to get a larger point, recursively bound the previous initial segment of g for ω steps). At any α in this club and Δ we would have F(α)<α and g(F(α))>α, contradicting closure. This is a direct ZF argument, not an appeal to the usual pressing-down lemma with hidden choices.

So the assignment strategy faces a genuine obstruction at a weak Mahlo which is a stationary limit of the targeted weak Mahlos, whenever the target class contains that stationary set. The conclusion here requires a ground assignment and the stated rich family of lifts. An assignment added in an outer model, where δ* can have become singular or the old set can have lost stationarity, is not ruled out by this argument.

## 4. Actual forcing and preservation: what the literature does and does not supply

* Bagaria–Koellner–Woodin, *Large cardinals beyond choice*, [§6, Theorem 6.1, Claim 3 and Theorem 6.2 (author-uploaded copy)](https://www.researchgate.net/publication/335275399_LARGE_CARDINALS_BEYOND_CHOICE), includes a real choiceless cofinality-changing preservation argument. The DC version uses countable closed stems on Eω and ω-club tails to obtain cofinality ω₁; the finite-stem version obtains ω without DC. The proof uses full Berkeley parameter fixation to fix the condition and names, and fixes the target cardinal itself. The countable stems from a tail of fixed points are fixed by j. It is a useful source precedent for the fixed-coordinate idea but does not lift an embedding moving a large family of distinct targets.
* Classical Magidor forcing changes a measurable cardinal's cofinality to a smaller uncountable regular value by using a coherent sequence of normal measures of adequate length. For a concrete exposition, see the coherent-sequence construction in [*The tree property at double successors of singular cardinals of uncountable cofinality*](https://www.sciencedirect.com/science/article/pii/S0168007217301215) and the discussion in [*Intermediate Models of Magidor-Radin Forcing—Part II*](https://arxiv.org/pdf/2105.11700). These constructions use more than the existence of a single club-filter atom or a well-founded uniform ultrafilter. Goldberg's results in the starting theory do not give the required coherent high Mitchell sequences for all proposed targets. We cannot quote the ZFC preservation theorems as ZF theorems here.
* A naive Levy collapse on each interval (β_i,δ_i] would avoid needing measures, but in ZF its condition poset need not be wellorderable and its effect on other regular cardinals is not obtained by the usual choice-based closure/distributivity argument. Choosing β_i above all previous targets eliminates the obvious overlapping-interval problem; it does not bound the sizes of the previous forcing posets or prove regularity preservation at β_i.

A further elementary limitation applies to *any* proposed natural lift through an actual cofinality-changing forcing at a moved coordinate. Let f:β→δ be the source generic cofinal enumeration and suppose δ and β move to larger ground regular j(δ) and j(β). The ground sets j[δ] and j[β] are separately bounded in those targets. The restriction of J(f) to the ground set j[β] is a graph inside a bounded ordinal rectangle below j(δ). It recovers f by applying the inverse ground ordinal maps. If a purported independent target forcing over an intermediate model M containing these maps adds no such bounded subsets of j(δ), the restriction is already in M, so f is also in M. Hence a target factor with a no-new-bounded-subsets theorem must already see the source cofinal sequence at its base, or the lift cannot work. An ordered iteration with δ before j(δ) could in principle meet this requirement; the independent-factor approach does not. This still does not give the master generic in the ordered iteration.

There is also a problem at the *fixed* coordinates of a potential long system. A long increasing closed stem all of whose ordinal entries are fixed by j must have no new entries in its image: compare the fixed endpoints of its gaps and its fixed maximum. But then its order type is fixed as well. Even worse, no such closed stem can have order type greater than a moved regular critical point: at that limit index the stem has an element with cofinality the critical point (ascending continuity in the ground), which could not itself be fixed. Thus the short-stem argument from the Berkeley cofinality theorem cannot be naively repeated with tails of closed fixed-point stems of length β≥λ. A new construction of the alternate generic is required.

At present there is no checked implementation of the varying-cofinality forcing retaining rank Berkeley and unbounded regulars. The ordinal assignment in §2 is real, but it supplies neither the coherent measures nor simultaneous lifts of the new sequences. The fixed-length relative result remains separate.
