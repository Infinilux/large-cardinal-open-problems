# Q5.2: insertion-style club shooting and the fixed-target dense obstruction

**Status:** paper-level forcing analysis only. No lifting or preservation theorem, and no proof of Q5.2, is asserted. The actual internal closed-master combination for a prescribed ordinal map is separately checked in [Q52ClubMaster.lean](Goldberg/Q52ClubMaster.lean) (commit [348ab97](https://github.com/Infinilux/goldberg-q5-1/commit/348ab97fed88243f8a0b17f2524b99535879c6ec)); its ground-prefix criterion is [e3b50dc](https://github.com/Infinilux/goldberg-q5-1/commit/e3b50dc2125170de5de9fe05a203c66b0735a41a).

## Concrete forcing being considered

Let μ < δ be infinite regular cardinals. Work in a model of ZF; the subset S of δ consists of ordinals above μ which are nonregular in that model. In particular all successor ordinals above μ belong to S.

Consider conditions p = (Aₚ,Nₚ), where:

- Aₚ is a bounded ordinary closed subset of S, of ordinal cardinality strictly less than μ.
- Nₚ is a bounded set of strictly fewer than μ intervals of the form (l,r] with l < r < δ.
- Aₚ is disjoint from the union of Nₚ.

A condition strengthens another by enlarging both coordinates. Endpoint and positive-point lists are actual sets of ordinals, or pairs of ordinals, in the model. They do not rely on a simultaneous external enumeration of arbitrary sets. The capacity parameters may be moved by an elementary embedding; in particular one could hope to have j(μ) > δ in an application where δ itself is moved.

The generic union of Aₚ is unbounded: for any prescribed bound choose a successor above it and all old endpoints, and add it to Aₚ. For a limit α > μ not already positive, the closedness of Aₚ gives an ordinal l < α such that (l,α] is disjoint from Aₚ. Adding that interval excludes α and supplies a left neighborhood without positive points. This deciding operation is dense for each such α (or the condition already makes α positive). Consequently the generic union is ordinarily closed as well as unbounded, and it avoids the ground regular cardinals. Its minimum is above μ, so the omitted low ordinals do not affect ordinary closedness.

This shows the forcing adds the desired kind of club; it does not by itself show that δ stays regular.

## The crucial least-unexcluded-point calculation

Fix any marker a > μ and any condition p. The set of ordinals strictly above a that are not covered by any of Nₚ is nonempty, since all of Nₚ is bounded below δ. Let b be its least element.

By definition every ordinal strictly between a and b is already excluded by Nₚ. Despite this, b itself is an allowed positive point:

* If b is a successor, it is nonregular and b > μ.
* If b is a nonzero limit, let x vary strictly between a and b. For every such x there is an interval (l,r] ∈ Nₚ with l < x ≤ r. Since b was not excluded, necessarily r < b: if r ≥ b, then l < b ≤ r would exclude b too. The set of right endpoints r < b of these intervals is thus cofinal in b. It is a set of ordinals which is a surjective image of a subset of the actual Nₚ. Since Nₚ has ordinal cardinality < μ, this endpoint set has cardinality < μ in ZF and its increasing order type is < μ. As b is a limit ordinal, the increasing enumeration is a short cofinal sequence in b. In particular cf(b) < μ < b, so b belongs to S.

The existence of the endpoint set and its increasing enumeration uses ordinary Replacement and ordinal wellordering, not Choice. All positive points of p strictly above a lie among the unexcluded ordinals, so none precedes b. Now Aₚ ∪ {b} is still bounded and closed, its ordinal cardinality remains < μ, and it avoids Nₚ. This extension forces b to belong to the generic club and forbids every ordinal strictly between a and b.

Therefore, for **every** given marker a > μ, the set of conditions determining the exact first positive point after a is dense. More precisely a condition in that dense set has a positive b > a for which every x strictly between a and b is covered by one of its actual forbidden intervals. This explicit coverage is a bounded formula in the ordinals and the actual interval set. It is preserved by elementary embeddings. The right-closed nature of the forbidden intervals was fully accounted for in the endpoint calculation; an open-right interval as a single primitive is not needed.

The same proof applies with finite conditions (the capacity μ = ω). It also extends to any larger allowed positive set which includes the successors and the ordinals of cofinality < μ above μ.

## Fixed-target obstruction to lifting

Now suppose j is an actual elementary self-embedding of a sufficiently high ground rank, with crit(j) = κ < δ and j(δ) = δ. The target forcing uses capacity j(μ) and the target's allowed nonregular set above j(μ). Assume the bounded ordinal graph j restricted to δ belongs to the target model where genericity is required (as it does for a sufficiently high full rank-segment target).

Given a source generic G and a putative target generic H containing j″G, for each common fixed marker a > μ the dense calculation gives some source p ∈ G determining a first point b. Since j fixes a, and the coverage statement is preserved, j(p) determines j(b) as the first target positive after a. Thus every such marker's first target positive must be in j″δ. This does not assume end-extension of the conditions.

On the other hand the target has a dense set forcing the opposite property at **some** sufficiently high common fixed marker:

1. Given any target condition, choose a fixed ordinal a below δ exceeding all its endpoints, all its positive points, and both μ and j(μ). Fixed ordinals are unbounded below δ: iterate any ordinal bound under j for ω steps and take the supremum. Regularity of δ bounds the iteration below δ and elementarity, together with j(ω) = ω, fixes that supremum.
2. Put r = a + κ and b = r + 1. Both lie below δ by closure of an infinite initial ordinal under addition of smaller ordinals. The ordinal b is a successor above j(μ), thus an allowed target positive. Neither κ nor κ + 1 is in the ordinal image of j. Since j fixes a, the equality j(t) = a + κ + 1 would imply that t = a + ξ for some ordinal ξ and j(ξ) = κ + 1, by ordinal subtraction on the interval above a and strict increase of addition in its right argument. This is impossible. Hence b is not in j″δ.
3. Add b to the target positive set and the single interval (a,r] to the forbidden set. These additions avoid all old data, preserve closed boundedness, and use only one additional point and interval, so every infinite target capacity allows them. This condition determines b as the first target positive after the fixed marker a.

The defining dense subset is available in the target by the actual bounded graph of j. A target generic meeting it cannot contain j″G. Thus in the fixed-δ situation this insertion scheme does **not** evade the same first-point obstruction that occurred for end-extension forcing. Capacity expansion, arbitrary placement of later points, and using only right-closed forbidden intervals do not remove this dense obstruction.

The proof above is specifically for j(δ) = δ. If j(δ) > δ and sup j″δ is strictly below j(δ), fixed markers from the source do not lie beyond arbitrary target bounds; the density argument is not automatically valid there. The separate master combination proves that a closed image hull with top sup j″δ has only ground nonregular points if the top is above δ and the source/image data are correct. It still does not show that this hull is a condition belonging to the correct target intermediate model or that a genuine target generic exists in the same extension.

## Preservation and further variants

There is also a basic preservation problem even before lifting. The finite-capacity instance is the usual positive-point/half-open-interval idea of Baumgartner club forcing. The higher-cardinal ZFC versions require substantially more than just the point/interval data to avoid collapse; see Friedman, Mitchell, and the survey [*Iterated Forcing and Forcing Axioms*, slides on adding clubs with finite conditions](https://webpages.ciencias.ulisboa.pt/~gmferreira/Dzamonja2Lisboa2020.pdf#page=102). Those cardinal-preservation arguments do not carry over just from the availability of rank Berkeley embeddings or ordinary internal <μ closure.

Allowing arbitrarily large bounded positive and negative sets instead makes it dense to settle a complete bounded initial segment, reducing to end-extension on the positive sets. Even allowing just arbitrary bounded positives in the presence of a ground nonregular club C₀ makes it dense to settle the C₀-trace: fill up to a cutoff with every permitted C₀ point not in the current forbidden intervals. The fill is closed because each excluded point has an entire earlier excluded neighborhood. It can be united with the old closed positive set.

Thus none of these variants currently yields a preservation-and-lifting argument for Q5.2.
