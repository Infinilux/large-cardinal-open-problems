# Independence of the greatest lower bound of the countable-ordinal critical ideals

**Candidate complete relative-independence answer, 28 December 2026.** Hu–Luo [Question 7.2](https://arxiv.org/html/2608.02686v1#S7) is the same question as Kowalczuk [Question 3.4](https://arxiv.org/pdf/2603.00674v1#page=7): does the family of critical ideals conv_α, 2≤α<ω₁, have a greatest lower bound in the Katětov order? We show that the answer is independent of ZFC, relative to its consistency.

The negative side is proved in [CHNoGreatestLowerBound.md](CHNoGreatestLowerBound.md): under CH, any strictly decreasing chain of length ω₁ of ideals on countably infinite sets has no greatest lower bound. This applies to the strictly decreasing critical ideals by Filipów–Kowalczuk–Kwela, as quoted by Kowalczuk Proposition 2.4. The present file proves the positive consistency direction. Its main new point is a bounded-color normalization lemma for the Katětov maps, which enables use of a finite-color adaptation of Steprāns' strong-Q-sequence forcing. This is a statement about the entire Katětov order, not just the dense-product candidates.

We write I≤_K J when there is a map from the underlying set of J to that of I with J-small inverse images of I-small sets.

## 1. Fixed finite color capacity suffices

For each n∈ω put h(n)=2^(n+1). Consider the following assertion B:

There is an almost disjoint family of infinite subsets (R_α:2≤α<ω₁) of ω such that for every family of functions c_α:R_α→ω with c_α(n)<h(n), there is c:ω→ω with c(n)<h(n) and c|R_α=^*c_α for every α (equality except for finitely many points).

Unlike unrestricted ω-valued uniformization, the permitted number of colors at each n is fixed and finite.

**Normalization lemma.** Let X be an infinite countable compact metrizable space whose isolated points are dense, R⊆ω infinite, and b:X→R a bijection. Given any f:X→ω and any h:ω→ω with h(n)→∞ and h(n)>0, there is a finite-to-one map r:X→X satisfying
- for every ε>0, d(x,r(x))<ε except for finitely many x;
- f(r(b^{-1}(n)))<h(n) for all but finitely many n∈R;
- if the derived set of B⊆X is finite, the derived set of r^{-1}[B] is finite.

Here d is a fixed compatible metric. To prove the lemma, write X' for the derived set of X, a nonempty compact set. Every neighborhood of a member of X' contains infinitely many isolated points: remove any finite set of isolated points, retain an open neighborhood of the nonisolated point, and use density. For each k≥1 select a finite set F_k of isolated points, disjoint from all earlier F_i, with distance from every point of X' to F_k less than 1/k. Compactness gives a finite subcover, and the preceding observation permits avoidance of finitely many previous points.

Enumerate x_n=b^{-1}(n) for n∈R. For each ε>0 only finitely many x∈X have distance ≥ε from X', because that closed set is compact with no limit point in X. Choose strictly increasing integers N_k, tending to infinity, so that whenever n∈R and n≥N_k, we have d(x_n,X')<1/k and h(n)>max_{y∈F_k}f(y). For N_k≤n<N_{k+1}, choose r(x_n) in F_k within 2/k of x_n. On the finitely many initial points define r arbitrarily. The sets F_k are pairwise disjoint and each stage uses only finitely many n; hence each fiber of r is finite. The first two properties hold by construction.

For the third, if z is in the derived set of r^{-1}[B], choose pairwise distinct x_j∈r^{-1}[B] with x_j→z. By the first property r(x_j)→z, and by finite-to-oneness pass to a subsequence of distinct image points. These belong to B, so z is a member of the derived set of B. Thus (r^{-1}[B])'⊆B', proving the lemma. ∎

## 2. B implies a greatest lower bound

For each α let X_α=ω^α+1 with its order topology. Fix bijections b_α:X_α→R_α. Define an ideal on ω by
$$J=\{B\subseteq\omega:\ \forall\alpha\, [b_\alpha^{-1}[B]\in\mathsf{conv}_\alpha]\}.$$
It contains all finite sets, is proper, and J≤_K conv_α via b_α. (The inverse image of ω is the full X_α, which is not in conv_α for α≥2.)

Let K be an arbitrary proper ideal on a countably infinite set, transferred to ω by a bijection, such that K≤_K conv_α for each α. Choose witness maps f_α:X_α→ω. These are not assumed definable, uniform, bounded, or injective. By the source's finite-derived-set characterization of conv_α and the normalization lemma, composition with r_α as in that lemma is still a witness: for B∈K, f_α^{-1}[B] is conv_α-small, and r_α^{-1} of that set is still conv_α-small. In addition the colors
$$c_\alpha(n)=f_\alpha(r_\alpha(b_\alpha^{-1}(n))) \qquad(n\in R_\alpha)$$
are eventually less than h(n). Change their finitely many exceptions to 0. This preserves the witness property (ideals contain the finite sets). Apply B to these colorings, obtaining c:ω→ω with c|R_α=^*c_α. Then for every B_0∈K and every α,
$$b_\alpha^{-1}[c^{-1}[B_0]] \subseteq r_\alpha^{-1}[f_\alpha^{-1}[B_0]]\ \cup\ \text{a finite set}.$$
Thus c^{-1}[B_0]∈J. The map c witnesses K≤_K J. As K was an arbitrary common lower bound in the whole preorder, J is a greatest lower bound. Finite underlying-set degenerate conventions do not affect the order of proper ideals containing all finite sets, which necessarily have infinite domains.

The lemma is essential: merely having binary strong-Q-sequences does not directly uniformize arbitrary countably valued functions. It permits a fixed, point-dependent finite alphabet chosen before forcing.

## 3. Relative consistency of B (finite-color Steprāns construction)

We give the finite-color version of the forcing argument explicitly. Its binary version is [Steprāns, Strong-Q-sequences and variations on Martin's axiom, 1985, Section 2, Lemmas 9–10 and Theorem 11](https://doi.org/10.4153/CJM-1985-039-6), particularly the finite amalgamation and pigeonhole proof of Lemma 10. The variation here uses a fixed ground-model finite alphabet at each n. No unrestricted countable-color uniformization theorem is assumed.

Start in a model of ZFC+GCH. Let P be the standard forcing for an almost disjoint family, with conditions finite matrices p:n_p×F_p→2, F_p a finite subset of ω₁. Extension enlarges both rectangle dimensions, agrees on the old rectangle, and at any added row at most one of the old columns in F_p receives a 1. By the Δ-system lemma, an uncountable family of p can be thinned to the same height with matching matrices on the common root of the column sets. Their pairwise unions at that height are conditions, proving ccc. The generic family R_α consists of points where column α has bit 1. The sets are infinite by density (a new row may activate that column alone), and any two are almost disjoint by the order restriction. Indeed a condition mentioning both columns at height k forces their intersection to be contained in k.

For any family of permitted colors (c_α) of this generic family, let K(c) consist of finite partial maps g:ω₁→ω such that, for all α,β∈dom g,
$$ n\in R_\alpha\cap R_\beta,\quad n\ge\max(g(\alpha),g(\beta))
\ \Rightarrow\ c_\alpha(n)=c_\beta(n).$$
The order is reverse inclusion. Each α can be added to a condition by choosing its new cutoff beyond the finitely many intersections with other columns. The generic union defines cutoffs for all α; define a single color at n from any α containing n above its cutoff (and use 0 if none). The condition property makes this well-defined and gives eventual equality on every R_α.

Over P perform a finite-support iteration of the forcings K(c) of length ω₂, with bookkeeping of the color families appearing in intermediate extensions. We prove that the full two-step forcing P*Q is ccc. The proof applies to arbitrary choices of names for the families, not merely to names inherited from the ground model.

### Finite amalgamation proof

Suppose an uncountable antichain of P*Q were given. Strengthen each condition to one with determined finite iteration values: every nontrivial finite partial cutoff map has been decided by the condition's preceding part. This standard dense refinement is obtained by deciding the largest undecided support coordinate first, adding only earlier support coordinates as needed; no infinite strictly decreasing sequence of ordinals is possible. Enlarge the P-part's column set to contain every column mentioned in any of these decided maps, maintaining all decisions.

By Δ-system and countable pigeonhole thinning, arrange that:
1. the finite column sets have a common root, the same size m, and the same height k for the P-matrix;
2. the increasing enumerations of the column sets identify the common root pointwise, and the matrix entries match under these identifications;
3. the finite iteration supports form a Δ-system with common root S of size r;
4. at each shared coordinate σ∈S, the finite cutoff maps have the same domain positions and values under the column identifications.

All the data in these requirements, apart from the varying finite sets themselves, have only countably many possibilities. For the order positions of common column indices there are finitely many patterns at fixed m. It is therefore possible to thin to uncountably many with these properties.

Let
$$C=\prod_{n<k}h(n)^m,$$
a finite positive integer. Select C^r+1 of the conditions. Union their P-matrices at height k; the common-root entries agree, and since no rows have been added relative to the chosen conditions this is a valid extension of all their P-parts. It forces that every intersection of distinct involved columns is contained in k.

Process the common support coordinates in increasing order. Between two common coordinates, all original nonroot coordinates in the remaining conditions are disjoint, so merge their conditions. A strengthened common prefix preserves the fact that each original value is a condition at its stage, since it extends that condition's prefix. At a common coordinate σ, first strengthen the common earlier part to decide all the finitely many colors on n<k for the finitely many columns from the currently retained candidates (values outside a column can be set to 0). There are at most C possible tables per candidate, using the fixed enumeration of its m columns. Retain a largest class of candidates agreeing on this table, losing at most a factor C. Merge their finite cutoff maps at σ. On common columns the maps agree. To check legality for two distinct columns from different candidates, an overlap point necessarily has n<k. Transfer the first column to the corresponding position in the second candidate. The two candidates agree on column membership at n, cutoff values, and color table. Thus, above both cutoffs, equality of colors follows from the second candidate's original condition; if the two transferred column positions are the same, equality is immediate. This makes the union a valid K(c)-condition.

A strengthened prefix used to decide finite colors may introduce additional earlier support coordinates; these are all below σ, where all original nonroot coordinates of the remaining candidates have already been merged. They cause no conflict with later original coordinates. Dropped candidates' earlier requirements need not be removed. Thus after processing all r common coordinates, at least two candidates remain: iterating ceil(N/C) r times from N=C^r+1 leaves at least two. Merge the disjoint final nonroot tails. This gives a common extension, contradiction. The proof also covers r=0 and k=0 with empty-product convention.

Consequently P*Q is ccc at every length of the iteration. The same argument with h=2 is the key finite amalgamation in Steprāns' Lemma 10; here the finite bound is C instead of the binary count of bit patterns.

### Bookkeeping

Each K(c) has size at most ω₁, and there is a dense set of determined finite-support conditions of size at most ω₁ at each stage β<ω₂ (including P). Under GCH there are at most ω₂ nice names there for ω₁-indexed families of functions on countable sets into the prescribed finite alphabets. For example they can be coded by subsets of ω₁×ω×ω with at most ω₁ relevant forcing conditions in their nice names, and (ω₁)^{ω₁}=ω₂ in the ground model. Standard bookkeeping of pairs (β, index of a name at β) schedules every such name at some later stage below ω₂; this can be done with each pair scheduled after its β. Names not forced to be valid families may be replaced by a fixed zero assignment wherever invalid. Every family in the final extension has a nice name using only ≤ω₁ support coordinates because the whole forcing is ccc and it is coded on ω₁×ω×ω. These coordinates are bounded below the regular cardinal ω₂, so the name appears at an intermediate stage and is handled by the bookkeeping. The resulting uniformizer survives all later forcing. The ccc preserves ω₁ and ω₂, and P's family remains infinite and almost disjoint. This proves B in the final ZFC model, using only consistency of ZFC as the ground-model consistency assumption.

## 4. A second route via the published tower construction (cross-check)

This route also makes transparent why the finite capacities can be fixed in advance. In a GCH model build a strictly decreasing mod-finite ultrafilter base (F_α:α<ω₁) by enumerating subsets of ω, using pseudointersections at countable limit stages, and at each successor choosing an infinite subset deciding the next set and discarding infinitely many points. Put T_α=ω\F_α. This is a strictly increasing mod-finite tower generating a nonmeager ideal.

Partition a new countable set into consecutive finite nonempty blocks B_n of size n+1 and inflate every T_α to T_α^*=⋃_{n∈T_α}B_n. The inflated tower is still strict mod finite and its difference charts are the inflations of R_α=T_{α+1}\T_α. The filter generated by the complements of T_α^* is nonmeager. Indeed, Talagrand's finite-interval characterization of a nonmeager filter says that every partition into consecutive finite intervals must have infinitely many intervals missed by some filter member. Given such a partition of the inflated ω, take an infinite subsequence of intervals whose finite block-index supports are pairwise disjoint. Among the unions of the even and odd subfamilies of supports, at least one is not in the original ultrafilter; choose F_α almost contained in its complement. Then its inflation misses infinitely many of the indicated intervals, as required.

The guided Grigorieff construction of Chodounský, [Strong-Q-sequences and small d (2012)](https://doi.org/10.1016/j.topol.2012.05.012), as explained explicitly in Chodounský–Dow–Hart–de Vries, [The Katowice problem and autohomeomorphisms, Theorem 4.2 proof](https://webpages.charlotte.edu/adow/katowiceproblem.pdf#page=7), starts with a strictly increasing tower generating a nonmeager ideal. Its proper, ω^ω-bounding iteration makes the tower's difference charts a binary strong-Q-sequence. Apply that construction to the inflated tower. Each number c_α(n)<2^(n+1) is a binary word of length n+1 over B_n. A single binary uniformizer on the inflated difference charts agrees with the words on all but finitely many bits of each chart; hence it agrees on all but finitely many whole blocks. Decoding gives B for the original chart family in this extension. This is an alternative to the explicit ccc iteration in §3, not an assumption of unrestricted ω-color uniformization.

## Conclusion, attribution and scope

Under CH the whole Katětov order has no greatest lower bound of this chain, by the companion negative theorem. In the extension of §3 (or §4), the ideal in §2 is such a greatest lower bound, for every lower bound without definability restrictions. Accordingly the original Q7.2 and Q3.4 (one and the same question) are relatively independent of ZFC. The proof does not require large cardinals. This is not an answer to the different question of whether the particular dense-product candidate of Kowalczuk Q3.7 must be greatest in some given model; it is not greatest under CH, and its status in the positive GLB models is not asserted.

All classical ingredients, including the strict critical-ideal hierarchy, finite-derived-set characterization, strong Q-sequences, and forcing method of Steprāns and Chodounský, are credited to their sources. The bounded-color normalization and its application to all lower bounds bridge the known forcing construction to the original question; the earlier CH diagonal argument supplies the opposite direction. The source papers explicitly leave the full question open. Searches of the actual WRS paper/answer catalogs and TR detailed catalog by both source IDs, titles, authors, and the exact critical-ideal GLB terms, together with public literature searches, did not locate a direct previous resolution. As with the rest of this repository, the status is a complete candidate paper proof subject to external review, not an assertion of global priority or Lean verification.
