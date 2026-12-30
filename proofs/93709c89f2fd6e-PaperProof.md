# Countable cofinality case of Ikegami–Trang Question 6.2

**Scope:** Complete paper proof for θ=Θ of countable cofinality, not for arbitrary singular Θ. No additional large-cardinal, choice, or well-founded-ultrapower assumptions. Not Lean-formalized; novelty search provisional.

## Source

D. Ikegami and N. Trang, *Preservation of AD via forcings*, Israel J. Math. 269 (2025), 947–974, [arXiv:2304.00449](https://arxiv.org/abs/2304.00449), §6, Question 6.2 asks for a forcing adding a subset of singular Θ and preserving AD, under ZF+AD⁺+V=L(P(R)). Theorem 5.1 gives the analogous positive answer for regular Θ; Theorem 5.2 excludes their HOD Cohen forcing when Θ is singular. We give a different forcing in the countable-cofinality singular case. The introduction immediately before Theorem 5.2 explains that AD_R holds in the singular setting under the original question's hypotheses.

**Theorem.** Assume ZF+AD_R+V=L(P(R)) and cf(Θ)=ω. Then there is a set forcing P such that in every P-generic extension V[G], P(R) is unchanged but there is a new subset of Θ. Consequently AD holds in V[G]. In particular, this proves the affirmative answer to Question 6.2 whenever cf(Θ)=ω.

Here and below, Θ is the ground-model ordinal. In fact it is unchanged, since every surjection from R onto an ordinal can be recovered from its prewellordering on R and the order type of that prewellordering, and the sets of reals are unchanged.

## 1. Two determinacy inputs

First, there is an increasing cofinal sequence of uncountable regular cardinals ⟨κ_n:n<ω⟩ below Θ together with a sequence ⟨U_n:n<ω⟩ of uniform κ_n-complete ultrafilters on κ_n. This sequence does not require countable choice for arbitrary higher-rank objects. By the strong-partition-cardinal proof of Ikegami–Trang, Theorem 2.5, strong partition cardinals are cofinal in Θ under AD. Fix a cofinal sequence in Θ, available by cf(Θ)=ω, and choose at each step the least strong partition cardinal exceeding the corresponding term and the preceding cardinal. For the measure use the canonical ω-club measure on that cardinal: the collection of subsets containing the points of cofinality ω in some club. The strong partition relation yields the correct-type pair partition relation, and hence this measure is normal, uniform and κ-complete in ZF (W. Chan, *Coding and anticoding of bounded subsets of cardinals under determinacy hypothesis*, [paper](https://williamchan-math.github.io/papers/coding_anticoding_bounded_subset_cardinal.pdf), Fact 2.21(4), together with the normality observation preceding Definition 2.7). For clarity, the implication to the correct-type pair relation follows by coloring increasing κ-sequences according to the color of the suprema of their first and second successive ω-blocks. A homogeneous set of cardinality κ gives a club of limit points. Each pair of its cofinality-ω points is realized by the suprema of these two blocks from the homogeneous set (and the two blocks can be extended to an increasing κ-sequence). No sequence of choices of measures is used: the measures are uniformly definable from the chosen ordinals. In particular this argument does not assume full DC (which fails in the AD_R countable-cofinality case). For a uniform normal ultrafilter, κ-completeness follows directly: if a sequence of fewer than κ large sets had small intersection, the least failing index is regressive on a large tail and normality contradicts largeness of that indexed set. Uniformity and completeness imply regularity of κ.

Second, every well-orderable family of sets of reals in the ground model has orderable cardinality below Θ.

**Compression lemma.** If F⊆P(R) is a nonempty well-orderable set in V, its well-ordered cardinal is <Θ.

*Proof.* Work in V. Fix a wellordering of F. By V=L(P(R)), the chosen wellordering and its ordinal enumeration are ordinal definable from a single set B of reals: constructibility from P(R) permits finitely many members of the transitive closure of P(R) as parameters, and finitely many sets of reals and real parameters can be joined using a finite tag. Every member of F is therefore ordinal definable from B. By Solovay's theorem (Ikegami–Trang, Theorem 2.6), there is C⊆R not ordinal definable from B and any real. For each A∈F, Wadge's lemma gives A≤_W C, for otherwise C's complement would be continuously reducible to A, making C ordinal definable from B and a real code for the reduction. Thus every A∈F is the inverse image of C under a continuous self-map of the real space. Continuous maps of Baire space have real codes; applying the inverse-image operation and sending irrelevant codes to a fixed member of F provides a surjection from R onto F. Composing with the ground wellordering gives a surjection onto its order type, which must be <Θ. □

This is the same compression mechanism as the proof of Ikegami–Trang's Lemma 2.15(1) following Theorem 2.8 and their regular-Θ preservation proof (Theorem 5.1, Claim 3, Subclaim 1). Only Theorem 2.6, Wadge comparability, and the constructible-universe hypothesis are needed for this version.

## 2. The diagonal tree forcing, in ZF

Let K=⋃_{n<ω}∏_{i<n}κ_i. Elements of K are finite sequences; K is well-orderable in ZF (each finite product of ordinals has a canonical lexicographic wellorder, and take their ordinal sum by length).

A condition p=(s,T) consists of a stem s∈K and a downward-closed subtree T⊆K containing s, such that every node of T is comparable with s, and for every t∈T extending s, the successor set

Succ_T(t)={ξ<κ_|t|: t⌢ξ∈T}

belongs to U_|t|. The order q≤p means the stem of q extends that of p and its tree is contained in T. A direct refinement has the same stem. For t∈T extending s, write T_t for the tree of nodes of T comparable with t.

The following compatibility criterion will be used: if the stem of q extends the stem of p and belongs to T^p, then p and q are compatible, since the intersection tree with the longer stem is measure-splitting. Two conditions with the same stem are always compatible. Every finite stem has a full tree, so the forcing is nonempty. All definitions are set-sized in V. Choice of branches is never necessary: finite stems can be extended by the least successor, and any requested finite number of steps is accomplished by recursion.

## 3. Pure decision without choice

**Lemma.** Every statement in the forcing language can be decided by a direct refinement of any given condition.

*Proof.* Fix p=(s,T) and a sentence φ. Call a node t∈T extending s good with sign b∈{0,1} if some condition (t,S) refining (t,T_t) forces φ^b, where φ^1=φ and φ^0=¬φ. The sign, if it exists, is unique by same-stem compatibility.

We first make a canonical choice of a deciding tree at every good node. For each fixed t and b for which there is a direct deciding refinement, let S_t^b be the union of *all* trees S of such refinements forcing φ^b. This is a legitimate t-stem subtree of T_t: at any node belonging to the union, one witness tree already has a measure-one successor set, so the union does also. Moreover (t,S_t^b) forces φ^b. Indeed, if q refines (t,S_t^b), its stem u lies in a witnessing S. The longer-stem compatibility criterion then gives a common refinement of q and (t,S) forcing φ^b. Thus conditions forcing φ^b are dense below (t,S_t^b). This use of a union, rather than selecting separate witnesses, is essential in ZF.

Suppose that t has a measure-one set of good immediate successors. Since U_|t| is an ultrafilter, one of the signs b occurs on a measure-one set C of its immediate successors. Graft the canonical trees S_(t⌢ξ)^b for ξ∈C to the stem t, keeping t's predecessors. This operation is definable by Separation, Replacement and Union. Its root successor set is C, and every subsequent successor set is large by the corresponding canonical deciding tree. Refinements with stem extending t by at least one coordinate are dense below the grafted condition. Each is compatible with a b-deciding canonical tree, and in fact refines it after choosing the first new coordinate. The grafted condition therefore forces φ^b, and t is good.

Consequently, if t is bad (not good), a U_|t|-large set of its immediate successors is bad. If s were bad, retain precisely those extensions of s all of whose intermediate nodes are bad (and retain every predecessor of s). This is a valid s-stem condition, because each retained node has a measure-one set of bad successors. By the forcing theorem, it has a deciding refinement. The stem of that refinement is then a good node of the original T, contradicting its retention in the bad-only subtree. Hence s is good. □

The argument uses no dependent choice, selection of arbitrary witness trees, infinite partition relations or well-foundedness of ultrapowers. It uses only finite stems and the ultrafilter axioms. The construction of the maximal direct deciding tree is uniform in the original condition and sentence.

## 4. No new bounded subsets of Θ

**Lemma.** If β<Θ is an ordinal, P adds no subsets of β.

*Proof.* Fix a name dot B for a subset of β and any p. Extend p's stem to length m sufficiently large that β<κ_m (and hence β<κ_i for i≥m). Write the resulting condition as p'=(t,T'). For each ξ<β, pure decision gives a direct refinement deciding the sentence check ξ∈dot B. The sign b_ξ is unique, and Section 3 gives a canonical same-stem tree S_ξ forcing that sign, by union of all such deciding direct refinements of p'. All these objects form a single β-indexed family by Replacement, without any choice.

The intersection S=⋂_{ξ<β}S_ξ, for β>0, is a legitimate t-stem measure-splitting tree: the successor sets of any node of the intersection are intersections of β many members of U_i, where i≥m and β<κ_i. Use T' itself for β=0. The condition (t,S) determines dot B as the ground set {ξ<β:b_ξ=1}. Such conditions are dense below the original p. □

This also shows that all sequences of length ω of bounded ordinals below Θ are ground objects. Indeed, for fixed β<Θ, their graphs can be coded by subsets of an ordinal of cardinality at most max(ω,|β|)<Θ using arithmetic of wellordered cardinals in ZF. In particular, there are no new reals.

## 5. No new sets of reals

Fix a name dot A for a subset of the ground R. By Section 4 this covers arbitrary names for subsets of the reals in the extension (after restricting to a condition that forces the stated type, if necessary).

For every stem t∈K define the ground set of reals

A_t={x∈R : there is a condition with stem t forcing check x∈dot A}.

Same-stem compatibility makes the positive and negative direct-decision possibilities mutually exclusive, and pure decision from the full t-tree ensures that exactly one of them holds for each real x. Thus A_t is the complete pointwise prediction at t. Replacement yields the single ground family (A_t:t∈K). Its set of distinct members F is well-orderable by least t in the fixed wellordering of K. By the compression lemma let (B_ξ:ξ<β) enumerate F without repetition, where β<Θ. Let c:K→β be the map such that A_t=B_c(t).

Let G be generic and let s_n be the length-n prefix of its generic branch (the union of all stems of members of G). These prefixes exist for every n by density of arbitrarily long stems. The sequence (c(s_n):n<ω) has values bounded by β, and hence belongs to V by Section 4. Therefore (A_(s_n):n<ω) is a ground-model sequence.

For each x∈R, genericity gives p∈G deciding check x∈dot A. For every n≥|stem(p)|, s_n belongs to T^p, and the condition (s_n,(T^p)_(s_n)) refines p. It has stem s_n and forces the same sign as p. By same-stem compatibility the prediction made by A_(s_n) must have precisely this sign. Thus

A=dot A^G={x∈R : for all sufficiently large n, x∈A_(s_n)}.

The right side is obtained in V from the ground sequence, by Separation. Consequently P(R)^{V[G]}=P(R)^V. Every game on the integers has a ground payoff and a ground winning strategy, so AD survives. This argument explicitly proves preservation of the whole power set of the reals rather than only preservation of the reals.

## 6. A genuinely new subset of Θ

The generic branch g=(g(n):n<ω) is not a ground object. For every ground f∈∏_{n<ω}κ_n, the conditions forcing g≠f are dense: from a condition of stem length n choose an immediate successor not equal to f(n), possible because U_n is uniform. Hence genericity excludes every such f. The graph of g, coded by an injection ω×Θ→Θ in V (wellordered infinite-cardinal arithmetic in ZF), is a new subset of Θ.

Together Sections 4–6 establish the theorem. □

## Limits and novelty

The theorem resolves the countable-cofinality singular case of the published question, not the uncountable-cofinality case. The restriction is substantive: finite-stem tree forcing admits the pure-decision argument above, whereas replacing the stems by transfinite sequences requires additional limit-stage analysis. In addition, the pointwise predictions are a sequence indexed by ω, which is recovered using bounded-subset preservation. This paper makes no claim that the same proof works for uncountable cofinality.

No indexed matching proof was found in the public web search using the paper title and authors with singular Θ/diagonal Prikry/Q6.2 search terms. This is not an exhaustive priority claim; direct live Hexagon results were unavailable. The construction and proof should be described as an internally checked candidate, conditional only on the standard determinacy results explicitly cited above, not as a peer-reviewed result.


Status: internally audited AI-assisted proof candidate for the full countable-cofinality branch, not a resolution of arbitrary singular Θ, not Lean-verified or independently peer-reviewed.


## Addendum: a general sufficient condition for the remaining case

The compression lemma above gives the following useful criterion, without a cofinality restriction: assume ZF+AD_R+V=L(P(R)). If a set forcing Q is well-orderable in V and adds no bounded subsets of Θ, then Q preserves P(R). Indeed, for a name for a subset of the ground reals define A_p={x∈R:p forces that x belongs to the name} for each p∈Q. By the compression lemma the distinct sets A_p admit an enumeration (B_i:i<β) for an ordinal β<Θ. In the extension the set of indices i for which B_i=A_p for some p in the generic is a subset of β, hence belongs to the ground. The interpreted name is exactly the union of this old indexed subfamily, by the forcing theorem. No new reals are added either by the bounded-subset hypothesis. This proves the criterion.

It does **not** establish the existence of such a Q adding a fresh subset of Θ when cf(Θ)>ω. The actual diagonal tree forcing of Sections 2–6 need not be well-orderable: there we use the stronger per-stem direct-decision principle and eventual predictions instead. A route for uncountable cofinality would require a fresh-subset forcing with suitable bounded-subset preservation, or a new transfinite-stem argument; no proof of either is asserted here.
