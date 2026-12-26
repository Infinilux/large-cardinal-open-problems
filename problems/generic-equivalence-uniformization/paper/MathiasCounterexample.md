# Hyperfinite equivalence of generics does not give a Borel invariant generic uniformization

**Candidate complete negative answer to Calderoni–Sinapova [Forcing, genericity, and CBERs, Question 5.13](https://arxiv.org/html/2503.14811v4#S5), current version 4 (26 November 2026).** In the Borel-uniformization sense of Section 5, hyperfiniteness of the equivalence-of-generics relation does not suffice for a generic invariant uniformization. The counterexample is ordinary Mathias forcing. The argument also excludes an invariant uniformization for this particular forcing in Question 5.11, without settling the other forcings listed in that question.

## Setting and the known ingredient

Fix a countable transitive model M of a sufficiently large finite fragment of ZFC, as permitted by the source's Section 5 (or take the transitive collapse of its well-founded countable model). Let ℳ be ordinary Mathias forcing as interpreted by M, and let X be the external space of infinite subsets of ω which are Mathias generic over M. Its equivalence relation is
     
    a E b  iff  M[a]=M[b].

Weltsch, [Mathias Forcing and Hyperfiniteness, arXiv:2612.07318v2, Theorem 4.5](https://arxiv.org/html/2612.07318v2#S4), proves that E is hyperfinite. This is an earlier result and is essential to the application; it is not claimed as a new result here. His Proposition 2.7 and Corollary 2.8 recall the classical Mathias property:
     
    if a∈X and b⊆a is infinite in the ambient universe, then b∈X.

This is the external-subset statement we will use, not merely a statement about subsets in M[a]. Also if a,b∈X have finite symmetric difference then M[a]=M[b], either directly because finite sets of natural numbers belong to M or by the leftward implication of Weltsch Proposition 3.4 with the identity permutation.

If the poset in Calderoni–Sinapova's Section 5 is required to be complete Boolean in M, replace ordinary Mathias forcing by its regular open completion RO^M(ℳ) in M. The usual maps between generic filters on a poset and its Boolean completion are Borel in the external countable coding, preserve their generic extensions, and yield the same equivalence relation and uniformization question. Specifically, the Mathias filter associated to a real z is { (s,A)∈ℳ^M : s⊆z⊆s∪A }, as in Weltsch's discussion after Definition 2.5. Each membership condition is Borel in z. Thus the generic-real and generic-filter presentations are Borel interconvertible, and using the real presentation costs no generality for this counterexample.

## A thinning lemma for Borel invariant maps

Suppose F:X→ω^ω is Borel and E-invariant, in the sense that equal generic extensions have exactly the same F-value. We show that some infinite Mathias real b has the following strong property:
     
    all infinite z⊆b have the same F-value.

Take any a∈X, which exists externally by countability of M. Every member of [a]^ω is still in X, so F restricts to a Borel map on this subspace of infinite subsets with its ordinary product topology. Since F is E-invariant, changing finitely many entries of such a subset, while retaining infinitude and membership in [a]^ω, leaves F unchanged.

Enumerate all pairs (i,j)∈ω² as (i_m,j_m), m∈ω. The sets
     
    L_m = {z∈[a]^ω : F(z)(i_m)=j_m}

are Borel. Starting with a, use the Galvin–Prikry theorem for binary Borel colorings of infinite subsets, one coordinate test at a time, to choose descending infinite sets a_m⊆a such that for every m either [a_m]^ω⊆L_m or [a_m]^ω∩L_m=∅.

Take a diagonal infinite b⊆a almost contained in every a_m (successively choose an increasing point from the current a_m). For any z∈[b]^ω and any m, the infinite set z∩a_m is obtained from z by a finite deletion and belongs to [a_m]^ω. Both are Mathias reals over M by the cited subset property. Therefore their F-values are equal. It follows that each coordinate equality F(z)(i_m)=j_m has the same truth value for every z∈[b]^ω, the truth value chosen at step m. Since the tests include all (i,j), the entire function F(z) is the same for every infinite z⊆b. Write this common value as y∈ω^ω. This proves the lemma.

We used only Borel Ramsey homogeneity for binary predicates, not an incorrect assumption that arbitrary countably colored Borel subsets have a monochromatic infinite set. The modulo-finite invariance is what makes the diagonal thinning work. Similar Ramsey techniques for finite-change-invariant Borel functions appear in Schrittesser–Törnquist [arXiv:1904.05824](https://arxiv.org/abs/1904.05824) in a different context.

## Failure of generic uniformization

Assume F satisfies the additional genericity condition of the original Definition 5.3: F(z) is Cohen generic in ω^ω over M[z] for every z∈X. Apply the lemma to get b and the common value y.

Externally choose an infinite z⊆b with increasing enumeration d(n)>y(n) for all n, by successive choices from the unbounded set b. The Mathias subset property makes z another member of X. We have F(z)=y. But d∈M[z], being the increasing enumeration of z.

In M[z], for each k∈ω the set
     
    D_k={s∈ω^{<ω}: ∃n≥k with n<|s| and s(n)>d(n)}

is dense open in Cohen forcing ω^{<ω}, ordered by extension: any given finite string can be extended at a fresh coordinate n≥k with a larger value. A Cohen generic real over M[z] has an initial segment in every D_k. Since y(n)<d(n) for every n, y fails even to meet D_0. This contradicts F(z)'s required genericity.

Consequently the hyperfinite E of Mathias forcing admits no Borel invariant uniformization taking each generic extension to a Cohen generic real over it. This gives a negative answer to Question 5.13.

The Borel condition is essential: without it a nondefinable choice of one Cohen generic over each countable extension is available by the axiom of choice in the ambient universe. Our answer is about the invariant *Borel* uniformization used throughout Section 5, not arbitrary classwise choice. We also do not negate the explicitly weaker eventual-equality conclusion discussed in Remark 5.7.

## Source and priority check

The latest original arXiv v4 has Question 5.13 explicitly open, and Definition 5.3 uses the codomain ω^ω and exact class invariance. The later hyperfiniteness result of Weltsch v2 (17 December 2026) is cited above, together with its established Mathias reals facts. We checked that paper and neighboring recent work (De Bondt 2611.34109; Smythe 2611.30679) for an answer to the stronger invariant-uniformization question, plus actual WRS/TruReTuring indexes and targeted public index and scholarly searches for the source, title, authors and exact uniformization statement. No direct prior answer to this question was located; this does not ensure global priority. The short new argument applies the Borel thinning lemma to the established Mathias hyperfiniteness result. External mathematical review remains pending.
