# Polynomial-time decision procedure for relative degree of rational series

**Literature audit:** Zixuan He [WRS-P012410-v1, 24 December 2026](https://worldresearchstate.com/research/papers/WRS-P012410/v/1/) already proves this exact criterion and polynomial-time decision, plus sharper complexity results. The below independent derivation is retained only as an alternate proof, not counted as a new answer.

Source: Lorenzo Clemente, [Autobóz open problem 25.3, Relative degree for rational series](https://automata.exchange/25.3-relative-degree-for-rational-series/), July 1, 2025. Affirmative decidability answer; polynomial time in a rational linear representation. External review pending.

Let Σ={a,b} and f:Σ*→Q be a rational series, supplied by a finite linear representation f(w)=λ A_w γ of dimension d, with rational row λ, column γ and two transition matrices A_a,A_b (products taken in word order). The question is whether there is a nonnegative integer r such that

    supp(f)⊆a^r Σ*, and f(a^r b)≠0.

If the convention for N excludes zero, simply reject the r=0 case; no other part changes.

## The candidate is unique and bounded

Define h(k)=λ A_a^k A_b γ. The Cayley–Hamilton theorem gives a homogeneous recurrence of order at most d for h. If its first d terms vanish then all terms vanish, so no relative degree exists. Otherwise let r be the first nonzero term, computed among k=0,...,d−1. This is the only possible relative degree: any solution r' must have h(r')≠0, and h(k)=0 for every k<r' since a^k b does not begin with a^r'. Thus r'=r. This also proves the universal bound r<d for any representation of positive dimension (the identically zero series has no relative degree).

## Check support

Compute the rational column subspace W=span{A_w γ:w∈Σ*}. Start with span γ; repeatedly multiply basis vectors by A_a,A_b and adjoin those outside the current span. Stabilization occurs after at most d independent vectors, and the stabilized space is invariant under both matrices and contains γ. By induction it contains A_wγ for all w; conversely every generated vector is in that span, so equality holds.

The words that do not start with a^r are precisely:
* a^k with 0<=k<r;
* a^k b w, with 0<=k<r and w∈Σ*.

Consequently the support condition is equivalent to the finite collection of tests, for all 0<=k<r,

    λ A_a^k γ = 0,   and   λ A_a^k A_b annihilates W.

The second test is performed on a basis of W and is equivalent to vanishing on all words a^k b w by linearity and the definition of W. The first checks the remaining short words. If all hold, return YES with degree r (h(r) was already nonzero); otherwise return NO. For r=0 there are no support tests.

## Complexity

Use exact rational Gaussian elimination for span membership; each admitted basis vector can be kept as a raw product A_wγ of length <=d (process one admitted vector at a time under both matrices; each new vector extends a previously admitted word, and there are at most d admissions). Candidates h(k) and the rows for the support tests involve at most d factors. Clearing denominators initially or bounding product numerators and denominators shows their bit lengths are polynomial in dimension and rational input bit size. Exact linear algebra therefore takes polynomial bit complexity, as do all remaining matrix-vector products and tests. A rational expression input may first be converted to a finite linear representation by standard rational-series constructions; the complexity assertion above is explicitly measured in the representation.

The procedure decides the original question and returns the unique relative degree when it exists. It needs neither a search over unbounded words nor a zero-occurrence algorithm for arbitrary linear recurrences: only the initial vanishing segment matters here.
