# Well-orderable reaping families at countable cofinality under determinacy

**Candidate complete negative answer to Question 1** of Bahrke–Trang, [*Independent families under determinacy-like hypotheses*, arXiv:2611.14366v1, §2](https://arxiv.org/html/2611.14366v1#S2), also in the [author's PAMS draft](https://sites.cos.unt.edu/~ntrang/ADmifs.pdf). The question asks whether, under AD⁺, a cardinal κ of countable cofinality can carry a well-orderable [κ]^{<κ}-reaping family. We show this is impossible already under ZF+AD, without assuming choice or a cofinal sequence of smaller cardinals.

We prove the following general statement in ZF: if κ is an infinite initial ordinal, λ=cf(κ) is infinite, and there is no injection λ⁺→P(λ) (the paper's bold-face GCH at λ), then any well-orderable family R⊆[κ]^κ has a single splitter Y⊆κ with |Y∩x|=|x−Y|=κ for every x∈R. This removes the cf(κ)>ω hypothesis in Theorem 9.

## 1. Coding growth by order type

Fix a strictly increasing continuous cofinal sequence (ρ_ξ:ξ<λ) in κ. For x∈[κ]^κ and ξ<λ, the tail x∩[ρ_ξ,κ) has order type κ. Indeed otp(x)=κ because κ is an initial ordinal and |x|=κ; removing a bounded initial part cannot reduce the order type below κ, as the sum of two ordinals both of cardinality smaller than an infinite initial ordinal κ still has cardinality less than κ (an elementary arithmetic fact for well-orderable infinite sets in ZF). By continuity of order types of increasing initial segments of a well-ordered set, the order types of x∩[ρ_ξ,ρ_η) for η>ξ have supremum κ. Define the uniquely determined function
```
f_x(ξ)=min {η>ξ : otp(x∩[ρ_ξ,ρ_η)) ≥ ρ_ξ}.
```
Such η always exists. Using order types is essential: a singular successor cardinal in ZF need not have a cofinal sequence of smaller cardinals, and no choice of a sequence of cardinal bijections is needed.

The collection F={f_x:x∈R} is well-orderable (use the least preimage under a chosen well-order of R). The graph of each f_x is a subset of λ×λ, which is in bijection with λ in ZF for infinite well-orderable λ. Thus F injects into P(λ). Under the hypothesized bold-face GCH, its well-orderable cardinal is at most λ. If R is empty the theorem is trivial, otherwise enumerate F as (f_i:i<λ), permitting repetitions by padding with a single fixed element. This one enumeration needs no infinite family of choices.

## 2. A single increasing sequence splitting every member

Choose g:λ→λ increasing continuously by transfinite recursion, starting g(0)=0, at each nonzero limit taking the supremum, and at successors choosing g(α+1)>g(α) and
g(α+1)≥sup {f_i(g(α)):i≤α}.
Regularity of λ=cf(κ) guarantees all values remain below λ. The strict increase makes g cofinal in λ. For each fixed x, write f_x=f_i. For every α≥i, by definition of f_x,
otp(x∩[ρ_{g(α)},ρ_{g(α+1)})) ≥ ρ_{g(α)}.

Partition λ into two disjoint cofinal subsets P,Q (e.g. even and odd finite remainders of ordinals). Let Y be the union of the intervals [ρ_{g(α)},ρ_{g(α+1)}) with α∈P. They are disjoint from all Q-indexed intervals. For each x the order type of Y∩x is at least the supremum of ρ_{g(α)} along sufficiently late α∈P, namely κ. Similarly x−Y contains the sufficiently late Q intervals and has order type at least κ. Both are subsets of κ, so their order types and cardinalities are exactly κ. This is a simultaneous splitter in the precise sense of Definitions 4–5.

## 3. Consequences

When cf(κ)=ω, AD rules out an injection ω₁→R (the paper's Fact 1), hence also ω₁→P(ω). Thus the hypothesis above holds in ZF+AD and gives the full negative answer to Question 1 under the stronger stated AD⁺ hypothesis as well. Equivalently for this case the functions f_x form a countable well-orderable set of reals, and the same recursion is an ordinary increasing diagonal sequence. No dependent choice was used.

When AD⁺ and cf(κ)<Θ, the paper's Fact 3 (Steel–Woodin) gives bold-face GCH at cf(κ). Thus the proof extends Corollary 10 to [κ]^{<κ}-reaping, including countable cofinality. Combining with the paper's Proposition 12 about Boolean combinations also extends the corresponding no-maximal-well-orderable independent-family consequence in Proposition 13. These are companion consequences of the same result, not separately counted questions. The Chang-like-model questions Q2/Q3 remain open here.

## Source and priority

The original arXiv v1 and the author Trang's PAMS draft both explicitly ask Q1 just after Corollary 10. The countable-cofinality restriction is genuine in the stated original theorem. Actual WRS and IIS searches by ID, current Transoperability/TruReTuring/Luminary indexes, author-site and targeted title/phrase searches found no matching public answer. The source's original uncountable-cofinality construction, determinacy facts, and the general method of coding along cofinal sequences are credited; the order-type diagonal construction is the new candidate proof. Bounded search rather than a priority guarantee; external review pending.
