# Joint stochastic dominance of sorted partial sums fails

Source: Zeng–Zou–Su–Hu, [arXiv:2511.00764](https://arxiv.org/abs/2511.00764), §6 second open question, Eq. (6.2). We disprove it already for two iid strictly positive risks from H and strictly positive weights. External review pending.

Take M=256. Let X_1,X_2 be independent copies of the equal mixture of Pareto(1), supported on [1,∞) with tail 1/x, and M times Pareto(1). The transformed survival function is

    t ↦ 0.5 min(t,1) + 0.5 min(Mt,1),

which is concave, so F belongs to H exactly as required. The risks have infinite mean. Introduce independent fair mixture labels to speak of a low or high scale.

For λ<1/2 write (A_λ,B_λ)=(λX₁,λX₁+(1−λ)X₂). Take η=1/4 and θ=1/3, so 0<η<θ<1−θ<1−η. The source's conjectured two-variable order is (A_η,B_η)≤st(A_θ,B_θ), the usual multivariate stochastic order. Consider the upper set

    U={(a,b): a>M/8 or b>3M/4}.

At λ=η, whenever at least one mixture label is high, the vector belongs to U: X₁ high implies A_η>=M/4, while X₂ high implies B_η>=3M/4+X₁/4>3M/4. Thus P_η(U)>=3/4.

At λ=θ, on the label combination (low,high) the event fails whenever X₁<=M/16 and X₂<=17M/16, since then A_θ<=M/48<M/8 and B_θ<=M/48+17M/24=35M/48<3M/4. The conditional probability of this failure is exactly (1−16/M)/17. On the two-low label combination, membership in U implies either X₁>3M/8 or max(X₁,X₂)>3M/4 (the second coordinate is a convex combination). By the union bound its conditional probability is at most 8/(3M)+8/(3M)=16/(3M). The other two label combinations have total probability 1/2 and can be bounded by one conditionally. Hence

    P_θ(U) <= 3/4 − (1−16/M)/68 + 4/(3M) < 3/4,

where strictness holds whenever M>16+272/3, including M=256. Therefore P_η(U)>P_θ(U) for an increasing upper set, contradicting the required multivariate order. Both sorted main weight vectors are positive and have sum one; the example does not challenge the known scalar terminal-sum order, only its stronger simultaneous partial-sum version.
