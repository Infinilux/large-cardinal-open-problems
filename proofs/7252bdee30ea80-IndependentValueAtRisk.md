# Superadditivity of Value-at-Risk for independent nonidentical heavy-tailed risks

Source: Zeng–Zou–Su–Hu, [arXiv:2511.00764](https://arxiv.org/abs/2511.00764), §6 first open question (p. 26 of PDF). We prove the proposed inequality for independent V-distributed risks, and disprove it for the larger class H*, even with strictly positive risks having infinite means. Literature correction: the same affirmative V and negative nonidentical H* results are already in [Universal Value-at-Risk superadditivity, arXiv:2606.22884](https://arxiv.org/abs/2606.22884), Theorem 4 and Example 7. The elementary staircase construction below is an independent alternate proof, not counted as a new open-question solution.

Write VaR_β(X)=inf{x:F_X(x)>=β} for β∈(0,1). Distributions in V are preserved by positive scaling, as are distributions in H*.

## V: positive answer

Let X_i be independent nonnegative V-distributed variables. Put a_i=VaR_β(X_i), discarding terms with a_i=0 since they only increase the sum and contribute zero on the right. If all a_i=0 the inequality is immediate. Otherwise let A=sum a_i, Y_i=X_i/a_i and θ_i=a_i/A. The Y_i are independent with distributions in V and all have VaR_β(Y_i)=1.

Apply Vincent's concentrated portfolio stochastic dominance (Theorem 2.7 in the source): the mixture Z taking Y_i with probability θ_i independently of the risks satisfies Z≤st sum θ_i Y_i. Its cumulative distribution at x<1 is a weighted average of numbers all strictly below β, and at x=1 each is at least β. Hence VaR_β(Z)=1; monotonicity of quantiles under stochastic dominance implies VaR_β(sum θ_i Y_i)>=1. Scaling by A and restoring the discarded nonnegative terms proves the desired inequality for arbitrary n and β.

## H*: explicit counterexample

For t>=0 put s(t)=floor(t)+min(10 fractional_part(t),1). This is continuous, nondecreasing, nonnegative, and subadditive. Indeed integer parts cancel and we only need consider fractional parts u,v in [0,1). When u+v<1, min(10(u+v),1)<=min(10u,1)+min(10v,1). When u+v>=1 at least one, say u, is >=1/10, so 1+min(10(u+v−1),1)<=1+min(10v,1), because u<=1. The inequality follows.

Set h₁(t)=s(2.09t)/2.9 and h₂(t)=s(1.09t)/1.9. Each is nondecreasing and subadditive, vanishes at zero, equals 1 at t=1 and is strictly greater than 1 for every t>1 (the point 1 is inside a rising stair). Moreover h₁(0.4)=10/29 and h₂(0.6)=10/19.

Take r=1/100 and independent nonnegative variables X_i with survival functions P(X_i>x)=r min(h_i(1/x),2) for x>0 and P(X_i>0)=2r. These define genuine distributions (continuous survival on x>0, correct limits at 0 and infinity). Since min(c,f) for nonnegative subadditive f and c≥0 is subadditive, both transformed tails t↦P(X_i>1/t) are subadditive, which is precisely H*. They have infinite mean because for large x the tails are a positive constant times 1/x. For β=1−r both quantiles are exactly 1, since their survival at 1 is r and strictly exceeds r at every x<1.

Let W=(2/5)X₁+(3/5)X₂. The event W>1 is contained in the union of the events (2/5)X₁>1, (3/5)X₂>1, and both X_i positive, since if one is zero the other summand must itself exceed 1. Thus independence gives

    P(W>1) <= r(10/29+10/19)+4r² < r.

W has no atom at 1 (each X_i has only the atom at zero, and independence and convolution preserve absence of positive atoms). Its distribution is therefore continuous at 1 and the strict inequality implies VaR_β(W)<1. Positive scaling of the individual risks gives the desired failure for their unweighted sum.

## Enforcing strict positivity

To avoid any ambiguity in the word positive, modify each transformed tail to

    t ↦ min(1, r min(h_i(t),2)+λt),

where λ>0. This is again continuous nondecreasing subadditive, tends to 0 at t=0 and equals 1 for all sufficiently large t. Hence its distribution is in H*, has infinite mean, and is bounded below by a strictly positive number. Denote independent risks with these tails by X_i^(λ). As λ decreases to zero their distributions converge weakly to X_i; using independence, the law of (2/5)X₁^(λ)+(3/5)X₂^(λ) converges to W. Since W has no atom at 1 and its tail there is strictly less than r, the same strict tail bound holds for sufficiently small λ. The new individual distributions stochastically dominate X_i, so their β-quantiles are at least 1. The modified weighted sum has continuous distribution at 1 (both marginal distributions are continuous everywhere), and its β-quantile remains strictly below 1. With Z₁=(2/5)X₁^(λ) and Z₂=(3/5)X₂^(λ), this provides strictly positive H*-distributed independent risks satisfying

    VaR_β(Z₁+Z₂) < 1 <= VaR_β(Z₁)+VaR_β(Z₂).

Thus the general H* assertion is false; the V assertion holds without requiring identically distributed risks.
