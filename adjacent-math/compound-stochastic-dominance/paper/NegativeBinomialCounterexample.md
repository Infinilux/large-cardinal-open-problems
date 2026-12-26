# Compound negative binomial laws do not preserve infinite-mean stochastic dominance

Source: Zeng–Zou–Su–Hu, [Further Developments on Stochastic Dominance for Convex Combinations of Infinite-Mean Random Variables](https://arxiv.org/abs/2511.00764), immediately after Theorem 5.1, §5. The paper explicitly asks whether its compound-binomial equivalences extend to Cnb(α,p;F). Both extensions fail, for every fixed α>0. External review pending.

Use the Pareto(1) severity X with survival function S(x)=1/x for x>=1, and 1 for 0<=x<1. It belongs to both H and H* in the source: the transform S(1/t)=min(t,1) is concave and subadditive. For independent copies, for x>2, direct integration gives

    S₂(x)=P(X₁+X₂>x)=2/x+2 log(x−1)/x²

(as also in the source Example 3.13). Indeed integrate the density 1/u² on [1,x−1] against the tail 1/(x−u), and add 1/(x−1); partial fractions yield the displayed formula.

Let N have negative-binomial distribution with parameter α and probability p in the convention

    P(N=n)=(1−p)^α (α)_n p^n/n!,  n>=0.

Let Y be the random sum of N independent severities, independent of N. Using the opposite probability convention only replaces p by 1−p. For any fixed x>2, as p decreases to zero,

    P(Y>x)= αp/x + p²[α/x+α(α+1) log(x−1)/x²]+O(p³).

Proof: the n=1 term is (αp−α²p²+O(p³))/x, the n=2 term is (α(α+1)p²/2+O(p³)) S₂(x), and P(N>=3)=O(p³) by the probability generating series, so higher terms are uniformly bounded by that remainder.

If Y₁,Y₂ are independent such compound variables, their sum has the same compound distribution with shape 2α, by the negative-binomial generating function [(1−p)/(1−pz)]^α and independence. Apply the same expansion at 2x to the increased shape:

    P((Y₁+Y₂)/2>x)=αp/x+p²[α/x+α(2α+1) log(2x−1)/(2x²)]+O(p³).

Subtracting the tail of Y, the second-order coefficient is

    (α/x²)[(α+1/2)log(2x−1)−(α+1)log(x−1)].

The bracket tends to minus infinity as x increases, because it equals −(1/2)log x+O_α(1). Choose a fixed x>2 sufficiently large to make this bracket negative, then choose p>0 sufficiently small. The diversified half-and-half average now has a strictly smaller tail at x than Y. This contradicts (SD*), which requires the diversified average to be stochastically no smaller than the individual. It also contradicts (SD), the asserted reverse majorization monotonicity: compare weights (1/2,1/2) with (1−δ,δ) for δ→0. The latter weighted law tends to Y₁, whose distribution is continuous at the chosen x>2 (a mixture of convolutions of continuous Pareto laws, with an atom only at zero). Therefore for some δ>0 sufficiently small the strict reverse inequality already holds with both weights positive.

Thus for every α>0 there exist F in both H and H*, and p in (0,1) (indeed all sufficiently small p for the selected fixed x), for which neither desired stochastic dominance holds. The necessity direction of the analogues is not disproved: if the dominance held for all p, the source's first-order rare-event argument applies with αp replacing mp. Explicitly each weighted sum tail for strictly positive weights equals αp sum_i S(x/w_i)+O(p²); the limiting majorization or individual comparison produces the corresponding defining inequalities for H or H*. The failure is the proposed sufficiency.
