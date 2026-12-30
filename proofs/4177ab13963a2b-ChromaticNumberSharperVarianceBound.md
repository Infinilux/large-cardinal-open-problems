# A sharper chromatic-number bound from minimum excedance variance

Source: Yaqubi–Mirzavaziri, [Excedances of graph-supported permutations and the order of the vertices](https://arxiv.org/pdf/2612.39302#page=12), Question 8.5, second sentence. We give an explicit universal strengthening of Theorem 5.2 and a graph where it produces a strictly better chromatic-number lower bound.

Use the paper's random graph-supported permutation σ with the fixed positive probability weights, its covariance matrix K_G, order vector ε_<, and q(G)=min_< ε_<^T K_G ε_<. In the paper's notation this is 4 min_< Var(exc_<(σ))−Var(fix(σ)). Define
    W_m = expected number of cycles of length m in σ, m≥3.
These weights are nonnegative. For every integer k≥3 put
    B_k = Σ_{m≥3} W_m (m−2 ceil(m/k))².
The following is an explicit bound from minimum variance:
    If q(G)>0 then χ(G) ≥ min{k≥3 : q(G)≤B_k}.
For q(G)=0 the source proved G is bipartite, and its chromatic number is one for an edgeless nonempty graph and two otherwise.

To prove the bound, repeat the color-order argument of Theorem 5.2. If G has a proper k-coloring, order all vertices by increasing color. Along a directed m-cycle C, let there be a ascending arcs and d descending arcs. The differences of successive colors are nonzero integers of magnitude between 1 and k−1, summing to zero; consequently a≤(k−1)d and d≤(k−1)a. Since a,d are integers, both are at least ceil(m/k). Thus the square of the circulation is bounded by (m−2 ceil(m/k))² (this number inside the square is nonnegative for m≥3,k≥3). The source's covariance identity gives for this order
    ε_<^T K_G ε_< = E Σ_C (circulation of C)² ≤ B_k,
where the sum is over cycles of σ of length at least three. The minimum q(G) is at most this value. Since B_k is nondecreasing in integer k once k≥3, the claimed lower bound follows. The set is nonempty, e.g. whenever k≥χ(G). Each summand improves or equals the original bound W_m(1−2/k)²m²; consequently the new lower bound never weakens that derived from the original inequality.

**Strict improvement example.** Let G=K₄ with the uniform permutation law (the paper's x₀=y₀=1). Among 24 permutations there are 8 three-cycles (three moved vertices and a fixed point) and 6 four-cycles; thus W₃=8/24 and W₄=6/24. Every order has the same circulation-squared sum distribution. Three-cycles have absolute circulation 1. Of the six directed four-cycles, exactly two traverse the total order in a cyclic increasing or decreasing sequence and have absolute circulation 2; the others have circulation zero. Hence q(G)=(8+8)/24=2/3. The old k=3 upper bound is (8·9+6·16)/(24·9)=7/9≥2/3, which cannot exclude k=3. The refined B₃=(8/24)·1²+(6/24)·0²=1/3<2/3, which proves χ≥4, exactly correct. Thus incorporating cycle-length integrality strictly strengthens the original minimum-variance bound.

This answers the explicit second question in 8.5; the first question's general classification of optimizing orders remains separate. Source and related-keyword checks found no identical prior answer; external review pending.
