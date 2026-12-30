# Asymptotically sharp approximation ratio of greedy wild coloring

Source: Anders–Foster-Greenwood–Garcia–Krawzik, [arXiv:2508.06711](https://arxiv.org/abs/2508.06711), Algorithm 5.10, Question 7.5. The additive-error question has a [public answer](https://www.trureturing.org/research/anders-foster-greenwood-garcia-krawzik-2025-wild-number-greedy-gap/); this note treats the separate multiplicative question, not a new solution of that already answered additive question. External review pending.

For a connected finite simple edge-colored graph of palette size l≥2 let GREEDY be the number of edges chosen by the maximum-dip rule. For w>0,

    GREEDY/w <= H_(l-1) = 1+1/2+...+1/(l-1).

Moreover the logarithmic leading constant 1 is optimal: the limsup, as l tends to infinity, of the worst GREEDY/w divided by log l is 1, even independent of tie breaking.

## Upper bound

For an edge set S let f(S) be the sum over colors i of kappa(G_i)-kappa(G_i union S), where kappa counts components on the full vertex set. This is a nonnegative integer monotone submodular function (a sum of graphic matroid rank gains). Its target Q=sum_i(kappa(G_i)-1) is attained by exactly the wild sets. Any first marginal is at most l-1 since the edge's original color is unchanged.

Fix an ordered optimum O={o_1,...,o_m}, its prefixes P_j, and the greedy sets S_t. Put r_{j,t}=f(S_t union P_j)-f(S_t union P_{j-1}); these nonnegative integers are nonincreasing in t by diminishing returns, sum to Q-f(S_t), and are initially <=l-1. At step t with dip d_t=f(S_t)-f(S_{t-1})>0, sum_j(r_{j,t-1}-r_{j,t})=d_t. Charge unit cost proportionally to these decreases. Since d_t >= r_{j,t-1} (greedy maximizes the marginal on S_{t-1}, which dominates that after adding P_{j-1}), the j charge is at most (r_{j,t-1}-r_{j,t})/r_{j,t-1} when the numerator is nonzero. This is at most the sum of 1/a over integers r_{j,t}<a<=r_{j,t-1}. Summing the telescoping harmonic intervals bounds the total by m H_(l-1).

## Tight asymptotic construction by set-cover realization

Let q>=2 and r>=q. Take a rectangular universe of q columns and r rows, with a_i elements in each intersection of row i and column j, where s_(r+1)=0, a_i=floor(s_(i+1)/(q-1))+1, s_i=s_(i+1)+a_i. Available sets are the columns, rows and all singletons. Optimum is q: using all columns covers; omitting any column requires at least one chosen row or singleton for each of the r rows, hence at least r>=q sets. Initially and after dropping rows in descending order of size, the largest remaining row has size q a_i > s_i, the remaining size of each column. Thus greedy necessarily uses rows until finished (ties among rows interchangeable). It uses r sets.

Write lambda=q/(q-1). The recurrence gives s_r=1, lambda s_(i+1) < s_i <= lambda s_(i+1)+1, hence lambda^(r-1) <= s_1 <= (lambda^r-1)/(lambda-1). Universe size m_0=q s_1 has log(m_0+1)=r log lambda+O_q(1).

Realize this set-cover instance with a finite simple edge-colored graph with l=m_0+1 colors. More generally, for any finite universe U and candidate sets containing its singletons, use a fiber indexed by each bitstring in {0,1}^U, each fiber a copy of Z_P for a prime P>2(|U|+1). Palette U plus an extra color 0. Inside each fiber, assign one undirected cycle of a different step d=1,...,|U|+1 to each color. Each cycle connects the fiber and no edges overlap, by primality and the step bound.

For each hypercube edge with flipped bit j, between its two fibers add one edge of each color c!=j (including 0), using distinct endpoint labels for these colors. Thus color j has precisely two connected components, indexed by the j-bit: all fibers with a fixed j-bit are connected via the remaining hypercube directions. Color 0 is connected. For each distinct available set S of size at least two, add a color-0 edge joining the zero fiber and the characteristic-bit fiber of S. These pairs were not hypercube neighbors, so simplicity is preserved. All edges now cross the two components of exactly the colors belonging to their associated set (empty inside a fiber, singleton for hypercube edges, S for new edges). Wild-coloring connects color j exactly when some chosen edge crosses its original components; the dip of one edge equals the number of not-yet-hit colors. Every set is realized and no extra nonempty set pattern occurs. Therefore both optimum and all maximum-dip greedy sequences correspond to set cover.

Here GREEDY/w=r/q, so the ratio divided by log l tends, as r tends to infinity for fixed q, to 1/[q log(q/(q-1))]. Let q tend to infinity; that coefficient tends to 1. The harmonic upper bound proves the matching limsup. This is sharp at leading logarithmic order; we do not claim the exact worst ratio for every finite l.
