# No termination-time bound depending only on n and the confidence set

**Candidate counterexample to the polynomial termination-time conjecture** in Zabarianska–Proskurnikov, *Opinion Dynamics With Set-Based Confidence*, IEEE Control Systems Letters 2024, [DOI 10.1109/LCSYS.2024.3479275](https://doi.org/10.1109/LCSYS.2024.3479275), §V “Convergence Rate”; preprint [arXiv:2408.01753](https://arxiv.org/pdf/2408.01753#page=6), §V asks how termination time/rate depends on O and n. The formal version specifically conjectures polynomial dependence on n under Assumptions 1–3 with no stubborn agents. We give a fixed confidence set (indeed the same strip-cross shape illustrated in the source) and a fixed number of agents for which termination time is unbounded over initial conditions. Theorem 1's finite termination for each initial condition is not contradicted.

## 1. Exact example in two dimensions

Fix the closed symmetric confidence set

    O={(z₁,z₂)∈R² : min(|z₁|,|z₂|)≤1}.

It contains a neighborhood of zero, so satisfies the source's assumptions 1–3, with no boundedness requirement. In fact its Fig. 1b uses this same shape up to the strip width. With no stubborn vertices, each agent at time t updates to the arithmetic mean of its own opinion and the opinions of all agents whose difference from it belongs to O.

For any positive integer m, put four agents at the corners (±3^m,±3^m) of a square. At time t until the square shrinks enough, write a_t=3^{m−t}. Distances between horizontal or vertical neighbors have one coordinate zero, so they trust each other; diagonal differences have absolute coordinates both 2a_t, so they do not trust each other if 2a_t>1. Each vertex then averages itself with its two side-neighbors. Directly that average is its current vector divided by 3. Consequently, by induction, for t=0,…,m the graph on distinct opinions is the four-cycle, and at time t+1 the corner vectors are divided by 3. At t=m the half-side length is 1, at t=m+1 it is 1/3. From t=m+1 all four agents mutually trust (all coordinate differences ≤2/3), and on the next update all become exactly zero. Earlier states were nonconstant in time and had four distinct opinions. Thus the exact termination time is m+2.

For any fixed n≥4 add n−4 agents all at the same static point (10·3^m,10·3^m). Their differences from every square opinion have both coordinates greater than 1 throughout the evolution, so they do not interact with the original four agents; they interact among themselves and remain fixed. The time m+2 remains the exact termination time of the enlarged system.

Therefore for this **fixed** O, for every n≥4 the supremum of termination time over initial conditions is infinite. No polynomial in n, or in fact any finite bound in n and O alone, can hold under the stated assumptions. The same construction also works with the open strips min(|z₁|,|z₂|)<1 because none of the relevant differences is on the threshold at the indicated times. This disproves the general conjecture without any issue about boundary regularity.

## 2. A corrected uniform bound with initial diameter included

For comparison, finite initial diameter D yields a uniform bound in n, dimension d, D/R (where the Euclidean ball of radius R lies inside O) even for arbitrary symmetric O. The following elementary quantitative bound is exponential in n and is offered as a corrective estimate, not as the optimum or a separate open-problem count.

Let an ordinary update have adjacency graph undirected with self loops, and row-stochastic averaging matrix A, so every nonzero A_ji≥1/n. For each coordinate separately sort the real values into y₁≤…≤y_n. Define the potential F=∑_{i=1}^n w_i y_i with w_i=(2n)^{−(i−1)}. Ties may be ordered arbitrarily. For the updated coordinate values, let π(j) be the new sorted rank of the value at old row j, and set v_i=∑_j w_{π(j)} A_ji, where columns i are indexed by their old sorted ranks. Thus F(new)=∑_i v_i y_i and ∑v=∑w.

For an old sorted prefix U={1,…,m}, m<n, consider rows j with ∑_{i∈U} A_ji=1. The self-loop property means these are exactly h vertices in U with no graph edge to its complement. All other rows have that sum ≤1−1/n. Rearrangement of the fixed weights gives

    ∑_{i≤m} v_i ≤ ∑_{i≤h} w_i +(1−1/n)∑_{i>h}w_i.

If h=m there are no crossing edges by symmetry, and the actual sum is the sum of m permuted weights, bounded above by ∑_{i≤m} w_i. If h<m, sum the geometric tail in the displayed bound to get

    ∑_{i≤m} v_i ≤ ∑_{i≤h} w_i + (1−1/(2n−1))w_{h+1}
                  ≤ ∑_{i≤m} w_i − δ,

where δ=w_n/(2n−1). Thus every prefix deficit is nonnegative, and each prefix crossed by a graph edge has deficit at least δ. Abel summation gives

    F(new)−F(old) = ∑_{m=1}^{n−1} (∑_{i≤m}(w_i−v_i))(y_{m+1}−y_m) ≥0.

For every graph edge this increase is at least δ times the absolute difference in that coordinate between its endpoints: each old sorted cut between the two endpoints crosses that edge. Every coordinate stays in its original range of width at most D under averaging, so its total potential increase over all time is at most 2D (the sum of weights is less than 2).

In any round having a nonclique connected component, take two nonadjacent vertices of that component. Their Euclidean difference is at least R, since all differences of norm less than R are mutually trusted. A simple graph path joining them has at most n−1 edges, so some edge has Euclidean discrepancy at least R/(n−1), and some coordinate discrepancy at least R/((n−1)√d). Hence summing the d coordinate potentials bounds the number of these rounds by

    2dD(n−1)√d/(δR).

Every other nonterminal round consists of complete components. Each then averages to one common opinion in its component, reducing the number of distinct opinions by at least one (otherwise the state was already stationary). Equal opinions always have identical trust neighborhoods and updates, so once equal they never separate. At most n−1 such rounds occur. Combining gives an explicit finite bound in n,d,D/R, showing why an initial-spread parameter cannot simply be dropped in the general model. Related s-energy techniques for bidirectional averaging are older; the short sorted-potential derivation here is only for clarity.

## Status and literature

The original assumptions permit the unbounded confidence set used in Section 1; we do not claim the same obstruction to a polynomial bound with bounded O or a prescribed fixed initial diameter. The broader rate issue in the presence of stubborn agents is not settled here. We checked the original preprint and formal version, and later publications by the authors including the heterogeneous HK work arXiv:2611.21656 and the cited later conference article, as well as actual WRS/TR/IIS/aiXiv/Luminary/Transoperability and targeted public searches by source and statement. The later heterogeneous norm/periodicity problems are different. No matching earlier counterexample to the stated no-stubborn polynomial-time conjecture was located, but no worldwide priority or external verification is claimed.
