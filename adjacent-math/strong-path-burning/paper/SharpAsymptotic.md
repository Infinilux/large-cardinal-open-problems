# Sharp asymptotics for burning strong products of paths

**Earlier solution:** Zixuan He, [WRS-P007182-v1, 10 December 2026](https://worldresearchstate.com/research/papers/WRS-P007182/v/1/#answer-d0ba004912ec0a7f), already proves Conjecture 2.7 with the same leading constant and a sharp-order remainder, plus uniform bounds. The independent proof below is retained, not counted as a new answer.

**Status:** complete paper proof of Conjecture 2.7 of Ambrose et al., with a stronger fixed-dimension asymptotic constant; independent mathematical/source verification passed. External peer review and formalization pending.

Source: Sally Ambrose, Evan Angelone, Jacob Chen, Daniel Ma, Arturo Ortiz San Miguel, Wraven Watanabe, Stephen Whitcomb and Shanghao Wu, *Burning games on strong path products*, arXiv:2509.20572v2, Conjecture 2.7, https://arxiv.org/pdf/2509.20572v2#page=8.

The one-dimensional result b(P_n)=ceil(sqrt(n)) is classical. The two-dimensional leading constant was already established by Mitsche–Prałat–Roshanbin, *Burning number of graph products*, TCS 746 (2018) 124–135, https://doi.org/10.1016/j.tcs.2018.06.036, author-hosted PDF Theorem 10 https://www.math.ryerson.ca/~pralat/papers/2018_graph_products.pdf#page=7. Their proof uses strips of consecutive radii in the plane. The present argument generalizes that strip idea to arbitrary fixed dimension d, rather than claiming the known d=1,2 cases as new. No later general-dimensional result was located in the literature check.

## Theorem

Let G_{n,d}=P_n ⊠ ... ⊠ P_n be the strong product of d paths with n vertices each. For every fixed positive integer d,

b(G_{n,d}) ~ c_d n^{d/(d+1)},     c_d=((d+1)/2^d)^{1/(d+1)},     n→∞.

Furthermore, the bounds with absolute constants

(1/2)n^{d/(d+1)} ≤ b(G_{n,d}) ≤ 4n^{d/(d+1)}

hold simultaneously for all n,d≥1, so the Theta assertion is true even if interpreted uniformly in dimension.

## 1. Metric and burning covers

The graph has vertex set [n]^d. Its distance is the maximum coordinate distance, since one step changes each coordinate by at most one, and all differing coordinates can be moved toward their targets simultaneously. Thus a radius-r ball is an axis-aligned discrete cube of side 2r+1, truncated at the boundary. Its volume is at most (2r+1)^d.

A t-round burning process has a source at each used round i (1≤i≤t) that can cover a radius-(t−i) ball by round t. Conversely, if a collection of balls of distinct such radii covers the graph, the centers are valid prescribed ignitions. If a prescribed center is already burned when its turn arrives, its radius-(t−i) ball is still burned by round t through ordinary propagation; ignite any available unburned vertex at that turn, or stop if completion has already occurred. Unused rounds may likewise ignite arbitrary unburned vertices. Hence existence of the ball cover suffices.

## 2. Lower bound

Put t=b(G_{n,d}). The union of the source balls must cover n^d vertices. Consequently

n^d ≤ Σ_{r=0}^{t−1}(2r+1)^d.

For fixed d, t→∞ as n→∞ and the right side equals (2^d/(d+1)+o(1))t^{d+1} by Riemann sums. Thus liminf b/(c_d n^{d/(d+1)})≥1. For a uniform bound simply use n^d≤t(2t−1)^d≤2^d t^{d+1}, so t≥2^{−d/(d+1)}n^{d/(d+1)}≥(1/2)n^{d/(d+1)}.

## 3. Sharp asymptotic upper bound

Fix d and ε>0. Set t=ceil((1+ε)c_d n^{d/(d+1)}). In particular t=o(n). Let M be a positive integer independent of n to be chosen below. For j=0,...,M−1 set

a_j=floor(jt/M), a_M=t, L_j=a_{j+1}−a_j, s_j=2a_j+1.

The t available radii are partitioned into groups r=a_j,...,a_{j+1}−1 of length L_j. Every radius in group j can cover any integer box all of whose coordinate side lengths are at most s_j: choose its coordinate-wise integer midpoint. Even if a box is truncated, this conclusion holds.

Use the first coordinate as a slab direction. A slab of thickness s_j across the remaining d−1 coordinates can be partitioned into

C_j=ceil(n/s_j)^{d−1}

such boxes. Accordingly, group j can cover q_j=floor(L_j/C_j) whole slabs of thickness s_j, assigning distinct radii from that group to the boxes. The slabs for different j are placed consecutively in the first coordinate. If their total width is at least n, truncate the final slab and ignore any subsequent ones. All boxes are in [n]^d, including their chosen centers.

For n large and all j, s_j≤2t; hence C_j≤(n/s_j)^{d−1}(1+2t/n)^{d−1}. As floor(x)≥x−1,

Σ_j q_j s_j ≥ (1+2t/n)^{−(d−1)} (Σ_j L_j s_j^d)/n^{d−1} − 2Mt.

For fixed M, as n→∞,

(Σ_j L_j s_j^d)/t^{d+1} → (2^d/M) Σ_{j=0}^{M−1}(j/M)^d.

Since the latter tends to 2^d/(d+1) as M→∞, choose fixed M so that

(1+ε)^{d+1}(d+1)/M · Σ_{j=0}^{M−1}(j/M)^d > 1.

With this choice, divide the width lower bound by n and let n→∞. The prefactor tends to 1, the error 2Mt/n tends to zero, and t^{d+1}/n^d tends to (1+ε)^{d+1}c_d^{d+1}. It follows that the liminf of total slab width divided by n is strictly greater than 1. In particular the boxes cover the entire grid for sufficiently large n. By §1, b≤t. Since ε>0 was arbitrary, the limsup is at most 1. Together with the lower bound this proves the asserted exact leading constant.

## 4. Uniform upper bound in all dimensions

Let x=n^{1/(d+1)} and s=ceil(n^{d/(d+1)})=ceil(x^d). Use t=2s rounds. The first s available radii have r≥s, and thus each covers a box with side lengths at most 2s+1. Partition each coordinate into ceil(n/(2s+1)) intervals of length at most 2s+1. Because n=x x^d and s≥x^d,

ceil(n/(2s+1)) ≤ ceil(x/2) ≤ x,

where the final inequality holds for every real x≥1 (check 1≤x<2 separately, and use x/2+1≤x for x≥2). Hence there are at most x^d≤s boxes. Assign them to the first s rounds, and their radius-s balls cover the grid by time 2s. Section 1 justifies the burning process even if some prescribed centers were burned early. Therefore b≤2s≤4n^{d/(d+1)}.

Both the stated conjecture and the stronger fixed-dimension conclusion follow. This is a purely mathematical covering proof, not a numerical search or an exact tiling assumption.
