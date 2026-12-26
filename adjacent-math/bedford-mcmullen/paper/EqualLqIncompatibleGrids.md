# Equal full L^q spectra on incompatible Bedford–McMullen grids

**Candidate solution (paper proof, not yet refereed).** Banaji–Kolossváry, [Intermediate dimensions of Bedford–McMullen carpets with applications to Lipschitz equivalence, Question 2.8](https://arxiv.org/html/2111.05625v2#S2.SS3), asks for nonuniform-fibre carpets with identical uniform-Bernoulli L^q spectra that cannot be represented on a common grid.

## Construction

Use the IFS maps (x,y) ↦ ((x+i)/m,(y+j)/n). Carpet 1 has m=16, n=256, three columns i=0,2,4 with heights 1,1,2, respectively. Carpet 2 has m=64, n=2^24, six columns i=0,2,4,6,8,10 with heights 1,1,1,1,2,2. In both cases choose row digit 0 in a height-one column and digits 0,2 in a height-two column. All digits are within the grid. Let N denote the total number of allowed pairs (4 and 8, respectively), and let ν be the measure assigning weight 1/N to each map. Both carpets have nonuniform fibres. Set γ=log n/log m, so γ=2 and 4 respectively. By the original paper's Theorem 2.4(2), a common grid would force equal γ, which is impossible.

## Spectrum at all real q

We justify the full spectrum directly to avoid relying on an identity stated only near q=1 in the source. In either example γ is an integer. At level k, a symbolic approximate square Q fixes the first k pairs of digits and the first γk horizontal digits. Let δ_k=n^{-k}=m^{-γk}. Its support has diameter at most √2 δ_k. Distinct approximate squares have their supports separated by at least δ_k: in a coordinate with a first differing fixed digit at level l, the difference of digits is at least 2, and the remaining tails can cancel at most one unit m^{-l} or n^{-l}; the fixed lengths are γk and k. These symbolic pieces are disjoint and partition the support.

For r with δ_{k+1}/4≤r≤δ_k/4, a ball centered on the support meets only its own k-square. It contains the (k+2)-square of its center, since √2 δ_{k+2}≤δ_{k+1}/4. The ratio of a child's mass to its parent's mass is bounded below independently of k: conditioning one additional row and γ more column digits has probability at least N^{-(γ+1)}. Thus for any such ball centered in Q,
    
    N^{-2(γ+1)} ν(Q) ≤ ν(B) ≤ ν(Q).

The disjoint radius-r balls whose centers are in a single k-square number at most a constant depending only on n (area packing in an enlarged square, since r≥δ_k/(4n)). Conversely choosing one radius-r ball per k-square gives a disjoint packing since 2r<δ_k. Hence for every fixed real q, including negative q and zero, the supremum of the sums of ν(B)^q over disjoint radius-r balls with centers in the support is comparable, by positive constants independent of r, to Σ_Q ν(Q)^q. This is the packing definition (2.8) in the original. For q<0 the power reverses inequalities, but the two-sided uniform mass comparison still gives the claimed comparability.

By independence of digits,
    
    Σ_Q ν(Q)^q = N^{k(1-q)} (Σ_j (N_j/N)^q)^{(γ−1)k},

where j ranges over the occupied columns and N_j is the height. Since −log r=k log n+O(1), the spectrum exists for all real q and is

    T_ν(q) = log N/log n − q log N/log m + (1/log m−1/log n) log(Σ_j N_j^q).

For the first carpet this is 1/4−q/2+(1/8)log₂(2+2^q). For the second it is 1/8−q/2+(1/8)log₂(4+2·2^q), the same expression. This proves the conjunction of both requested properties, for the entire real q-axis.

## Scope and literature check

The grid obstruction and the general near-q=1 expression are credited to the original paper. The explicit pair above and the full-real-q direct verification provide the candidate answer to Question 2.8; we do not claim to solve Questions 2.7, 2.9, or 2.17. As of the research check (2026-12-27), searches of the WRS research and answer indexes, TruReTuring, IIS, Transoperability, aiXiv, Luminary archives and targeted literature / Hexagon queries located no match to this exact question or construction. Incomplete indexing means that this is not a priority claim. No Lean formalization or independent external review yet.
