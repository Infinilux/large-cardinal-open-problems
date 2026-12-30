# A regularity obstruction to the root-clique construction

Source: Das–Kumar–Kushwaha, *The v-number of binomial edge ideal of block graphs*, arXiv:2612.41228, PDF p. 12, final paragraph. The remaining question asks for connected G with v(J_G)=reg(S/J_G)=ν for every ν≥2. The paper already treats disjoint unions of C4 and C5.

**Status: rigorous obstruction to one proposed construction, not a solution of the question.**

Take k≥2 disjoint cycles C_{n_i} with n_i∈{4,5}, choose one root a_i in each, and add precisely all edges of a complete graph on the roots. Set ν=Σ_i(n_i−2). The resulting G is connected, but

reg(S/J_G)=ν+1, and v(J_G)≤ν.

Indeed choose two different cycles. Inside each chosen cycle take the induced path on n_i−1 vertices beginning at its root (delete one root neighbor); join these two paths at the root edge. This is an induced path of length (n_i−2)+(n_j−2)+1. In every remaining cycle delete the root, leaving an induced path of length n_l−2. No cross-edges join these other paths with anything, since all added edges joined roots. The induced subgraph is a disjoint union of paths, with total edge count ν+1. By the standard induced-subgraph monotonicity of binomial edge ideal regularity and additivity on disconnected graphs, reg(S/J_G)≥ν+1.

The graph's blocks are exactly the central root clique and the k cycles. Jayanthan–Sarkar, *A note on the regularity of binomial edge ideals of cactus graphs*, arXiv:2005.08594v2, Theorem 3.2, gives the matching upper bound reg(S/J_G)≤1+Σ_i(n_i−2).

For the v-number upper bound, select n_i−2 consecutive vertices of each cycle including its root. This is a connected dominating set on G because each cycle is dominated by its selected path and the selected roots form a clique. The local v-number at the empty-cut prime equals the connected domination number (see arXiv:2304.04898 or arXiv:2304.06416). Hence the global v-number is at most ν.

The proposed connected replacement for the disjoint union therefore cannot realize the diagonal pair, regardless of the exact v-number. This does not rule out other connected graphs.
