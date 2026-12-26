# Exact equality of the residual-ball and position-unfolding bounds

Source: Cho–Fazekas–Wiedenhöft, [Deterministic Bandwidth of Finite Languages](https://arxiv.org/abs/2608.24246), EPTCS 451 (2026), DOI 10.4204/EPTCS.451.7, §6, first future-work paragraph.

For a nonempty finite language L with at least one nonempty word, let M be the trim minimal partial DFA, q₀ its start state, D the maximum length of an accepted word, H_i the states reached from q₀ after exactly i letters, and h_i=|H_i|. In the notation of the source define U=max_{1≤i≤D}(h_{i−1}+h_i−1), B=max_{p,ℓ≥1} ceil((|B_ℓ(p)|−1)/ℓ), where the directed ball B_ℓ(p) includes the states reachable from p within ℓ letters. Let d be the maximum number of distinct one-step successor states of any state of M. The given bounds are d≤B≤bw_DFA(L)≤U.

**Theorem.** U=B if and only if U=d. In particular, over a fixed alphabet Σ, simultaneous equality forces bw_DFA(L)=U=B≤|Σ|. There are infinitely many finite languages attaining equality on every nonempty fixed alphabet, but their bandwidth cannot grow unboundedly.

**Proof.** Fix p and a depth i with p∈H_i. Let R_j be the set of states reachable from p in exactly j steps, r_j=|R_j|. Then R_j⊂H_{i+j}; beyond D such sets are empty since the minimal partial DFA is trim and its accepted words have lengths at most D. We have r₁≤d. For each adjacent pair of positive j, r_j+r_{j+1}≤U+1 (also when the second layer is empty beyond D, since r_j≤U+1). The ball minus its center has at most Σ_{j=1}^ℓ r_j elements, even if a state appears at multiple depths.

If ℓ=2t, group successive layers in t adjacent pairs, obtaining |B_ℓ(p)|−1≤t(U+1). If ℓ=2t+1, use r₁≤d and t pairs of the other layers, obtaining |B_ℓ(p)|−1≤d+t(U+1). Dividing by ℓ and taking ceilings gives
    B ≤ max(d, ceil((U+1)/2)).
For U≥3, ceil((U+1)/2)≤U−1, so U=B forces d=U. For U=1 the language has a nonempty word, hence d≥1 and d≤U. For U=2, if d=1 then from the start there is at most one reachable state at every depth, by induction on the depth. All h_i for 0≤i≤D are then 1, so U=1, contradiction. This proves necessity in all cases; sufficiency is immediate from d≤B≤bw_DFA≤U.

For a fixed alphabet Σ={a₁,...,a_q}, q≥1, choose the distinct languages
    L_m={a_j a_j a₁^m : 1≤j≤q}, m=0,1,2,...
Every accepted word has length m+2. The q residuals after one letter are pairwise distinct singleton continuation languages {a_j a₁^m}. The residuals after two letters all coincide with {a₁^m}; after that the single shared tail advances to acceptance. Residuals at different depths are distinct because their words have different lengths. Thus h₀=1, h₁=q, h_i=1 for 2≤i≤m+2. U=q and d=q at the start, yielding B=bw_DFA=U=q. This gives the requested infinite family and rules out the stronger interpretation in which the common bandwidth tends to infinity.

The empty language and {ε} have no positive accepted-word depths and can be treated separately with zero trivial bandwidth; the statement about nontrivial bounds does not rely on choosing a convention for their empty maximum.

Status: complete answer to the fixed-alphabet matching-bounds question and a stronger equality classification. The other decision/minimization questions in §6 remain separate. The source-number and related literature searches did not find a prior matching solution; this does not establish priority.
