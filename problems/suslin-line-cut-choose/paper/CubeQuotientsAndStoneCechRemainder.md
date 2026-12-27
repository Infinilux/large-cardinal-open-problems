# Cut-and-choose games on the Stone–Čech remainder

Candidate complete answer to Chiozini–Csernák–Soukup [*Cut-and-choose games in topological spaces*, arXiv:2510.05754v3, Problem 7.2](https://arxiv.org/pdf/2510.05754v3#page=16).

**Theorem.** In ZFC, ps(ω*)=sm(ω*)=𝔠, where ω*=βω\ω.

## A lower bound for compact spaces mapping onto cubes

Let K be compact Hausdorff and q:K→2^κ a continuous surjection with κ infinite. For each ordinal α<κ, each Seeker strategy of length α admits a play whose terminal outcome contains a compact set mapped onto a nontrivial subcube. Moreover one fixed membership target witnesses sm(K)≥κ.

A subcube is specified by fixing some coordinates and leaving the others free. Start with C₀=2^κ and a minimal closed subset K₀⊆K mapped onto C₀. Such minima exist by Zorn's lemma: a decreasing chain of compact sets all surjecting onto a given closed set has intersection still surjecting, using compactness of each fiber. The restricted continuous surjection is irreducible, meaning no proper closed subset covers its whole image.

Maintain closed sets K_β nested, all contained in the actual outcomes after β moves, q(K_β)=C_β a subcube, and q restricted to K_β irreducible. At a successor, if the strategy's open query U misses K_β, answer outside U and keep K_β. Otherwise K_β\U is a proper closed subset of K_β, and its image is closed and strictly smaller than C_β (by compactness and irreducibility). Its complement includes a nonempty relative basic clopen subcube C_{β+1}⊆C_β, adding only finitely many fixed coordinates. Answer inside U. The set K_β∩q⁻¹(C_{β+1}) lies in U, is compact and surjects onto C_{β+1}. Minimize it again to obtain K_{β+1}.

At a limit λ set C_λ=⋂_{β<λ}C_β, still a nonempty subcube by consistency of nested assignments. The intersection of the K_β maps onto it: for each y∈C_λ the nested compact nonempty fibers have nonempty intersection. Minimize the closed intersection over C_λ to restore irreducibility. At each stage β, the total added fixed coordinates is at most a finite union per previous successor, less than κ when β<κ (for finite β it is finite). Thus at the terminal α<κ a free coordinate remains. The terminal outcome contains K_α, so cannot be a singleton.

For the membership game, choose one representative of every finite-flip equivalence class of 2^κ and color each point according to the parity of its finite Hamming distance from that representative. Every subcube with a free coordinate contains points of both colors, by flipping that coordinate. With Y the inverse image under q of the first color, the same terminal set has members of Y and of its complement. Thus no strategy of length α<κ wins either game (the membership target Y works for all α). Consequently ps(K),sm(K)≥κ.

## Application

For completeness, construct an independent family of size 𝔠 on the countable set D=⋃_{n<ω}({n}×P(2^n)). For every binary infinite sequence r put A_r={(n,H):r↾n∈H}. Given distinct finitely many r_i and prescribed membership bits, all sufficiently large n distinguish their prefixes, so select H realizing exactly those bits. Every finite pattern occurs infinitely often. Identify D with ω. On free ultrafilters p, define q(p)(r)=1 iff A_r∈p. Each coordinate is clopen, hence q is continuous. Any desired pattern on all coordinates extends the family of its indicated A_r or complements together with the cofinite filter, since every finite intersection is infinite. The ultrafilter lemma supplies a free p realizing the pattern. Thus q:ω*→2^𝔠 is surjective.

The lower bound with κ=𝔠 now gives both invariants ≥𝔠. The clopen base of ω* has size at most 𝔠 (subsets of ω modulo finite); asking its members gives a point-separating strategy of length 𝔠 and also decides membership. This completes both exact values. ∎

The two requested invariants constitute one source problem, conservatively counted as one. The actual WRS broad catalog search (source ID, authors, game terminology) found only answers to other questions in the source, including P1.2, P7.3 and C7.6, not P7.2. Actual TruReTuring directory and public exact source/author queries likewise found no direct prior. Proof is a candidate awaiting external review, not Lean verified.
