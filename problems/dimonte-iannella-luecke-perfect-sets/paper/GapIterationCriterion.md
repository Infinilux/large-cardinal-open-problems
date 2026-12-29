# Perfect sets from parameter-preserving interval iterations

**Status:** conditional positive result for Dimonte–Iannella–Lücke Question 5.1, not a solution of the original question. Independent exploration checked this argument. Source: *Descriptive properties of I2-embeddings*, arXiv:2311.00376, §5, https://arxiv.org/pdf/2311.00376#page=20. We adapt the normal-measure iteration technique of Lücke–Müller, *Σ1-definability at higher cardinals*, arXiv:2110.01468, Lemmas 2.1–2.2.

Let λ be singular of countable cofinality, with an increasing cofinal sequence (λ_i:i<ω) of inaccessible cardinals. Let X⊆P(λ) be Σ1-definable from (λ_i), parameters of rank below λ, and optionally λ. Assume that there are infinitely many pairwise successive gaps (λ_{i_n},θ_n=λ_{i_n+1}), with i_n strictly increasing, and a measurable μ_n in each gap, with a normal measure U_n. The chosen gaps are above the ranks of the bounded parameters. Write M^n_α for the normal iteration by U_n to stage α from V, with maps j^n_{α,β}.

**Additional sufficient hypothesis:** there is one x∈X such that for all n,

    x∩θ_n ∉ M^n_{θ_n}.

Under this hypothesis X contains a closed homeomorphic copy of the Baire space of λ, namely ^ωλ.

## 1. Local discrepancy

The critical points of the normal iteration of a measure on μ_n below inaccessible θ_n are below θ_n and cofinal in θ_n at stage θ_n, and the image of μ_n there is θ_n. This is the standard inaccessible bound for normal-measure iterations used in Lücke–Müller Lemma 2.1. If for every δ<θ_n,

    x∩j^n_{0,δ}(μ_n) = j^n_{0,δ}(x∩μ_n),

then the direct limit gives x∩θ_n=j^n_{0,θ_n}(x∩μ_n): each ordinal below θ_n is fixed from some stage onward. This places x∩θ_n in M^n_{θ_n}, contradiction. Thus choose a positive δ_n<θ_n for which this equality fails. The existence of such discrepancies is actually sufficient without the stated nonmembership assumption.

## 2. Build a tree of local choices without moving the parameters

Use at level n a branching cardinal b_n=μ_n, so b_n<θ_n and sup_n b_n=λ. At the root the embedding is the identity. Given a finite initial choice, write i:V→M for the corresponding finite concatenation of local iterations. Previous gaps end below μ_n, so i fixes μ_n and θ_n. It also fixes each λ_i: each previous iteration uses a measure in one gap only, for a length below the upper inaccessible endpoint. All cardinals in the parameter sequence at or below the lower endpoint are fixed by the critical point; all at or above the upper endpoint are fixed by the size bound for such an iteration. The bounded-rank parameters are fixed by the choice of the first gap.

Inside M, repeat the normal iteration of i(U_n), denoting its internal maps by h_{a,b}. By elementarity, i(x) and the image of its μ_n initial segment have the local discrepancy at d=i(δ_n)<θ_n. Choose strictly increasing lengths τ_β for β<b_n by τ_0=0, τ_{β+1}=τ_β+h_{0,τ_β}(d), and at limit indices take suprema. All lengths remain below θ_n because θ_n is inaccessible in M, b_n<θ_n, and iterations of such length have their relevant images below θ_n. The recursion can take place in M; b_n is fixed, and each θ_n remains regular there. Attach one child for each β<b_n, with embedding h_{0,τ_β}∘i.

For β<γ, transferring the discrepancy at d to the τ_β stage shows that the two images of x differ below h_{0,τ_β+d'}(μ_n)<θ_n, where d'=h_{0,τ_β}(d). Indeed τ_γ≥τ_β+d'; the later iteration maps fix ordinals below the critical point at that intermediate stage, so the disagreement persists, exactly as in the comparison argument in Lücke–Müller Lemma 2.1. All future gaps have critical points above θ_n, so this discrepancy persists through all later stages. Every local embedding fixes the entire original λ-sequence as noted above.

## 3. Infinite concatenation and topology

For an infinite choice c∈∏_n b_n, concatenate these increasing-gap iterations. The linear iteration of the set of normal measures is well-founded by the normal-iteration theorem used in Lücke–Müller §2; later embeddings have cofinally increasing critical points. The direct-limit embedding i_c fixes each λ_i individually (after a sufficiently late stage all further critical points exceed that ordinal), hence fixes λ and the entire countable sequence, as well as the bounded parameters. Elementarity followed by Σ1 upward absoluteness gives x_c=i_c(x)∈X.

The map c↦x_c is continuous because finite choices stabilize all initial segments below the next critical point; it is injective because distinct choices at level n give distinct restrictions to θ_n. It has continuous inverse on its range by the same finite-level separation. The image is closed: if y is in the closure, at each successive level it must agree up to θ_n with an image from the already determined prefix, and those restrictions distinguish the children uniquely. Thus y determines a branch c, and its agreement with x_c on the cofinal θ_n gives equality.

The countable product ∏ b_n of discrete infinite cardinals increasing cofinally to λ is homeomorphic to ^ωλ. One direct construction partitions every basic cylinder into λ many clopen subcylinders: split its first free coordinate into countably many nonempty pieces, and for the piece indexed by m use all extensions of length increased by m+2. These resulting cylinders are pairwise disjoint, cover the original cylinder, increase their finite prefix length, and have total number λ by cofinality of the b_n. Label them by λ, and recursively repeat in each cylinder. Infinite choice sequences correspond bijectively and homeomorphically to points in the product. This gives the required closed copy in X.

## 4. The exact obstacle to using only |X|>λ

Cardinality alone does not force the sufficient nonmembership condition for a predetermined sequence of gaps and measures. For each n choose a bounded interval I_n⊆[λ_{i_n},μ_n) of size λ_{i_n}, so the intervals are disjoint and their sizes are cofinal in λ. Set B=⋃ I_n. Then |P(B)|=2^λ>λ. But if x⊆B then x∩θ_n is bounded below μ_n, so it belongs to V_{μ_n}⊆M^n_{θ_n}. Thus this entire large family fails every specified local discrepancy requirement. Of course it itself has the perfect set property; this is not a counterexample to Q5.1. It disproves the naive intermediate inference from |X|>λ to the needed local nonmembership.

The special case of λ-analytic sets is already known to satisfy the λ-perfect set property (see Dimonte–Motto Ros, *Generalized descriptive set theory at singular cardinals of countable cofinality*, arXiv:2511.16188, §7.1). That theorem alone does not apply to arbitrary set-theoretic Σ1 definitions in Q5.1.

A separate possible negative route to the stronger V_λ parameter version would require a uniformly definable enumeration of bounded subsets allowing an arbitrary thin-set parameter to be recovered from the supercompact-cardinal sequence. A cardinality bijection in V does not supply a Σ1-definable decoding, so this route remains incomplete. Neither Q5.1 in full generality nor the same paper's I1-based Q5.2 is resolved by these arguments.

## Updated scope (2026-12-30)

The **second, stronger parameter clause** of Q5.1 has a separate candidate relative-consistency counterexample in [PaperProof.md](../PaperProof.md) ([main 6e9500d](https://github.com/Infinilux/xiaoti-kuangzuo/commit/6e9500d7af94e591b2645131b5f5299bc2960873)). It allows the additional parameter Vλ, precisely as the source does; the first clause (bounded-rank parameters plus the supercompact sequence) remains open, and the conditional argument above is still only a sufficient criterion. This does not answer Q5.2. Independent math audit passed, no Lean or peer review.
