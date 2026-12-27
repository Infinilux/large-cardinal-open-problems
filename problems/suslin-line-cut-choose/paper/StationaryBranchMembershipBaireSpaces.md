# Exact set-membership numbers of all Baire spaces

Candidate complete ZFC answer to Chiozini–Csernák–Soukup, [*Cut-and-choose games in topological spaces*, arXiv:2510.05754v3, Problem 7.4](https://arxiv.org/pdf/2510.05754v3#page=16). Here B(κ)=κ^ω with discrete factors and logκ denotes the least cardinal μ with κ≤2^μ.

**Theorem.** For every cardinal κ≥2, sm(B(κ))=max(ω,logκ)=ps(B(κ)). For κ∈{0,1} the set-membership number is 0. No restriction on cardinal arithmetic or cofinality of κ is needed.

## Upper bound

The source Corollary 6.2 (also Theorem 6.3, which treats quasi-developable spaces) gives ps(X)=log|X| for metric spaces; membership requires no more moves than separation. As |B(κ)|=κ^ω for κ≥2, log(κ^ω)=max(ω,logκ): if μ=max(ω,logκ), then κ^ω≤(2^μ)^ω=2^μ, while κ^ω≥κ and κ^ω≥2^ω. This gives the upper bound.

## Closed-set reflection at regular cardinals

Fix an uncountable regular cardinal λ. Let E^λ_ω={δ<λ:cf(δ)=ω}. Partition it into two disjoint stationary subsets S₀,S₁, using the standard stationary splitting theorem. Consider the target Y⊂λ^ω consisting of strictly increasing sequences whose supremum lies in S₀.

We first establish a closed-set lemma. Suppose C⊆λ^ω is closed, and for δ in some stationary S⊂E^λ_ω there are strictly increasing x_δ∈C cofinal in δ. Let T* be the tree of finite sequences that occur as prefixes of x_δ for stationarily many δ∈S. The empty sequence is in T*. For any s∈T* and γ<λ, we can find t∈T* extending s, of strictly greater length, whose last coordinate exceeds γ. To see this, restrict the witnessing stationary set to δ>γ. For each such δ some coordinate after s exceeds γ. Split the stationary set into the countably many possible least such indices; one part remains stationary by λ-completeness of the nonstationary ideal. Fix that index, then apply Fodor's lemma successively to the finitely many coordinates through it, each regressive since x_δ is cofinal in δ by entries strictly below δ. All are constant on a stationary subset, producing the required t. Choose once a witness extension F(s,γ).

There is a club D⊆λ closed under this finite-arity operation F in the following sense: for δ∈D, s∈T* with entries below δ and γ<δ, all entries of F(s,γ) are below δ. This is the ordinary closure-club argument for an operation on finite tuples at a regular uncountable λ, taking successive suprema of fewer than λ many outputs. Given any δ∈D∩E^λ_ω, use a cofinal sequence γ_n in δ to construct successive extensions s_{n+1}=F(s_n,γ_n), starting with the empty sequence. Their union is strictly increasing, lies in λ^ω and is cofinal in δ. Every finite prefix belongs to the ordinary prefix tree of C, because each s_n is witnessed by elements of C. By closedness, the union itself lies in C. This proves the lemma.

## Lower bound for regular λ

Let α be an infinite ordinal with α<logλ. Suppose the Seeker has a strategy for G_α(Y,B(λ)). For every δ∈S₀ choose increasing x_δ cofinal in δ and play the actual membership answers of x_δ against the strategy. There are at most 2^{|α|}<λ final answer histories, and the nonstationary ideal is λ-complete; therefore a stationary subset of S₀ has one common history h. All queries U_β along this history are now fixed.

For each positive answer β and each of these x_δ choose a finite basic cylinder around x_δ contained in U_β, and record its prefix length n_δ(β)∈ω. There are at most ω^{|α|}=2^{|α|}<λ possible length assignments. Thin to a stationary subset with one assignment (n_β) constant. For each positive β define the clopen set V_β consisting of all points whose length-n_β cylinder is wholly contained in U_β; it is a union of length-n_β cylinders, as is its complement. For negative answers use the closed complements of U_β. Let C be the intersection of all these clopen/closed conditions together with the closed condition of strict increase between successive coordinates. Then C is closed, lies in the terminal outcome for history h, and contains all the chosen x_δ for a stationary subset of S₀.

By the closed-set lemma some club D has the property that every δ∈D∩E^λ_ω admits an increasing cofinal sequence in C. Pick δ∈D∩S₁; the resulting sequence is not in Y, while the original stationary witnesses in C lie in Y. The history h therefore has a mixed outcome. The alleged strategy does not win. It follows that sm(B(λ))≥logλ whenever logλ>ω; the finite lower bound below supplies the remaining case.

## Reduction to arbitrary κ and small cardinals

For every κ≥2, B(κ) contains the closed subspace B(2). This subspace has a dense co-dense subset (for instance the eventually zero binary sequences). No finite Seeker strategy can decide that target: at each step the Hider chooses a side containing a nonempty open subspace of the current nonempty open set, and after finitely many moves the remaining open set meets both colors. Monotonicity of the worst-case membership number under subspaces follows by restricting any outer-space strategy for the subset target to the subspace. Hence sm(B(κ))≥ω.

For any infinite ordinal α<logκ, let λ=(2^{|α|})^+≤κ. Then λ is an uncountable regular cardinal and 2^{|α|}<λ, so α<logλ. The preceding construction gives a target on the closed copy B(λ)⊆B(κ) defeating every strategy of length α there. Monotonicity implies sm(B(κ))>α. This proves the lower bound max(ω,logκ) for all κ≥2. When κ=0 or 1, B(κ) has at most one point and no moves are necessary. Together with the upper bound this proves the theorem. ∎

The stationary splitting theorem, stationarity/club machinery, and the source's established metric separation value are credited as standard inputs. This answers the full source Problem 7.4, not merely its earlier special cardinal subcases. Actual WRS broad catalogs contain results on the source's other problems, not P7.4; actual TR directory and precise public searches found no direct previous answer. Candidate paper proof pending outside review; not Lean checked.
