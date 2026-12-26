# Joint representation of upper and lower asymptotic-density convergence degrees

Source: Paolo Leonetti, [Representation of Degrees of Convergence by Nonadditive Measures](https://arxiv.org/abs/2612.39853), §1.4, asks for the joint representation outside the uncountable compact case already solved in Theorem 1.8. We give the complete criterion for every metric space, using its elementary empirical-measure realization lemma.

For a sequence (x_n) in X, write
\[
 D^+(x)=\inf_{r>0}\limsup_{N\to\infty}\frac1N|\{n<N:x_n\in B(x,r)\}|,\qquad
 D^-(x)=\inf_{r>0}\liminf_{N\to\infty}\frac1N|\{n<N:x_n\in B(x,r)\}|.
\]
Nonnegative sums over X mean suprema of sums over finite subsets.

**Theorem.** Let X be a metric space with at least two points and f,g:X→[0,1]. Put h=f−g, s=Σ_x g(x), and T=1−s. A single sequence satisfies D^+=f and D^−=g if and only if:
* s≤1 and 0≤h(x)≤T for all x;
* h is upper semicontinuous and its positive support {h>0} is separable;
* if X is countable and compact, then for every x∈X, Σ_{y≠x}h(y)≥T.

In the uncountable compact case the support is automatically separable, and the criterion recovers the source's Theorem 1.8. For a singleton space both degrees are necessarily identically 1.

## Necessity

The finite disjoint-ball argument gives Σg≤1: take sufficiently small mutually disjoint balls around arbitrary finitely many distinct points; the lower density of each is at least the corresponding g. The same argument with one upper density and all remaining lower densities gives f(x)+Σ_{y≠x}g(y)≤1, hence h≤T, while f≥g by definition.

To show h upper semicontinuous, fix x and ε>0, choose a ball B(x,r) whose upper density is at most f(x)+ε. For any distinct y∈B(x,r/2), take disjoint small balls around x and y contained in B(x,r). Their lower and upper densities, respectively, give g(x)+f(y)≤f(x)+ε by the inequality for a limsup plus a liminf. Consequently h(y)≤f(y)≤h(x)+ε. This proves upper semicontinuity. The positive support of h is a subspace of the closure of the countable range of (x_n), which is separable metrizable; hence that support is separable.

If X is countable compact, let C be the nonempty family of weak accumulation points of the probability empirical measures. The source's compact-space identity (13) holds on any compact metric space, regardless of cardinality: it follows from Portmanteau and decreasing balls. It yields g(x)=inf_{μ∈C}μ{x}, f(x)=sup_{μ∈C}μ{x}. The latter identity follows from weak compactness and upper semicontinuity of evaluation on closed balls, as in the source; the lower identity follows by exchanging two infima and continuity from above. Put G=Σ_x g(x)δ_x, a finite atomic measure. Every μ−G is a positive measure of total mass T, with atom at y at most h(y), and inf_{μ∈C}(μ−G){x}=0. Since X is countable, total mass is the sum of singleton masses; for each x,
\[
 T-(\mu-G)\{x\}\le\sum_{y\ne x}h(y).
\]
Taking the supremum over μ yields the last condition.

## Reduction for sufficiency

Use the original Theorem 1.8 for uncountable compact X. In the remaining cases we construct a sequence of finite positive measures λ_j of mass T with
\[
 \inf_{r>0}\limsup_j\lambda_j(B(x,r))=h(x),\qquad
 \inf_{r>0}\liminf_j\lambda_j(B(x,r))=0.                       \tag{1}
\]
Adding the fixed G yields both desired local degrees because G(B(x,r))→g(x). Approximate G+λ_j in total variation by finitely supported probability measures ν_j with error ≤1/j (redistribute the omitted mass of G onto one point). The source's Lemma 2.1 supplies a single sequence with upper density of visits to every A⊂X equal to limsup_j ν_j(A). Applying the same identity to complements gives the lower density equal to liminf_j ν_j(A). Thus (1) suffices. If T=0 use λ_j=0.

## Noncompact metric case

Choose an escaping sequence z_j, meaning no subsequence converges in X; this is possible by noncompactness of a metric space. For each x some small ball eventually misses z_j, otherwise one could choose a subsequence converging to x.

For each rational q>0 choose a countable dense subset of the superlevel set {h≥q}; the sets are separable because the positive support is a separable metric space and each subspace is again separable. Enumerate the union in a target list y_j that repeats every chosen point infinitely often, if nonempty. Define
\[
\lambda_{2j}=h(y_j)\delta_{y_j}+(T-h(y_j))\delta_{z_j},
\qquad \lambda_{2j+1}=T\delta_{z_j}.
\]
If the support is empty, just use the escaping measures. The odd measures give the lower equality in (1). For sufficiently small balls around any x the escaping points eventually contribute nothing, and the other mass there is at most sup_B h; letting radius decrease proves the upper bound by upper semicontinuity. For q<h(x) and any ball around x, some chosen point of {h≥q} lies inside it and is repeated infinitely often. This gives limsup≥q and then equality for x. Thus this case needs no additional restriction.

## Countable compact metric case

First suppose H=Σ_y h(y)δ_y has finite total mass. The required outside-sum condition and h(x)≤T ensure that for each x there exists a measure λ_x^+≤H of mass T with atom h(x) at x, and a measure λ_x^-≤H of mass T with zero atom there. Indeed allocate the desired mass among the countably many other atoms within their available capacities; their total capacity is at least T. All these choices are atomic. Repeat both measures for each x infinitely often in a countable sequence. Each is dominated by H, so limsup_j λ_j(B(x,r))≤H(B(x,r)), tending to h(x); repeated λ_x^+ provides the reverse inequality. Repeated λ_x^- gives liminf≤λ_x^-(B(x,r)) tending to zero. This proves (1).

If Σ h=∞, choose finite F⊂X with Σ_{p∈F}h(p)≥2T and a positive δ with the balls B(p,δ), p∈F, disjoint. For each target y∈X, choose
\[
\lambda_y^+=h(y)\delta_y+r_y ,
\]
where r_y is a measure of mass T−h(y) supported on F, with atom at p bounded by h(p), and excludes p if y∈B(p,δ). There is at most one excluded p, with h(p)≤T, so the remaining capacity is at least T. Also choose, for each p∈F, a measure λ_p^- supported on F\\{p}, with mass T and atoms bounded by h. Such measures exist by the same capacity argument. Repeat each of these countably many measures infinitely often.

For x∉F every sufficiently small ball around x misses F; the upper bound is sup_B h and the lower equality follows using any λ_p^-. For x∈F take a small ball around x that contains no other member of F and lies in B(x,δ). If y lies inside that ball then r_y excludes x, so λ_y^+ gives at most sup_B h. If y lies outside, the only contribution is r_y{x}≤h(x). The λ_p^- have the same upper bound. Thus upper semicontinuity gives the needed upper ≤h(x), and repeated λ_x^+ attains ≥h(x). Repeated λ_x^- if x∈F attains zero mass in this ball. This completes (1) in all cases and proves the theorem.

The extra countable-compact inequality is sharp, not merely Σh≥T: the residual mass must be able to avoid every specified point as well as realize its maximum. The statement treats exactly the remaining joint upper/lower asymptotic-density problem, not other simultaneous capacity representations.

Status: full independent proof using the source's established Lemma 2.1 and compact identities. Searches by source ID/title and alternate preprint mirror, WRS full index, and relevant research archives found no matching prior solution. External review pending.
