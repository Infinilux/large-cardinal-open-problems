# Joint representation of upper and lower degrees of convergence on arbitrary metric spaces

**Status:** complete paper proof candidate, independently mathematically reviewed. External peer review and Lean formalization pending.

Source: Paolo Leonetti, *Representation of Degrees of Convergence by Nonadditive Measures*, arXiv:2612.39853, §1.4 (PDF p. 10), which asks for a general-metric-space counterpart of Theorem 1.8. We use its Lemma 2.2 and equation (13); these concern ordinary initial-segment asymptotic densities, not Banach densities.

## Theorem

Let X be a nonempty metric space and f,g:X→[0,1]. Define the upper and lower degrees of convergence of a sequence (x_n) using the upper and lower asymptotic densities of {n:d(x_n,x)<ε}, followed by the infimum over ε>0.

There exists a single sequence in X with upper degree f and lower degree g if and only if all of the following hold:

1. s=Σ_{x∈X}g(x)≤1, where the sum is the supremum over finite subsets.
2. 0≤f(x)−g(x)≤1−s for every x, and f−g is upper semicontinuous.
3. {x:f(x)>0} is separable.
4. If X is countable compact and s<1, then, writing h=(f−g)/(1−s), one has Σ_{y≠x}h(y)≥1 for each x∈X.

For s=1, condition 2 forces f=g, and condition 4 is vacuous. In particular conditions 1–3 suffice for every noncompact metric space and every uncountable compact metric space. For finite X the additional condition is the explicit finite sum inequality. For singleton X these conditions force f=g=1.

## 1. Reduction to a compact space

For compact metric K and a sequence in K, let C be the nonempty compact set of subsequential weak limits of empirical probability measures. The upper degree at x equals sup_{μ∈C}μ({x}), and the lower degree equals inf_{μ∈C}μ({x}), by the source's equation (13), proved via the Portmanteau inequalities for balls. Conversely, its Lemma 2.2 realizes any nonempty compact convex family C of probabilities on K as precisely the empirical weak cluster family.

We will repeatedly use the following closure fact. If for every x in a specified subset and ε>0 there is an open neighborhood O_x in K such that every generator ν satisfies ν(O_x)≤h(x)+ε, then every probability in their weakly closed convex hull has mass at {x} at most h(x). The neighborhood bound extends to convex combinations by linearity and to their weak limits by the lower semicontinuity of mass of an open set (Portmanteau). Let ε tend to zero. In particular this avoids the incorrect assertion that upper bounds on individual atom masses automatically persist under weak limits.

A closed separable metric subspace Z embeds homeomorphically into the Hilbert cube; let K be the closure of its image. If Z is noncompact, then K\Z is nonempty. A sequence in K can be replaced term by term with points of Z at distance at most 1/(n+1) in K. Uniform continuity of continuous functions on K and Cesàro averaging show that its empirical weak cluster family is unchanged. At points of Z the degree computed in K equals the degree computed in X: both use cofinal neighborhood bases in the subspace Z and all terms of the replacement sequence lie in Z. At points outside Z the degree is zero since Z is closed in X.

## 2. Necessity

Given a witnessing sequence, take Z to be the closure of its range in X. This is closed and separable; hence the positive upper-degree support is separable (metric separability is hereditary). Compactify Z as above. Formula (13) supplies a compact family C on K with the prescribed sup and inf atom masses on Z.

The finite sums of g are at most 1, since every μ∈C dominates Q=Σ_{x∈Z}g(x)δ_x. (The sum is countably supported.) If s=1 every μ equals Q and f=g. Otherwise set r=1−s and D={(μ−Q)/r:μ∈C}. This is a compact nonempty family of probabilities. On Z its upper atom envelope is h=(f−g)/r; its lower atom envelope is zero.

The upper atom envelope of any compact family on K is upper semicontinuous, e.g. by the compact-family ball identity (14) in the source, or by taking weakly convergent maximizing measures and using Portmanteau on closed neighborhoods. Thus h is upper semicontinuous on Z and by zero extension also on X because Z is closed. It is between 0 and 1.

If X is countable compact, choose directly K=X in this argument. Every probability is the sum of its atom masses. For each x and ε>0 some ν∈D has ν({x})<ε, since the infimum is zero. Therefore Σ_{y≠x}h(y)≥Σ_{y≠x}ν({y})>1−ε. Let ε→0, giving condition 4.

## 3. Sufficiency: countable compact X

If s=1 the singleton weak cluster family {Q} suffices. Assume s<1. It is enough to construct a compact convex family D of probabilities on X with sup atom envelope h and inf atom envelope zero, then use C=Q+rD.

### Finite total residual capacity

Suppose Σh<∞. Let D consist of all probabilities p with p({x})≤h(x) at every x. For fixed x and ε>0 choose a finite F containing x with Σ_{y∉F}h(y)<ε. A neighborhood O_x avoiding F\{x} has p(O_x)≤h(x)+ε uniformly for p∈D. The closure fact proves D weakly closed, hence compact; convexity is immediate.

Since Σ_{y≠x}h(y)≥1, one can distribute an arbitrary prescribed amount m∈[0,1] among y≠x subject to capacity h(y) (enumerate those points and at each step allocate the minimum of the remaining amount and capacity). With m=1, the result has zero mass at x. With m=1−h(x), put h(x) at x. This proves nonemptiness and attains both required atom extrema.

### Infinite total residual capacity

Suppose Σh=∞. Select disjoint finite sets F_0,F_1 with Σ_{y∈F_i}h(y)≥1 for i=0,1. Their distance Δ is strictly positive. Choose δ=Δ/3. For each η choose i(η)∈{0,1} so dist(η,F_{i(η)})≥δ; otherwise triangle inequality would contradict the distance Δ.

Let ν_η be a probability with atom h(η) at η and its remaining mass 1−h(η) distributed on F_{i(η)} within the caps h. Also choose reservoir-only probabilities ρ_i on F_i obeying these caps. Define D to be the weakly closed convex hull of {ν_η:η∈X}∪{ρ_0,ρ_1}. It is compact and convex. For any x and ε>0 take O_x sufficiently small that h(η)≤h(x)+ε on O_x, its diameter is less than δ, and it excludes all points of F_0∪F_1 other than possibly x. In each ν_η, the moving atom η and any reservoir point cannot both belong to O_x by the positive separation. Thus ν_η(O_x)≤h(x)+ε; the same holds for each ρ_i. The closure fact establishes the atom cap. The generator ν_x attains h(x), while for each x at least one reservoir-only probability has zero mass at x because the reservoirs are disjoint. This completes the countable compact case.

## 4. Sufficiency: noncompact X

The countably supported Q is defined as above. Choose a countable dense subset of {f>0}. Choose also a sequence in X having no convergent subsequence in X, which exists because a metric space is compact iff sequentially compact. Let Z be the closure of the union of these two countable sets, adding support(Q) if necessary. Then Z is separable, closed, contains {f>0}, and is noncompact (the escaping sequence has no convergent subsequence). In a compact metric compactification K of Z choose b∈K\Z.

If s=1 use the singleton family {Q} on K. Otherwise h is upper semicontinuous and bounded by 1 on Z. Make the residual family D the weakly closed convex hull of δ_b together with

ν_η=h(η)δ_η+(1−h(η))δ_b,   η∈Z.

For x∈Z and ε>0 choose a K-open neighborhood avoiding b whose trace on Z is small enough that h≤h(x)+ε. Then each generator has neighborhood mass at most h(x)+ε. The closure fact bounds every member's atom at x by h(x). The generator ν_x attains h(x); δ_b attains zero. Thus C=Q+rD has the desired upper and lower atom envelopes on Z. By Lemma 2.2 realize C on K and approximate the sequence by Z as in §1. No mass that escapes to b creates a positive degree outside Z. The replaced sequence on X realizes f,g at every point.

## 5. Sufficiency: uncountable compact X

Here the source's Theorem 1.8 already proves exactly the required result under conditions 1 and 2. A compact metric space is separable, so condition 3 is automatic. Alternatively use any nonatomic probability on X as reservoir: the probabilities h(η)δ_η+(1−h(η))P_0 and P_0, passed to their weakly closed convex hull, realize h and zero via the same closure argument, since P_0(O_x) tends to zero with the neighborhood. Add Q and apply Lemma 2.2.

Together the cases prove the complete arbitrary-metric-space joint representation criterion. This addresses the explicit open extension in §1.4, not a claim about the authors' other results or research priority.
