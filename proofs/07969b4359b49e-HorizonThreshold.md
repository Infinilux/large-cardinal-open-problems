# A finite-horizon covering variant that recovers the infinite density threshold

A constructive quantitative supplement to Kanellopoulos, [*Finite Pinwheel Covering*, arXiv:2607.28574v5, §6](https://arxiv.org/html/2607.28574v5#S6), [ISAAC 2026](https://doi.org/10.4230/LIPIcs.ISAAC.2026.45). The paper asks for an alternative finite model respecting the infinite density threshold, because its exact k-visits model has no upper threshold. We remove only the equal-visit-count constraint while preserving minimum gap constraints and the finite horizon. This is a separate variant, not a claim to solve the original exact-k-visits model.

For frequencies F=(f_1,...,f_n), a legal H-slot word fills each of H positions with a task and ensures any two consecutive occurrences of task i differ in position by at least f_i. Define D_H as the supremum of {0} together with densities Σ_i 1/f_i of instances admitting no H-slot word. The known infinite upper threshold from the source is
α*=Σ_{j≥0} 1/(2^j+1).
Then D_H increases to α*, and for H≥2
```
0≤α*−D_H <4/H.
```
A similar result holds for the closer length-kn model, in which every instance with n tasks is asked only for a legal word of length kn without prescribing the multiplicities. Write ρ_k for its upper threshold. For k≥2, if m is the largest positive integer with 2^m≤km,
```
0≤α*−ρ_k < 4/[k(m+1)] = O(1/(k log k)).
```

## Proof

Every infinitely schedulable instance has legal finite prefixes. Consequently the finite bad instances are a subset of the infinite bad instances, and D_H≤α*, with the bad sets increasing as H increases. Conversely an infinitely unschedulable instance has a finite alphabet and a finitely branching tree of its legal finite words. If all levels were nonempty König's lemma would give an infinite legal word. Thus the union of the finite bad sets equals the infinite bad set and the supremum converges to α*. The identical argument works for the length-kn model as k→∞, with n fixed for any given instance.

For quantitative lower bounds let B_m=(2,3,5,...,2^{m−1}+1). We prove that its maximum legal word length is exactly 2^m−1. When m=1 only a single occurrence can be scheduled. For m>1, delete all occurrences of the frequency-2 task; these cannot be adjacent, so the remaining word has length at least floor(H/2). Between consecutive retained positions there is at most one deleted position, so the position gap in the compressed word between any repeated task is at least ceil(f/2) whenever its original required spacing was f. The resulting word is legal for B_{m−1}, forcing floor(H/2)≤2^{m−1}−1. Therefore H≤2^m−1. To attain equality, place a maximum-length B_{m−1} word in the even positions and the frequency-2 task in all odd positions. Its repeated-task gaps double, so they meet each required frequency f of B_m, since 2ceil(f/2)≥f. The frequency-2 gaps are exactly two. This finishes induction.

For H≥2 choose m=floor(log₂ H); then B_m is a finite bad instance, so D_H≥Σ_{j=0}^{m−1}1/(2^j+1). The remaining infinite sum is less than 2^{1−m}≤4/H. For the length-kn variant choose m maximal with 2^m≤km. Since B_m has m tasks, it is bad at that horizon, and the same tail upper bound holds. Maximality gives 2^{m+1}>k(m+1) and m≥floor(log₂k), yielding the stated O(1/(k log k)) bound.

## Scope

The known exact infinite threshold is quoted from the paper's previous literature. We provide a finite alternate definition and explicit convergence rates; the exact-k-visits disconnection question for k≥3 and the strong-hardness conjectures remain open here. Because the original text calls this a future direction rather than a separate definite numbered problem, count this only as a complete quantitative supplement. The current arXiv and ISAAC source and actual WRS/TR/Trans/IIS/Diderot/math.distributed checks have not revealed the same quantitative statement, but the bounded search is not a priority guarantee.
