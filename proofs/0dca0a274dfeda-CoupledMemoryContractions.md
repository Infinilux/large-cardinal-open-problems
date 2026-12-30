# Coupled and tupled maximum-type contractions with memory

Sources: Çevik, [Vector metrics II, Problem 7.2](https://arxiv.org/abs/2612.38010); Çevik and Özeken, [Coupled fixed point results for new classes of functions on ordered vector metric space](https://doi.org/10.1007/s10474-024-01393-3) (2024). The following unified theorem combines a finite tuple space with maximum-type finite-memory contraction; it covers signed monotonicity and comparability-preserving conditions, with an explicit scalarization test. We spell out the extra hypotheses for nonlinear controls and uniqueness instead of assuming that every shift inequality alone preserves diagonal comparability.

Let E be an Archimedean pre-Riesz space and (X,d) a sequentially complete E-valued vector metric space, in the order-bound sense of Vector metrics II. Let Y=X^m with D(x,y)=Σ_i d(x_i,y_i). It is complete: each coordinate of a Cauchy sequence is Cauchy and converges, and the sum of their finitely many decreasing null bounds is again decreasing to zero (by successively taking infima in each summand). Let R be a reflexive symmetric relation on Y. For a tuple of signs, R can be comparability in the corresponding signed product order.

## Maximum-type memory theorem

Let p≥1, F:Y^p→Y, and φ:E_+→E_+ be monotone, φ(0)=0, and continuous at zero in the sense b_j↓0 implies φ(b_j)↓0. Suppose that whenever a_0 R a_1 R ... R a_p,

* F(a_0,...,a_{p−1}) R F(a_1,...,a_p);
* if w≥D(a_i,a_{i+1}) for each i, then D(F(a_0,...,a_{p−1}),F(a_1,...,a_p))≤φ(w).

Take z_0,...,z_p=F(z_0,...,z_{p−1}) with adjacent R and distances bounded by w, where φ(w)≤w. Suppose the increasing partial sums of Σ_{j≥0}φ^j(w) have a supremum S in E, and put τ_l=S−Σ_{j<l}φ^j(w). Then τ_l↓0. Define z_{n+p}=F(z_n,...,z_{n+p−1}).

**Claim.** The orbit converges, with D(z_n,z*)≤pτ_{floor(n/p)}. Its limit satisfies G(z*)=z*, where G(z)=F(z,...,z), if either F is sequentially continuous or z_j R z* for infinitely many j.

The first p successive distances are at most w. Induction using the shift inequality gives e_n=D(z_n,z_{n+1})≤φ^{floor(n/p)}(w): for n≥p the previous p distances have indices n−p,...,n−1, whose block bounds are at most φ^{floor(n/p)−1}(w), since the iterates of w decrease. Adjacent R is preserved by the same induction. The triangle inequality thus bounds every later distance by pτ_{floor(n/p)}. Completeness gives z*, and taking the limit in this bound is valid by the triangle inequality and an order-null convergence bound.

Continuity gives G(z*)=z*. For the alternative, let j tend to infinity along z_j R z*, and n=j−p+1. Starting at the lag tuple (z_n,...,z_j), append z* p times using successive shifts. All intermediate concatenated chains are R-chains and their adjacent distances are at most b_n=pτ_{floor(n/p)}. Consequently D(z_{n+p},G(z*))≤pφ(b_n)↓0. With z_{n+p}→z* this proves the claim.

**Uniqueness.** Assume additionally G preserves R and D(Gx,Gy)≤χ(D(x,y)) on R, where χ is monotone and χ^j(v)↓0 for every v≥0. If every pair of fixed points is connected by a finite R-chain, they coincide: each edge contracts under G^j with bound χ^j(D(edge)), and the finite sum decreases to zero while the endpoints remain fixed. The shift inequality alone implies a diagonal estimate with χ=pφ by shifting a constant x tuple into a constant y tuple along x R y, but one must check both the decay of pφ and preservation of R by G. For a stronger all-comparable-lag-list estimate with bound φ(w), χ=φ suffices. It is not necessary to suppose R is transitive.

## Coupled conditions and signed k-tuples

For m=2 let G(x,y)=(T(x,y),T(y,x)). Mixed monotone T gives order preservation for the (+,−) product; second-type mixed monotone gives order reversal in that product. Both preserve comparability. Increasing and decreasing double-monotone T give respectively preservation and reversal for the (+,+) product. For nonmonotone T take the actual hypothesis that G sends comparable pairs to comparable pairs. In every case coordinate swapping respects comparability (possibly reversing the direction), and the coordinate inequalities d(T(x,y),T(u,v))≤(λ/2)D((x,y),(u,v)) for comparable pairs add to D(Ga,Gb)≤λD(a,b). Taking p=1, φ=λ id gives the coupled theorems with initial z_0 R G(z_0). The common upper or lower bound uniqueness condition gives a chain of length at most two. If the initial condition, coordinate sign conventions or comparison direction are reversed, the symmetric relation still works.

For arbitrary m, let each output coordinate of F be an m-coordinate update, possibly with its specified coordinate permutation and signs, depending on p lag tuples. Require that the resulting product update obey the stated shift-comparability condition and that each output distance is ≤φ(w)/m for every common bound w on the adjacent input tuple distances. Summing proves the same theorem. This gives a uniform construction of the tupled and coupled finite-memory version of maximum-type control. The comparability condition must be checked for the chosen permutations; it is not automatic for arbitrary permutations.

For the original p=1 linear contraction, a coordinatewise limit comparability subsequence condition suffices even if the subsequences differ between coordinates: along each coordinate, take a finite segment of the orbit from index n to a later index j_i at which that coordinate is comparable to its limit, then append the limit. Each consecutive pair is comparable and the total coordinate length of this chain is at most 2τ_n. In the product, change one coordinate at a time along these chains, keeping the other coordinates fixed. Each edge is a signed-product comparable pair and the total D-length is at most 2mτ_n. The diagonal nonexpansive bound gives D(Gz_n,Gz*)≤2mτ_n→0. Thus no synchronization of the separate coordinate subsequences is needed. For genuine memory, the same argument is available with an all-comparable-lag-list nonexpansive bound on F, whereas the shift-only version uses the product-level condition in the theorem.

## Scalarizable regime

For u∈E_+, define the extended metric ρ_u(x,y)=inf{c≥0:D(x,y)≤cu}. Archimedeanness guarantees that a finite infimum is attained and zero distance implies equality. On each finite-distance component the metric is complete: a ρ_u-Cauchy sequence is order-Cauchy with scalar multiples of u as bounds; after passing to its order limit, the same distance estimates hold by the triangle inequality and the decreasing null convergence bounds.

The precise ray bound for reducing the maximum-type control to a scalar λ-contraction is
```
φ(cu) ≤ λ c u  for all c≥0, with some constant λ<1.
```
Equivalently, the supremum over c>0 of the u-gauge of φ(cu)/c must be <1. This is the uniform test on the **control**, not a necessary condition on a particular F that might satisfy a better estimate. On a comparable chain in the component, take c=max_i ρ_u(a_i,a_{i+1}); the output shift distance is at most λc in ρ_u. If the initial p distances lie in that component, all orbit distances do too. With unrestricted comparability or a component chain connecting the relevant lag tuples, the corresponding updates stay in the same component. For general R do not claim F maps every point of a metric component into itself without such connectivity. On the actual orbit and its comparable limit the block contraction gives geometric scalar convergence bounds λ^{floor(n/p)}. If u is an order unit no infinite-distance pairs occur.

The scalar test is automatic for φ(v)=λv on every ray; this recovers each signed linear coupled and tupled case. With only the diagonal estimate pφ, scalar uniqueness by that estimate needs pλ<1 plus the R-chain hypothesis; with the stronger diagonal control φ, λ<1 suffices. In the nonlinear case the ray test characterizes when this uniform scalar-control reduction applies, while the vector theorem can still apply if it fails. For example the nonlinear control θ(t)=t/(1+√t)^2 on positive real coordinates has summable iterates but θ(cu)/(cu)→1 at any nonzero coordinate as c↓0, so no nonzero u passes the uniform strict scalar ray test.

This is an explicit combination for the product comparability formulation of Problem 7.2. External review and formalization pending; it does not assert that weaker, differently formulated memory conditions are equivalent.
