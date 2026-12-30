# A prime object among all idempotent semigroups

**Candidate complete affirmative answer to Question 5.1** of George M. Bergman, [*On semigroups that are prime in the sense of Tarski, and groups prime in that sense or in the sense of Rhodes*, author's PDF p.9](https://math.berkeley.edu/~gbergman/papers/prime_semigps.pdf#page=9), [Communications in Algebra 54 (2026), DOI 10.1080/00927872.2025.2578211](https://doi.org/10.1080/00927872.2025.2578211). We show the two-element meet band is Tarski-prime in the category of all nonempty idempotent semigroups, including infinite ones; no cancellation or unit assumptions on the factors.

Let E={0,1} under minimum. Suppose S,T are bands and S×T≅E×U. Transport the map on E×U that replaces the E-coordinate by 0 to an endomorphism σ on S×T, and transport projection to E to a homomorphism φ:S×T→E. Then σ is an idempotent central multiplier:
```
σ(x)y=xσ(y)=σ(xy),    σ²=σ.
```
The fixed-point set of σ is exactly φ^{-1}(0), and every fixed point has exactly two preimages.

Recall that action equivalence (agreement of both left and right multiplication) is equality in any band: if x and y are action equivalent, then x=x²=xy=y²=y. For arbitrary s,u∈S and t,v∈T, the multiplier identities give
```
pr_S σ(s,t)·u=s·pr_S σ(u,v),
u·pr_S σ(s,t)=pr_S σ(u,v)·s.
```
Fixing v, these show for fixed s that the S-coordinate of σ(s,t) has the same left and right products for every t. By the observation for bands it is independent of t. The symmetric argument applies to the T-coordinate. Thus σ(s,t)=(a(s),b(t)) for maps a:S→S and b:T→T. Since σ is an endomorphism and idempotent, both maps are idempotent endomorphisms.

For x∈Fix(a) and y∈Fix(b), the fiber of σ over (x,y) is a^{-1}(x)×b^{-1}(y), and has two elements. Both fixed sets are nonempty because the respective maps are idempotent on nonempty sets. Consequently one of the maps has every fixed-point fiber of size two, and the other has every fixed-point fiber of size one: fix a point of one fixed set and vary the other. Relabel the factors so a has the two-element fibers and b the one-element fibers. Since idempotent maps hit only fixed points and each b-fiber already contains its fixed point, b=id.

Therefore φ(s,t)=0 iff a(s)=s, independently of t. Define α:S→E by this condition. Since φ is a homomorphism and t can be fixed at an idempotent of the band T, α is a meet homomorphism. Each fiber a^{-1}(x) has exactly two points, one of which is the fixed point x itself and one of which is not fixed. Consequently
```
S → E×Fix(a),   s ↦ (α(s),a(s))
```
is a bijection. It is a semigroup homomorphism, since α and a are homomorphisms; Fix(a) is a subsemigroup. It exhibits E as a direct factor of S. Thus E is prime in the category of bands. This solves Q5.1 affirmatively even with arbitrary infinite factors.

## Source and prior-answer audit

The question is explicitly asked in the current journal version and author's PDF. The older finite-band unique-factorization/refinement result (McKenzie, 1972, [DOI 10.1007/BF02945043](https://doi.org/10.1007/BF02945043), also discussed in a 2010 UCT thesis) is relevant for finite bands, not the arbitrary infinite-factor case above. Known Rhodes primeness and subdirect irreducibility of the two-element semilattice are different concepts and do not themselves establish this direct-factor assertion. Targeted searches of old semigroup/band direct-decomposition literature, exact question number, source and author, and the actual WRS, IIS, TR, Transoperability, Luminary indexes did not reveal the all-bands direct-factor result; a public problem description still lists it as open. The finite-band prior is explicitly credited. The check is bounded, external review pending.
