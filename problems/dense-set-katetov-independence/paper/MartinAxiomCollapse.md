# The independence of dense-set dependence in the Katětov order

**Candidate paper proof for Hu–Luo, [Dense-set dependence in the Katětov order for uncountable coordinate ideals, Question 7.1](https://arxiv.org/html/2608.02686v1#S7), 3 August 2026.** Their Theorem 1.1 establishes strictly different coordinate ideals from nested countable dense sets under CH. We give the opposite conclusion under MA_{ℵ₁}(σ-centered), equivalently p>ℵ₁. Together with their theorem this proves relative independence over ZFC. Question 7.2 about a greatest lower bound in the whole Katětov order is not answered.

## The retraction theorem

Let {X_α: α∈A} be countably infinite compact metrizable spaces each having dense isolated points, with |A|≤ℵ₁. For each α let I_α consist of subsets of X_α with finite derived set. For any countable dense D in X=∏ X_α put

$$J_D=\{B\subseteq D:\ \forall\alpha\in A,\ (\pi_\alpha[B])'\text{ is finite}\}.$$

Assume MA_{ℵ₁}(σ-centered). Then for any two countable dense sets D and E, J_D≡_K J_E. More precisely, if D⊆D*, there is a retraction r:D*→D satisfying for every B⊆D and α∈A,

$$(\pi_\alpha[r^{-1}[B]])'\subseteq(\pi_\alpha[B])'.$$

### Proof

The easy Katětov direction J_{D*}≤_K J_D is given by inclusion. For the other direction write D*\D={e_m:m<ω} with no repetitions, treating a finite difference by any retraction (adding finitely many points leaves a derived set unchanged). Choose a compatible metric d_α on each X_α and let O_α be the dense set of its isolated points.

Use the forcing of pairs (s,F) where s is a finite sequence in D and F is a finite subset of A×ω. To extend (s,F) to (t,G), require s⊆t, F⊆G, and for all |s|≤m<|t| and (α,k)∈F require

$$t(m)(\alpha)\in O_\alpha,\qquad
d_\alpha(t(m)(\alpha),e_m(\alpha))<2^{-k}.$$

This is a partial order; transitivity follows from the inclusion of F in G. Conditions with the same stem s form a centered set, since one can take the union of finitely many constraints without changing s. There are only countably many possible stems. The sets requiring an arbitrary given constraint (α,k) to be included are dense. So are the sets requiring the length to exceed any specified integer: for every new position, the finitely many coordinate requirements can be met simultaneously by choosing isolated points inside the corresponding metric neighborhoods (using the smallest requested radius on a coordinate). Each isolated point is open as a singleton, so the resulting cylinder intersects D by product density. No separability of the full product beyond the supplied D is used.

Apply MA_{ℵ₁}(σ-centered) to the at most ℵ₁ dense sets. The union of the stems is a function t:ω→D. For each α and k, all but finitely many m satisfy the displayed requirements. Set r(e_m)=t(m), and r(x)=x for x∈D. Thus for each α, the α-coordinates of t(m) are eventually isolated and

$$d_\alpha(t(m)(\alpha),e_m(\alpha))\longrightarrow0.$$

Fix B⊆D and α. If z is a limit point of π_α[r^{-1}[B]], choose distinct points of this projected set converging to z. If infinitely many are supplied by B itself, z is a limit point of π_α[B]. Otherwise pass to points supplied by different e_m with r(e_m)∈B; the distinct coordinates allow a subsequence with m→∞. Their images' coordinates converge to z by the metric estimate. Importantly, z is nonisolated in X_α, whereas the image coordinates are eventually isolated, so the image coordinates are eventually different from z. A sequence converging to z, with every term different from z, implies z is in the derived set of the image set. This last use of isolated points prevents the otherwise possible failure in which all the image coordinates equal the limit itself. The displayed derived-set inclusion follows. In particular small B has small preimage, proving the reverse Katětov reduction.

For arbitrary D,E, apply the assertion twice using D∪E as the larger dense set. ∎

## Application to the original question

The source uses X_α=ω^α+1 for countable α≥2, with the order topology. These spaces are compact metrizable and their isolated points are dense. By the source's Lemma 2.1, conv_α is precisely the family of sets with finite derived set. Thus the preceding J_D is exactly the original Conv(A,D).

Under MA_{ℵ₁}(σ-centered), for every uncountable A⊆[2,ω₁) all choices of countable dense sets are equivalent, even nested choices as in Theorem 1.1. This contradicts that theorem's conclusion whenever it is read for any A⊆[3,ω₁) of size ℵ₁. Under CH, the positive answer is the original Theorem 1.1. Both axioms are relatively consistent with ZFC; e.g. the usual finite-support ccc iteration yields MA with continuum>ℵ₁ from a suitable model of ZFC. Thus the conclusion of Theorem 1.1 is independent of ZFC relative to its consistency, giving a negative answer to the ZFC-provability question 7.1.

The same retraction theorem holds under MA_{|A|}(σ-centered) for larger index sets whenever the stated countable dense subsets exist. It does not exhibit the greatest lower bound in the entire Katětov order; no claim on Q7.2.

## Attribution and status

The CH direction, definition of coordinate ideals, finite-derived-set characterization and countably-many-active-coordinates absorption are from Hu–Luo. The reverse consistency construction above is an application of σ-centered Martin's axiom with isolated-coordinate approximation. It establishes all-coordinate absorption under that axiom. Candidate paper proof, not yet externally peer reviewed or Lean formalized.
