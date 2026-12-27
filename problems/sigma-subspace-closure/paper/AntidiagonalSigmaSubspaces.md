# Sigma-subspaces need not be norm closed or strongly sigma-closed

Candidate negative answers to the questions in Fritz et al., [*Categories of abstract and noncommutative measurable spaces*, arXiv:2504.13708v2](https://arxiv.org/pdf/2504.13708v2#page=23), after Definition 3.1.11 (p.23) and after Definition 3.5.11/Remark 3.5.12 (p.39). All examples take place in the commutative von Neumann algebra B=ℓ∞(N)⊕ℓ∞(N).

## 1. A sigma-subspace which is not norm closed

Let V₀={(f,−f): f∈c₀₀(N)}. It is a complex linear *-subspace of B. Its only positive element is zero, because both f and −f would have to be nonnegative. If an increasing self-adjoint sequence lies in V₀, each successive difference is a positive member of V₀, so the sequence is constant. This verifies precisely the source Definition 3.1.11(i), namely closure under increasing sequential suprema existing in the ambient algebra. But V₀ is not norm closed: finite truncations of the real sequence (1/k)_{k≥1}, with opposite second coordinate, converge uniformly to a pair outside V₀. Thus the first question has a negative answer.

The source Fact 3.5.10(ii) and Remark 3.5.12(i) say that strong sigma-subspaces must be norm closed; V₀ consequently also gives a basic negative answer to the second general question. We prove a stronger, nonvacuous variant next.

## 2. Unital, norm-closed counterexample to strong sigma-closure

Put V={(c·1+f,c·1−f): c∈C, f∈c₀(N)}. This linear *-subspace contains the unit of B. It is norm closed: the scalar c is recovered as half the sum of the two components (a constant sequence), and f as their half difference, so norm convergence gives convergence of c and f within their respective closed spaces.

For an increasing self-adjoint sequence a_n=(c_n·1+f_n,c_n·1−f_n) in V with supremum in B, the two coordinate inequalities give

c_m−c_n≥0,  ||f_m−f_n||∞≤c_m−c_n  (m≥n).

The scalar sequence is bounded above because the ambient increasing sequence is order bounded above, and c_n lies between its initial value and an upper bound on both coordinates. Thus c_n converges, and the f_n are norm Cauchy in c₀. The sequence a_n converges in norm to a member of V, which is its ambient order supremum. Therefore V is a sigma-subspace, including all the requirements of Definition 3.1.11.

Let e_n be the characteristic function of {1,…,n} in ℓ∞. Then a_n=(e_n,−e_n)∈V and a_n=b_n−d_n with b_n=(e_n,0) increasing to (1,0), and d_n=(0,e_n) increasing to (0,1). In the source's order-limit definition (3.5.5), both increasing decompositions are in B, so Lim a_n=(1,−1). This point is not in V: the two components force c=0 and f=1, which fails f∈c₀. Hence even unital norm-closed sigma-subspaces need not be strongly sigma-closed. ∎

## 3. The separately mentioned sigma-injection case

Neither V₀ nor V is a C*-subalgebra, and the general question whether images of sigma-injections of sigma-C*-algebras are strongly sigma-closed is not answered.

Two positive special cases can be isolated. If the ambient algebra B is commutative and A⊆B is a sigma-closed C*-subalgebra, an ambient order-convergent self-adjoint sequence a_n=b_n−d_n in A has bounded total variation: the ambient increasing decomposition implies |a_{n+1}−a_n|≤(b_{n+1}−b_n)+(d_{n+1}−d_n). Positive and negative parts of differences belong to A by its C*-functional calculus, so their partial sums are bounded increasing sequences in A. Sigma-closure of A now supplies both limits in A and their difference is the ambient order limit by the source's uniqueness. Real and imaginary parts give the general order-convergent case.

Likewise, if B=B(H) for separable H, a sigma-closed unital C*-subalgebra of B is monotone net-closed: for each bounded increasing positive net choose successively indices approximating its supremum on a fixed countable dense set of vectors, obtaining an increasing sequence with the same supremum. By the standard monotone closure theorem for operator algebras A is a von Neumann algebra and hence strongly closed. Ambient order limits are strong-operator limits of the two increasing components and consequently belong to A. The general noncommutative sigma-injection question remains open.

**Audit:** v2 dated 2026-01-27 explicitly identifies the lack of counterexample after Definition 3.1.11 and the strong question on p.39. WRS full 19,716 answers/13,537 papers, actual TR full directory, repository ledgers and exact public searches found no direct prior examples. The independent EmergentMind listing still marks strong sigma-closedness open. We conservatively count only one source problem (norm-closure counterexample), since its failure already implies the unrestricted strong version fails; §2 and §3 are substantive supplements, not independent solved count. Candidate proof pending outside review; not Lean verified.
