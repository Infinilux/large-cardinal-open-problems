# All computably enumerable preorders arise as membership and nonmembership consistency orders

**Candidate affirmative answers to Hamkins–Stonestrom Questions 9 and 13**, [The pattern of consistency strength for membership in a computably enumerable set](https://arxiv.org/html/2610.24919v1#S5), 17 October 2026.

## Theorem

Assume PA+Con(PA) is consistent. Given any computably enumerable preorder P on the natural numbers, there are c.e. sets A and B such that, for all standard m,n,

m P n iff PA proves Con(PA+n∈A) → Con(PA+m∈A),

and

m P n iff PA proves Con(PA+n∉B) → Con(PA+m∉B).

These are the external metamathematical equivalences requested by Questions 9 and 13. They do not assert that PA uniformly proves that a given presentation of the full relation P agrees with the consistency order.

## Proof

Put S=PA+Con(PA). By Andrews–Sorbi, [Effective inseparability, lattices, and pre-ordering relations, arXiv:1901.06136, Corollary 55(1), journal Corollary 7.2](https://arxiv.org/pdf/1901.06136#page=21), the preorder of Σ₁ sentences ordered by provable implication in any consistent c.e. extension of Robinson arithmetic is universal for c.e. preorders. In our case S satisfies all these hypotheses. Thus there is a computable sequence of Σ₁ sentences σ_n satisfying

(1)  m P n iff S proves σ_m → σ_n.

The trivial one-cluster preorder can also simply be realized by the same sentence at every index.

Use the effective Friedman–Goldfarb–Harrington theorem (FGH): from a Σ₁ sentence σ one can computably obtain a sentence ρ such that

(2)  PA proves Con(PA) → (σ ↔ Prov_PA(ρ)).

Here Prov_PA is arithmetized PA provability. For the effective construction, write σ=∃s D(s) in standard bounded witnessing form, and use the effective diagonal lemma to take a Σ₁ fixed point ρ equivalent in PA to “there exists s with D(s) and with no PA proof of ρ of index t<s.” If σ holds with witness s, either there is a proof t<s of ρ, or that witness establishes ρ; formalized Σ₁ completeness gives Prov_PA(ρ) in either case. Conversely if p is a proof of ρ and σ fails, there is a bounded check that no σ-witness exists at indices ≤p and that p is a proof of ρ. Using formalized Σ₁ completeness, these facts have PA proofs with the relevant numeral parameters; elementary proof manipulation excludes all proposed witnesses s≤p (by the first fact) or s>p (by proof p), hence gives Prov_PA(¬ρ). Under Con(PA) this is impossible. The effective fixed-point construction is the standard uniform FGH theorem; see Kurahashi, [Some Observations on the FGH Theorem](https://doi.org/10.1007/s11225-023-10045-6).

Apply (2) uniformly to σ_n to obtain computable ρ_n. Let T_n=PA+¬ρ_n. By formalized deduction PA proves ¬Con(T_n) iff Prov_PA(ρ_n), and since T_n extends PA, PA proves Con(T_n) implies Con(PA). Combining these facts with (2) gives, in PA, exactly

(3)  Con(T_n) ↔ (Con(PA) ∧ ¬σ_n).

Consequently, for each standard pair m,n:

PA proves Con(T_n) → Con(T_m)

iff PA proves (Con(PA) ∧ ¬σ_n) → (Con(PA) ∧ ¬σ_m)

iff S proves ¬σ_n → ¬σ_m

iff S proves σ_m → σ_n

iff m P n.

These equivalences follow from (3), the deduction theorem, classical contraposition and (1), respectively. Both positive and negative comparisons are exact; we do not need models of PA to correctly recognize negative instances of a c.e. relation, the difficulty identified in the original paper.

Finally apply the original [Theorem 6](https://arxiv.org/html/2610.24919v1#S4) to the computably enumerated list (T_n): there is a c.e. set A for which PA proves Con(T_n) ↔ Con(PA+n∈A) for every n. Apply the original [Theorem 14](https://arxiv.org/html/2610.24919v1#S6) to the same list to obtain a c.e. set B for which PA proves Con(T_n) ↔ Con(PA+n∉B). Substituting gives precisely the two assertions of the theorem.

Alternatively, for nonmembership, the ρ_n constructed by the effective FGH proof are uniformly computable Σ₁ sentences, so enumerate n when a witness to ρ_n is found. For each fixed standard n, PA verifies the finite computation of its sentence code and the enumeration test, giving the required equivalence. Uniform PA-provable totality of the external code-generation algorithm is not needed. ∎

## Scope and attribution

Andrews–Sorbi's universality theorem, effective FGH, and the two uniform membership/nonmembership realizations of Hamkins–Stonestrom are credited to their sources. The bridge is to use the consistency-shifted theory S and the exact negative consistency coding (3). This supplies the missing c.e. comparison for the two distinct numbered questions, rather than claiming any of the old theorems themselves as new. The actual WRS paper/answer catalogs, TR directory, source ID, author and exact question searches, including Hamkins's October discussion, found no direct earlier resolution of these two questions. Candidate result pending outside review; not Lean verified.
