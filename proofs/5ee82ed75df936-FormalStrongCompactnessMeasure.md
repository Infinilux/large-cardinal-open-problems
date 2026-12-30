# Strong compactness and the formal naturality criterion

**Candidate affirmative answer to Question 7.4 as formally stated** in Holy–Lücke–Müller, [*Outward compactness*, arXiv:2402.15788v2, p.31](https://arxiv.org/pdf/2402.15788v2#page=31), accepted by Israel Journal of Mathematics (author pages). This note deliberately distinguishes the precise Definition 4.3 from the stronger informal motivation in its surrounding discussion. It is a short formal modification of measures already defined by the authors.

## The construction

Let A=ψ↑_stc be the authors' formula in Propositions 4.1–4.2; let B=Ψ_ms be their measurable-cardinal measure, shown to be an L²-measure of closeness in Proposition 3.2. Put
```
Ψ(N,M,μ,ν,ρ) := A(N,M,μ,ν,ρ) ∨ (B(N,M,μ,ν,ρ) ∧ μ=ω).
```
This is still an L²-measure of closeness in Definition 3.1.

* For Definition 2.1(2)(A),(B), each original measure implies suitability and A already holds on the required equal-model tuples. For (C), restriction at the prescribed limit rank preserves each original measure's truth, and the same μ parameter remains ω or not ω. The disjunction therefore preserves the restriction equivalence.
* The formula μ=ω has bounded (equivalently Δ₁) definitions in the relevant transitive fragments. Both original measures have the Δ₁ definitions relative to ZFC* and ZFC⁻ required by Definition 3.1(2); finite conjunctions/disjunctions preserve these classes.
* For Definition 3.1(3), take the disjunction of the original second-order witnesses A* and (B* ∧ the same ω condition on the first ordinal parameter). The evaluation domains and parameter interpretations are exactly the original ones; ω is internal and absolute there (the ordinals involved are limit ordinals, and the ranks contain the appropriate finite sets). This gives the required second-order representation.

## Largeness is unchanged

Definition 2.3 tests the measure on tuples whose μ parameter is a cardinal λ≥η>κ, where η is a limit ordinal and κ is the cardinal being tested. In particular for every infinite κ the added μ=ω disjunct is false on **every** tuple in the largeness definition. Thus κ is Ψ-large iff it is A-large. Proposition 4.2 gives the desired equivalence with existence of a strongly compact cardinal ≤κ. For finite κ, an elementary embedding fixes κ so no such largeness witness exists, and no finite strongly compact cardinal exists.

## The formal naturality condition

By Proposition 4.4 there are two second-order sentences φ_0,φ_1 such that one is satisfiable in V and a suitable σ-closed forcing P flips that sentence's satisfiability. Choose the satisfiable sentence φ_i in V. The proof of Proposition 4.4 explicitly constructs, for every proposed limit witness η>κ to outward satisfiability at any uncountable κ, a large rank θ>η and a collapse extension containing a P-generic G, with
N=V_θ^{V[G]}, M=V_θ^V
an outer ZFC* model pair of the required kind, satisfying Ψ_ms(N,M,ω,κ,η). In N the singleton theory {φ_i} is not satisfiable, because the forcing has flipped the prescribed statement about 2^{ℵ1}=ℵ2; this exact contradiction is the last step of Proposition 4.4.

The new measure Ψ holds at the very same test tuple (N,M,ω,κ,η), by its second disjunct. Since {φ_i} is not even <ω-satisfiable there, the proposed witness η fails in the definition of Ψ-outward satisfiability. This works for each η and any uncountable κ. The singleton theory is satisfiable and therefore <κ-satisfiable in V. In particular κ=ω₁ gives a ZFC-provable witness to Definition 4.3.

Combining these verified properties gives precisely the L²-measure requested by the formal Question 7.4, including all cardinal quantifiers in its largeness equivalence.

## Limit and attribution

Proposition 4.2 already proves the original strong-compactness equivalence; Proposition 4.4 already proves the relevant nontriviality example for Ψ_ms. The only new candidate observation is that the μ=ω test is used in the specified formal naturality criterion, and is never tested by largeness for infinite cardinals. This construction exploits the weakness of Definition 4.3, not a substantive uniform measure that has the authors' suggested natural behavior at every parameter. We do not claim to satisfy a strengthened informal philosophical requirement, nor to answer Question 7.3.

Checked the current arXiv v2 (2025-04-24), author's accepted-manuscript pages, Definition 2.1, 2.3, 3.1, 4.3, Propositions 3.2, 4.1–4.4, and the Q7.4 wording. Actual WRS corpus, TruReTuring current list, source ID/title and targeted academic searches found no direct prior answer. This is a bounded priority check; external review pending.
