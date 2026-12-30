# Neither C₋ nor C@ has a finite native axiom basis

**Source.** Md. Aquil Khan, [Modal Logics for Covering Systems in Rough Set Theory, §8(a)](https://arxiv.org/html/2612.32970#S8). Both answers are negative for finite axiom schemes in the original bimodal language over the paper's fixed rules (Definition 37). This is a paper proof, not a Lean claim.

## A finite separating structure

Fix k ≥ 0, put r = k+1 and N = 2r−1. Take distinct worlds x,y,u and a_i,b_i for 1 ≤ i ≤ N. Let R contain all ordered pairs except the pairs a_i,b_i in both directions. The cover has the blocks

- A_S = {x} ∪ {a_i : i ∈ S} and B_T = {y} ∪ {b_i : i ∈ T}, for every r-element S,T ⊆ [N];
- {a_i,u}, {b_i,u} for each i, and {u}.

For P ⊆ W write I(P) for the union of all blocks contained in P and R[P] for the set of worlds related to some point of P. Interpret □ by I. Interpret the upper modality in the two structures by
`G₋(P)=R[P]` and `G@(P)=I(P)∪R[P\I(P)]` respectively. These need not be genuine covering semantics for the two modalities together: the extra edge xRy is crucial.

In the notation of Definition 37, the truth set of e_i(β) is E₋(P)=P or E@(P)=P\I(P), with P the truth set of β. The two alternatives σ_i^0,σ_i^1 have truth sets W\E_i(P), G_i(P). Every R-clique is contained in one of those two sets: if it meets E_i(P), every point of the clique is related to that witness. All cover blocks are R-cliques, so Split_i holds. Also G_i(∅)=∅, and I(P)⊆G@(P). The common H₀ box axioms hold because I is a genuine covering interior: it is monotone, deflationary, idempotent, and fixes W. Propositional reasoning, monotonicity for □ and replacement of equivalents under either modality preserve global validity; for replacement only extensionality, not upper monotonicity, is needed. Uniform substitution also preserves frame validity by reinterpreting the atoms as truth sets.

## Witness schemes up through k

Except for the unordered edge {x,y}, every R-edge lies in an open R-clique, where open means a union of blocks. For two points among u,a_i,b_i, use the union of the associated anchor blocks (or {u} for u). To join x to a_i take an A_S containing a_i; to join x to b_i take one avoiding i and adjoin {b_i,u}; to join x to u adjoin {u} to any A_S. Use the interchanged constructions for y. The reflexive edges are covered by individual blocks. If r=1 there may be no r-set avoiding i; in that case use the entire construction with k replaced by max(k,1), which still tests all schemes of index at most k. Hence below we can assume k≥1.

Fix j≤k and arbitrary truth sets for β_1,…,β_j. A dichotomy test is automatic on all W if its E_i is empty, has at least two points, or is a singleton universal vertex: use respectively the first, second, or second alternative. In the middle case use that any vertex has at most one nonneighbor. Every other test asks about E_i={a_h} or {b_h}, and singles out index h. Thus there are at most k tested indices. For the exceptional edge choose an untested t and r-element sets S,T with S∩T={t}, by splitting the other 2r−2 indices evenly. The open set O=A_S∪B_T contains x,y and has no matched pair at a tested index. In a nonautomatic test it either excludes the unique point of E_i or contains that point but excludes its only possible nonneighbor. Hence for every test it is contained in at least one alternative.

Now if t_i(ψ) holds at v, there exists w with vRw in the truth set E_i of e_i(ψ): this follows directly from G₋ and, for G@, by the clause ¬□ψ in t_@(ψ). Apply the preceding open-set argument to v,w, using a clique on nonexceptional edges. It gives an open O containing both points and included in a single conjunction γ of the selected alternatives, so both points satisfy □γ. The truth set D of e_i(ψ)∧□γ then contains w. For @, w also lies outside I(D), since D⊆[[ψ]] and w∉I([[ψ]]). Thus v satisfies the upper modality applied to e_i(ψ)∧□γ in either case, establishing W_i^j.

## Failure at N and consequence

Set [[ψ]]={y} and [[β_i]]={a_i}. These singletons have empty interior. At x the antecedent t_i(ψ) holds. Any successful disjunct would require both x and y to satisfy □γ: the upper argument is contained in {y}, and the upper of the empty set is empty. Hence γ must hold throughout some A_S and some B_T. Since |S|=|T|=r and N=2r−1, pick h∈S∩T. The first alternative at test h fails at a_h, and the second fails at b_h (the interior of {a_h} is empty and b_h is its only nonneighbor). Contradiction.

For either logic, suppose finitely many schemes over the original fixed rules axiomatize its valid formulas. Its schematic representatives, viewed as formulas with distinct propositional variables for the placeholders, have finite proofs in the paper's complete H_i (Theorem 47). There is a common finite bound k on witness indices used in those proofs. The corresponding separating structure validates the representatives, all their substitution instances, and the fixed rules. It consequently validates every theorem of the hypothetical finite basis, but fails W_i^N, which is valid by the paper's soundness theorem. Thus neither logic has a finite basis in the native bimodal language over these rules. Nothing here precludes a finite axiom system after expanding the language, or the paper's translation to KDB.
