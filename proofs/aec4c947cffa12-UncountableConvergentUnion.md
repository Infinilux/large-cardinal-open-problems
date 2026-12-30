# A complete convergent chain need not be one class-collapse extension

**Candidate complete negative answer to the natural hypothesis stated immediately after Theorem 33** in Scambler–Straffelini, [*Set-theoretic inevitability*, arXiv:2610.31040v1, §6](https://arxiv.org/html/2610.31040v1#S6). The hypothesis is that each union of a complete convergent chain over a countable transitive model M is equal to a single M[G] for G generic for Coll(ω,<Ord). We show the hypothesis fails, using exactly Definition 31 (which requires forcing completeness and directedness, not a linear or externally countable family). Theorem 33, concerning agreement of first-order theories, is unaffected.

## 1. A perfect family of finitely mutually generic collapses

Fix any countable transitive set model M of ZFC. Let θ=Ord^M, an externally countable ordinal. Use the standard finite-support product presentation P_β=Coll(ω,<β)^M for β<θ, with coordinates Coll(ω,ξ) for 2≤ξ<β (equivalently its usual finite-condition representation; it suffices to use any fixed nontrivial countable-coordinate factor, e.g. ξ=ω, in presentations that omit finite factors). Externally consider the Polish space
A=∏_{2≤ξ<θ} ξ^ω
with each ordinal ξ discrete and countable in the external universe. For every n≥1, β<θ and dense set D∈M of the finite product P_β^n, let U_D⊆A^n consist of the tuples of total coordinate assignments whose β-restrictions extend a condition in D. It is open and dense: any finite coordinate specification on the n branches gives a genuine finite condition in the ground model at the coordinates below β, and density permits an extension meeting D. Choices above β can be preserved.

There are externally only countably many such requirements since M is countable. A standard perfect-tree fusion (equivalently Mycielski's theorem) gives a perfect set K⊆A such that every tuple of finitely many **distinct** members of K meets all requirements for its arity. To see the fusion directly, split each basic clopen cylinder into two disjoint nonempty smaller cylinders at each stage. For each of the first finitely many dense-open requirements and each ordered tuple of distinct current cylinders of the relevant arity, successively refine those cylinders so their product is contained in the required dense open set. The refinements can be made for the finite list since each set is dense open; each previous inclusion survives shrinking. Take diameters tending to zero in a compatible complete metric. Distinct finitely many limit branches eventually lie in distinct cylinders, so the corresponding tuple meets each requirement. The Cantor family K is externally uncountable. The functions at a fixed nontrivial countable coordinate (e.g. ξ=ω) of distinct members are distinct, because the two-coordinate product has the ground-model dense set requiring disagreement at some input. These functions canonically code distinct reals.

Write g_r↾β for the P_β-generic induced by r∈K. For finite F⊆K and β<θ put
E(F,β)=M[(g_r↾β)_{r∈F}].
This is an ordinary set-forcing extension of M by the finite product, hence a model of ZFC with exactly the same ordinals. If F⊆F' and β≤β', then the product splits into the old factor and additional coordinates, so E(F',β') is a set-forcing extension of E(F,β).

## 2. A directed and forcing-complete collection

Let C be the collection of all set-forcing extensions N=M[h] of M which are contained in some E(F,β), including M itself. Each E(F,β) belongs to C. We check precisely Definition 31.

*Directedness.* Given N_i⊆E(F_i,β_i), take E'=E(F_1∪F_2,max(β_1,β_2)). Both N_i are transitive intermediate ZFC models between M and this single set-forcing extension. By the standard intermediate-model theorem for set forcing, E' is a set-forcing extension of each N_i. As E'∈C, condition (2) of Definition 31 holds. No comparable ordering of N_1,N_2 is required.

*Forcing completeness.* Let N=M[h]∈C and let a nonempty forcing P∈N be given. Fix E=E(F,β) containing N. In N the family D of all its dense subsets of P is a set, namely the dense members of its internal power set of P. Because P and its elements are unchanged in the containing transitive model E, every member of D is genuinely dense in P there. In E take a ground ordinal ξ<θ with cardinality in E at least |D|^E; this is possible since E has choice and Ord^E=Ord^M. Increase ξ if necessary so ξ≥2. Choose r∈K−F, and β'>max(ξ,β). The enlarged E'=E(F∪{r},β') is an extension of E by a product including the fresh collapse coordinate Coll(ω,ξ) from branch r. The mutual genericity and product factorization ensure that ξ, and therefore D, is countable in E'. In E' enumerate D, construct a descending sequence of conditions meeting them one by one by density, and let H be its upward closure. Then H∈E' is P-generic over N. Standard set-forcing name evaluation inside the containing transitive model gives N[H]⊆E'. Moreover N[H] is a set-forcing extension of M by the two-step iteration giving N followed by P. Hence N[H]∈C, proving condition (1) of Definition 31.

Thus C is a complete convergent chain in the exact sense of the paper.

## 3. The union is too large externally

Every r∈K gives a model E({r},β) with β above that fixed coordinate containing the corresponding real, so the union M_C=⋃ C contains continuum-many distinct actual reals. In particular it is uncountable in the external universe. By contrast, for any class-collapse generic G over the externally countable M, the usual class-forcing set-name extension M[G] consists of evaluations of set-names belonging to M. There are at most countably many such names externally; equivalently, as used in the source, every such set-name is handled at a bounded collapse stage. Hence every single M[G] is externally countable. It cannot equal M_C.

The construction is uniform for every externally countable transitive M of ZFC. It does not dispute or use Theorem 33: models can agree in first-order theory with ground parameters and still have different external cardinality. Nor does it address the more restrictive new question of convergence for an externally countable cofinal sequence of models.

## Scope and priority

Definition 31 and the explicit unverified hypothesis immediately after Theorem 33 were checked in arXiv v1 (2026-10-22); the author's publication page identifies the same work as accepted in Review of Symbolic Logic. The standard countable-model genericity, perfect-set fusion, intermediate-model theorem and product collapse facts are credited. The bounded search of the live WRS index (12,446 papers), exact TruReTuring list, source/author/title and targeted Hexagon/aiXiv/Transoperability/academic searches found no direct answer to this precise hypothesis. Related work on generic multiverses, countable ascending sequences of forcing extensions and non-amalgamation is not claimed new. External review and absolute priority remain unconfirmed.
