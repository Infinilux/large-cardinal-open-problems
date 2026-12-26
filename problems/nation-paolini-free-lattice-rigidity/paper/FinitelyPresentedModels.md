# Finitely presented models of the theory of a finite-rank free lattice

**Status:** conditional result for Nation–Paolini Problem 1.2; the full finitely generated rigidity question remains open. Independent mathematical review passed. This deduction does not repeat the already established lower-bounded case.

Source: J. B. Nation and G. Paolini, *Elementary properties of free lattices III: Undecidability of the full theory*, arXiv:2511.13149, Problem 1.2, https://arxiv.org/pdf/2511.13149#page=2. The authors' preceding paper *Elementary properties of free lattices II: Decidability of the universal theory*, arXiv:2504.09128v2, §6 (https://arxiv.org/pdf/2504.09128v2#page=30), already proves rigidity for lower-bounded finitely generated models (Theorem 6.6). The remaining question is unrestricted finitely generated models.

## Proposition

If L is a finitely presented lattice and L≡F_n, where F_n is a finitely generated free lattice, then L≅F_n. Consequently a counterexample to Problem 1.2 must be finitely generated but not finitely presented.

### Proof

For n≤2 the free lattice is finite, so elementary equivalence alone forces isomorphism. Let n≥3. As in §6 of the preceding paper, take F_n as the prime elementary submodel of L. This is legitimate by the stated prime-model property. For each k<ω, let δ_k be the first-order definable finite-depth subset of the standard free lattice specified there. Because the generators form a finite definable set, δ_k(L) consists exactly of the same finite set of lattice terms in those generators as in the elementary submodel F_n. In particular δ_k(L)⊆F_n; δ_0 includes the join-prime elements by the statement preceding Lemma 6.3 and Corollary 6.5.

For join-irreducible p, use Freese et al.'s finite-closed-set property for finitely presented lattices, *Free and Finitely Presented Lattices*, Theorem 2-6.5 and the construction preceding Theorem 2-6.4, https://math.hawaii.edu/~ralph/Preprints/FreeLat-ExtendedVersion.pdf#page=17. Each such p belongs to a finite closed set J(p) of join-irreducibles in which every finite join cover of any member can be refined. (Finitely presented lattices are free over a finite partially defined lattice, the setting of that theorem.)

Recall the first-order join-dependency relation from Nation–Paolini II, Definition 2.19: uDv if u≠v, v is join-irreducible and for some q, u≤v∨q but u≰s∨q for all s<v. If u is a member of J(p), and uDv with v nonzero, refine {v,q} to a finite cover of u from J(p). If this cover did not contain v, all its members below v would be strictly below it. Their finite join is strictly below v since v is join-irreducible (if empty, take bottom); all other members are below q. This contradicts u≰s∨q for every s<v. Thus v belongs to J(p).

Under the irreducibility convention that includes bottom, a relation into bottom may be vacuous, but bottom has no outgoing D-relations to nonzero join-irreducibles, since taking s=0 would contradict the condition. Add bottom to J(p) if necessary; the enlarged finite set contains all D-descendants of p.

The free lattice has no finite directed D-cycles, since along the join-dependency relation its ordinary D-rank decreases (with the bottom a terminal vertex). For each positive integer ℓ absence of a D-cycle of length ℓ is a first-order sentence. Therefore L has no finite D-cycles either. The reachable D-graph starting at p is finite and acyclic, so p has finite D-height.

We show by induction on this height that p belongs to some δ_k(L). If there is no outgoing relation, Lemma 6.4 of Nation–Paolini II, transferred to L by elementarity, implies p is join prime; it therefore satisfies δ_0. For larger height, every D-successor has smaller height; finitely many successors have a common bound k for membership in the increasing sequence δ_k. Then the transferred Lemma 6.3 implies δ_{k+1}(p). Thus p∈F_n.

Finally Lemma 6.1 of Nation–Paolini II says every element of L is the join of at most three join-irreducibles (a first-order property of F_n); each belongs to F_n by the preceding argument. Since the elementary submodel is a sublattice, every element of L lies in it. This proves L=F_n inside the elementary embedding, giving the claimed isomorphism.

The missing step in the unrestricted Problem 1.2 is to control D-descendants of join-irreducibles in a general finitely generated elementary extension, where finite presentation and hence the finite-closure argument cannot be assumed. In particular finite generation plus Whitman's condition alone does not imply finite presentation (see DeMeo–Mayr–Ruškuc, arXiv:1907.08046). No unconditional conclusion is asserted.
