# The full countable symmetric group has no cofinitary representation

**Source:** Lukas Schembecker, *Isomorphism types of definable (maximal) cofinitary groups*, [arXiv:2512.24318v1, p.6, Question 9](https://arxiv.org/pdf/2512.24318v1#page=6). We answer negatively in ZFC: S_ω cannot be isomorphic to any cofinitary subgroup of S_ω, so it has neither a cofinitary nor maximal cofinitary representation in any model of ZFC.

**Proof.** Suppose ρ:S_ω→S_ω were a faithful cofinitary representation. Decompose the original copy of ω into even and odd points E and O. Identify E with Q and let H≅(Q,+) act on E by translations, fixing O pointwise. Let K≅Sym(O) be the full symmetric group on O, fixing E pointwise. Then H and K commute as subgroups of S_ω, and K is uncountable (for instance independent transpositions on infinitely many disjoint pairs).

In the represented action choose a point x moved by ρ(H), which exists since H is nontrivial and ρ is faithful. Its H-orbit is infinite: every action of H on a finite set is trivial, because H has no nontrivial finite group quotient. To verify the latter, for any homomorphism H→F with F finite and exponent d, each q∈Q is d(q/d) and its image is therefore the identity.

Since K is uncountable and the represented point set is countable, the evaluation map k↦ρ(k)(x) from K to ω is not injective. Thus some nonidentity k∈K fixes x. As k commutes with H, for every h∈H,
```
ρ(k)(ρ(h)(x))=ρ(h)(ρ(k)(x))=ρ(h)(x).
```
So the nonidentity permutation ρ(k) fixes every point of the infinite H-orbit, contradicting cofinitarity. □

The proof actually excludes every group containing commuting subgroups H,K with H nontrivial and admitting no nontrivial finite quotients and K uncountable. For example one could instead take H the infinite finitary alternating group. Faithfulness is automatic for a cofinitary action in the abstract-group sense: any nonidentity element in the kernel would fix all points. No set-theoretic assumption beyond ZFC is used.

**Audit.** The current paper's Q9 and group-action definition are explicit. Actual WRS (13,224 papers), IIS and ordinary title/author/topic searches, Kastermans's publicly available isomorphism-types paper and questions note on cofinitary groups were checked on 2026-12-27. No directly matching prior answer was found. Cameron's 1996 survey abstract was accessible but the full text was not, so this is not a claim to have exhaustively verified every older source. The result is a candidate paper answer pending external review. Q10 concerning products of maximal cofinitary groups is not addressed.