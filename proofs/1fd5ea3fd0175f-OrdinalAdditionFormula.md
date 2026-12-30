# Exact ordinal rank of sums of selective-ultrafilter iterates

**Candidate complete answer to Question 3.21** from Fernández-Bretón–Navarro-Castillo–Soria-Rojas, [*Q-points, selective ultrafilters, and idempotents, with an application to choiceless set theory*, arXiv:2412.13499v2, p.22](https://arxiv.org/pdf/2412.13499v2#page=22), [JLMS 112 (2025), e70249](https://doi.org/10.1112/jlms.70249).

**Theorem.** If p is a selective ultrafilter as in the paper and u,v∈G^p, then
```
ρ_p(u+v) = ρ_p(v) + ρ_p(u),
```
where on the right is ordinary, generally noncommutative, ordinal addition, in the indicated order.

## Proof

Recall from Definitions 3.7–3.10 the cumulative hierarchy G^p_1 of principal ultrafilters, successor stages formed by p-limits of sequences from the previous stage, and union at limit stages. The rank ρ(u) is the least α with u∈G^p_{α+1}. Rank is invariant under Rudin–Keisler equivalence by Lemma 3.8. If α=ρ(u)>0, a p-generating sequence (u_n) has p-limit u and ρ(u_n)<α for every n.

We first note that **every** X∈p satisfies
```
sup_{n∈X}(ρ(u_n)+1) = α.
```
The supremum δ is positive and ≤α. Replace the terms off X by a fixed principal ultrafilter. The p-limit is unchanged since X∈p. Every resulting term belongs to G^p_δ by rank minimality and the cumulative hierarchy, including when δ is a limit. Hence u∈G^p_{δ+1}, and α≤δ. This proves the identity (also used in the paper's proof of Lemma 3.18).

Fix v and let β=ρ(v). Induct on α=ρ(u), for all u of rank α. If α=0, u is the principal ultrafilter at an integer n, so u+v is the translate of v by n and is Rudin–Keisler equivalent to v (shift and shift-back on the image). Thus ρ(u+v)=β=β+0.

If α>0, choose a p-generating sequence (u_n). Corollary 3.17 of the paper gives X∈p such that
```
ρ(u+v) = sup_{n∈X}(ρ(u_n+v)+1).
```
By the induction hypothesis, each ρ(u_n+v)=β+ρ(u_n). Therefore
```
ρ(u+v)
 = sup_{n∈X}(β+(ρ(u_n)+1))
 = β+sup_{n∈X}(ρ(u_n)+1)
 = β+α.
```
The middle equality follows from continuity of ordinal addition in its right variable at limit ordinals; if the displayed supremum is a successor, it is attained. This completes transfinite induction.

The order matters: e.g. if ranks ω and 1 are realized, adding in the two orders yields ω+1 versus ω. We neither use nor claim a formula for natural (commutative) ordinal addition. The proof uses precisely Corollary 3.17 supplied in the paper and the transfinite recursion in the proofs of its nearby estimates; those known results are explicitly credited. This resolves Q3.21, not Blass's subsequent conjecture 3.22.

## Source/priority

Checked the June 2025 arXiv v2 PDF and journal metadata, with Definition 3.9, Corollary 3.17, and Q3.21 exact numbering. The journal final full text was not accessible during this check. The author publication page, actual WRS papers index, actual TruReTuring list and targeted aiXiv, IIS, Hexagon, Transoperability, title/phrase/author queries did not reveal a matching published formula in these ranks. This is a bounded audit, not confirmation of priority; external review pending.

## Consequence (not a separate counted question)

For nonprincipal selective p every countable ordinal is realized as a rank. Indeed, inductively choose ranks α_n<α so that the supremum of α_n+1 on each infinite subset is α (constant α−1 at a successor, strictly increasing cofinally at a nonzero limit). Use Rudin–Keisler embeddings of chosen rank-α_n ultrafilters onto disjoint infinite sets A_n⊂ω to obtain a sequence u_n of disjointly supported ultrafilters of those ranks. Their p-limit w is nonprincipal since no singleton belongs to more than one u_n. The paper's Theorem 3.13(2) applies to this injective sequence and gives rank equal to the supremum of ρ(u_n)+1 on a p-large subset, which is α. Rank 0 is principal. Hence ranks ω and 1 do occur, and the formula gives the two genuinely different orders ω and ω+1. In particular ρ_p is a surjective antihomomorphism to the countable ordinals under ordinal addition. If a principal selective filter is admitted by convention, its hierarchy has rank 0 only; the original formula still holds.
