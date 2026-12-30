# A nonmetrizable CT₃ space with exactly one nonisolated point

Source: Yang–Wu, [Axioms of Continuous Separation](https://arxiv.org/pdf/2608.13086v2#page=30), PDF Problems 9.3 and 9.4 (HTML 9.52 and 9.53). This settles the existence of a nonmetrizable CT₃ space positively, and disproves the proposed implication for spaces with one nonisolated point. It does not address existence of a nonmetrizable CT₄ space.

Fix an uncountable cardinal κ, put D=N_{≥1}×κ with discrete points, and adjoin p. For a≥0 and finite B⊂κ write
    E(a,B)={(n,α): n≤a or α∈B}.
Give p a neighborhood base X\E(a,B), where X=D∪{p}. The sets contained in one E(a,B) form an ideal I. Every point of D is isolated, all ideal sets are clopen, and X is Hausdorff and T₁. The point p is not isolated because no E(a,B) contains D.

The space is not first-countable at p. Given any countable collection of neighborhoods, enlarge each complement into some E(a_i,B_i). Choose α∈κ\∪_i B_i; its full vertical branch belongs to the ideal but is not contained in any E(a_i,B_i). Its complementary neighborhood therefore contains none of the proposed base neighborhoods as a subset. In particular X is not metrizable.

## Clopen hyperspace tests

Write Cld(X) for the nonempty closed subsets with the full Vietoris topology. Every closed F avoiding p belongs to I. For any F define B_a(F)={α: (n,α)∈F for some n>a}. For integers a≥0, b>a, m≥0, put O_{a,b,m} equal to the collection of closed F satisfying:
1. p∉F;
2. |B_a(F)|≤m;
3. each α∈B_a(F) has a witness (n,α) in F with a<n≤b.

Every closed set avoiding p is in some such O, by the ideal definition and the choice of a finite witness band.

Each O is clopen in Cld(X). At a member F, the upper condition F⊂E(a,B_a(F)) confines the branches to B_a(F), and finitely many lower conditions hitting one chosen band witness in each branch preserve all these branches. The conditions are Vietoris-open, establish openness, and also show B_a is locally constant there.

For the complement, if |B_a(F)|>m, choose m+1 distinct branch witnesses above a: hitting their singleton open sets is a lower-open neighborhood in the complement. If p∉F with at most m branches but a branch α has no band witness, take a lower condition hitting one high point of this branch and an upper condition avoiding its finite band {a<n≤b}×{α}, a closed finite set. These force failure of condition 3.

It remains to handle F containing p with C=B_a(F) of size at most m. Put
    U=X\{(n,α):a<n≤b and α∉C},
    V=X\E(b,C).
The removed sets are in I, so U,V are open neighborhoods of p. Also F⊂U and F meets V. In the Vietoris neighborhood U⁺∩V⁻, any G avoiding p meets V at a point above b in a branch α∉C. But G⊂U rules out a band witness for that α. Thus G cannot be in O; sets containing p already fail condition 1. This proves closedness.

Enumerate all triples (a,b,m) in nondecreasing order of N=max(a,b,m), with finite tie blocks. For F avoiding p choose the first successful test, and define the clopen envelope
    E(F)=E(N,B_a(F)).
It contains F and avoids p, and is locally constant at every such F, since the first successful cell is clopen and its branch set is locally constant there. For a closed F containing p and any k, exclude the finitely many tests with N<k. This is a Vietoris neighborhood of F, and every p-avoiding G in it has E(G) containing the entire first k horizontal levels.

## A continuous CT₃-map

On T₃(X)={(x,F):F∈Cld(X), x∉F}, define
    φ(x,F)=(E(F), X\E(F))     if p∉F and x∉E(F);
             (X\{x}, {x})     otherwise.

In the first case E(F) is nonempty because it contains F, the complement is nonempty since it contains p, and both are clopen. In the other case x is isolated (if x=p, then F avoids p and x is outside E(F), so the first case applies). Since x∉F, the two nonempty closed outputs have the required cover and avoidance properties.

Continuity holds locally by constancy. If F avoids p, restrict to a neighborhood with constant E(F), then the two cases are separated by the clopen envelope. In the singleton case x is isolated, so also fix x. If F contains p, x=(k,α) is isolated. Fix x and restrict to the neighborhood of F excluding tests with N<k. Every nearby p-avoiding G then contains x in its envelope (not necessarily in G); on the domain the output is the same singleton pair, and for nearby G containing p it is also that pair. Hence the map is continuous everywhere.

This proves X is CT₃ despite not being first-countable and having exactly one nonisolated point. The original 9.3 first existence question is answered, and 9.4 is false, by the same construction. The additional CT₄ existence question is separate.

Status: full paper construction and proof. No matching prior answer was found in WRS full indexes and other source/keyword searches, but priority and review are pending.
