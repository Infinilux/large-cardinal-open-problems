# Ordinary unions of lengths in reduced finitary power monoids are intervals

**Candidate answer to the first explicit part of Tringali [Question 5.3](https://arxiv.org/pdf/2602.15754v3#page=16), Power monoids and their arithmetic: a survey.** This is a short combination of existing results in that survey with an elementary torsion reduction. We claim no new proof of those ingredients. The second question about unions of minimal lengths remains distinct and is not answered by this argument.

Let H be any monoid with identity 1 and P=P_fin,1(H), the monoid of finite subsets containing 1, with setwise multiplication. Use the source's ordinary factorizations into irreducibles (not necessarily atoms), its length sets L(X), and U_k(P)=union of the length sets containing k, for k≥1.

We prove the exact alternatives:
     
* if H is trivial, U_k(P)=∅ for all positive k;
* if H has a nonidentity element x with x²=1 or x²=x, U_k(P)=N_{>0} for all positive k;
* otherwise, when H is nontrivial, U_1(P)={1} and U_k(P)=[2,∞)∩N for all k≥2.

Thus the answer concerning ordinary unions is affirmative for every k, not just sufficiently large k.

In the trivial case P has only its identity with empty factorization, proving the first alternative. In the second case the set A={1,x} is irreducible by the source's Proposition 4.6 (two-element sets are quarks). It satisfies A²=A. Therefore it has an ordinary irreducible factorization of every positive length, namely A repeated that many times. A nonidentity set has no length-zero factorization; hence L(A)=N_{>0}, giving the asserted union for every positive k. This argument uses irreducibles rather than atoms, exactly as required by the source's definitions.

In the third case, except for the excluded x²=x or x²=1 exceptions, the source's Theorem 4.7(ii) ensures every irreducible is an atom. Thus any length set containing 1 is exactly {1}; length zero is excluded for all nonidentity elements. In particular for k≥2 every U_k is contained in [2,∞)∩N.

If H contains an infinite-order element, the source already recalls after Question 5.3 that P_fin,0(N) embeds as a divisor-closed submonoid via its powers and that [2,∞)∩N⊆U_k for every k≥2. That yields equality.

If H instead consists entirely of finite-order elements (in the source's monoid sense, each has finitely many distinct powers), the absence of nontrivial idempotents forces H to be a group. Indeed any x has eventually periodic powers, so some positive power is an idempotent (take a sufficiently large exponent in the eventual periodic part divisible by the period). That idempotent is 1 by the assumption, so x has a two-sided inverse. Hence H is a torsion group. Because there are no order-two elements, every nonidentity element has finite odd order at least three (an even-order element would have an order-two power). Choose any such element, producing a finite odd-order cyclic subgroup. Its reduced power monoid embeds divisor-closed in P (source Proposition 3.2): a factor of a set contained in that subgroup must itself be contained in the subgroup, since every factor contains the ambient identity. Thus its ordinary length sets are preserved. For this odd-order cyclic group, the values quoted from Cossu–Tringali, Example 3.12(2), immediately after Question 5.3 give [2,∞)∩N as the union for every k≥2. This is the missing inclusion in the remaining case and completes the proof.

We do not use the even-order cyclic formula as printed in the survey: the presence of an order-two element gives the idempotent irreducible above, so all positive k, not just k=1, have ordinary union N_{>0}. In particular the stated separate even-order k=1 entry must be understood consistently with this immediate observation; it does not affect the cited odd-order case.

The source's very different Conjecture 5.1 on realizing arbitrary individual length sets has a previously reported public formal solution in a non-torsion setting ([Davis, 2026-11-24](https://itsdavis.com/solved-conjectures/results/fan-tringali-power-monoid-lengths/)); this note does not claim credit for that result. For the exact *general* ordinary union question 5.3, targeted literature plus actual WRS/IIS/Luminary/TruReTuring and public index checks did not reveal a prior separate answer beyond the explicitly used ingredients. Given the short derivation from the original survey, this should be described as the general conclusion of the existing results, not a new difficult factorization theorem. The minimal-length union question is still left open here. No assurance of worldwide priority is given.
