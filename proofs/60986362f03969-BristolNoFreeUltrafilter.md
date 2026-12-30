# No free ultrafilters on omega in the Bristol model

## Problem and result

Asaf Karagila, [*Approaching a Bristol model*](https://doi.org/10.1017/bsl.2025.10126), Bulletin of Symbolic Logic, published online 24 November 2025, §10.4, Question 10.16 (journal PDF p.44), asks whether there are any free ultrafilters on ω in the Bristol model.

**Theorem.** No free ultrafilter on ω exists in the Bristol model described in that article. This holds for every choice of the Bristol sequence in the construction. In fact, the first decoded full forcing extension already cannot contain a family deciding all subsets of ω in the first symmetric model and having pairwise infinite intersections.

The proof uses the first two stages of the original construction, and the author's low-rank stabilization theorem. It does not assume the Boolean prime ideal theorem or dependent choice in the Bristol model.

## 1. Source facts and notation

Start with L and a Cohen generic c∈2^ω, with P=Add(ω,1) the finite partial functions from ω to 2. Write M for the Bristol model and M_1, M_2 for its first and second symmetric stages. We use the following facts from Karagila's paper, all for its actual construction.

* The first permutable family is a family {A_ξ:ξ<ω_1^L} of infinite subsets of ω in L, pairwise almost disjoint. A disjoint approximation B=(B_ξ:ξ∈I), with I∈[ω_1^L]^{<ω_1^L} in L, consists of pairwise disjoint sets B_ξ=^* A_ξ such that A_γ∩⋃_{ξ∈I}B_ξ is infinite exactly for γ∈I. Here =^* is equality modulo finite sets. This is Definition 2.10. We will write |B|=⋃_{ξ∈I}B_ξ.
* By Definition 2.14 the derived group G consists of the permutations π of ω in L which implement bounded permutations ι(π) of ω_1^L, meaning π[A_ξ]=^* A_{ι(π)(ξ)} for every ξ. It acts on P by changing the coordinates of the finite partial functions. The derived filter has the pointwise stabilizers fix(B) of |B| as a filter basis. Thus every hereditarily symmetric P-name has a disjoint-approximation support B whose pointwise stabilizer fixes it. This is precisely the support usage in the proof of Proposition 3.2. The value of any such name under c belongs to M_1, and every element of M_1 is such a value.
* For each ξ, write R_ξ for the set of reals of L[c∩A_ξ], with the canonical P-name as in §3.1. Proposition 3.5 gives the exact name identity

      π dot(R_ξ) = dot(R_{ι(π)(ξ)}).

  In particular, if ι(π) is the identity, π fixes every individual dot(R_ξ). The underlying reason is that these names are made from decent almost-A_ξ-names, so they forget finite changes and permutations of the coordinates of A_ξ.
* Write ρ=〈R_ξ:ξ<ω_1^L〉 for the first decoded sequence. Proposition 3.7 describes the forcing Q in M_1: its conditions, with reverse inclusion as order, come from the ground-countable restrictions ρ↾I (I∈[ω_1^L]^{<ω_1^L}∩L) and their permuted versions. The sequence ρ is generic over M_1 for this forcing. The full Q-generic filter H_ρ consists of the conditions which are restrictions of ρ. Equivalently it consists of the conditions ρ↾I for those I: a condition in Q which is contained in ρ must be its restriction to its own domain. In particular M_2, the next symmetric stage, is a submodel of the full forcing extension M_1[H_ρ]. See §3.2 and §4.2.
* Definition 8.1 says that an α-set is a subset of P^α(η) for some ordinal η. Proposition 9.1 (Theorem 5.5 of the original article [*The Bristol model: an abyss called a Cohen real*](https://arxiv.org/abs/1704.06939)) states that an α-set in M already belongs to M_{α+1}. In particular, a family U of subsets of ω is a **1-set**, and if U∈M then U∈M_2. No claim that all such families belong to M_1 is needed.

These are the only properties of the later construction needed below.

## 2. Names evaluated in the decoded forcing are fixed by within-fibre permutations

Let K be the subgroup of G implementing the identity permutation of ω_1^L. For π∈K, Proposition 3.5 gives

    π dot(ρ) = dot(ρ),

where the sequence is named in the usual way by its named entries and canonical ordinal indices, all of which are fixed by π. In the same way, π fixes the P-name for H_ρ: each restriction dot(ρ)↾check(I) is fixed and the index family [ω_1^L]^{<ω_1^L}∩L is fixed. This generic-filter name is a P-name in L, though not necessarily hereditarily symmetric.

The canonical name for Q in Proposition 3.7 is likewise fixed by π∈K. Its constituent condition names are permuted restrictions of dot(ρ); if σ∈G then the induced action on the individual R_ξ names is by the index permutation ι(σ), and π leaves each such name fixed. Alternatively, the whole collection of permuted restrictions is invariant because left multiplication permutes the collection of σ∈G.

**Lemma.** For every u∈M_1[H_ρ] there is a P-name dot(u) in L and a disjoint approximation B in L such that dot(u)^c=u and, for every π∈K∩fix(B),

    1_P forces π dot(u) = dot(u).                             (1)

**Proof.** Since u belongs to M_1[H_ρ], choose a Q-name τ∈M_1 such that τ^{H_ρ}=u. Choose a hereditarily symmetric P-name hat(τ) in L whose c-value is τ. By the first-stage support property, some disjoint approximation B satisfies

    fix(B) ⊆ sym_G(hat(τ)).

Inside L, regard hat(τ), dot(Q), and dot(H_ρ) as ordinary P-names. Use the ordinary P-forcing theorem to choose a P-name dot(u) for the uniquely specified result of evaluating the interpreted Q-name hat(τ) at dot(H_ρ). Formally, in a P-generic extension, take this value if the interpreted objects give a Q-name and the indicated filter, and take the empty set otherwise. This default makes the operation total. The defining formula uses ordinary set recursion for evaluation of a set-forcing name. At the actual generic c the validity conditions hold, and this evaluation equals τ^{H_ρ}: the evaluation is absolute between the full Q-extension and L[c] by recursion on the name. In particular dot(u)^c=u.

If π∈K∩fix(B), then π fixes hat(τ) by its support, and fixes dot(Q) and dot(H_ρ) by the name identities just established. The forcing automorphism lemma applied to the defining formula for evaluation shows that π dot(u) is forced by 1_P to be the value of exactly the same functional operation on exactly the same three names. Uniqueness gives (1). Notice the distinction here: it is not necessary that dot(u) itself be hereditarily symmetric, and invariance of the *sequence alone* would not suffice without fixing the evaluated Q-name. ■

## 3. A supported Cohen comparison with almost-complement symmetry

Suppose, towards a contradiction, that U is a free ultrafilter on ω in M. By Proposition 9.1, U∈M_2⊆M_1[H_ρ]. Choose dot(U) and B as in the lemma, and let I be the index set of B.

Pick ξ∈ω_1^L∖I. By the disjoint-approximation property, A_ξ∩|B| is finite. Thus

    D = A_ξ ∖ |B|

is an infinite set in L. In L choose a bijection e:ω×{0,1}×ω→D. For n∈ω and i∈{0,1}, let the binary sequence x_{n,i} be given by

    x_{n,i}(k) = c(e(n,i,k)).

The two sequences for any n are forced to be distinct: below any finite Cohen condition one can extend the condition at a new pair of coordinates e(n,0,k), e(n,1,k) to give them different bits. In other words 1_P forces them to be distinct, for every n.

Use the lexicographic ordering on binary sequences, and define a subset r of ω by

    n∈r  iff  x_{n,0}<lex x_{n,1}.

This is a set of L[c∩A_ξ], since the ground function e and bits of c restricted to D suffice. Also c∩A_ξ∈M_1 (its natural name is fixed by the pointwise stabilizer of A_ξ, using the singleton disjoint approximation); as M_1 is a transitive inner model of ZF containing L and this real, it contains L[c∩A_ξ]. Thus r∈M_1⊆M, as is ω∖r.

Let dot(r) be the ordinary P-name defined by this comparison. Because U is an ultrafilter on ω in M, exactly one of r and ω∖r lies in U. Call the one which lies in U s, and take dot(s) to be the corresponding name dot(r) or its complement, making this choice externally after fixing the actual c. Also, because U is free, the intersection of any two elements of U is infinite. This last assertion involves only the actual elements of the set U, all subsets of ω, and is absolute to L[c]. Therefore the ordinary forcing theorem in L[c] supplies a finite condition p∈c such that

    p forces dot(s)∈dot(U) and
      for all a,b∈dot(U), a∩b is infinite.                    (2)

It is not being claimed that U decides all subsets of ω in L[c]; that would use a false absoluteness assertion. Only membership of the particular s and the pairwise infinite-intersection assertion are used.

Put F={n : dom(p) meets {e(n,i,k):i<2,k∈ω}}. This is a finite subset of ω in L. Define π to be the following permutation of ω in L:

    π(e(n,0,k))=e(n,1,k) and π(e(n,1,k))=e(n,0,k)
         for n∉F and all k;
    π(j)=j otherwise.

We verify every property of this permutation needed by the source's symmetric system.

1. π fixes the support pointwise, since it moves coordinates only in D and D∩|B|=∅. Thus π∈fix(B), once membership in G is established.
2. π[A_ξ]=A_ξ exactly, since π permutes a subset D of A_ξ and is the identity elsewhere. If γ≠ξ then A_γ∩D is finite by almost disjointness, so π changes A_γ only by removing and adding finitely many points. Consequently π[A_γ]=^* A_γ for every γ, and π implements the identity index permutation. That permutation is bounded, so π belongs to the actual source group G, indeed to K. This argument does not enlarge G to all permutations of ω or invoke automorphisms flipping individual bit values.
3. πp=p, since π fixes every coordinate in dom(p).
4. For n∉F the action on the compared streams swaps the two streams; because they are forced distinct, the lexicographic comparison reverses. For n∈F it leaves both streams unchanged. Hence 1_P forces π dot(r) to agree with ω∖dot(r) outside F. Whether dot(s) names r or its complement, this yields

       1_P forces dot(s)∩π dot(s) ⊆ check(F).                  (3)

Now apply π to the membership assertion of (2). The ordinary forcing automorphism lemma, πp=p, and (1) give

    p forces π dot(s)∈π dot(U)=dot(U).

Using also (2), the condition p therefore forces the intersection dot(s)∩π dot(s) to be infinite. This contradicts (3), since F is finite. The contradiction establishes the theorem. ■

## Scope of the conclusion

The argument proves the negative answer to Question 10.16 for the source's Bristol model, regardless of the permutable family and the later Bristol sequence. The support argument actually excludes in M_1[H_ρ] any family U of subsets of ω which decides every first-stage real, is a free filter there in the pairwise-infinite-intersection sense, and contains the chosen decisions. Later Bristol stages cannot repair this by adding an ultrafilter, because the established 1-set stabilization proposition places every putative such family back in M_2.

This is a paper proof based on the cited symmetric-extension results; it is not a formalized Lean proof. It asserts neither the absence of ultrafilters on every other set nor an answer to the other questions about weak choice principles.


**Prior-art check (27 December 2026).** The source's published Question 10.16 remains explicitly posed. Targeted web, WRS and aiXiv queries found no corresponding answer; the public Hexagon search returned zero results for `Bristol model` and `Karagila`. Five `free ultrafilter` matches concerned other questions and models, not Bristol's construction. These checks do not establish priority. Independently AI-reviewed paper proof, not human referee review.
