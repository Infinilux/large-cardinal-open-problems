# I2 suffices for existential equivalence of all free LD algebras

**Scope.** Cramer–Ho–Miller Edwards–Trang, [*Free Left Distributive Algebras and a Canonical Extension*, arXiv:2604.08768v1, Theorem 36(1), pp. 16–18](https://arxiv.org/pdf/2604.08768v1#page=16), prove that A_n and A_m have the same existential first-order theory for all positive n,m≤ω using I1. Their Question 66, p. 34, asks whether that conclusion and two further results can be proved in ZFC or imply Con(ZFC).

We show that the existential-theory conclusion already follows from **I2**, a strictly earlier axiom in the standard rank-into-rank hierarchy. We do not resolve its provability in ZFC, the proposed consistency lower bound, or the other two conclusions in Question 66.

The proof below extends the inverse-limit and iterated-range method in Brooke-Taylor–Cramer–Miller Edwards, [*A free two-generated left distributive algebra of embeddings*, arXiv:2508.02244, especially Proposition 19, Lemma 21 and Theorems 23–24](https://arxiv.org/pdf/2508.02244#page=17). The many-generated construction is independently derived here; importantly, the [11 September 2026 ESI lecture of Sheila Miller Edwards](https://www.esi.ac.at/events/t3386/) already publicly announced joint work with Brooke-Taylor extending the free-embedding-algebra result to countably and continuum many generators. That announcement must be credited. We claim no priority for the many-generated embedding construction; the purpose of this manuscript is to exhibit carefully the I2 upper bound for the specific existential-theory conclusion using this method.

## 1. Setup and previously established results

Let j:V_λ→V_λ be a nontrivial Σ¹₁-elementary rank-to-rank embedding, equivalent to I2 by Theorem 10 of arXiv:2508.02244. Write E_λ for the nontrivial rank-to-rank embeddings whose critical sequences are cofinal in λ. Let κ_m=j^m(crit(j)), and write j_m for the right powers defined by

\[
 j_0=j,\qquad j_{m+1}=j\cdot j_m,
\]

where · is application of embeddings and composition is denoted ∘. Then crit(j_m)=κ_m, each j_m is Σ¹₁-elementary, and (Lemma 7 of arXiv:2508.02244)

\[
 j_m(\kappa_t)=
 \begin{cases}
 \kappa_t & t<m,\\
 \kappa_{t+1}&t\ge m.
 \end{cases}
\]

We use the following exact results of that paper:

1. **Closure and inverse limits:** Theorem 11 gives preservation of Σ¹₁-elementarity under composition and application. Proposition 14 gives it for an inverse limit of Σ¹₁-elementary embeddings whenever the liminf of their critical points is λ. The inverse limit is obtained by finite initial compositions on each V_α once the remaining factors fix V_α.
2. **Square roots with range and agreement:** Lemma 16: for any Σ¹₁-elementary p∈E_λ and finite tuples ā,b̄ in V_{λ+1}, there is an elementary p̂∈E_λ such that p̂·p̂=p, ā⊆rng⁺(p̂), and p̂(b)=p(b) for every b in b̄. Here rng⁺ uses its canonical extension; on V_λ it is the ordinary range.
3. **Propagation of gaps:** Lemma 21: for cardinals crit(k)<δ<μ<λ, if Def_{V_λ}(rng(k)∪V_δ) misses [δ,μ), then every finite application descendant k·e_1···e_l whose intermediate critical points are all below δ has range missing [δ,μ). The full iterated range irng(k) is the union over nonempty finite such application descendants, as in Definition 22.
4. **Freeness criterion:** the quadrichotomy proof of Theorem 24 uses that two generators are Σ¹₁-elementary with disjoint iterated ranges. In §4 we spell out the same argument for arbitrary finite generator sets.

These are genuine large-cardinal inputs, not consequences claimed from ZFC alone.

## 2. Omission patterns for inverse limits

For any infinite coinfinite A⊆ω, let a_0<a_1<⋯ enumerate A. Define nonnegative integers

\[
 r_0=a_0,\qquad r_m=a_m-a_{m-1}-1\quad(m>0).
\]

Define K_A to be the inverse composition of r_m copies of j_m for m=0,1,2,…, in increasing m-order from left to right. Zero copies are omitted, and a finite power here means a power under composition, not application. Since ω\A is infinite, there are infinitely many nonzero r_m. The sequence of critical points of the factors has liminf λ: each m contributes only finitely many factors, and the κ_m increase cofinally in λ. Thus Proposition 14 gives a nontrivial Σ¹₁-elementary rank embedding K_A. More explicitly, letting m* be the least index of a nonzero r_m, its critical point is κ_{m*}: all factors fix V_{κ_{m*}} and K_A(κ_{m*})=κ_{a_{m*}}>κ_{m*}. The endpoint computation below gives K_A(κ_t)=κ_{a_t}, with a_t>t for all t≥m*, so the critical sequence increases cofinally along the original κ-chain. Hence K_A∈E_λ in the source convention.

For any m<ω and any α∈[κ_m,κ_{m+1}), the inverse limit agrees on α with the composition of all factors through block m (later factors fix α). The endpoints κ_m and κ_{m+1} are mapped by this finite composition to κ_{a_m} and κ_{a_m+1}. Indeed composition acts right-to-left on an input, and at each factor j_t, t≤m, the index of an endpoint is increased by one. The total number of factors through block m is a_m−m. Therefore

\[
 K_A[\kappa_m,\kappa_{m+1})\subseteq
     [\kappa_{a_m},\kappa_{a_m+1}).
\]

All factors fix ordinals below κ_0. In particular K_A's range misses every interval of the critical sequence whose index lies outside A. We require the stronger definability gap, established next.

## 3. Definability gaps and disjoint iterated ranges

We claim that for every d∉A,

\[
 [\kappa_d,\kappa_{d+1})\cap
 \operatorname{Def}_{V_\lambda}(\operatorname{rng}(K_A)\cup V_{\kappa_d})
 =\varnothing. \tag{1}
\]

Write n_f(m−1)=∑_{t<m}r_t; this is zero for m=0. Each omitted index d has the unique form

\[
 d=m+n_f(m-1)+u,\qquad 0\le u<r_m.
\]

To verify this, for m=0 the indices so represented are [0,a_0); for m>0 they are precisely [a_{m-1}+1,a_m). These intervals partition ω\A.

Split the inverse composition for K_A as p∘q, where p contains all factors from blocks t<m and the first u copies from block m, while q starts with one of the remaining copies of j_m and continues with the remaining composition. Thus p is a finite composition (possibly the identity), p(κ_m)=κ_d, p(κ_{m+1})=κ_{d+1}, and q fixes V_{κ_m}. Because q begins on the left with j_m, we may write q=j_m∘q′ and its range misses [κ_m,κ_{m+1}). All these compositions/limits are genuine elementary embeddings by the preceding inputs.

Fix finitely many parameters b_1,…,b_r in rng(K_A) and a_1,…,a_s in V_{κ_d}. Suppose first p is nonidentity. It is Σ¹₁-elementary, so Lemma 16 supplies a square root p̂ that agrees with p at κ_m, κ_{m+1}, and p^{-1}(b_i) for every i, and with all a_i in its range. In applying the lemma, all the desired range parameters a_i belong to V_λ, so ordinary range membership follows from extended range membership. Also p̂^{-1}(a_i)∈V_{κ_m}, because rk(a_i)<κ_d=p̂(κ_m); therefore it belongs to rng(q), as q fixes all of V_{κ_m}. Each p^{-1}(b_i) belongs to rng(q) by b_i∈rng(p∘q). Hence all a_i,b_i are in rng(p̂∘q).

The interval [κ_d,κ_{d+1}) is missed by rng(p̂·j_m). More explicitly, j_m has no ordinal image in [κ_m,κ_{m+1}), and this absence is expressible using the graph of j_m restricted to κ_{m+1}, which is a set of V_λ. Applying p̂ to that restriction gives (p̂·j_m)↾p̂(κ_{m+1}), so the corresponding interval with both endpoints moved by p̂ is still missed. Values of arguments at least p̂(κ_{m+1}) cannot be in the interval, since every elementary embedding is increasing and nondecreasing above the identity on ordinals. The braid law

\[
 p̂\circ j_m=(p̂\cdot j_m)\circ p̂
\]

now implies that rng(p̂∘q) also misses that interval. Its range is an elementary substructure of V_λ; any element uniquely first-order definable in V_λ from parameters in that range must itself belong to the range. In particular no ordinal in the claimed gap is definable from the chosen parameters.

If p is the identity, then d=m and all a_i already belong to rng(q), while b_i∈rng(q) by definition. Its range misses the same interval [κ_m,κ_{m+1}). The elementary-substructure argument applies directly. Since finite tuples of parameters were arbitrary, this proves (1) in both cases.

Let A,B be distinct infinite coinfinite subsets of ω with finite intersection. Define irng*(K)={K}∪irng(K), allowing a chain of length zero. Suppose for contradiction that some e belongs to irng*(K_A)∩irng*(K_B). This provides two fixed finite application chains (possibly empty) to e, one starting at K_A and one at K_B. Choose N large enough that the critical points of both initial embeddings K_A,K_B and every intermediate embedding in both chains are below κ_N and all elements of A∩B are below N. For every d≥N either d∉A or d∉B. By (1), Lemma 21 applied to the corresponding nonempty chain implies that rng(e) misses [κ_d,κ_{d+1}); if that chain is empty use (1) directly. Thus its ordinal range is bounded below κ_N, contradicting that e:V_λ→V_λ is increasing on ordinals and λ=sup_d κ_d. We conclude

\[
 A\cap B\text{ finite}\quad\Longrightarrow\quad
          \operatorname{irng}^*(K_A)\cap\operatorname{irng}^*(K_B)=\varnothing .
 \tag{2}
\]

## 4. Freeness for arbitrarily many labels

Choose any finite family A_0,…,A_{n−1} of pairwise almost disjoint infinite coinfinite subsets of ω; the n residue classes for n≥2 suffice. Let K_i=K_{A_i}. By §3 their iterated ranges are pairwise disjoint, and all K_i are Σ¹₁-elementary.

For completeness, the following is precisely the quadrichotomy reasoning of Theorem 24 of arXiv:2508.02244, with n variable symbols instead of two. Evaluate free LD terms in the K_i. If two terms s,t are unequal under the LD identity, the quadrichotomy theorem in the conservative application-and-composition extension gives either an iterated left-subterm inequality in one direction or a variable clash. In the first case the evaluated embeddings cannot be equal by irreflexivity of the iterated left-subterm relation on rank embeddings. In the second case there is a common initial word p in the application/composition language (possibly empty), and distinct free variables x_i,x_j at its two divergent positions, with p x_i below s and p x_j below t in the left-subterm comparison as in the source proof.

If p is nonempty, its evaluation P is Σ¹₁-elementary by closure of these embeddings under both operations, hence Σ¹₂-elementary by Martin's theorem (Theorem 12). The assertion that two embeddings have disjoint iterated ranges with length zero allowed is Π¹₂ in their predicates, just as in the source proof of Theorem 24 (the added empty-chain possibility is only a finite disjunction). Consequently P transports the disjointness (2) of K_i,K_j to that of P·K_i,P·K_j. If p is empty use the original pair directly.

Every strict left-subterm extension is an application descendant, and a nonstrict one permits the empty chain. Equality of the evaluations of s,t would contradict the disjointness of the two enlarged iterated ranges. This is why the length-zero refinement in (2) is useful.

This proves that the evaluation homomorphism of the free LDA A_n into the algebra generated by K_0,…,K_{n−1} is injective. In fact, the same proof applies to every family of K_A indexed by a pairwise almost disjoint family of infinite coinfinite A, because each comparison uses only finitely many variables. An almost disjoint family of size 2^{ℵ₀} is given by coding the finite initial segments of each infinite binary branch by natural numbers. Thus the method yields even that many free generators; the earlier workshop announcement noted in the scope must be credited for this broader many-generator result.

## 5. Transfer to the one-generator algebra

Now fix the original j giving the right powers, and let A_j be its one-generated application algebra, isomorphic by Laver's theorem to A₁. Let ⟨δ_l:l<ω⟩ be the increasing enumeration of critical points of elements of A_j. It is cofinal in λ, since it includes all κ_m. Let

\[
 A_{j,l}=\{e\cap^* V_{\delta_l}:e\in A_j\}
\]

be the weak-restriction algebras in §6 of arXiv:2508.02244. The weak intersection e∩* V_δ records all pairs (a,b)∈V_δ² such that b∈e(a). As explicitly stated there (Theorem 26 and surrounding text), the finite-level projection supports application and composition, agreeing with those operations on embeddings. This can also be checked in Laver's original [*On the algebra of elementary embeddings of a rank into itself*, arXiv:math/9204204, p. 3 before Lemma 2, and Theorem 11(i)–(iv), p. 12](https://arxiv.org/pdf/math/9204204#page=12): weak-restriction equality is a congruence for application and composition on the rank embeddings; the projection of the application-and-composition algebra P_j is represented by the first 2^l left powers of j, allowing the zeroth (identity). Its identity projection is also represented by the nonzero left power j_(2^l) whose critical point is δ_l, and every positive left power belongs to A_j. Thus every finite composition of A_j elements has its projected weak restriction in A_{j,l}, not merely in a potentially larger composition algebra. The inverse limit D_j is the family of embeddings whose weak restrictions at all these levels belong to A_{j,l}; the source identifies this inverse limit with that of the finite Laver tables.

For each A⊆ω as above and l<ω, all sufficiently late factors in K_A fix each element of V_{δ_l}. Thus on V_{δ_l} the inverse limit agrees with a finite composition of the j_m, which belong to A_j. Its weak restriction is consequently in A_{j,l}. This proves K_A∈D_j for all the many-generator embeddings constructed above, not just for the original two-period pattern.

Let an existential sentence in finitely many LDA variables be true in A_n. Since A_n is generated by its free generators, choose terms representing the witnesses and replace the quantified witnesses by those terms. Reduce the resulting quantifier-free formula to a true finite conjunction of equations and inequations (choose a satisfied disjunct of a disjunctive normal form). Each equality of terms is an LD identity in the free algebra.

Evaluate the terms on K_{A_0},…,K_{A_{n−1}} from §4. All the required inequations hold by freeness. There is one common finite level l at which all these inequations are detected by the weak restrictions: if embeddings e,f differ, pick x with e(x)≠f(x), then a member of the symmetric difference of e(x),f(x); these finite-rank witnesses occur in V_{δ_l} for large enough l. For each variable choose a representative h_i∈A_j of the weak restriction of K_{A_i} at that same level. Such representatives exist by membership in D_j. Since the weak projections respect application at this level, every required inequation remains true of the h_i (unequal projections imply unequal embeddings). Every positive LD identity remains true as well. These witnesses therefore realize the original existential sentence in A_j≅A₁.

Conversely A₁ embeds in A_n by freeness, so true existential sentences in A₁ also hold in A_n. The case A_ω follows because any existential sentence witnesses its quantifier-free formula using finitely many finite terms, which involve only finitely many free generators; restrict to the corresponding finite free subalgebra. We have proved the full equivalence

\[
 \mathrm{ZFC}+I2\quad\Longrightarrow\quad
     A_m\equiv_{\exists} A_n\ \text{for all}\ 1\le m,n\le\omega.
\]

This removes the use of I1 from this one upper-bound theorem, while retaining the rank-into-rank I2 assumption. The explicit open disjunction in Question 66 (a ZFC proof versus a consistency-strength lower bound) is left untouched.

Independent mathematical review passed the exact I2 sources, inverse-limit omission patterns, definability gaps and range propagation, many-generator quadrichotomy and weak-restriction congruence from Laver, and simultaneous finite inequation transfer. The source workshop announcement is explicitly credited; no priority is claimed for the many-generator construction. This is an upper-bound supplement to Q66, not an answer to its ZFC-only question, not a reduction of all the hypotheses used in Q67, and not a new original-question count. No Lean or peer review.
