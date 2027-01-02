# HOD covering without cardinal-correctness at aleph fixed points — Question 6.4, partial result

**Status (2027-01-02):** AI-assisted paper-proof candidate; not independently reviewed, no Lean proof, not a complete answer to the general question. The contribution is a restricted affirmative theorem and a localization of any counterexample.

Source: Benhamou–Cummings–Goldberg–Hayut–Poveda, [*Compactness phenomena in HOD and the Optimality of Magidor's Covering theorem*, arXiv:2608.24190v2](https://arxiv.org/html/2608.24190v2), Theorems 4.5, 4.7, 4.8 and Question 6.4. Read the hypotheses of Theorem 4.8 as in the paragraph immediately preceding it: the local covering hypothesis is over **V-cardinals** below the strong limit. All sizes in this note are computed in V. We use the published argument of Theorem 4.7 at the top cardinal, not its conclusion as a hypothesis at smaller ordinals.

## Statement

Work in ZFC. Let K be an infinite strong limit cardinal of uncountable cofinality. Suppose that for each V-cardinal L<K, every subset of L of size at most cf(L) has a superset in HOD contained in L of size at most cf(L) (the source's cf(L)^+-cover property). The proof below uses the hypothesis only for sets of size exactly cf(L).

For clarity, the full covering property at a means that every X⊆a has a HOD cover Y⊆a with |Y|=|X|.

**Theorem.** If full covering fails somewhere at or below K, there exist a<K, a regular infinite cardinal t, and X⊆a of size t having no HOD cover of size t, with:

1. t=cf(a)<|a|, and a is a HOD-cardinal but not a V-cardinal;
2. t≥cf(K); the order type of the V-cardinals in [a,K) is at most t;
3. if 2^t<|a|, then a is regular in HOD.

In particular, if aleph_K=K, full covering holds at every a≤K without cardinal-correctness of HOD below K. This includes every strongly inaccessible K and every singular strong-limit aleph fixed point of uncountable cofinality.

## Proof of 1 and 2

First there is a failure strictly below K. Otherwise if K is singular, Theorem 4.7 gives full covering at K as well. If K is regular, a subset of K of size <K is bounded and hence covered by the assumption of full covering everywhere below K; for size K, use K itself.

Among all failures below K, choose t to be the **least size of an offending set globally**; only then choose the least a<K admitting an offending set X of size t. In particular at *every* ordinal below K, all sets of size <t have exact-size covers, and at every ordinal below a all sets of size ≤t do. This order of minimization is important when the index of an enumeration may exceed a.

Finite sets of ordinals are in HOD, so t is infinite. Since a is itself in HOD, t<|a|. If a were a successor, cover the part of X below its predecessor and adjoin the last ordinal if necessary; the size remains t. Also if X were bounded in a, minimality of a would give a cover. Thus a is limit and cf(a)≤t.

Suppose c=cf(a)<t. In V choose an increasing cofinal sequence (a_i : i<c) in a. For every i<c choose a HOD cover Y_i⊆a_i of X∩a_i of size ≤t by the two minimality properties. Put

    C = {Y⊆a : Y∈HOD and |Y|^V≤t}.

C is an ordinal-definable set of hereditarily ordinal-definable elements, so C∈HOD (no V-enumeration is assumed to be in HOD). The HOD canonical well-order gives a bijection e:b→C in HOD for some ordinal b. As V sees |b|≤2^|a|<K and K is initial, b<K. The set of indices I={e⁻¹(Y_i):i<c} has V-size ≤c<t. By global minimality of t, I has a HOD cover J⊆b of size |I|. The union of e[J] belongs to HOD, contains X and has size ≤c·t=t. This contradicts the choice of X. Consequently t=cf(a) (regular).

If a is not a HOD-cardinal, choose a HOD bijection from b<a onto a. Pull X back and cover it using the minimality of a, then map the cover forward; contradiction. If a is a V-cardinal, the assumed cf(a)^+-cover property at a covers X. Hence a is not a V-cardinal.

For any V-cardinal L∈[a,K) with cf(L)=t, the same local covering hypothesis at L covers X; intersect the HOD cover with a. So no such L exists. The V-cardinals above a and below K are cofinal in K. Their increasing enumeration is continuous at nonzero limit indices in its domain (a supremum of increasing cardinals is a cardinal). If the order type were >t, the cardinal at index t would have cofinality t, impossible. Its order type is therefore ≤t, and cofinality of K is ≤t.

If aleph_K=K, then for any a<K and regular infinite t<K choose b<K with aleph_b≥a. As K is initial and a limit cardinal, b+t<K, and aleph_(b+t)<K. That cardinal is ≥a and has cofinality t, contradicting the preceding obstruction. This proves the fixed-point assertion.

## Proof of 3: an envelope argument

Assume 2^t<|a| and a is HOD-singular. Fix in HOD an increasing cofinal map d:b→a with b<a. In V, choose a cofinal subset of b of size ≤t (cf(b)=cf(a)=t). By minimality of a, this subset has a HOD cover of size ≤t. Applying d yields a HOD cofinal set in a of V-size ≤t. Write (a_i:i<h) for its increasing enumeration in HOD, where |h|≤t and cf(h)=t≥ω₁.

For each i<h, in HOD uniformly enumerate all HOD subsets of a_i of V-size ≤t. Call the enumeration (Y^i_j:j<b_i). The whole sequence of enumerations is in HOD: the collections are ordinal definable from the HOD cofinal sequence and t, and the HOD well-order chooses their canonical enumerations.

For each Z⊆a of size ≤t (not necessarily in HOD), let f_Z(i) be the least j such that Z∩a_i⊆Y^i_j. Such j exists by the minimality of a. Define Z≺W when f_Z(i)<f_W(i) for all sufficiently large i<h. This relation on a set is well-founded in V: any infinite descending sequence would have an eventual threshold common to all its adjacent pairs since cf(h)>ω, giving an infinite decreasing sequence of ordinals. Let r(Z) be its well-founded rank.

For a rank value r, put U_r=⋃{Z:r(Z)=r}. This is an ordinal-definable subset of a, so it is in HOD. We do **not** claim that the family of Z's itself is hereditarily ordinal-definable.

Claim |U_r|≤2^t. For each Z of rank r define its V-envelope A_Z=⋃_{i<h}Y^i_{f_Z(i)}. It has size ≤t, and contains Z. If |U_r|>2^t, recursively for γ<(2^t)^+ select a rank-r set Z_γ and x_γ∈Z_γ outside ⋃_{δ<γ} A_{Z_δ}; that union has size ≤2^t at every step. For δ<γ, f_{Z_δ} and f_{Z_γ} differ at every sufficiently large i: once x_γ<a_i, equality would put x_γ in A_{Z_δ}. Since two sets of the same rank cannot be ≺-comparable, there must be some i<h with f_{Z_δ}(i)>f_{Z_γ}(i). Color {δ,γ} by the least such i. The number of colors is ≤t, so Erdős–Rado ((2^t)^+→(t^+)²_t) gives a homogeneous subset of size t^+. Its first ω members give a strictly decreasing ω-sequence of ordinal values at the fixed coordinate, absurd.

Now take r=r(X). U_r is a HOD cover of X of size ≤2^t<|a|. The increasing enumeration of U_r belongs to HOD and has domain some b<a (because its V-size is <|a|). Pull X back to b, cover there by minimality of a, and map forward. This contradicts the offending property of X and proves 3.

## Scope and prior work

* Theorem 4.8 of the source uses full cardinal agreement; this note adapts its enumeration argument with size-first minimization and adds a cofinality obstruction. The envelope argument adapts Theorem 4.5. The top-cardinal reduction uses Theorem 4.7. No claim is made of originating those methods.
* The original wording of Question 6.4 and its surrounding text remain the reference. If one instead assumes cf(L)^+-cover for **every ordinal** L<K (including noncardinals), the size-first argument proves the conclusion immediately at a; that assumption is stronger than the preceding paragraph's cardinal-only hypothesis.
* The remaining case includes non-fixed-point strong limits with a short final interval of cardinals, and HOD-regular non-V-cardinals as potential first failures. No general counterexample or full removal of cardinal-correctness is established.
* Searches for the exact question, HOD covering/cardinal-correctedness and Hexagon/GitHub matches on 2027-01-02 found the source v2 and related articles but no directly indexed identical fixed-point result. This is not an exhaustive novelty or expert review.
