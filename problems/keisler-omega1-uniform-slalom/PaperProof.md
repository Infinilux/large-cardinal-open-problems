# Keisler's isomorphism principle at aleph-one forces small category uniformity

**Candidate complete affirmative ZFC answer to Goto, Question 6.1(1).** Tatsuya Goto, *Keisler's theorem and cardinal invariants*, [arXiv:2109.04438v3, p. 10](https://arxiv.org/pdf/2109.04438v3#page=10), asks whether KT(aleph_1) implies a stronger condition than mcf=aleph_1, specifically whether it implies non(M)=aleph_1. The question is repeated in the author's [doctoral thesis, Question 5.6.1(1), p. 65](https://t-goto.jp/phdthesis.pdf#page=67) and in his [Vienna lecture of 16 July 2025, slide 19](https://www.dmg.tuwien.ac.at/fb8/2025_slides/Goto.pdf#page=19).

We prove more: KT(aleph_1) implies both non(M)=aleph_1 and c^exists=aleph_1, in particular cov(N)=aleph_1. The argument is ordinary compactness and an elementary chain with a single fixed nonstandard finite-size bound. It also yields a new necessary bound non(M)≤d for KT(aleph_0); it does not by itself settle the particular cov(M) question in 6.1(2).

## 1. An elementary pair with uniformly bounded external covers

Recall that KT(lambda) asserts that for every two elementarily equivalent structures of size at most lambda in a countable language there is a single nonprincipal ultrafilter U on omega such that their ultrapowers by U are isomorphic. We will only need one finite relational language (equivalently a finite many-sorted language, encoded by unary sort predicates).

Let A be the countable structure with three disjoint sorts:
* X, a copy of the natural numbers;
* F, a copy of the finite subsets of X, including the empty set;
* K, a copy of the natural numbers, with its usual strict order.

The relations are incidence E(x,s) (x belongs to the finite set s) and L(s,k) (the cardinality of s is at most k), together with the order on K. The last relation is part of the language, not an external finiteness test in nonstandard models.

By compactness take a countable elementary extension B_0 of A with an element k_* in K^{B_0} greater than every standard natural number, identified with its constant copy from A. The type requiring this is finitely satisfiable. In every elementary extension B' of B_0, for each externally finite tuple of points x_1,...,x_m from X^{B'}, there is an s in F^{B'} with

    L(s,k_*) and E(x_i,s) for every i≤m.                         (1)

Indeed, for each fixed m, A satisfies the first-order sentence that this holds for every tuple whenever k has at least m predecessors in K (with the evident case m=0). The same is therefore true in B', where k_* satisfies that finite predecessor condition. This argument does not assert that s is externally finite in B'.

Construct a continuous increasing elementary chain (B_alpha: alpha<omega_1) of countable structures extending B_0. At stage alpha take the type

    L(s,k_*) and {E(x,s): x in X^{B_alpha}}.

Every finite part is satisfiable in B_alpha by (1). The elementary diagram and compactness give a countable elementary extension B_{alpha+1} containing a realization s_alpha of this type. At countable limit ordinals take the union, which is countable and elementary. Let B be the union of the entire chain. Then B≡A, |B|≤aleph_1, and the following two properties hold with the **one fixed** bound k_*:

    B models L(s_alpha,k_*) for every alpha<omega_1;
    for every externally countable subset Z⊆X^B, some s_alpha
    is incident with every member of Z.                         (2)

The second property follows from regularity of omega_1: the countably many stages containing the elements of Z have a common bound below omega_1. The realization s_alpha at the next stage covers them. In fact B is uncountable, since A satisfies that every s misses some x, so each s_alpha containing the previous X-sort requires a point outside the previous X-sort in its elementary extension. Only the upper cardinality bound is needed.

## 2. Transport a cover across the ultrapower isomorphism

The following implication holds even if different nonprincipal ultrafilters U,V are allowed on the two sides:

    A^omega/U ≅ B^omega/V  implies
    there are g:omega→omega and (S_alpha:alpha<omega_1)
    with S_alpha(n)⊆omega, |S_alpha(n)|≤g(n) for all n,
    such that for each f:omega→omega some alpha satisfies
    {n:f(n)∈S_alpha(n)}∈U.                                      (3)

To prove it, use the isomorphism in the direction from B^omega/V to A^omega/U. The image of the constant k_* lies in K^{A^omega/U}, hence has a representative g taking values in omega on every coordinate (modify off a U-large set if necessary). Similarly the image of the constant s_alpha is represented by a sequence of actual finite subsets of omega. By Łoś and (2), this sequence satisfies the width bound g(n) on a U-large set. Replace its values by the empty set at every remaining coordinate. This gives S_alpha, without changing the represented ultrapower element. We may increase g pointwise to at least 1.

For any f∈omega^omega take the image of [f]_U under the inverse isomorphism, in X^{B^omega/V}. Represent it by a sequence y(n) with all y(n) in X^B (again change the irrelevant coordinates if needed). Its range is externally countable in the original universe. By (2) choose alpha for which every y(n) is incident with s_alpha. Łoś gives incidence between [y]_V and the constant s_alpha, so transporting to the A ultrapower gives the last assertion of (3). No use of saturation of the ultrapower, regularity of the continuum, or a prescribed ultrafilter is made.

KT(aleph_1) provides exactly such an isomorphism with V=U, since the constructed structures meet the stated size bounds. In what follows it is enough that the conclusion of (3) gives infinitely many hits, since U is nonprincipal.

## 3. Consequences for cardinal characteristics

### Category uniformity

For clarity we give the conversion from uniformly width-bounded slaloms to a family of functions. Partition omega into successive finite intervals I_n of length g(n) (using the positive increased bound). Fix bijections e_n:omega^{I_n}→omega. For each alpha and n list the members of S_alpha(n) in increasing order as s_(alpha,n,j), j<|S_alpha(n)|. Define a real x_alpha in omega^omega by setting its j-th coordinate within I_n to the j-th coordinate of the tuple e_n^{-1}(s_(alpha,n,j)), and filling unused sites of I_n by zero.

Given f∈omega^omega, encode its blocks as the function n↦e_n(f restricted to I_n). Apply (3). For each of infinitely many hit n, the corresponding member of S_alpha(n) is indexed by some j, and x_alpha agrees with f at the j-th site of that interval. Thus for every f some x_alpha agrees with f on infinitely many coordinates.

By Bartoszynski's classical characterization of category uniformity,

    non(M) = min{|H|: H⊆omega^omega and every f∈omega^omega
                        agrees infinitely often with some member of H}.

See Bartoszyński–Judah, *Set Theory: On the Structure of the Real Line* (1995), §2.4.A, Theorems 2.4.1 and 2.4.7 (the eventually-different relational system). We use the equality of cardinal numbers, not the false assertion that every cofinally matching family must itself be nonmeager. Applying the characterization to H={x_alpha:alpha<omega_1} gives non(M)≤aleph_1. Since countable sets are meager, equality follows.

### The weak localization covering characteristic and null covering

In Goto's notation c^exists is the minimum, over finite alphabets c(n) and widths h(n) of summable ratios h(n)/c(n), of the least size of a family of slaloms meeting every member of the product infinitely often (Definitions 1.5–1.6). Choose c(n) powers of two so large that c(n)≥2^(n+2)g(n). Intersect S_alpha(n) with c(n)={0,...,c(n)-1}. By (3) every point of the product of these alphabets is hit infinitely often by some resulting slalom, and the sum of the width ratios is at most ∑_n2^(-n-2)<∞.

This gives c^exists≤aleph_1. Each set

    {x∈product_n c(n): x(n)∈S_alpha(n) for infinitely many n}

is null for the product of the uniform finite measures: the measure of the union of hits at stages n≥m is at most the tail of the summable ratio series. Since the c(n) are powers of two, binary block concatenation is a measure-preserving identification of this product with Cantor space. Therefore this family of at most aleph_1 null sets covers Cantor space, and cov(N)≤aleph_1. Countable unions of null sets are null, so cov(N)=aleph_1. In particular c^exists=aleph_1 as well, either by the same countable-cover observation for every summable finite-alphabet choice or Goto's Fact 4.11.

Combining these arguments proves

    KT(aleph_1) ⇒ non(M)=cov(N)=c^exists=aleph_1.

This is genuinely stronger than the previously known mcf=aleph_1. In the usual model obtained by adding aleph_2 random reals over CH, d=aleph_1 by omega^omega-bounding, so mcf=aleph_1, but cov(N)=aleph_2 (as used in Goto Corollary 4.12). Thus mcf=aleph_1 alone cannot imply the conclusion. The same model has non(M)=aleph_2. This answers the first part in its two formulations.

## 4. A further necessary condition in the countable case

Use instead the countable structure B_0 from §1. Enumerate its X-sort as (y_j:j<omega). For every m, choose s_m in its F-sort satisfying L(s_m,k_*) and containing y_j for all j≤m by (1).

For any ultrafilter V on omega let d_V=cf(omega^omega/V,<_{V}), taking a cofinal family (p_i:i<d_V) of natural-valued functions modulo V. Let t_i(n)=s_{p_i(n)}. For every element [y]_V of the X-sort of B_0^omega/V, take a function a(n) giving the index of y(n) in the enumeration, then choose i with a≤_V p_i. By Łoś the element [y]_V is incident with [t_i]_V. All the [t_i]_V obey the **same** size bound [k_*]_V.

Consequently, if A^omega/U≅B_0^omega/V, the proof of (3) gives a width-bounded U-large hit cover with at most d_V slaloms. The block coding and null cover arguments of §3 now give

    max(non(M), c^exists) ≤ d_V ≤ d.

The inequality d_V≤d follows since a family dominating for eventual domination is cofinal in every nonprincipal ultrapower order. KT(aleph_0) supplies an isomorphism for these countable structures, so in particular

    KT(aleph_0) ⇒ non(M)≤d.

This adds a category bound to the existing c^exists≤d from Goto Theorem 4.1 (we also recover that bound by a different elementary pair). We have not established non(M)≤cov(M) from the countable principle, nor a consistency separation of that principle from the two displayed necessary bounds. No claim of answering the particular second question is made.

## 5. Sources, scope, and priority

* Exact question checked at [Goto v3 p. 10](https://arxiv.org/pdf/2109.04438v3#page=10), definitions on pp. 1–2 and Theorem 2.5, Corollary 2.6, Theorem 4.1, Fact 4.11, and Corollary 4.12. Also checked the author's [2024 thesis p. 65](https://t-goto.jp/phdthesis.pdf#page=67) and [2025 slide 19](https://www.dmg.tuwien.ac.at/fb8/2025_slides/Goto.pdf#page=19), both repeating the question.
* The cofinally matching description of non(M) is the established Bartoszynski–Judah §2.4.A equality; it is also explicitly used in modern presentations of the eventually-different relational system. The only new set-theoretic ingredient above is the uniformly width-bounded cover transported by the single isomorphism. The proof of the width-bound cover is based on compactness of first-order logic and the externally countable range of ultrapower representatives, not on a general saturation theorem.
* Targeted public searches for the exact question, author/title, non(M), KT(aleph_1), and slalom uniformity in arXiv and indexed WRS, Hexagon, and aiXiv returned the original question and the later re-listings, not a matching answer. These searches have incomplete coverage and are not a priority certificate.
* Suggested importance 4.3/5: this closes a question open in the author's 2025 talk and supplies two sharp necessary restrictions on the continuum diagram for Keisler's principle; it does not decide the entire KT spectrum. The paper proof is a candidate pending expert review and has not been checked in Lean.
