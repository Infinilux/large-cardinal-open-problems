# Keisler's isomorphism principle at aleph-one forces small category uniformity

**Update (2026-12-31):** [The category sandwich](CategorySandwich.md) now gives a candidate affirmative proof of the specific remaining clause of Goto Q6.1(2), KT(ℵ₀) ⇒ non(𝓜)≤cov(𝓜), from the directedness of the covers in §4. Statements below that this clause was still open describe the earlier version. The Sacks-model question remains separate.


**Candidate complete affirmative ZFC answer to Goto, Question 6.1(1).** Tatsuya Goto, *Keisler's theorem and cardinal invariants*, [arXiv:2109.04438v3, p. 10](https://arxiv.org/pdf/2109.04438v3#page=10), asks whether KT(aleph_1) implies a stronger condition than mcf=aleph_1, specifically whether it implies non(M)=aleph_1. The question is repeated in the author's [doctoral thesis, Question 5.6.1(1), p. 65](https://t-goto.jp/phdthesis.pdf#page=67) and in his [Vienna lecture of 16 July 2025, slide 19](https://www.dmg.tuwien.ac.at/fb8/2025_slides/Goto.pdf#page=19).

We prove more: KT(aleph_1) implies both non(M)=aleph_1 and c^exists=aleph_1, in particular cov(N)=aleph_1. The argument is ordinary compactness and an elementary chain with a single fixed nonstandard finite-size bound. It also yields a new necessary bound non(M)≤d for KT(aleph_0); and a direct reading of a published creature forcing separates it from the previous necessary condition c^exists≤d. This affirmatively answers the first formulation of Q6.1(2) as well; the particular cov(M) implication remains open here.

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

This adds a category bound to the existing c^exists≤d from Goto Theorem 4.1 (we also recover that bound by a different elementary pair). We have not established non(M)≤cov(M) from the countable principle. The next section separates our necessary condition from c^exists≤d, answering the more general part of Q6.1(2).

## 5. Sources, scope, and priority

* Exact question checked at [Goto v3 p. 10](https://arxiv.org/pdf/2109.04438v3#page=10), definitions on pp. 1–2 and Theorem 2.5, Corollary 2.6, Theorem 4.1, Fact 4.11, and Corollary 4.12. Also checked the author's [2024 thesis p. 65](https://t-goto.jp/phdthesis.pdf#page=67) and [2025 slide 19](https://www.dmg.tuwien.ac.at/fb8/2025_slides/Goto.pdf#page=19), both repeating the question.
* The cofinally matching description of non(M) is the established Bartoszynski–Judah §2.4.A equality; it is also explicitly used in modern presentations of the eventually-different relational system. The only new set-theoretic ingredient above is the uniformly width-bounded cover transported by the single isomorphism. The proof of the width-bound cover is based on compactness of first-order logic and the externally countable range of ultrapower representatives, not on a general saturation theorem.
* Targeted public searches for the exact question, author/title, non(M), KT(aleph_1), and slalom uniformity in arXiv and indexed WRS, Hexagon, and aiXiv returned the original question and the later re-listings, not a matching answer. These searches have incomplete coverage and are not a priority certificate.
* Suggested importance 4.3/5: this closes a question open in the author's 2025 talk and supplies two sharp necessary restrictions on the continuum diagram for Keisler's principle; it does not decide the entire KT spectrum. The paper proof is a candidate pending expert review and has not been checked in Lean.

## 6. Strict separation from the previous necessary condition: the first formulation of Q6.1(2)

**Theorem (relative consistency over ZFC).** There is a model of

    c^exists = d = aleph_1 < non(M), and not KT(aleph_0).

In particular c^exists≤d is strictly weaker than KT(aleph_0) in the consistency sense asked by Goto. This also supplies the separation sought in the parenthetical motivation for thesis Q5.6.1(3), but does not determine KT(aleph_0) in the Sacks model itself.

The model is not a new creature forcing construction. Use the published forcing of Fischer–Goldstern–Kellner–Shelah, *Creature forcing and five cardinal characteristics in Cichoń's diagram*, Arch. Math. Logic 56 (2017), [DOI 10.1007/s00153-017-0553-8](https://doi.org/10.1007/s00153-017-0553-8), [author-hosted full paper](https://shelah.logic.at/files/95049/1044.pdf). Begin with GCH and choose, for example, all four cardinal parameters κ_nm=κ_nn=κ_cn=κ_sk=aleph_2 in their Theorem 6.2.1. The theorem gives a cardinal-preserving forcing Q with

    d=cov(N)=aleph_1, non(M)=aleph_2.

We show that their **uniform rapid reading**, not just the weaker consequence of adding no random reals, forces c^exists=aleph_1. This distinction is essential: no-random alone would not give the required fixed alphabet and width.

### Fixed intervals from the forcing construction

Theorem 5.4.1 of FGKS, and the proof of Lemma 5.4.2 immediately after it, say that for every name r for an element of 2^omega and every condition p there is a stronger condition q rapidly reading r. For every h in the infinite set w_q of levels of q, the possible values of r restricted to H(<h) under q form a finite set A_h of cardinality at most maxposs(<h). The functions H and maxposs are **ground-model uniform functions of the levels**, not chosen anew for each name or each q. See their [§5.4, pp. 35–36 of the PDF](https://shelah.logic.at/files/95049/1044.pdf#page=36). (Here and below H(<h) is their H(<(h,-1)), the Sacks sublevel.)

Their specific construction of H in [§6.1, PDF p. 38, immediately before (6.1.6)](https://shelah.logic.at/files/95049/1044.pdf#page=38) has, at the Sacks sublevel (h,-1), a positive increment at least h+maxposs(<h) over the preceding sublevel. All other sublevel increments are positive. Thus if h≥1 and

    l_h = H(<h) - H(<h-1),     b_h = max(1,maxposs(<h)),

then l_h ≥ h+maxposs(<h), in particular

    sum_{h≥1} b_h / 2^(l_h) < infinity.                         (4)

For instance each summand is at most 2^(-h), since maxposs(<h) is a positive integer and m/2^m≤1. We can treat the finite initial portion independently. These quantities are fixed once the forcing is constructed.

Let the h-th block of a binary real (h≥1) have coordinates [H(<h-1),H(<h)), of length l_h. Write c(h)=2^(l_h) and hwidth(h)=b_h and fix the bijective binary block coding. Use an arbitrary finite initial segment of length H(<0) to turn any sequence in the product of these alphabets into a binary real. Equation (4) is the summable-ratio requirement in Goto Definition 1.6.

### The ground-model family covers the full product in the extension

Let x be any point of the fixed product in the Q extension, and let r be its binary block concatenation. Using the density of rapid readings, choose q in the generic filter rapidly reading a name for that r. For each h∈w_q with h≥1 define the finite slalom value T_q(h) to be the set of h-th block codes appearing in the possible prefixes A_h of r of length H(<h). Its cardinality is at most maxposs(<h)=b_h. Put T_q(h)=empty outside these levels (and choose any permitted value on initial coordinates).

This is a slalom in the ground universe with the fixed alphabets and widths in (4). It is not necessary to compute one slalom independently of q: under CH the set of **all** ground slaloms in this fixed product has size at most aleph_1, since a slalom is a sequence of finite subsets of finite sets. By the rapid reading property, q forces x(h)∈T_q(h) for every h∈w_q. The set w_q is infinite, so our arbitrary x is hit infinitely often by some member of the ground family. Consequently c^exists≤aleph_1 in the Q extension. The general lower bound cov(N)≤c^exists (or the elementary summable-ratio argument) yields equality.

Since §4 proved in ZFC that KT(aleph_0) implies non(M)≤d, this model refutes KT(aleph_0). It satisfies the old necessary bound c^exists≤d, even with both equal to aleph_1. The first, more general question in Goto Question 6.1(2) therefore has an affirmative answer, with explicit stronger necessary condition max(c^exists,non(M))≤d. The specific proposed strengthening non(M)≤cov(M) remains unproved here.

This section uses exactly previously published forcing and its rapid-reading estimates, credited above. The extra application is the observation that the fixed H-increments bound a **block** slalom with summable ratios for the entire product, which is stronger than a mere covering by ground-model null sets. The original Q6.1(2) and its separation motivation in the thesis were checked against these precise definitions. Targeted literature searches have not located this application; novelty remains provisional.

## 7. Higher-cardinal extension with genuinely finite widths

There is a uniform analogue for all infinite regular cardinals, using finite subsets even at uncountable indices. Adopt Goto's notation KT(κ;μ,λ) for the generalized principle on an index set of size κ, languages of size at most μ, and models of size at most λ, with a uniform ultrafilter on κ (as in [2025 slides 7, 10 and 17](https://www.dmg.tuwien.ac.at/fb8/2025_slides/Goto.pdf)). Write nm(κ), respectively cv(κ), for the least size of a family of members of κ^κ cofinally matching every member, respectively containing an eventually different member from every member. Equivalently these are b_κ(neq*) and d_κ(neq*) in Brendle–Brooke-Taylor–Friedman–Montoya, [Cichoń's diagram for uncountable cardinals, Definition 16 and Corollary 19](https://eprints.whiterose.ac.uk/118463/1/cichon-large%28revised%29.pdf#page=9).

**Theorem.** For every infinite regular κ:
1. KT(κ;aleph_0,κ^+) yields a uniform ultrafilter U on κ and κ^+ many finite-valued slaloms S_alpha:κ→[κ]^{<omega}, all with a common pointwise width g:κ→omega, such that for every f∈κ^κ some alpha has {i:f(i)∈S_alpha(i)}∈U. Hence nm(κ)=κ^+.
2. KT(κ;aleph_0,κ) implies nm(κ)≤d_κ. In both cases these conclusions hold already for a suitable individual pair of models of the same finite relational language, not merely for the full language quantification.
3. If κ is strongly inaccessible, these imply respectively non(M_κ)=κ^+ and non(M_κ)≤d_κ, by the established higher cofinal-matching characterization. No assertion of that characterization at a successor cardinal is made.

**Proof.** Replace the X-sort of A by κ, keep F=[κ]^{<omega}, and keep the size-bound sort K=omega with its ordinary order. This structure has cardinality κ irrespective of the value of κ^{<κ}. As before compactness produces a nonstandard k_* in an elementary extension.

For assertion 1 take a model B made of an elementary chain of length κ^+, with each stage of size at most κ, covering the X-sort at every stage by one element of the F-sort satisfying the nonstandard size bound. This is achieved by the identical first-order finite satisfiability argument (1). At limits below κ^+ the union of the earlier models has size at most κ, so elementary diagram plus downward Löwenheim–Skolem supplies the next stage of the required size. The final B has size at most κ^+ and its bounded-size cover absorbs every subset of its X-sort of external size at most κ. For ultrapowers indexed by κ, any one represented point has range of size at most κ. Consequently the proof of (3) carries over word for word and gives (1)'s finite-valued slalom cover. In particular k_* is transported to a natural-number-valued function, not to a κ-valued bound.

If κ is uncountable regular and a sequence S(i) of finite sets hits f on a set of cardinality κ, then some fixed finite list position j accounts for κ many hits: enumerate each S(i) in its ordinal ordering and partition the hit set into countably many list positions. For j<omega select that position wherever present, using 0 elsewhere. This replaces each slalom by countably many functions, one of which cofinally matches f. In the countable case use the finite-block argument of §3. Thus nm(κ)≤κ^+. Conversely every family of at most κ many functions admits one function eventually different from all of them: enumerate f_alpha (alpha<κ) and at i choose a value outside {f_alpha(i):alpha≤i}, which has size <κ. This gives nm(κ)≥κ^+, as claimed.

For assertion 2 build B instead as an elementary chain of length κ with stages of size <κ. In an uncountable regular κ this can start with a countable elementary submodel of the standard A, then a countable extension realizing the nonstandard k_* type. At every stage add a bounded-size F-element containing the whole prior X-sort; its type is finitely satisfiable as above and the new stage can have size at most the previous size plus aleph_0. Unions at stages of cofinality <κ remain of size <κ by regularity. Denote the elements so produced by s_alpha. Any element y of X^B lies in some stage, and hence is contained in s_alpha for all sufficiently large alpha. For an arbitrary κ-sequence y(i) in X^B, assign to each i an ordinal a(i)<κ beyond the stage containing y(i). A dominating family (p_j:j<d_κ) in κ^κ then yields a cover of the X-sort of B^κ/V by the bounded-size sets represented by i↦s_{p_j(i)}. Membership follows on a cobounded, hence V-large set, for every uniform V. Transport this cover to A^κ/U along the isomorphism supplied by KT. We obtain at most d_κ finite-width slaloms and hence a cofinally matching family of size at most d_κ, as before. For κ=omega assertion 2 is exactly §4. Assertion 3 is now the known equality of nm(κ) and non(M_κ) for strongly inaccessible κ. □

### SAT gives the largest eventually-different covering number at every regular cardinal

There is also a partial result on Goto's thesis Q5.6.2(1), without any inaccessibility or cardinal-arithmetic hypothesis:

    SAT(κ;aleph_0,κ) ⇒ cv(κ)=2^κ    for every infinite regular κ. (5)

The witnessing uniform U is regular. Here is a direct proof which does not assume the ultrafilter is regular in the statement of SAT. Take the ultrapower of ([κ]^{<omega},⊆). Its size is at least κ^+: construct κ^+ eventually pairwise different functions κ→κ by the usual recursion, listing the at most κ previous functions at each step and at coordinate i avoiding the first |i|+1 of their values. Their singleton representatives are pairwise distinct modulo a uniform ultrafilter. In particular the asserted saturation is above κ. The type requiring one finite-set element to contain each of the κ constant singleton elements is finitely satisfiable and hence realized by a representative (a_i:i<κ). For each γ<κ put X_γ={i:γ∈a_i}; these are in U and each coordinate lies in finitely many of them. This proves regularity.

Also |κ^κ/U|=2^κ: for each ground subset B⊆κ, code the intersection B∩a_i by the natural number whose binary digits indicate membership in the increasing enumeration of the finite set a_i. Two distinct subsets differ at some γ, and their codes differ at every coordinate in X_γ. Thus these 2^κ functions have distinct U-classes.

Put m(i)=max(1,|a_i|). This fixed finite bound is at least n on a U-large set for every n, since it contains the chosen n distinct constants on an intersection of finitely many X_γ. Partition κ into successive finite intervals I_i of length m(i), i<κ. For every finite interval the set κ^{I_i} has cardinality κ, so choose a bijection e_i:κ^{I_i}→κ. No assumption κ^{<κ}=κ or κ^aleph_0=κ is needed.

Given F⊆κ^κ of cardinality <2^κ, encode each f as i↦e_i(f restricted to I_i). Now use the ultraproduct of the inclusion orders [κ]^{≤m(i)}, each of size κ. The injection of κ^κ/U by singleton representatives shows that this ultraproduct has size exactly 2^κ. The type requiring S to contain every coded singleton is finitely satisfiable: for a finite list of length n, m(i)≥n on a U-large set. Saturation gives one representative S(i) of finite sets, of width at most m(i), containing each coded function on a U-large set of coordinates. On each I_i assign the j-th coordinate of the j-th decoded candidate in S(i) to the j-th available position, filling all unused places by 0. Concatenation matches each original f at cofinally many positions, since each code is hit on a U-large set and U is uniform. Thus no family of size <2^κ can be eventually-different dominating, proving (5).

This proves the full eventually-different conclusion of the inaccessible-case argument with no cardinal-arithmetic assumptions and with the original countable-language SAT principle. It does not settle the claimed value of cov(M_κ) in general at successors (or arbitrary weakly inaccessible κ), because the equality cv(κ)=cov(M_κ) used at strongly inaccessible κ is not available there. It also does not settle the consistency question 5.6.2(2); a separation of the necessary conditions at an inaccessible κ would suffice, but no such consistency claim is made here.
