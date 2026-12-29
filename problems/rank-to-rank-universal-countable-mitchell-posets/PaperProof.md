# Every countable partial order occurs in the rank-to-rank Mitchell order

**Candidate complete answer to both Ben-Neria–Müller Questions 5.1 and 5.2, with a stronger order-realization theorem.** Source: Omer Ben-Neria and Sandra Müller, *Infinite decreasing chains in the Mitchell order*, Archive for Mathematical Logic 60 (2021), 771–781, [DOI 10.1007/s00153-021-00762-x](https://doi.org/10.1007/s00153-021-00762-x), [published PDF §5, Questions 5.1–5.2](https://d-nb.info/1231684151/34#page=10), [arXiv:1908.10224v3](https://arxiv.org/abs/1908.10224v3). Their Lemma 2.2 uses the ordinary tree orientation (initial segments below extensions). The companion independently audited `An infinite binary Mitchell tree from one rank-to-rank extender` constructed the opposite, ill-founded orientation, and was intentionally conservative about the original questions' orientation. Here we realize **every countable partial order**, so all countable trees in either orientation, including trees with nodes of transfinite height, are covered under the original hypothesis. We use the canonical-extender preliminaries and the permanent-gap lemma proved in the companion paper; their needed forms are reproduced with complete proofs in Appendices A and B so this manuscript is independently checkable.

**Theorem.** Suppose there is a rank-to-rank extender. For every countable strict partial order `(P,<)` there exists one common height λ and a family of distinct rank-to-rank extenders `(E_s:s∈P)`, all over the original V, such that for every s,t∈P,

    E_s ∈ Ult(V,E_t)   iff   s<t.                                  (1)

In particular, every countable partial order is isomorphic to the induced Mitchell relation on a set of same-length rank-to-rank extenders. Taking the ordinary binary prefix order answers Q5.1, and taking any tree order on ω answers Q5.2. Taking their duals answers the ill-founded extension-order interpretations as well. We record this as one stronger theorem covering the two questions, not as several independent results.

## 1. Inputs and notation

Let j:V_λ→V_λ be a nontrivial Σ¹₁-elementary self-embedding obtained from the rank-to-rank extender. We use the standard I2/Σ¹₁ equivalence with the correct target stipulation `V_λ⊆M`; see Andretta–Dimonte, *The iterability hierarchy above I3*, [arXiv:1712.03877, Theorem 2.4](https://arxiv.org/abs/1712.03877). We call such Σ¹₁ self-embeddings at λ admissible. Write E(f) for the canonical length-λ extender derived from an admissible f, J_f for its full ultrapower embedding with `J_f restricted to V_λ=f`, and M_f for its transitive full ultrapower target. These extenders and full map restrictions are justified in Appendix A. In particular:

- Every M_f contains V_λ, and `J_f(λ)=λ`.
- If the graph of an admissible g belongs to M_f, then its canonical extender E(g) does as well, by deriving all bounded ultrafilters from the graph and V_λ via set recursion. Conversely E(g)∈M_f implies the graph g is in M_f, as proved by the bounded transitive-set ultrapower computation (Appendix A).
- The critical sequence `c(g)` is a cofinal ω-sequence in λ and is in M_g (its image under J_g is the tail, so prepend its first ordinal). If E(g)∈M_f then c(g)∈M_f as well, by the same graph-recovery fact.

We use `u·v` for Laver's rank-embedding application and `u◦v` for ordinary composition. The application is precisely the full image of the graph of v under J_u whenever u is admissible. Hence E(u·v)∈M_u when u and v are admissible. The identities

    (u◦v)·w=u·(v·w),       u◦v=(u·v)◦u                           (2)

and left distributivity of application are standard. The class of admissible embeddings is closed under composition and application, as well as under inverse limits with critical points increasing cofinally to λ. All these are Laver's theorems, given as Theorems 10–11 and Proposition 14 of Brooke-Taylor–Cramer–Miller Edwards, *A free two-generated left distributive algebra of elementary embeddings*, [arXiv:2508.02244v1](https://arxiv.org/pdf/2508.02244v1). We also use their square-root Lemma 16 and generalize their definability-gap Proposition 19 to sparse subsequences in §3. Their inputs are explicitly credited; their paper does not establish the present Mitchell factorization or countable-poset realization.

Write `(κ_n:n<ω)` for the critical sequence of j, consisting of inaccessible cardinals increasing cofinally to λ. Write `j^(0)=j`, `j^(r+1)=j·j^(r)` for right powers. They are all admissible, and their ordinal action on the original critical sequence is (source Lemma 7)

    j^(r)(κ_n) = κ_n           if n<r,
                  κ_(n+1)     if r≤n.                              (3)

Also

    j^(a) · j^(b) = j^(b+1)    whenever a≤b.                         (4)

For a=0 this is the definition; for the inductive step use left distributivity ` (j·j^(a))·(j·j^(b−1)) = j·(j^(a)·j^(b−1))`. In particular (2) and (4) give the precise commutation law

    j^(b) ◦ j^(a) = j^(a) ◦ j^(b−1)    if a<b.                    (5)

This law changes the exponent of the displaced higher factor by one and leaves that of the lower factor unchanged. It is the crucial combinatorics for the forward tree.

For f admissible and inaccessible δ<λ, let `H_δ(f)=Def^{V_λ}(rng f ∪ V_δ)`, unique first-order definability over V_λ using finitely many parameters from the indicated collection. We use the following result from the companion proof §2, restated with the one-edge case sufficient here and proved in full in Appendix B.

**Permanent-gap lemma (one-step case).** Suppose f is admissible, and `(δ_i,μ_i:i<ω)` is a sequence of inaccessible ordinal intervals below λ with δ_i increasing to λ, satisfying `H_(δ_i)(f)∩[δ_i,μ_i)=∅` for all i. If g is admissible with E(g)∈M_f, then every cofinal ω-sequence d in λ that belongs to M_g has all its entries outside every sufficiently late gap `[δ_i,μ_i)`. The threshold may depend on g and d. The companion proves this for arbitrary finite actual Mitchell descents, via bounded membership graphs `W_θ(h)={(x,y)∈V_θ²:y∈h(x)}`, not by assuming any transitivity of Mitchell order. For the one-step case, its proof first represents g in M_f by a bounded-domain function and finite seed; the weak restriction W_θ(g) for θ≥μ_i is then definable from rng f and V_(δ_i). Truncating ground coordinate-functions representing d below a small ordinal β<δ_i whose g-image is at least μ_i shows that an entry of d in the omitted interval would also be in H_(δ_i)(f), contradiction. Appendix B gives the full bounded-rank and fixed-seed argument needed in this manuscript. No propagation result for application images alone is being substituted here.

## 2. Sparse products and factorization through arbitrary subfamilies

Use one fixed sparse index sequence

    m_i = i²+2i          (i<ω),       D={m_i:i<ω}.

For any infinite subset S⊆D, enumerate its members increasingly as `s_0<s_1<...`. For finite S use its analogous finite list, and define empty products to be the identity. Define the candidate reverse product P_S by the stabilized finite composites

    p_(S,r)= j^(s_r) ◦ ... ◦ j^(s_0).

We prove it is well-defined and admissible, not merely a pointwise heuristic.

### 2.1. A valid inverse-limit presentation

For an increasing exponent sequence `(v_i:i<ω)` satisfying `v_i−v_(i−1)>i` for every i≥1, define `q_i=v_i−i` (q_0=v_0). The q_i strictly increase and are cofinal in ω. The reversed finite composites of j^(v_i) in fact equal the ordinary forward finite composites of j^(q_i):

    j^(v_r) ◦ ... ◦ j^(v_0) = j^(q_0) ◦ ... ◦ j^(q_r).             (6)

Induct on r. At the next step let `A=j^(v_(r−1))◦...◦j^(v_0)`. Since `q_r=v_r−r≥v_(r−1)`, repeated use of (4) and the first identity of (2) gives `A·j^(q_r)=j^(q_r+r)=j^(v_r)`. The braid identity in (2) implies `j^(v_r)◦A=A◦j^(q_r)`. This proves (6). All subsequences of D meet the exponent gap condition because if `s_i=m_(k_i)` with k_i≥i then for i≥1,

    s_i−s_(i−1) ≥ m_(k_i)−m_(k_i−1) = 2k_i+1 > i.

In particular the critical points of the right-hand forward factors in (6) increase to λ. Laver's ordinary inverse-limit theorem (cited above Proposition 14) makes the limit admissible. At each x∈V_λ the values of its finite forward composites stabilize because the later factors fix x. By (6) the reversed composites stabilize to the same value. This constructs P_S precisely as an admissible inverse limit. For finite nonempty S, admissibility is just finite closure under composition. We never assume general closure of admissible embeddings under arbitrary pointwise convergence.

### 2.2. Pulling out selected exponents

**Lemma 2.** For any infinite S⊆D and T⊆S there is a map R_{S,T} equal either to the identity, a finite composition of admissible right powers, or an admissible inverse-limit self-embedding at λ, with

    P_S = P_T ◦ R_{S,T}.                                          (7)

Here P_T is defined by the same rule for finite or infinite T. The lemma is a factorization of set graphs, not a statement about containment of whole ultrapower models.

**Proof.** At any finite truncation of S, start with its reversed product (large exponents to the left). Reorder the factors so the chosen exponents of T are in the left block in descending order, and the unchosen exponents form the right block in descending order of their **original indices**. Process chosen factors from largest to smallest. A lower chosen exponent `a=m_u` is moved left across each unchosen higher factor of original exponent `b=m_v` (v>u). Use (5) at each interchange: it keeps the chosen exponent a and decreases the unchosen factor's *current* exponent by one. This application is always legal. An unchosen factor of original exponent b=m_v has been decreased at most v times, since there are only v smaller global indices; its current exponent b' is therefore ≥m_v−v. For any smaller original chosen a≤m_(v−1),

    b'−1−a ≥ m_v−v−1−m_(v−1) = (2v+1)−v−1 = v ≥ 0.

Thus `a<b'` and (5) applies. The procedure produces exactly the reversal product of the chosen subfamily unchanged, followed by the reversal product of the unchosen subfamily with each exponent s∈S\T replaced by

    w(s) = s − |{t∈T:t<s}|.                                        (8)

An unchosen factor is crossed precisely once by every smaller chosen factor and by no larger one. This count is already its full count in the infinite S once that unchosen exponent occurs in the finite truncation, because all smaller exponents have already occurred. Thus the modifications are **compatible** as the finite truncations increase.

It remains to justify the limiting reordering. The modified exponent sequence of the unchosen factors is still sparse, if it is infinite. Indeed, for two successive unchosen global indices u<v,

    w(m_v)−w(m_u)
        = m_v−m_u − |{t∈T:m_u≤t<m_v}|
        ≥ m_v−m_u−(v−u)
        ≥ (v−u)(2u+2)
        ≥ 2u+2.

If m_u is at zero-based index i−1 in the unchosen sequence, then u≥i−1 and this gap is ≥2i>i for i≥1. The nonnegative modified exponents therefore satisfy the hypothesis of (6). The reversed product of the modified unchosen exponents has an admissible inverse-limit presentation when infinite, and an ordinary finite composition when finite. Declare it R_{S,T}.

For each x∈V_λ, the finite right-block composites eventually stabilize at `R_{S,T}(x)` (or are eventually constant for the finite case). The finite left-block composites likewise stabilize at `P_T(R_{S,T}(x))`, applied to this now-fixed element of V_λ. The exact finite reordering identity therefore passes to the pointwise limits, giving (7) for every x. This proves the lemma. ∎

## 3. The definability gaps of P_S and its critical-boundary action

**Lemma 3.** If S⊆D is infinite, the admissible P_S from §2 has the omitted intervals

    H_(κ_m)(P_S) ∩ [κ_m,κ_(m+1)) = ∅          for every m∈S.       (9)

Moreover,

    {P_S(κ_n): n<ω} = {κ_m:m∈ω\S}.                              (10)

In particular, (10) records the whole action on original critical-sequence boundary points, not on all ordinal points. It will provide a cofinal-sequence marker to which the permanent-gap lemma applies.

**Proof of (9).** We prove the needed generalization of Brooke-Taylor–Cramer–Miller Edwards Proposition 19, rather than applying it to an unrelated index list. By (6), P_S is the inverse limit of right powers with increasing exponent list `q_i=s_i−i`. More generally consider any such admissible inverse limit K of a strictly increasing list `(q_i:i<ω)` cofinal in ω. At index i let the finite prefix composition

    ℓ = j^(q_0) ◦ ... ◦ j^(q_(i−1))

(i factors; for i=0 empty), and T_i the inverse limit tail starting with j^(q_i). Thus `K=ℓ◦T_i`. By (3), for i>0,

    ℓ(κ_(q_i)) = κ_(q_i+i) = δ,
    ℓ(κ_(q_i+1)) = κ_(q_i+i+1) = μ.                              (11)

Set δ,μ to these same displayed boundaries also for i=0. We show `Def^{V_λ}(rng K∪V_δ)∩[δ,μ)=∅`.

For i=0, K fixes V_δ pointwise because all factors have critical point at least δ. Its range is contained in the range of its first factor j^(q_0), whose ordinal range misses `[κ_(q_0),κ_(q_0+1))=[δ,μ)`. Since the elementary substructure rng K contains its own finite-parameter uniquely definable elements and contains V_δ, this proves the gap.

For i>0 fix any finite list of parameters from V_δ, and any finite list of parameters b from rng K. Every such b has the form `ℓ(T_i(x))`, so ℓ⁻¹(b) is defined. The prefix ℓ is Σ¹₁, by closure under finite composition. Apply the square-root Lemma 16 of the cited 2025 paper to ℓ to obtain an elementary square root \(\bar\ell\): it agrees with ℓ on the two ordinal arguments `κ_(q_i)`, `κ_(q_i+1)`, and on each of the arguments ℓ⁻¹(b); and it has every selected parameter of V_δ in its extended range. This is also the ordinary range for each bounded parameter a in question: if `a=\bar\ell^+(A)` and a has bounded rank, choose β<λ with `rank(a)<\bar\ell(β)`; coherence of the usual extension gives `a=\bar\ell(A∩V_β)` because `\bar\ell(A∩V_β)=a∩V_(\bar\ell(β))`. Thus a has a bounded preimage in V_λ. (All these agreement and range requirements are finite, exactly as allowed by Lemma 16.) We require only that this auxiliary square root is elementary, not that it is Σ¹₁ or an extender embedding. Its agreement gives

    \bar\ell(κ_(q_i))=δ,       \bar\ell(κ_(q_i+1))=μ.

Then the elementary map `K'=\bar\ell◦T_i` has *all* the selected parameters in its range. For b this follows because `\bar\ell(T_i(x))=ℓ(T_i(x))=b`. For a selected parameter a∈V_δ, its preimage under the square root lies in `V_(κ_(q_i))` by the displayed rank equality. The tail T_i fixes that set pointwise, so a∈rng K'.

But the range of K' is contained in the range of `\bar\ell◦j^(q_i)`, and by the braid law this is contained in the range of `\bar\ell·j^(q_i)`. The ordinary ordinal range of j^(q_i) omits `[κ_(q_i),κ_(q_i+1))`, by its critical point. By elementarity of the square root, the application `\bar\ell·j^(q_i)` omits the image interval `[δ,μ)`; one may check this on each bounded-rank restriction of j^(q_i) and then take the union defining application, so no second-order elementarity of the square root is needed. Thus rng K' misses the gap. Any element uniquely definable over V_λ from the selected parameters belongs to rng K', because K' is elementary: apply elementarity to its preimage parameters and the uniqueness formula. Such a definable element cannot belong to `[δ,μ)`. The parameters were arbitrary. This proves the asserted gap, by the same square-root mechanism as the original Proposition 19 but for the arbitrary index list. In our application q_i+i=s_i, giving precisely (9).

**Proof of (10).** In the forward inverse-limit presentation of P_S by right powers with indices `q_i=s_i−i`, all factors with q_i>n fix κ_n when applied (they are on the inside/right); all remaining factors, applied in decreasing index order, increment its critical-sequence index by one, by (3). Therefore

    P_S(κ_n) = κ_( n + |{i:q_i≤n}| ).                              (12)

The function `r(n)=n+|{i:q_i≤n}|` is strictly increasing, unbounded in ω, and its successive increments are one or two. At each index n=q_i (if positive), `r(q_i−1)=q_i−1+i` and `r(q_i)=q_i+i+1`, so it skips precisely the number q_i+i=s_i. If q_0=0, its starting value is one and it skips 0=s_0. At all other indices no integer is skipped, and unboundedness rules out further missing integers in the tail. Thus its missing values are exactly the members of S, proving (10). ∎

### 3.1. Arbitrary position of an anchor exponent

For later use, let S be any infinite subset of D and let a=m_i be any member of D outside S. There is **no assumption that a is below S**. Set

    d=|{m∈S:m<a}|,       q=a−d.

The finite number d is at most i, so q is a nonnegative integer. Define

    f(S,a) = P_S · j^(q).                                         (13)

This map is admissible. By factorization Lemma 2 applied to the larger family `B=S∪{a}` and its selected subfamily S, the unique unchosen index a is changed by precisely the number d of smaller chosen exponents. Thus here the residual factor is exactly j^(q), and

    P_B = P_S ◦ j^(q) = f(S,a) ◦ P_S.                             (14)

The first equality is (7) and (8), and the second is the braid law. No assumption on the position of the anchor is hidden in (14).

The critical point of f(S,a) is κ_a. In fact, by the full-image interpretation of application it equals P_S(κ_q). To compute it by (12), let `s_l=m_u∈S` have forward index `q_l=s_l−l`. Those with u<i all satisfy

    q_l ≤ m_u ≤ m_(i−1) < m_i−i ≤ q

(the case i=0 has no such members). Those with u>i satisfy `l≤u` and hence

    q_l ≥ m_u−u = u²+u ≥ (i+1)²+(i+1) > m_i ≥ q.

There is no member with u=i. Thus exactly d of the forward indices q_l of P_S are at most q, and (12) gives `P_S(κ_q)=κ_(q+d)=κ_a`, as claimed.

The whole critical sequence of f(S,a) is

    c(f(S,a)) = (P_S(κ_(q+n)):n<ω).                               (15)

Indeed, the critical sequence of j^(q) is `(κ_(q+n):n<ω)` by (3). Apply the full embedding J_(P_S) to the definition of the critical sequence of this set graph; its graph image is the application in (13), and its critical sequence is computed correctly in the target, which has the same V_λ. This full embedding fixes ω, so the image sequence is exactly (15). In view of (10), the sequence (15) contains every sufficiently late original boundary κ_m for m∉S, and none for m∈S.

On the other hand the graph f(S,a) belongs to M_(P_S) by application, and so its canonical extender is in M_(P_S). Apply the permanent-gap lemma to the gaps (9) of P_S and the one-edge chain P_S→f(S,a). We conclude:

    Every cofinal ω-sequence d'∈M_(f(S,a)) avoids all
    intervals [κ_m,κ_(m+1)) for sufficiently large m∈S.            (16)

More precisely, there exists a bound such that no entry of d' lies in any gap with m∈S above that bound. Unlike (15), which records the explicit critical sequence of the embedding, (16) constrains *every* cofinal sequence in its full V-ultrapower. This is the point at which the previous permanent-gap theorem, rather than mere ordinary range omissions, is essential.
## 4. An arbitrary countable strict partial order

Let `(P,<)` be any countable strict partial order, with reflexive closure denoted by ≤. Partition a subset of the global sparse index set D into pairwise disjoint infinite private blocks D_s for s∈P, and choose in each block a distinguished anchor a_s∈D_s. This is ordinary countable combinatorics in ZFC; for finite or empty P the same convention works (the empty family handles empty P). Define

    B_s = ⋃_{u∈P:s≤u} D_u,       S_s=B_s\{a_s}.

Each S_s is infinite because `D_s\{a_s}⊆S_s`, and each is a subset of D omitting its anchor. There is **no ordering restriction on the numerical anchors**, nor a requirement that P be a tree or that nodes have finitely many predecessors. Use (13) for each arbitrary anchor and set

    f_s = f(S_s,a_s),       E_s=E(f_s).                            (17)

All f_s are admissible and their critical points κ_(a_s) are pairwise distinct by §3.1, because the anchors lie in pairwise disjoint blocks. Thus the E_s are pairwise distinct, of the same length λ.

**Every required edge is present.** Suppose s<t. Transitivity gives `B_t⊆B_s`, and antisymmetry of ≤ ensures s is not in the upward cone of t. Therefore `B_t∩D_s=∅`. In particular

    B_t = S_t∪{a_t} ⊆ S_s.

Apply Lemma 2 to S_s and the selected subfamily B_t. By that extraction result and (14), with `R=R_(S_s,B_t)`,

    P_(S_s) = P_(B_t) ◦ R = f_t ◦ P_(S_t) ◦ R.

Writing q_s for the anchor-adjusted exponent of s as in §3.1, use the composition-application law (2) to obtain

    f_s = P_(S_s)·j^(q_s)
        = (f_t ◦ P_(S_t) ◦ R)·j^(q_s)
        = f_t · ((P_(S_t) ◦ R)·j^(q_s)).                         (18)

Every map in this expression is elementary on V_λ (and the nontrivial right argument is admissible by the closure theorems). This is a literal application image of a set graph under the full V-extender embedding J_(f_t). Thus f_s∈M_(f_t), and its canonical length-λ extender E_s is also in M_(f_t). Hence E_s ◁ E_t holds for **every** ordered pair s<t, with no appeal to transitivity of the global Mitchell relation.

**No unwanted edge between unequal labels is present.** Suppose s≠t and s is not <t. Then s≰t (this includes both incomparable labels and the reversed pair t<s). Since t is not in the upward cone of s, its entire private block D_t is disjoint from B_s and hence from S_s. Yet `D_t\{a_t}⊆S_t`, and this is infinite, so

    S_t\S_s is infinite.

By (15), c(f_s) contains κ_m for every sufficiently large m∈`D_t\{a_t}`: such indices are all outside S_s. Each is in the omitted interval `[κ_m,κ_(m+1))` associated to the gap exponent m of S_t. By (16) for M_(f_t), a cofinal ω-sequence in λ belonging to M_(f_t) cannot have entries in gaps for arbitrarily large m∈S_t. Hence `c(f_s)∉M_(f_t)`. However `E_s∈M_(f_t)` would imply `c(f_s)∈M_(f_t)` by the bounded graph-recovery fact in §1. This rules out E_s ◁ E_t. Notice that incomparable elements of a poset may have common upper bounds; we never required their entire upward cones to be disjoint. The infinite private block of t is enough.

**No self edge.** If s=t, the length-λ nontrivial extender E_s is not in its own ultrapower: this is the irreflexivity of the rank-to-rank Mitchell relation, also a consequence of Goldberg's common-discontinuity well-foundedness theorem (see [*Rank-to-rank embeddings and Steel's conjecture*, Lemmas 6.4, 6.6; Theorems 5.8, 6.7](https://math.berkeley.edu/~goldberg/Papers/RankIntoRankEmbeddingsAndSteel%27sConjecture.pdf#page=11)). Thus the equality case has no edge, as required for a strict partial order.

These three cases prove (1) for every countable strict partial order P. The ordinary binary tree and its reverse are countable partial orders. Every tree order on ω, of any countable height, likewise is a countable partial order; no extra tree property is needed. This proves both source questions. ∎

## 5. Scope and attribution

This proof is distinct from the companion reverse-prefix tree construction and incorporates the ascending ω-chain as a special case. Its new ingredients are: the sparse reverse-product inverse-limit presentation; stable factorization under arbitrary subsequence extraction via (5); generalizing the alternating definability gaps of the 2025 paper to prescribed sparse gap sets; and the arbitrary-position anchor/private-block coding that realizes any countable partial order, including trees of transfinite height. Combining those ingredients with the independently established permanent-gap lemma produces both required inclusion edges and all nonedges of the induced relation. No class forcing, extra consistency hypothesis, or choice beyond ordinary ZFC is used. All extenders are actual extenders over V of one common λ. This is a **single stronger theorem** answering both source questions, not several independent new results. We do not assert the analogous realization of arbitrary uncountable partial orders: the proved hypothesis is countability, and indeed Ben-Neria–Müller exclude transitive Mitchell-decreasing ω_1-chains.

Original source bibliographic and prior audit: Ben-Neria–Müller, *Infinite decreasing chains in the Mitchell order*, AML 60 (2021), 771–781, DOI10.1007/s00153-021-00762-x, Q5.1/Q5.2; source arXiv version v3. Exact binary Mitchell tree searches and targeted 2025–2026 author follow-up searches found the original open question and the unrelated 2025 application-algebra tools, but no matching solution. Direct Hexagon HTTP200 queries in the companion paper returned zero works for source DOI, arXiv identifiers `1908.10224`, `2508.02244`, exact source title, `binary Mitchell tree`, `Mitchell order binary tree`, `rank-to-rank extenders binary tree`, `rank-to-rank Mitchell branching`, and `iterated ranges Mitchell order`. We credit all Laver lemmas and Brooke-Taylor–Cramer–Miller Edwards's square-root and original alternating-gap arguments; the latter is arXiv:2508.02244v1. This is an internal candidate complete paper proof of arbitrary countable partial-order realization, answering both orientations of both original tree questions, independently proof-audited; no formal Lean verification and no external submission have been made.


## Appendix A. Canonical length-λ extenders and recovery of their set graphs

For completeness we supply the standard extender details used in §1, using exactly the variable-domain convention of Ben-Neria–Müller §2. This avoids any accidental need for a complete ultrafilter on all unbounded-rank subsets of λ.

If f is an admissible rank self-embedding on V_λ, by the I2/Σ¹₁ equivalence it has an elementary extension `F:V→N` into a transitive class with `V_λ⊆N`. Its critical sequence is cofinal in λ, so F(λ)=λ. For a finite subset a⊂λ let ν_a be the least ordinal below λ with `a⊆f(ν_a)` (it exists by cofinality). Define the bounded-domain λ-extender

    E(f)_a = {X⊆[ν_a]^{|a|} : a∈f(X)}.

All X in this definition are of bounded rank below λ. This is precisely the canonical extender of length λ derived from F using these domains. All sets in the domain computations have bounded rank; no choice of a V-subset of λ missing from N is needed. The standard extender ultrapower and factor theorem gives `J_f:V→M_f`, where `M_f=Ult(V,E(f))` is well-founded by its factor into N, and `k:M_f→N` with `k∘J_f=F`. Its elements are represented as `[a,U]`, or `J_f(U)(a)`, for a finite seed a⊂λ and a ground function U on `[ν_a]^{|a|}`. This is Ben-Neria–Müller's ordinary representation used before their Lemma 2.1. For the factor the definition is `k([a,U])=F(U)(a)`, where the notation on the right uses the target image domain `[F(ν_a)]^{|a|}`. All equality and membership tests are the usual extender tests on a common finite support, using the bounded-domain ultrafilters above.

The range of k contains each ordinal below λ by taking its singleton seed and the identity-coordinate function. Hence k fixes every ordinal <λ, by induction. Also `k(J_f(λ))=F(λ)=λ`, so `J_f(λ)=λ`: an ordinal below λ is fixed and cannot map to λ, and an ordinal greater than λ cannot map down to λ under an increasing elementary map. In particular k fixes λ as well. The target N has bijections or surjections from ordinals <λ onto each rank V_α of N for α<λ, since it contains the original V_λ and λ is a limit of inaccessibles. Such bounded-rank statements can be reflected down by k, which fixes α and λ. Thus M_f has surjections from ordinals <λ onto its V_α, whose k-images are surjections onto V_α of N. Because those ordinal domains are fixed pointwise, every element of V_α of N is a k-image. Induction on rank then shows that k is the identity on all these sets and the two V_λ's agree. (At a given rank, all members of the corresponding N-set of lower rank are already in the range, so elementarity determines exactly its preimage.) Consequently `V_λ⊆M_f` and `J_f restricted to V_λ=f`. This proves that E(f) is genuinely a rank-to-rank extender of the required height, not merely an extender constructed inside some smaller inner model.

When h is another admissible map, J_f(h) as a full graph equals the application f·h. Indeed `J_f(h restricted to V_α)=J_f(h) restricted to V_(f(α))`, the left side equals `f(h restricted to V_α)` because the bounded graph restriction lies in V_λ, and the f(α) are cofinal in λ. Their union is precisely the definition of application. In particular this graph lies in M_f.

If any inner model N' of ZFC contains the entire graph h and all of V_λ, it can form E(h) by the explicit bounded-domain ultrafilter definition above: h determines ν_a, and all subsets X of those domains are of bounded rank below λ and hence belong to N'. Thus its set construction yields the same E(h).

Conversely, if E(h) belongs to an inner model N' containing V_λ, then the whole graph h belongs to N'. To see this, fix x∈V_λ and a transitive set A containing x of bounded rank below λ, e.g. the transitive closure of {x}. The transitive set `J_h(A)` is represented by the quotient of all pairs `(a,U)` with finite a⊂λ and U mapping the corresponding bounded support domain into A. This whole collection and the quotient membership can be formed in N' from E(h), λ and A. Every individual a,U is of bounded rank below λ, so the collections of representatives calculated in N' and V are the same. All ultrafilter comparison tests with E(h) are identical in the two models. The resulting quotient membership structure is well-founded and extensional in V (isomorphic to the transitive set J_h(A)), so its set-sized Mostowski collapse is absolute to N'. The equivalence class of the constant x gives exactly `J_h(x)=h(x)`. Replacement in N' over all x∈V_λ therefore reconstructs h as a set. In N' one can then perform the ordinary ω-recursion starting from the critical point of h and applying h repeatedly, so c(h)∈N'. For its own target M_h the critical sequence is also present directly: J_h fixes ω and sends c(h) to its tail, so prepending the initial critical ordinal recovers c(h) in M_h. There is no use of external countable closure of any of these inner models.

## Appendix B. The permanent-gap lemma in the one-step form used here

Let f,g be admissible, with E(g)∈M_f and hence g∈M_f by Appendix A. Suppose `(δ_i,μ_i:i<ω)` are inaccessible cardinals δ_i<μ_i<λ, the δ_i increasing cofinally to λ, for which `H_i=Def^{V_λ}(rng f∪V_(δ_i))` omits the whole interval `[δ_i,μ_i)`. We prove that any cofinal ω-sequence d' in λ belonging to M_g has **all of its entries** outside all sufficiently late intervals `[δ_i,μ_i)`.

Use finite-seed presentations

    g=J_f(F)(a),       d'=J_g(D)(b).

Here a,b are finite subsets of λ, and F,D have bounded support domains `[ν]^{|a|}` and `[ξ]^{|b|}`, respectively, with ν,ξ<λ. Choose i large enough that δ=δ_i exceeds the ranks of these two seeds and domains, and exceeds crit(g). Let μ=μ_i and H=H_i. These choices did not involve the sequence coordinate m<ω, and work uniformly for all sufficiently large i.

For any limit θ<λ define the weak bounded membership graph

    W_θ(h) = {(x,y)∈V_θ×V_θ : y∈h(x)}.

Its rank is bounded below λ, and from it and any x∈V_θ one can recover `h(x)∩V_θ` by taking a section. For any h defined on V_λ this is an ordinary definable operation on set graphs and rank bounds. In forming F we can modify irrelevant values so all F(x) are functions V_λ→V_λ: this follows by Łoś from g being such a function in M_f, and uses `J_f(λ)=λ` and the same V_λ in M_f. The identity serves as default function. For any limit β<λ define `F^β(x)=W_β(F(x))`. Its values and the domain of F are of uniformly bounded rank below λ, hence `F^β∈V_λ`. The full elementarity of J_f and the identical rank computations below λ give the exact equality

    J_f(F^β)(a) = W_(f(β))(g).

Choose limit β<λ large enough that θ=f(β)≥μ (f is cofinal on λ). Then `J_f(F^β)=f(F^β)` belongs to rng f, and a∈V_δ. Evaluating this image function on a puts W_θ(g) in H. Also θ∈rng f⊆H. Notice the crucial first-stage computation treats a genuine finite-seed representation, not necessarily g being in rng^+ f.

We show next that the ordinal range of g omits `[δ,μ)`. If g(α) belonged to the gap, let α_0 be the first ordinal with g(α_0)≥δ. As crit(g)<δ and the critical sequence of g is cofinal in λ, one of its critical-sequence members below δ is mapped to at least δ. Hence α_0<δ. By monotonicity `δ≤g(α_0)≤g(α)<μ`. But then g(α_0) is the actual ordinal recovered as the section of W_θ(g) at α_0 (since it is less than μ≤θ); both parameters belong to H. This contradicts the gap of H. So no ordinal image lies in the gap, and the first image g(α_0) crossing δ must be at least μ. Choose a limit ordinal β'<δ with g(β')≥μ, possible since δ is inaccessible.

Now fix **any** m<ω. Define ground ordinal-valued function D_m by evaluating D(x) at m when defined as an ordinal, using 0 as default. Then `d'(m)=J_g(D_m)(b)` since J_g fixes m and d' is an ordinal sequence. If `d'(m)<μ`, replace values of D_m at or above β' by 0, giving D'_m with range below β'. The corresponding image value at b is unchanged by elementarity, since the original image value is `<μ≤g(β')`. The unchanged common bounded support domain has rank <δ and β'<δ, so `D'_m∈V_δ` by inaccessibility. In particular W_θ(g) determines the truncated graph `g(D'_m)∩V_θ=J_g(D'_m)∩V_θ`. The finite-rank ordered pair `(b,d'(m))` has rank <θ because b has rank <δ and `d'(m)<μ≤θ`, with θ a limit ordinal. It is therefore visible in that truncated function graph. From H parameters W_θ(g), D'_m and b one can recover d'(m) uniquely as this function value, so d'(m)∈H. Therefore d'(m) cannot belong to `[δ,μ)`. Values at least μ are outside that interval already. The argument worked for every m with the *same* chosen δ_i, with no uniform bound on the original untruncated functions D_m needed. It follows that all entries of d' avoid every sufficiently late indicated interval, as desired. ∎

Bounded independent supplementary search: exact phrases about rank-to-rank countable partial-order/poset realizations, Q5.2 solutions, and 2025–2026 followups produced the 2021 original discussion and distinct normal-measure realization or application-algebra results, not a matching universal countable poset theorem. Proof independently checked by multiple mathematical readers; this remains a candidate pending external peer review.
