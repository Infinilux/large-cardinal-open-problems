# Supplement: exact stable-core coding for trace-preserving extensions of a one-measure model

**Status:** Measurable-cardinal supplement to the repository's existing answer to Friedman–Gitman–Müller, *Structural properties of the stable core*, §8, Question 2. The earlier [StableCoreNonIdempotence.md](StableCoreNonIdempotence.md) already answers the original question over L, proves arbitrary finite strict lengths over L, and gives exact stable-core coding over L[mu] for small or appropriately closed forcings by applying the authors' coding theorem to weakly homogeneous products. Nothing here is counted as a second solution of Question 2. This supplement extends the measurable case to arbitrary set-forcing extensions preserving a normal measure with the original trace, via a direct first-slice cardinal coding argument; and deduces arbitrarily long finite strict stable-core chains with the same measurable cardinal in every member. This is a finite-chain assertion, not an assertion that one model has an infinite descending stable-core iteration.

**Source.** Sy-David Friedman, Victoria Gitman and Sandra Müller, *Structural properties of the stable core*, Journal of Symbolic Logic (DOI [10.1017/jsl.2023.10](https://doi.org/10.1017/jsl.2023.10)), §8, Question 2, printed p. 916 ([published PDF, p. 28](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/17A9FAE3026C1457C77E679E17B16E4F/S0022481223000105a.pdf/structural-properties-of-the-stable-core.pdf#page=28); [author's manuscript, p. 27](https://victoriagitman.github.io/files/StableCoreSubmitted.pdf#page=27)). The question is whether the stable core of the stable core can be a proper submodel of the stable core. Throughout we use exactly the definition of the stability predicate in that article, rather than alternative definitions of the enriched stable core.

For a universe W, write S^W for its stability predicate: (m,alpha,beta) belongs to S^W if m>=1, alpha and beta are strong limit cardinals for which H_alpha and H_beta satisfy Sigma_m-collection, and H_alpha is Sigma_m-elementary in H_beta. Write SC(W)=L[S^W]. In SC(SC(W)), the inner stability predicate is computed anew inside the inner model, not inherited as a class predicate from W.

We use the following source results.

* Corollary 2.2: the ambient uncountable strong limit cardinals are definable in the stable core equipped with its stability predicate. Equivalently for the bounded decoding argument below, for sufficiently large strong limit rho and every uncountable alpha<rho, alpha is a strong limit if and only if (1,alpha,rho) lies in S. This is by Proposition 2.1: H_alpha and H_rho are Sigma_1-elementary in the universe and satisfy Sigma_1-collection whenever alpha and rho are uncountable strong limits.
* Corollary 2.6: forcing by P in H_gamma leaves the stability predicate unchanged on triples (m,alpha,beta) with alpha,beta>=gamma. In particular, adding one Cohen real leaves the stable core unchanged; their Proposition 2.7 explicitly uses that assertion over L. The same argument applies in L[mu]. The countable forcing does not change the uncountable strong limit cardinals and both coordinates in a nontrivial stability triple are uncountable. If omega is allowed as a strong limit in the definition, H_omega cannot be Sigma_1-elementary in H_alpha for uncountable alpha because the latter contains an inductive set and the former does not; any diagonal triple at omega is unchanged.
* Theorem 4.2: if kappa is measurable and L[mu] is the canonical inner model with a normal measure on kappa, then L[mu] is contained in L[S_m] for each m>=1. Corollary 4.3(1) gives SC(L[mu])=L[mu]. We also use SC(W) subset HOD^W, since S^W is ordinal-definable and its bounded pieces are in HOD.

Our coding argument is an adaptation of the collapse coding in their Theorem 3.1 and its measurable-cardinal version Theorem 4.7. The weak-homogeneity upper-bound argument is already established in the repository's preceding note, and is credited to that note as well as the standard homogeneity lemma. We only need the first slice of S and can use a freely spaced coding ladder rather than the original carefully chosen higher-elementarity pairs. This avoids extra hypotheses on the initial set forcing beyond preservation of the trace of the normal measure.

## 1. An exact stable-core coding lemma

Let N=L[mu] be the canonical one-measure model with measurable kappa. Let W=N[K]=N[A] be a set-forcing extension, where A is a subset of an ordinal theta. Assume that in W a normal measure nu on kappa extends the original mu in the precise sense nu intersect P(kappa)^N = mu. Such an ordinal code A may always be chosen for a set generic K using a ground-model enumeration of its forcing. Then there is a nontrivial set-forcing extension W[H] satisfying

    L[S_1^(W[H])] = SC(W[H]) = HOD^(W[H]) = W,

in which kappa remains measurable. The L case was already established (indeed for every individual slice) in the preceding repository note; it is not a new assertion here.

### 1a. The coding ladder

Let Q in N be a set forcing giving W=N[K]. Choose in N a sequence of triples (delta_xi,gamma_xi,beta_xi), for xi<theta+1. Here theta+1 is the successor **ordinal**; the last index is reserved for a dummy zero bit, not for a new data bit. Choose each delta_xi a cardinal strictly above all of kappa, |Q|^N, |theta|^N, and the supremum of the earlier beta_eta (eta<xi). Put gamma_xi=(delta_xi)^+, and choose beta_xi an uncountable strong limit cardinal strictly above gamma_xi. This recursion of set length is possible in N. All these cardinals and their relevant regularity and strong-limit properties persist in W because Q has size smaller than delta_xi, and set forcing of cardinality less than an uncountable strong limit cardinal preserves that cardinal's strong-limit property. We identify the sequence with its copy in W. (In the L case, omit kappa, or use omega in its place.)

Let B=A as a subset of theta+1, so theta is deliberately not in B. Define in W

    C_xi = 1                         if xi in B,
         = Coll(gamma_xi,beta_xi)     if xi not in B.
    C = product_{xi<theta+1} C_xi

with full supports, where Coll(gamma,beta) consists of the partial functions from gamma to beta of cardinality less than the regular gamma, ordered by reverse inclusion. The generic union is a surjection from gamma onto beta. We use the collapse computed in W. Every nontrivial factor and thus the full-support product is <=kappa-closed, since every gamma_xi>kappa is regular in W. Hence the forcing adds no new ordinal sequences of length at most kappa; in particular all subsets of kappa, and all sequences relevant to normality/completeness of a measure on kappa, are unchanged. The existing normal measure nu on kappa remains such a measure and has the same trace on the subsets of kappa in N. The dummy coordinate is a nontrivial collapse, so W[H] properly extends W.

### 1b. Exact decoding by strong limits

For each xi<theta+1,

    beta_xi is a strong limit cardinal in W[H] iff xi in B.        (1)

When xi is not in B, the generic at the xi-th coordinate collapses beta_xi below itself, so the conclusion is immediate even if additional cardinals are collapsed by other coordinates.

When xi is in B, factor C as C_<xi times C_>xi (the xi-th factor is trivial). Every condition of the prefix is coded by a subset of

    D_xi = { (eta,alpha,zeta) : eta<xi, alpha<gamma_eta, zeta<beta_eta }.

The size of D_xi in W is at most delta_xi by the choice of that cardinal, including when xi is a limit ordinal of arbitrary cofinality. Consequently

    |C_<xi|^W <= (2^delta_xi)^W < beta_xi.

The tail is either trivial or <gamma_{xi+1}-closed in W, since gamma_{xi+1} is the smallest regular closure cardinal of its factors and the product has full supports. In either case forcing with the tail first leaves beta_xi a strong limit cardinal and leaves the indicated size bound on the *ground-model* prefix poset intact. For clarity, the full product can be forced in this order; we use the fixed W-poset C_<xi, not a recalculation of its definition after the tail. The tail has added no new sequences of ordinals of length at most beta_xi. Now force with the prefix, whose size is below beta_xi. For a forcing of size tau<beta_xi, every nice name for a subset of any ground ordinal lambda<beta_xi is coded as a subset of lambda times the forcing, so there are at most 2^{max(tau,|lambda|)}<beta_xi such names. The forcing also preserves beta_xi as a cardinal by its size. Thus the prefix preserves strong-limitness of beta_xi, proving (1). No claim about the precise pattern of all other cardinals, or GCH throughout the extension, is needed.

### 1c. Lower and upper bounds on the stable core

Write Z=W[H]. The preserved measure nu in Z gives the very same canonical one-measure model: L[nu]=L[mu]=N. Indeed, induction on the constructible hierarchy with measure predicate shows equality level by level. At a common stage lying in N, the predicates agree on every member of that stage, by the trace equality nu intersect P(kappa)^N = mu (and both predicates are false away from subsets of kappa). The definability operation then gives the same next stage on both sides, and limits are immediate. Since kappa is still measurable in Z and L[nu] is this canonical one-measure inner model, Theorem 4.2 applied in Z gives N subset L[S_1^Z], hence N subset SC(Z). This is also the canonical-model inclusion used by the authors in their Theorem 4.7 for small and highly closed forcing over L[mu]. In the L case the inclusion L subset SC(Z) is automatic. In particular the entire set-length ladder from N is in L[S_1^Z].

Choose in Z one strong limit cardinal rho greater than all beta_xi, and use the bounded stability-predicate piece containing all triples (1,beta_xi,rho). This piece can be obtained in L[S_1^Z] by its usual predicate construction (each bounded ordinal piece of S_1^Z belongs to L[S_1^Z]). By Corollary 2.2 and (1),

    A = { xi<theta : (1,beta_xi,rho) in S^Z }.

This is a set in L[S_1^Z]; hence N[A]=W is contained in L[S_1^Z].

In the other direction, each factor of C is weakly homogeneous, as is its full-support product. For instance, for two conditions p,q of a nontrivial collapse one can permute its domain gamma so that the moved domain of p is disjoint from the domain of q (each has size <gamma). Then the union is a common extension. In W choose such automorphisms coordinate by coordinate; their product is an automorphism of C moving one given full-support condition to a condition compatible with the other.

The standard homogeneity argument gives HOD^Z subset W. No ordinal-definability of C in W is required for this inclusion: a uniquely ordinal-definable subset of an ordinal in W[H] is recovered in W by deciding membership with the forcing relation for the fixed set poset C, and weak homogeneity makes each ordinal-parameter sentence decided by the maximum condition. All hereditarily ordinal-definable sets can be encoded by such ordinal sets (using an ordinal-definable wellorder of their transitive closure). Since SC(Z) subset HOD^Z, we obtain SC(Z) subset W.

Together these inclusions give L[S_1^Z]=SC(Z)=HOD^Z=W as claimed. This proves the exact coding lemma. All forcing here is set forcing, and the measurable cardinal remains measurable at each coding step by closure. The construction also proves a positive special case of the neighbouring Question 3 about which universes can be stable cores of outer models; we do not claim a complete characterization for that question.

## 2. Finite iteration depth preserving one measurable cardinal

Start with N=L[mu], and let g be Cohen-generic over N for Add(omega,1). Set W_0=N and W_1=N[g]. The real g is new. By the Levy–Solovay small-forcing theorem, the filter generated by mu in W_1 is a normal measure nu on kappa whose trace on P(kappa)^N is mu. Corollary 2.6 gives S^(W_1)=S^N. As SC(N)=N, it follows that

    W_0 is a proper submodel of W_1, and SC(W_1)=W_0.

Given W_i already obtained for i>=1, it is a set-forcing extension of N (a finite composition of set forcings), and we may write it as N[A_i] for an ordinal subset A_i coding the total generic. It has the same measurable kappa with the very same measure nu and trace on P(kappa)^N, as all coding forcings after the initial Cohen real are <=kappa-closed. Apply the exact coding lemma to W_i to obtain a proper set-forcing extension W_{i+1} in which kappa is measurable and SC(W_{i+1})=W_i. For any fixed positive integer n this recursion produces

    W_0 proper subset W_1 proper subset ... proper subset W_n,
    SC(W_i)=W_{i-1} for every 1<=i<=n,
    SC(W_0)=W_0.

For n=2, in W_2 the stable core is W_1, but the stable core recomputed in W_1 is W_0, a proper submodel of W_1. The original Question 2 was already answered in the preceding repository note; the complementary result here is arbitrarily long *finite* strict chains with measurability preserved at every step. It does not assert that infinitely many iterations are strict in one universe.

## 3. Scope and prior literature

This supplement explicitly credits both the earlier repository proof, [StableCoreNonIdempotence.md](StableCoreNonIdempotence.md), and the stable-core containment, partial forcing absoluteness and coding technology of Friedman–Gitman–Müller (Corollaries 2.2, 2.6, 4.3; Theorems 3.1, 4.2, 4.7). It does not claim anew the already recorded answer to Question 2, nor the preceding note's finite-depth theorem over L or homogeneity upper bound. The distinct contribution is the arbitrary trace-preserving set-forcing scope of the first-slice coding lemma and the finite-depth conclusion with the same measurable retained in every model. Compare Friedman, *The stable core*, BSL 18 (2012), 261–267, and Friedman, *The enriched stable core and the relative rigidity of HOD*, Fund. Math. 235 (2016), 1–12 (a different predicate); the conclusion concerns exactly the simplified S definition in the source question.

An independent bounded web literature search for the original question wording, stable-core idempotence/non-idempotence, iterated stable cores, author talks and subsequent work found the source question but no matching external result. Direct queries to the public Hexagon API `GET /api/v1/works?q=...` returned zero results for each of `10.1017/jsl.2023.10`, `Structural properties of the stable core`, `1910.02265`, `iterated stable core`, `stable core non-idempotence`, and `stable core of the stable core`. The broad query `stable core` returned two unrelated items (2612.04927, Frankl-complete uniform families, and 2610.00369, unstable-core chemical mass-action networks). This supplies a bounded novelty check only, not a priority claim. The new scope is not a characterization of arbitrary universes which are stable cores, nor a claim about stronger stable-core predicates or arbitrary large cardinals.

Independent mathematical review checked the canonical measure trace identity, the source's containment and absoluteness theorems, the cardinal-spacing bounds and tail-first factorization, the homogeneous HOD upper bound and finite iteration. No mathematical gap was found. This is a candidate scoped strengthening, not a new count for Question 2 or a complete answer to Question 3.
