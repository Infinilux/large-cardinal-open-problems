# An x-amorphous set in the Bristol model

## Question and theorem

Asaf Karagila, [*Approaching a Bristol model*](https://doi.org/10.1017/bsl.2025.10126), Bulletin of Symbolic Logic, published online 24 November 2025, §10.4, Question 10.20 (journal PDF p.44), asks whether the Bristol model has an x-amorphous set: a set which is not well-orderable and admits no partition into two non-well-orderable sets.

**Theorem.** Yes. In every Bristol model of the construction described in the article, the set R of sets of reals from the initial permutable family is x-amorphous in the full Bristol model. In fact, any two disjoint subsets of R cannot both fail to be well-orderable.

Karagila's Proposition 3.8 establishes a strong amorphousness property of this R in the *first symmetric model*. His Proposition 9.6 and Theorem 9.7 already prove that R cannot be linearly ordered in the second stage and in the full model, respectively. We do not claim the non-well-orderability itself as new, nor assume that the earlier amorphousness property automatically persists. Later stages add uncountable, well-ordered subsets of R. Our argument first confines all subsets and relations on R in the full Bristol model to the second symmetric stage, and then uses a coordinated permutation at the two initial stages.

## 1. The original model and the two actions

Use the source notation, with superscripts on the first two permutable families to distinguish them. The ground is L, c is Cohen generic over L, P=Add(ω,1) is the forcing of finite partial binary functions, and

    A^0={A^0_ξ:ξ<ω_1^L},       A^1={A^1_η:η<ω_2^L}

are the permutable families on ω and ω_1^L, respectively. Write M_1 and M_2 for the first and second symmetric models, M for the full Bristol model, and G_0,G_1 for the corresponding derived groups.

For i=0,1 a disjoint approximation B_i is a ground-model family (B^i_η:η∈I_i), as in Definition 2.10 of the source, with each B^i_η differing from A^i_η by a bounded set and different B^i_η pairwise disjoint. Its covering property is that A^i_η has unbounded intersection with D_i=⋃B_i exactly when η∈I_i. For i=0 unbounded means infinite, and for i=1 it means unbounded in ω_1^L. The index set I_i is ground-model bounded in ω_{i+1}^L. The group G_i consists of the ground permutations of ω_i^L implementing bounded permutations of the indices of A^i, and the derived filter has the subgroups fix(B_i) of pointwise stabilizers of D_i as a basis (Definition 2.14). The original construction, [Karagila, *The Bristol model: an abyss called a Cohen real*, arXiv:1704.06939v4](https://arxiv.org/pdf/1704.06939v4#page=17), §4.2–4.4, specifically notes that the groups and filters come from L. Thus a second-stage support B_1 can be chosen in L, not merely in M_1.

For ξ<ω_1^L let

    R_ξ=P(ω)^{L[c∩A^0_ξ]},  R={R_ξ:ξ<ω_1^L},
    ρ=〈R_ξ:ξ<ω_1^L〉.

These are precisely the reals-based versions in §§3.1–3.2 of the newer article. The V_{ω+1}-based convention in the original construction is equivalent by the canonical ground-model coding of hereditarily finite sets by natural numbers; the same permutations act on the corresponding indices. Proposition 3.5 supplies invariant names dot(R_ξ) satisfying

    π dot(R_ξ)=dot(R_{ι(π)(ξ)})  for π∈G_0.

Propositions 3.5–3.6 give R∈M_1 and ρ↾I∈M_1 for every ground-countable I⊆ω_1. Proposition 3.7 identifies the next forcing Q in M_1 with the collection of the permuted countable restrictions of ρ, ordered by reverse inclusion. The actual Q-generic filter H_ρ over M_1 consists of its conditions contained in ρ. The second symmetric stage M_2 consists of evaluations at H_ρ of hereditarily symmetric Q-names in M_1, for the G_1 action and its derived filter.

The action of a permutation σ∈G_1 on a Q-condition q, regarded as a partial function, is the coordinate action

    (σq)(σξ)=q(ξ).

That is, it permutes the *domain*, leaving the values in the ground set R as they are. This is the source's derived action on sequences (the original paper, §4.4, the definition of Q_α and the range/domain compatibility argument (2), PDF p.18). By contrast, the preceding P-action permutes the *range labels* R_ξ by the index permutation it implements. Both actions are used below.

In M_2 the restriction ρ↾D_1 is present for each support B_1 as above. To see this explicitly, use the Q-name consisting of pairs (q, check((ξ,b))) for q∈Q, ξ∈D_1∩dom(q), and b=q(ξ). Its evaluation is the graph of that restriction. Every automorphism in fix(B_1) fixes its domain points, and so fixes this name. It is hereditarily symmetric because its entries are names for ordered pairs of ground ordinals and ground elements of R (hence use check names in the Q-system). Equivalently, this is the disjoint-approximation restriction of the generic sequence in the source's successor-stage construction. In particular its range

    R[D_1]={R_ξ:ξ∈D_1}

is well-orderable in M_2 by its enumeration on a subset of ω_1. No assumption that D_1 is countable is made.

## 2. Later stages add no subsets or binary relations on R

If ξ≠ζ, the sets A^0_ξ,A^0_ζ are almost disjoint. After discarding their finite intersection their Cohen restrictions are mutually generic over L by the ordinary product factorization of Cohen forcing. Finite changes add no new information over L. The mutually generic extensions therefore intersect exactly in L, so

    R_ξ∩R_ζ=P(ω)^L  for ξ≠ζ.

Each R_ξ contains a nonconstructible real, namely c∩A^0_ξ. In M_1 we can consequently define a surjection d:P(ω)^{M_1}→R: send a nonconstructible real that belongs to one of the sets in R to the unique such set, and send all other reals to the fixed default R_0. This is a function in M_1 by Separation and Replacement, using R and P(ω)^L. Its surjectivity is witnessed for each R_ξ by c∩A^0_ξ.

In M the same function d is still a surjection onto R, irrespective of whether its domain is all of P(ω)^M. In fact the source's Proposition 9.1 also gives P(ω)^M=P(ω)^{M_1}, since every real is a 0-set. For R×R use d×d composed with the standard even/odd coding of two reals by one.

If X⊆R belongs to M, its inverse image under d is a set of reals in M, hence a 1-set in Definition 8.1 of the source. By Proposition 9.1 it belongs to M_2. As d∈M_1⊆M_2 and X=d[d^{-1}[X]], X belongs to M_2. Similarly, if S⊆R×R belongs to M, its inverse image under the just-described surjection from a set of reals onto R×R is a 1-set in M, hence in M_2, and then so is S. This proves the promised stabilization for these particular sets and relations. It avoids claiming that all higher-order subsets in M stabilize at M_2.

## 3. Two-stage transpositions

We record the name argument used in both parts of the proof.

Suppose z_1,...,z_m are finitely many sets from M_2. Choose in M_1 hereditarily symmetric Q-names τ_1,...,τ_m whose values at H_ρ are these sets. Choose a common Q-support B_1 in L for these names; thus fix(B_1) is contained in the intersection of their symmetry groups. Choose hereditarily symmetric P-names hat(τ_j) for these τ_j, and a common P-support B_0 in L for the names hat(τ_j).

Let dot(z_j) be the ordinary P-name in L for the evaluation operation val(hat(τ_j),dot(H_ρ)), using default ∅ if the interpreted objects fail to be a forcing name and the indicated filter. Such a name exists by the ordinary forcing theorem and the uniqueness of set-name evaluation. At c it has value z_j. The evaluation agrees with that computed in M_1[H_ρ] by ordinary recursion on the names. The P-name dot(Q) is also invariant under G_0, since its condition names are the collection of all permuted restrictions. The pointwise support assertion for the τ_j is a set-level assertion about the action of the ground subgroup fix(B_1) on these names and holds at c. Its truth is absolute to L[c]: name action is a set recursion, and the group, poset and names belong to M_1. Hence we can choose a P-condition p∈c forcing this assertion (and any further finite assertions true at c that we want to use).

Let α,β be distinct members of ω_1^L outside I_0∪D_1. We may enlarge the disjoint approximation B_0 by finitely many points so that dom(p)⊆D_0. This preserves the family index set I_0 and the covering properties, is compatible with the previous support, and leaves A^0_α and A^0_β almost disjoint from D_0. If the original B_0 is empty we may first add an unused index different from α,β and then make the finite enlargement.

Choose disjoint infinite cofinite parts C_α⊆A^0_α∖D_0 and C_β⊆A^0_β∖D_0, lying in L. Use a ground bijection between them to swap C_α and C_β by a permutation π of ω, fixing all other points. Then πp=p, π∈fix(B_0), and π implements precisely the transposition σ=(α β) of ω_1^L. Indeed, swapping the cofinite parts interchanges A^0_α and A^0_β modulo finite sets. Any other A^0_ξ meets their union in only finitely many points, and hence is preserved modulo finite. Thus π lies in the actual G_0.

The same transposition σ, now viewed as a permutation of ω_1^L, preserves every member of A^1 modulo bounded sets: it moves only two points. Thus it implements the identity on the indices of A^1, lies in the actual G_1, and fixes D_1 pointwise because α,β∉D_1. It is therefore in fix(B_1).

Here is the exact relation between the two generic actions. Proposition 3.5 says that π applied to the P-name dot(ρ) replaces each entry dot(R_ξ) with dot(R_{σξ}); the positions are unchanged. Because σ is an involution, the resulting full sequence is the coordinate-permuted sequence ρ∘σ^{-1}. The Q-action of σ on H_ρ is exactly the filter H_{ρ∘σ^{-1}}: it sends each restriction to the corresponding restriction of this sequence, and ground-countable domains are preserved. Consequently, in the ordinary P-forcing language,

    1_P forces (π dot(H_ρ)) = σ[dot(H_ρ)].                    (1)

Since π fixes hat(τ_j), and dot(Q) is invariant, the forcing automorphism lemma and (1) give that π dot(z_j) is forced to be the value of hat(τ_j) evaluated using σ[dot(H_ρ)]. Under p, the interpretations τ_j are fixed by σ in the second symmetric group: σ∈fix(B_1) and p forces the support assertions. For any name τ and filter H the elementary name-action identity is val(τ,σ[H])=val(σ^{-1}τ,H), by induction on τ. Applying it under p yields

    p forces π dot(z_j)=dot(z_j),  for 1≤j≤m.                 (2)

Thus the transposition fixes each of our evaluated second-stage objects below p, while it swaps the first-stage names dot(R_α),dot(R_β) exactly. It is not asserted that the evaluated names are themselves hereditarily symmetric P-names. The two-stage evaluation argument is what gives (2).

## 4. R is not well-orderable and has no split into two non-well-orderable sets

First suppose w is a well-ordering of R in M. By §2, as a binary relation it belongs to M_2. Take z_1=w and its supports as above. The complement of D_1 in ω_1 is unbounded: for any unused index η∉I_1, the unbounded A^1_η meets D_1 only in a bounded set. Since I_0 is countable, choose distinct α,β outside I_0∪D_1. If necessary interchange their names so that (R_α,R_β)∈w for the strict relation of this wellorder. (We may replace a non-strict wellorder by its strict part.) Choose p as in §3 forcing the relevant membership and that w is a strict ordering on R; these are absolute facts about the sets in L[c]. Construct π and σ after p has been chosen. Applying π to the forced membership, using πp=p and the exact names for R_α,R_β, gives

    p forces (dot(R_β),dot(R_α))∈π dot(w)=dot(w),

where the final equality is (2). This contradicts strictness and the distinctness of the two R-sets. Thus R is not well-orderable in M.

Next suppose X,Y are disjoint subsets of R in M and neither is well-orderable in M. They belong to M_2 by §2. Choose z_1=X,z_2=Y and their common supports as in §3. The set

    R[I_0] ∪ R[D_1]

is well-orderable in M_2: its first part is enumerated in M_1 by the ground-countable sequence ρ↾I_0, and the second part by ρ↾D_1 in M_2. The union of two well-orderable sets is well-orderable in ZF. Hence any of its subsets in M is well-orderable there. Since X and Y are not, choose R_α∈X and R_β∈Y outside this union. The R_ξ's are pairwise distinct, so α and β are distinct and outside I_0∪D_1.

Choose p as in §3 which additionally forces that dot(R_α)∈dot(X), dot(R_β)∈dot(Y), and dot(X)∩dot(Y)=∅. All these are absolute assertions about the actual sets in L[c]. The two-stage transposition then gives, by applying π to the membership statements in conjunction with (2),

    p forces dot(R_β)∈dot(X) and dot(R_α)∈dot(Y).

This contradicts the forced disjointness. Thus no two disjoint subsets of R can both be non-well-orderable.

In particular a partition of R into two non-well-orderable sets is impossible, while R itself cannot be well-ordered. This is exactly the definition in Question 10.20, answering it affirmatively. ■

## Scope

The proof uses the actual first and second symmetric groups of the Bristol construction, the canonical first decode, and the published 1-set stabilization theorem. Unlike the initial-stage strong ℵ1-amorphousness result, the conclusion does not claim there cannot be a partition into two uncountable subsets: later stages do add large well-ordered subsets. The conclusion concerns *non-well-orderability* in the entire Bristol model. This is a paper proof, not a machine-checked Lean proof.


**Prior-art record (27 December 2026).** The published source explicitly asks Question 10.20. The earlier non-linearly-orderable result (Proposition 9.6 and Theorem 9.7) is credited above; the split-exclusion result, not the non-well-orderability alone, answers the question. Targeted web/WRS/aiXiv checks showed no existing answer; public Hexagon searches for `Bristol model`, `Karagila` and `x-amorphous` returned zero matching works. No priority guarantee is implied. Independently AI-reviewed paper proof, not human referee review.
