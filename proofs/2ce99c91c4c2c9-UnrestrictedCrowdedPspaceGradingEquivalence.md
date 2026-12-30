# Crowded Hausdorff P-spaces and Specker's grading axiom: the unrestricted question

**Result.** Complete candidate answer to the previously open **unrestricted** branches of Tachtsis–Wajch Question 11.5(1)–(3), and to Problems 1.1 and 1.2(1), relative to the stated consistency hypothesis. We obtain a ZF equivalence, not merely a model-dependent construction. A full set-forcing preservation argument also gives a negative answer to both branches of Q11.7, independently of the original model's continuum. No Lean or external-peer validation is claimed.

Source: E. Tachtsis and E. Wajch, [Constructing crowded Hausdorff P-spaces in set theory without the axiom of choice, arXiv:2510.11935v1, §11](https://arxiv.org/html/2510.11935v1#S11). The two branches in Q11.5 are the existence of a nonempty crowded zero-dimensional Hausdorff P-space whose carrier is well-orderable, and the unrestricted existence assertion. The earlier [WO proof](WellOrderableCrowdedPspaceEquivalence.md) already answers the WO branch. Here we handle the unrestricted branch.

## 1. The exact ZF equivalence

For any set X, let I_X be the intersection of all families of subsets of X that contain all singletons and the empty set, are downward closed, and are closed under unions of explicitly given omega-sequences. It is a set and a canonical sigma-ideal, possibly improper. In this paper we call a set X **graded** when X belongs to I_X. Equivalently X is generated from its at-most-countable subsets by iterating countable unions: the union closure of such subsets is downward closed (intersect each stage with any fixed subset of X), and each at-most-countable set itself is a countable union of finite sets. This uses no choice of enumerations from a family. Specker's grading principle J is that every set is graded.

**Theorem (ZF).** The following are equivalent:
1. Some set fails to be graded (negation of J).
2. Some set X carries a proper sigma-ideal I containing every finite subset.
3. There is a nonempty crowded zero-dimensional Hausdorff P-space.
4. There is a nondiscrete T1 P-space.
5. There is a nondiscrete Tychonoff P-space.

Here a P-space means that every countable intersection of open sets is open. No countable choice is assumed.

**Proof of (1) iff (2).** The least family I_X constructed above is proper precisely when X is not graded. Conversely, any proper I as in (2) contains I_X, so X cannot belong to I_X.

**(2) implies (3): finite-word topology.** Put W=X^{<omega}, including the empty word. Write s≼t when s is an initial segment of t. For a finite word t let C_t={u:t≼u} be its full cone. For s∈W and A∈I give s the basic neighbourhood

    B(s,A) = {s} ∪ ⋃_{a∈X\A} C_(s⌢a).

Let the topology consist of all unions of such basic sets. This is a basis: if u belongs to B(s,A), then either u=s, or u extends s through an allowed immediate successor and C_u⊆B(s,A). For the intersection of two basic sets containing u, these observations give a basic neighbourhood at u inside the intersection (use the union of two excluded sets when needed).

Every B(s,A) is clopen. If u is outside it and incompatible with s, C_u=B(u,∅) misses B(s,A). If u extends s through a forbidden immediate successor, the same is true. If u is a proper initial segment of s, exclude the single next letter of s from u, using the fact that singletons belong to I. This basic neighbourhood misses even C_s. These are all possibilities.

Distinct nodes can be separated by disjoint clopen neighbourhoods: incomparable ones have disjoint cones, and in the ancestor case exclude the next letter of the descendant at the ancestor and use the descendant's cone. The space is crowded because X∉I, so every B(s,A) contains an immediate successor of s.

The P-space proof needs care: choosing a basic neighbourhood for each member of a given countable family may require choice. Instead, if U is open and s∈U, define

    A(s,U) = {a∈X : C_(s⌢a) is not a subset of U}.

There exists some basic neighbourhood B(s,A) contained in U (as proved in the basis check). Hence A(s,U)⊆A∈I, so A(s,U)∈I by downward closure, and B(s,A(s,U))⊆U. For a given sequence (U_n) of open sets all containing s, Replacement gives the sequence (A(s,U_n)) without any choice. Their union A* belongs to I. Then B(s,A*)⊆⋂_n U_n. Thus the intersection is open.

The nonempty W, with the empty word as a point, is the required zero-dimensional Hausdorff crowded P-space. This construction does not invoke a general claim that a sigma-ideal automatically yields a P-space via an arbitrary finite-subset topology.

**(3) implies (5) implies (4).** A zero-dimensional Hausdorff space is Tychonoff in ZF: given a point outside a closed set, use a single clopen neighbourhood disjoint from that closed set and its two-valued characteristic function. Nonempty crowded means nondiscrete. Tychonoff implies T1.

**(4) implies (2).** Choose a nonisolated point p in a nondiscrete T1 P-space Z. Put X=Z\{p} and

    I = {A⊆X : p∉cl_Z(A)}.

This is downward closed and contains all finite sets. For any given sequence (A_n) of members, the complements of their closures are canonically defined open neighbourhoods of p, without selecting any open witnesses; their countable intersection is open in the P-space and misses ⋃_n A_n. Thus that union belongs to I. Since p is nonisolated, p∈cl_Z(X), so I is proper. QED.

## 2. Gitik model: the unrestricted negative answer

Use **Gitik's stronger grading theorem**, not an induction on arbitrary nonwellorderable cardinalities. Gitik, [All uncountable cardinals can be singular, Israel J. Math. 35 (1980), 61–88, Theorem 6.3](https://doi.org/10.1007/BF02760939), establishes a ZF model from arbitrarily large strongly compact cardinals in which every set is generated from at-most-countable sets by iterating countable unions. The theorem's precise form is also explicitly used in the published [Sequential and distributive forcings without choice, Corollary 3.5 and proof of Corollary 3.8, CMB 66 (2023)](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/sequential-and-distributive-forcings-without-choice/3091B1B28B91617CE7207685AF8FAA76). The original Springer full text is subscription-restricted; the latter research article states exactly the grading property with attribution to Theorem 6.3.

The class formulation there implies the local formulation J used above: for any fixed X, induction on the generation rank shows that Y∩X∈I_X for every generated set Y. The at-most-countable base is immediate, and intersection with X commutes with the given countable unions. Set Y=X. No well-foundedness of the comparison of arbitrary cardinals is used.

Consequently **every T1 P-space in Gitik's actual model is discrete**, including carriers with no well-ordering. Equivalently, the negative answers to Question 11.5(3) hold for both branches, and to (1) both existence principles are not provable in ZF relative to Gitik's consistency assumption. Problems 1.1 and 1.2(1) receive the corresponding negative relative-consistency answers. The positive ZFC examples are elementary; we do not claim the large-cardinal bound is optimal.

## 3. Strict separation in the unrestricted branch of Q11.5(2)

Write G for the existence of an infinite well-ordered cardinal with uncountable cofinality. If such a kappa exists, the ideal of bounded subsets of kappa is a proper sigma-ideal: a countable family of bounded subsets has canonically defined ordinal suprema, jointly bounded because cf(kappa)>omega. Thus G implies unrestricted crowded P-space existence, independently of the earlier WO result.

For strictness, start in Gitik's ZF model M (or any ZF model in which every infinite initial ordinal has cofinality omega). Form the ordinary **basic Cohen symmetric extension over M** by P=Fn(omega×omega,2,<omega), with the permutations of the first coordinates and the normal filter generated by stabilizers of finite subsets of omega. Use the hereditarily symmetric names. The general symmetric-extension theorem for set forcing over ZF gives a model N of ZF containing M with the same ordinals. This use of symmetry does not need choice in M.

Let a_i be the i-th Cohen real and A={a_i:i∈omega}. All a_i and the set A have hereditarily symmetric names, whereas their enumeration need not. The a_i are pairwise distinct, by the usual finite-condition dense sets, and A is infinite.

We check directly that [A]^{<omega} is a sigma-ideal in N, avoiding a reliance on a choice principle in M. Suppose (F_n)_n∈omega is an N-sequence of finite subsets of A with name supported by finite E⊂omega. If outside E an a_i belongs to F_n, there is a condition p in the full generic extension's forcing relation forcing a_i∈F_n and |F_n|=k for some k∈omega. These particular atomic membership and finite-cardinality statements about the interpreted set are absolute to the full extension. Fix k+1 distinct fresh indices j outside E and outside all first coordinates of dom(p) and outside {i}. Let pi_j swap i with j. It fixes E, so fixes the sequence name; the symmetry lemma yields pi_j p forcing a_j∈F_n and |F_n|=k. The finitely many pi_j p are mutually compatible: their moved i-coordinates are on pairwise disjoint fresh indices, and all other coordinates agree. Their union forces k+1 distinct elements of F_n, contradiction. Hence ⋃_n F_n⊆{a_i:i∈E}, a finite set in N. This proves sigma-closure, including for sequences that already exist internally in N. Thus the finite-set ideal is proper on A, giving a crowded zero-dimensional Hausdorff P-space in N by §1.

Every infinite **limit ordinal** had cofinality omega in M, because in ZF each such cofinality is an infinite regular initial ordinal and the only such ordinal in M is omega. Its old cofinal sequence survives in N. In particular no uncountable well-ordered regular cardinal can appear in N. This argument does not assert preservation of particular initial ordinals or of all powersets, which is unnecessary. Hence N satisfies the unrestricted P-space assertion and fails G. This proves strict weakness of the unrestricted assertion over ZF in the relative-consistency sense, starting from the same large-cardinal hypothesis used for Gitik's model. The WO assertion, in contrast, is equivalent to G by the previous proof.

## 4. Complete negative answer to Question 11.7, without Theorem 6.5

Question 11.7 asks whether R not being a countable union of countable sets implies either crowded P-space existence principle. We can construct a countermodel from the same grading theorem as §2, without assuming anything about the size of the reals in Gitik's original model.

### 4.1 Grading J is preserved by all set forcing

**Lemma (ZF).** Suppose M satisfies J, in the sense of §1, and G is generic for any set forcing P in M. Then the full forcing extension M[G] satisfies J.

Proof. First all ground sets remain graded: any old witnessing construction by countable unions of at-most-countable sets remains such a construction in the extension. Formally, if a set is in the ordinal-indexed grading hierarchy of M, induction on its grading rank shows that it is in the hierarchy of M[G]; old countability witnesses and old sequences remain valid. No selection of simultaneous grading witnesses is needed.

In any ZF model, a subset of a graded set is graded: intersect each member of the original grading hierarchy with the given subset, using induction on rank. Also every surjective image of a graded set is graded, since images of countable sets are countable and taking the image commutes with each given countable union. Again these claims require no choices of enumerations.

Now let y=τ^G be any set in M[G], with τ a forcing name belonging to M, represented as a set of pairs (σ,p). The set

    D = {(σ,p)∈τ : p∈G}

is a subset of the ground set τ, hence graded in M[G]. By the definition of name evaluation, the map (σ,p)↦σ^G, restricted to D, is an onto map to y. (For a convention reversing the components of pairs, reverse them here.) It is a set function by Replacement. Thus y is graded. This proves J in the full extension; no assertion about arbitrary symmetric submodels of the extension is made. QED.

### 4.2 Choosing a cardinal-preserving extension that makes R too large

Work in the ZF grading model M furnished by Gitik 1980, Theorem 6.3. Let κ=(ω₂)^M, a well-ordered cardinal in M. Force over M with the **full** finite-partial-function forcing P=Fn(κ×ω,2,<ω). Let G be a generic filter and N=M[G]. By the lemma N still satisfies J.

We need κ to remain above ω₁ in N; a bare appeal to the ZFC ccc preservation theorem would not suffice in ZF. Here is a direct cardinal preservation proof for this particular forcing.

Fix a well-order of P in M, possible because finite tuples from κ×ω and their finite binary assignments are canonically well-orderable. For any antichain A⊆P in M and each n<ω, the family A_n of conditions of domain size n has at most 2^n elements. Indeed, if it contained 2^n+1 distinct conditions, their finitely many domains would have finite union F. The corresponding pairwise disjoint cylinders in 2^F would each have size 2^{|F|-n}, impossible. This is only finite counting. Now inject all of A uniformly into ω×ω: send a∈A_n to (n, its index in the fixed forcing well-order restricted to the finite A_n). This gives a canonical witness of countability for every antichain, not merely an existential ccc assertion.

Suppose p forces that a name f maps an infinite initial ordinal λ^M onto a larger initial ordinal θ^M of M. For each α<λ there is a dense collection below p of conditions deciding f(α); construct a maximal antichain A_α of such deciding conditions by greedily traversing the fixed well-order of P restricted below p, inserting a deciding condition iff incompatible with all previously inserted ones. The ordinal recursion is defined without choice, so the sequence of antichains exists in M. Maximality in the dense deciding collection implies predensity below p. Every member decides a unique ordinal in θ. Write V_α for the set of ordinals thus decided. Each V_α has a canonical injection into ω by taking the least natural code of a condition deciding each value, using the explicit antichain injection above. These maps are uniform in α. Consequently ⋃_{α<λ} V_α injects into λ×ω, by selecting the least α at which each ordinal occurs and its corresponding natural code. This set cannot exhaust θ in M. Yet forcing surjectivity requires that it exhaust θ: every possible value of f(α) in a generic extension through p is among V_α. Contradiction.

Every collapse of a ground infinite well-ordered cardinal would give a surjection from a smaller ground ordinal, which can be replaced by its ground initial ordinal. Finite and countable edge cases are immediate, or follow from the same uniform argument. All ground initial ordinals are therefore preserved; no new initial ordinals appear because ground bijections are preserved. In particular κ=ω₂^N.

The generic union adds a sequence (r_ξ)_{ξ<κ} of distinct binary reals, by the ordinary dense sets to define each coordinate and force a bit disagreement for any prescribed distinct indices. Hence N has an injection κ→R.

In any ZF model ω₂ cannot be a countable union of at-most-countable sets: for a given sequence of countable subsets of ω₂, the canonical order type of each subset is <ω₁. Assign each ordinal in the union its least witnessing index n and its position in that subset's inherited order. This injects the union into ω×ω₁, of cardinality ω₁ in ZF. If R were a countable union of countable sets in N, its subset consisting of the r_ξ would be too, and the injection κ→R would pull that sequence back to a countable union of countable subsets covering κ=ω₂. Contradiction.

Thus N satisfies R is not a countable union of countable sets but still satisfies J. By §1 every T1 P-space in N is discrete. This answers both implications in Question 11.7 negatively, relative to Gitik's large-cardinal hypothesis. The proof uses no claim about Gitik's Theorem 6.5 and no additional assumption about the continuum in the original model. Q11.7 is a separate consistency consequence using the preservation result, while the two existence assertions are not counted twice.

## 5. Audit and scope

The already solved WO branch and the earlier local P-space canonical-transversal theorem are not counted again. One new unified candidate result answers the unrestricted branch of Q11.5, including all three questions. Unlike the earlier WO result one cannot reason by induction on all cardinalities, and there is no hidden countable choice in the topology or in the symmetric extension's support argument. ZF suffices for the equivalence; the consistency applications invoke Gitik's published grading theorem, not a new proof of that forcing construction. Q11.7 is now proved separately using preservation of J by full forcing and direct ZF preservation of well-ordered cardinals by finite Cohen conditions. Public source and repository keyword searches found no already indexed proof of this exact unrestricted equivalence or resolution; the full live WRS/Hexagon/aiXiv/AFTD archives were not accessible for exhaustive priority checks.
