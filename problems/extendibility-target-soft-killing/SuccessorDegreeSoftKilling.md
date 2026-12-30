# Exact adjacent soft killing at every successor degree of partial extendibility

**Carmody Q28, successor-degree strengthening.** Erin Carmody, *Mitchell rank for supercompactness*, MLQ **72** (2026), 587–602, [DOI 10.60866/CAM.334](https://doi.org/10.60866/CAM.334), [published Q28, p. 601](https://api-diamond-oa.lib.cam.ac.uk/server/api/core/bitstreams/b5226c7b-1d94-4e15-a3c9-e80b36123fec/content#page=15), asks about soft killing of η-extendibility and its targets. The earlier repository proof for 0<η<κ gives exact target truncation but only a finite-width bound on the surviving degree. This note sharpens this to **exactly adjacent degrees for every successor η<κ**. The separate 0-versus-1 supplement handles degree zero. No claim about the exact boundary η→η+1 at positive limit η is made.

We use the usual η-extendibility convention j:V_{κ+η}→V_τ, crit(j)=κ. For η<κ the target cardinal is λ=j(κ), and, in the successor-degree cases below, τ=λ+η. The 0-targets are the θ>κ with Vκ≺Vθ and κ inaccessible, in the convention of Bagaria–Hamkins–Tsaprounis–Usuba (BHTU), [arXiv:1307.3486v2, p. 8](https://arxiv.org/pdf/1307.3486v2#page=8).

**Theorem (ZFC).** Let η=ξ+1<κ be a nonzero successor ordinal, and suppose that κ is (η+1)-extendible. Choose any ground (η+1)-extendibility target λ of κ. There is a set-forcing extension W such that:

1. The η-target spectrum of κ is exactly its ground spectrum truncated at λ, inclusive. All old η-witnesses at targets ≤λ persist and all witnesses at those targets in W were already in V.
2. The (η+1)-target spectrum is exactly its ground spectrum truncated strictly below λ, with the same witnesses at those smaller targets.
3. No extendibility witness of degree at least η+1 has target λ or larger, and there is no positive-degree witness of any degree at a target >λ.

In particular, choosing λ to be the least (η+1)-target gives an extension where κ is η-extendible but not (η+1)-extendible, and λ is its largest η-target. There is no GCH or full extendibility assumption.

The proof uses the known connection between successor-degree extendibility and local supercompactness (Goldberg, 2018), but the forcing uses it differently: it destroys an elementary invariant at the very next rank while leaving the entire rank needed for the retained embedding intact.

## 1. The rank facts and a standard interpretation

We spell out the model-theoretic interpretation used below, in order not to assume that the low rank model literally contains large ordinals or families of measures.

Let j:V_{κ+η+1}→V_{λ+η+1} be a witness, where η=ξ+1<κ. Both κ and λ are inaccessible: restrict to V_{κ+1}→V_{λ+1}, which is legitimate since these ranks are definable from κ and λ in the corresponding structures. Rank induction first gives j↾Vκ=id: for every set of rank <κ its image has the same members by induction and elementarity. Regularity and strong limit at the top ordinal are absolute to V_{κ+1} and V_{λ+1}, respectively. For κ, any alleged cofinal function from an ordinal <κ into κ, or a surjection from P(α) onto κ with α<κ, is a member of V_{κ+1}; its j-image has the same fixed inputs and values below κ, contradicting cofinality or surjectivity onto λ. The critical point is an uncountable limit ordinal because successor operations, finite ordinals and ω are fixed. Thus κ is strongly inaccessible, and elementarity of the restricted embedding yields the same about λ.

Here are extra details about the height and rank definitions. If the original target height is written as τ without assumption, τ is a successor since the source has a largest ordinal. By induction on ζ≤η, j(κ+ζ)=λ+ζ: successor steps follow by elementarity, and at a nonzero limit ζ<κ an ordinary graph of a cofinal sequence of length cf(ζ) in κ+ζ has rank at most κ+ζ, hence is present in the source. Its domain is fixed, so its image is cofinal in j(κ+ζ) with supremum λ+ζ. The largest source ordinal therefore maps to λ+η, giving τ=λ+η+1. To define low rank sets uniformly in these finite-height structures, first define V_γ for any relevant limit γ by the existence of a rank function on the transitive closure of a given x with rank(x)<γ. For each such x the function has rank strictly below the limit γ; any purported witness in the transitive rank model computes the actual rank. For a rank with a finite successor remainder, take the finitely many successive powersets of this limit rank. All rank sets we relativize to are actual elements of the surrounding structure. In particular j fixes Vκ pointwise, satisfies j(Vκ)=Vλ and j(V_{κ+ξ})=V_{λ+ξ} as equalities of images of elements (not pointwise images of their members). Consequently Vκ≺Vλ and restriction of j gives an η-witness to λ.

Put β=κ+ξ, X=V_β, and Y=V_{β+1}=P(X). The domain of j is V_{β+2}=P(Y). Correspondingly put X'=V_{λ+ξ}, Y'=P(X'). Write a=|X|, m=|Y|=2^a, and a'=|X'|, m'=|Y'|=2^{a'}.

**Interpretation lemma.** The embedding j induces an elementary embedding

    J:H_{m^+}→H_{(m')^+}

with critical point κ, J(κ)=λ, and J(X)=X'. The relevant successor cardinals are computed in V. This standard interpretation and its use to derive local supercompactness from successor-degree extendibility were given by Gabriel Goldberg in [his 5 March 2018 answer, MathOverflow 294449](https://mathoverflow.net/questions/294440/extendibility-vs-supercompactness/294449). Here is a self-contained account.

First there are parameter-free (once the finite remainder of β is fixed) definable injections p_X:X×X→X and p_Y:Y×Y→Y, computed correctly in the source rank structure and sent by j to their target analogues. Write β=β₀+n for β₀ a limit ordinal, n<ω. On V_{β₀} use ordinary Kuratowski pairs, which stay below this limit rank. From an injection p_n on V_{β₀+n}, define the next one, on its powerset, by

    p_{n+1}(u,v) = {p_n(0,z): z∈u} ∪ {p_n(1,z): z∈v}.

This is a subset of V_{β₀+n}, is injective by the disjoint tags, and is given by a finite first-order recursion. The finite n is fixed by j, and the relevant ranks V_{β₀+i} are correctly defined as above. No set of all pairs of members of Y at its ordinary Kuratowski rank is needed.

Represent an object of H_{m^+} by a rooted well-founded extensional relation on D⊆Y, with distinguished root r∈D, such that the whole D belongs to the predecessor closure of r. A code is a tuple of three elements of the surrounding structure: D⊆Y, a subset C⊆Y that encodes the binary relation E by p_Y, and r∈D. All three elements lie in V_{β+2}. Do not require the ordinary set-theoretic ordered triple itself to belong to that structure: this is an interpretation on tuples.

Validity of the code is first-order expressible in V_{β+2}. For well-foundedness, quantify over all nonempty subsets of D and demand an E-minimal element. For predecessor closure, quantify over all subsets of D that contain r and are closed downwards under E, and require every one to equal D. These quantifiers are exact because every subset of D is in the structure. The other conditions are the ordinary first-order relational conditions. Thus validity is absolute. By the Mostowski collapse in V a valid code represents precisely one root object whose transitive closure has size ≤m. Conversely every H_{m^+} object admits such a code, by choosing an injection of its transitive closure (including itself) into Y and coding its membership relation by p_Y.

Equality of represented objects is first-order expressible by the existence of a rooted isomorphism of two coded structures. Its graph is itself encoded as a subset of Y by p_Y. Membership of the first represented object in the second is expressed by being isomorphic to the rooted predecessor substructure at an immediate E-predecessor of the second root. That substructure is definable by the same downward-closure test and is a subset of the second carrier. All relevant subsets and isomorphism graphs are again present, so these interpreted equality and membership relations are the actual ones. Induction on first-order formulas now translates satisfaction in H_{m^+} into satisfaction in the rank structure: when quantifying over H_{m^+}, quantify over valid code tuples, and use the interpreted equality and membership just described.

Send each code tuple coordinatewise by j and collapse its image. By elementarity the resulting object depends only on the represented object and the induced J is elementary. For each x∈Y, one may use the actual carrier tc({x})⊆Y with the true membership relation and distinguished root x. The assertions that the code's carrier is the downward closure of its root and that its relation is membership are absolute and move to the corresponding assertions about j(x). Thus J(x)=j(x) for x∈Y. In particular ordinals ≤κ and the set X itself are elements of Y, giving the required critical point, J(κ)=λ, and J(X)=j(X)=X'. This proves the lemma.

## 2. A necessary next-rank reflection invariant

Let δ=a^+, so κ≤a<δ≤m by Cantor. Since a≥κ,

    m^{<κ}=(2^a)^{<κ}=m.

Hence Pκ(δ) has size at most m. Its elements, all its subsets, all functions from it to δ, and all families of fewer than κ such subsets are in H_{m^+}: their full transitive closures have size at most m. This statement concerns H_{m^+}, not V_{β+2}; the interpretation in Section 1 is precisely what justifies using these objects.

The target λ is inaccessible and κ+η<λ, because η<κ<λ. Therefore m<λ. The seed s=J''δ has hereditary size at most (m') in the target: its elements are ordinals below J(δ)∈H_{(m')^+}, and it has external size δ<λ. It belongs to H_{(m')^+}; the statement that it is a subset of J(δ) of size less than λ is correctly computed there, since a bijection of size at most δ with s also lies there. The source and target H-structures correctly compute the small-subset operation on δ and J(δ): the full source Pκ(δ) is an element, so elementarity sends its defining formula to the target, where all individual relevant subsets and enumerations of size <λ lie in H_{(m')^+}. Thus s∈J(Pκ(δ)).

Define, in V,

    U = {B⊆Pκ(δ): s∈J(B)}.

J is a set map between the two hereditary-size structures, so this is a well-defined set. Boolean operations and intersections of length less than κ are correctly computed by both structures (all the relevant families are in the source and their images in the target; J fixes the index length). It follows that U is a κ-complete ultrafilter. It is fine since J(α)∈s for every α<δ. It is normal: if f:Pκ(δ)→δ belongs to V and f(t)∈t on a U-large set, then f is in H_{m^+}; J(f)(s)∈s, so J(f)(s)=J(α) for some α<δ, which gives {t:f(t)=α}∈U. This proves δ-supercompactness of κ, an instance of Goldberg's stronger general prior theorem.

We need only the following particular consequence of δ-supercompactness:

    R(δ): every stationary S⊆{α<δ: cf(α)=ω}
          reflects at some β̂<δ of uncountable cofinality.

For completeness, let i:V→N be the normal fine ultrapower embedding by U. It is well-founded, N is closed under δ-sequences, i(κ)>δ, and t=sup i''δ< i(δ) has cofinality δ in N. If C⊆t is a club in N, the continuous cofinal function α↦sup i''α on limit α<δ has club preimage of C. (Unboundedness follows by alternating countably many larger elements of C and values of that function; closure is by continuity.) This preimage meets S at a point α of cofinality ω, where i(α)=sup i''α because crit(i)>ω. It follows that C meets i(S). Thus i(S)∩t is stationary in t as computed by N, and t has uncountable cofinality there. Elementarity gives R(δ).

The assertion R((|X|)^+) is first-order in H_{m^+} with parameter X and is evaluated correctly there. The cardinal a=|X| and successor δ=a^+ are determined correctly since δ≤m and all relevant injections/bijections have hereditary size ≤m. Every subset of δ and its initial segments, all countable cofinal sequences and all clubs in those segments similarly belong to H_{m^+}. Therefore stationarity, reflection and the cofinality tests in R(δ) are absolute. The same applies in the target to X' and δ'=(|X'|)^+≤m'. Elementarity of J yields R(δ') in V.

More generally the argument establishes the invariant for **any** (η+1)-extendibility witness between these rank levels: the source and target agree on R at the cardinal successor of the size of their respective V_{κ+ξ} and V_{λ+ξ}. This statement can be used in a forcing extension as well, even if the former larger embedding is destroyed.

## 3. Force failure of the reflection invariant at exactly the next rank

In the ground V let Δ=(|V_{λ+ξ}|)^+=(a')^+. This is regular and at least ω₂. Let S_Δ be the usual forcing adding a nonreflecting stationary subset of Δ∩Cof(ω). We use the established forcing of James Cummings, *Iterated forcing and elementary embeddings*, [Handbook of Set Theory, Example 6.5, author PDF p. 21](https://www.math.cmu.edu/users/jcumming/papers/repaper_finished_june_2008.pdf#page=21). It is Δ-strategically closed, for every regular Δ≥ω₂, and does not require Δ^{<Δ}=Δ or GCH.

Recall its conditions are functions p:γ→2, γ<Δ, with 1's only at ordinals of cofinality ω, and such that for every limit ζ≤γ of uncountable cofinality there is a club in ζ on which p is zero. The order is end-extension. For the strategic closure, the responding player keeps a strictly increasing sequence of domain markers assigned zero and, at each nonzero limit turn, uses the union plus a new zero at the supremum of the previous domains; the earlier markers form a club disjoint from 1's at the only new boundary of uncountable cofinality. Equivalently one can use the standard alternating-turn strategy of the cited example. In particular the forcing is <Δ-distributive and preserves the regular cardinal Δ and all smaller cardinals. To see stationarity of the generic 1-set, given a condition and a name for a club, extend through an ω-sequence of conditions forcing points of that club arbitrarily far above their domains, and then lengthen each domain beyond the forced club point; with the resulting interleaving, the supremum ζ has cofinality ω, belongs to the forced club, and at this new boundary one may assign ζ the value 1 (no uncountable-cofinality condition at ζ). For every ζ<Δ of uncountable cofinality some generic condition passes ζ and records a disjoint club, so the generic set does not reflect. These are precisely the standard properties of the forcing.

Let M=V[G] for this first forcing. Its <Δ-distributivity means in particular that it adds no new subsets of the ground set X'=V_{λ+ξ}, whose size is a'<Δ. All the lower rank sets are unchanged (induction on ranks; at each successor below the specified rank a new set would be a subset of an unchanged lower ground rank). Hence

    V_{λ+η}^M = V_{λ+η}^V,

where η=ξ+1. The cardinal sizes of X' and its successor Δ also do not change. Thus the original η-embedding to λ survives. The stationary nonreflecting S⊆Δ∩Cof(ω) contradicts R(Δ) in M, even though V_{λ+η} is unchanged. At the source, δ=(a)^+<λ<Δ, and no subsets of δ have changed; R(δ) persists.

Now in M force with Q=Add(Δ^+,1), partial functions of size less than the M-cardinal Δ^+, obtaining W=M[H]. This forcing is <Δ^+-closed, so it adds no subsets of Δ and preserves Δ and Δ^+. In particular the stationarity and nonreflection of S, the sizes of X and X', the unchanged rank V_{λ+η}, and the source reflection R(δ) all persist. We do not need preservation of the entire V_{λ+η+1} across this second step.

If an (η+1)-embedding to λ existed in W, the exact model-theoretic interpretation in Section 1, now performed in W, would induce an elementary map of the corresponding hereditary-size structures taking X to X'. R(δ) is true and is correctly evaluated by the source hereditary-size structure. Therefore R(Δ) would be true by elementarity and its absoluteness in the target, contrary to S. Thus no such witness exists.

## 4. Eliminate all larger targets without changing the retained rank

The second forcing Q is nontrivial, almost homogeneous, strategically <κ-closed, isomorphic to Q×Q (split its Δ^+-sized coordinate set), and its rank is at most Δ^+ plus a finite ordinal.

Suppose θ>λ is a 0-target in W, so Vκ≺Vθ. The rank Vκ is still unchanged and satisfies ZFC. Therefore Vθ satisfies ZFC, which implies θ is a limit ordinal and |V_α|^W<θ for all α<θ: the actual V_α is an element of Vθ and its Choice and Replacement give an ordinal enumeration of that set of length an ordinal <θ. Consequently θ is a strong limit cardinal. (Otherwise a noncardinal θ has |θ|<θ with |P(|θ|)|≥|θ|^+>θ; failure of strong limit for a cardinal gives the same contradiction to the rank size bound.) Since θ>λ and ξ<κ<λ, we have λ+ξ+1<θ. From the size bound for V_{λ+ξ}, and θ being a limit cardinal, Δ^+<θ follows. Here Δ and Δ^+ are the actual final cardinals, equal to those of M by the closure of Q. Thus Q∈V_θ^M.

Apply BHTU [arXiv:1307.3486v2, Theorem 8, pp. 14–15](https://arxiv.org/pdf/1307.3486v2#page=14) to M⊆W. Its hypotheses require precisely the above nontrivial, almost homogeneous strategically <κ-closed Q∈V_θ in the ground, isomorphic to its square. There is no hypothesis of ground Σ₂-correctness or an initial forcing gap. The theorem excludes Σ₃-extendibility of κ to θ in W; hence it excludes Vκ≺Vθ. This proves that there is no 0-target above λ. Every positive-degree embedding restricts to an elementary inclusion Vκ≺V_{j(κ)}, so there is no positive-degree target above λ either.

For every η-target ν≤λ, the rank structures V_{κ+η} and V_{ν+η} are unchanged, and no new graph of an embedding between them is added. At any ν<λ the entire graph has rank below the inaccessible λ and is unchanged. At ν=λ the target rank may have ground size ≥Δ, but each η-embedding graph is a function from a ground set of size m<λ to the unchanged ground set V_{λ+η}. By ZFC in V choose a ground ordinal enumeration of the latter set. A new such graph would give a new ordinal sequence of length m<λ<Δ, impossible by <Δ-distributivity of the first forcing and the closure of the second. All ground graphs remain elementary for the unchanged structures, so the witnesses are exactly preserved.

For the (η+1)-targets ν<λ, the relevant rank structures and graphs have rank below λ (since η+1<κ<ν<λ and λ is a limit cardinal), and no new witnesses can appear or disappear. At λ the preceding Section 3 excludes them, and all larger targets have been excluded. Any hypothetical degree ≥η+1 embedding to λ restricts to the (η+1)-embedding on V_{κ+η+1}: those initial rank structures are definable and actual, or the restriction is the original embedding if the degrees are equal. This completes all three claims. Choosing the least old (η+1)-target gives the exact adjacent separation. ∎

## Scope, prior and verification

The theorem strengthens the old finite-width target-soft-killing proof in this repository for the entire successor-degree hierarchy below κ, including all finite positive degrees. Its necessary local-supercompactness lemma is prior work of Goldberg (2018), not a new claim; its nonreflection forcing is the standard Cummings-handbook example, and the target cap is BHTU Theorem 8. The new combination uses the locally expressible stationary-reflection invariant at the cardinal successor of the size of the rank just before the preserved rank. This lets us destroy the very next extendibility degree without altering the preserved rank at all. Exact limit-degree separation remains open in this manuscript: a singular limit rank cannot in general be handled by the same distributive first forcing.

Bounded source checking included the published Carmody Q28, BHTU Theorem 8 and its precise hypotheses, Goldberg's 2018 interpretation/local-supercompactness result, and Cummings Example 6.5. Searches for exact adjacent soft-killing statements and a construction using nonreflecting stationary sets at such extendibility targets did not locate a matching result beyond those ingredients and the earlier repository finite-width proof. This is a bounded literature check, not a guarantee of priority. Independent internal mathematical audit passed; no Lean or external peer review. This is a strengthening of the existing Q28 entry, not a separate original-question count.


**Combined independent v1.3 assessment (same Q28 contribution).** K=4.0 (degree and target soft-killing in a central large-cardinal hierarchy); A=4.1 (exact adjacent separation at zero and all nonzero successor η<κ, with exact individual target spectra; positive limit and η≥κ regimes not solved); Aeff=4.1; I=3.7 (rank-matched reflection destruction beyond the old finite-width endpoint, while H interpretation and BHTU/Kunen/standard nonreflection forcing are credited); D=2.8 (sharpens target and degree controls, with no asserted unrelated major consequence); T=3.7 (single method across all successor degrees below κ). Exact score 3.66/5, interval 3.40–3.92; below 4.20. Previous assessment remains in score history; neither the zero boundary nor this strengthening is a separately counted full solution.
