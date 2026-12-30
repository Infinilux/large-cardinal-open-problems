# Exact soft killing from 1-extendibility down to 0-extendibility

**Scoped supplement to Carmody Q28.** Erin Carmody, *Mitchell rank for supercompactness*, MLQ **72** (2026), 587–602, [DOI 10.60866/CAM.334](https://doi.org/10.60866/CAM.334), [published Question 28, p. 601](https://api-diamond-oa.lib.cam.ac.uk/server/api/core/bitstreams/b5226c7b-1d94-4e15-a3c9-e80b36123fec/content#page=15), asks about soft killing of η-extendibility and its targets. This note treats the **first adjacent boundary, 0 versus 1**, with an exact target cutoff. It complements the earlier repository proof for positive η<κ, which gives exact target truncation but only a finite-width degree cutoff η+30. The companion [successor-degree supplement](SuccessorDegreeSoftKilling.md) handles nonzero successor η<κ; neither supplement proves positive limit-degree exact adjacency.

We use the convention explicitly stated by Bagaria–Hamkins–Tsaprounis–Usuba, *Superstrong and other large cardinals are never Laver indestructible*, [arXiv:1307.3486v2, p. 8](https://arxiv.org/pdf/1307.3486v2#page=8): κ is 0-extendible with target θ when κ is inaccessible, θ>κ, and Vκ ≺ Vθ; κ is 1-extendible with target λ when there is an elementary embedding V_{κ+1} → V_{λ+1} with critical point κ and j(κ)=λ. Thus the degree-0 notion is an elementary inclusion, not an elementary embedding moving an ordinal absent from the domain. Positive degrees are embeddings j:V_{κ+η}→V_τ as in that source and the earlier repository proof.

**Theorem (ZFC).** Let κ be 1-extendible and choose any of its 1-extendibility targets λ. There is a set-forcing extension W with:

1. the 0-extendibility target spectrum of κ exactly its ground spectrum truncated at λ, inclusive;
2. the 1-extendibility target spectrum of κ exactly its ground spectrum truncated *strictly below* λ, with all ground witnesses at smaller targets preserved and no new such witnesses;
3. no positive-degree extendibility witness for κ at target λ or larger.

In particular, choosing λ to be the least 1-extendibility target yields an extension where κ is 0-extendible, with largest 0-target exactly λ, but is not 1-extendible (or extendible at any positive degree). Only the ground 1-extendibility hypothesis is required, not full extendibility or GCH.

## 1. Rank facts and the tree property

Let j:V_{κ+1}→V_{λ+1} be a ground witness. Rank induction first gives j↾Vκ=id: for each lower rank, its points are fixed by the preceding induction and membership is preserved. Both κ and λ are inaccessible. For κ, regularity and strong limit follow directly from the embedding: a cofinal function f:α→κ with α<κ (or a surjection f:P(α)→κ with α<κ) would have rank at most κ and be in V_{κ+1}; its image has the same fixed inputs and unchanged small ordinal values, contradicting cofinality or surjectivity onto λ>κ. The critical ordinal is an uncountable limit ordinal because elementary embeddings fix finite ordinals, ω, and successor operations. These descriptions of inaccessibility are evaluated correctly in V_{κ+1}: graphs of all relevant prospective functions have rank at most κ, and the lower powersets are present. They transfer to λ and are correctly evaluated in V_{λ+1}. In particular λ is inaccessible in V.

Rank induction gives j↾Vκ=id, and the rank structures Vκ and Vλ are definable in the respective domains with κ and λ as their rank bounds. By relativizing formulas to these structures one obtains Vκ ≺ Vλ. Thus λ is already a ground 0-target.

The cardinal κ has the κ-tree property. Indeed take any κ-tree, code it if necessary as a tree relation on κ, so the underlying relation is a set of rank at most κ. Its image under j is a λ-tree. A node at level κ in the image tree has predecessors at every level α<κ. The old αth level has size <κ, so its elements are bounded below the regular κ in the chosen ordinal coding, and the level belongs to Vκ and is fixed by j. The image tree's levels below κ and their inherited order therefore agree with the original tree. Those predecessors yield a cofinal branch of the original tree.

The statement that the largest ordinal κ has this tree property is first-order expressible and correctly evaluated in V_{κ+1} (and likewise for an inaccessible λ in V_{λ+1}). Quantify over tree relations on subsets of the top ordinal. Such relations are subsets of κ×κ, with their Kuratowski-pair elements of rank <κ, so have rank at most κ. A predecessor set of a node has a prescribed ordinal order type α<κ iff there exists a witnessing isomorphism graph, also of rank at most κ. The assertions about the size of levels below κ similarly use maps with graphs of rank at most κ, and branches are subsets of κ. Thus all the relevant witnesses and counterwitnesses are present, not just approximate versions. Since an inaccessible cardinal's trees of height κ with levels of size <κ have size κ, ordinal coding does not restrict the usual tree property. Elementarity gives the same tree property at every 1-extendibility target.

## 2. The two set-forcing steps

First force with the usual Kunen poset S_λ for adding a homogeneous λ-Suslin tree T. We use the established theorem as stated in Cheng–Friedman–Hamkins, *Large cardinals need not be large in HOD*, [arXiv:1407.6335v2, Lemma 15, p. 15](https://arxiv.org/pdf/1407.6335v2#page=15): at an inaccessible λ this forcing has size λ, is strategically <λ-closed, adds a λ-Suslin tree, and S_λ * T is forcing-equivalent to Add(λ,1).

Consequently the first step preserves Vλ, λ and λ⁺, and introduces a λ-Aronszajn tree (the Suslin tree). For preservation of λ and λ⁺ one can also use the indicated factorization: the combined Cohen forcing is <λ-closed of size λ (since λ is inaccessible), hence preserves both cardinals; they cannot have collapsed in the intermediate model. Strategic <λ-closure gives no new ordinal sequences of length <λ, and hence no new Vλ sets by inaccessibility.

Write M=V[T]. In M force with Q=Add(λ⁺,1), in its standard presentation by partial functions from λ⁺ to 2 of size less than λ⁺. Let W=M[H] be the final extension. The second forcing is <λ⁺-closed, so it preserves V_{λ+1}^M, λ and λ⁺. In particular it adds no branch to T, because any branch through this tree of size λ would be coded by a subset of λ. The tree-property failure at λ persists. The original Vλ, and thus V_{κ+1}, are still unchanged.

The second forcing is nontrivial, almost homogeneous, strategically <κ-closed and isomorphic to its square (split its λ⁺-sized coordinate set into two copies). Its rank is at most λ⁺ plus a finite ordinal. No hypothesis about Σ₂-correctness or Σ₂-extendibility of κ in M is needed.

## 3. Exact target cutoff

First, all 0-targets θ≤λ are exactly unchanged, as both rank structures Vκ and Vθ are unchanged. In particular λ remains a 0-target.

Suppose θ>λ is a putative 0-target in W. Since Vκ satisfies ZFC and Vκ ≺ Vθ, the rank model Vθ satisfies ZFC. In particular θ is a limit ordinal, and for each α<θ, the actual Vα is an element of Vθ, so Vθ's Choice gives it an actual well-order and a corresponding ordinal enumeration by an ordinal smaller than θ. Hence |Vα|^W<θ for every α<θ. This implies that θ is a strong limit cardinal: if θ were not a cardinal, put μ=|θ|<θ, and use |P(μ)|≥μ⁺>θ in contradiction to the bound applied to V_{μ+1}; if θ were not strong limit, use the same bound for P(α) for an α<θ. As θ>λ and 2^λ≥λ⁺, we have θ>λ⁺. The cardinal λ⁺ is unchanged from M, so the second forcing Q belongs to Vθ^M.

Therefore the ground-hypothesis-free Bagaria–Hamkins–Tsaprounis–Usuba Theorem 8 applies to M⊆W and target θ. Its hypotheses are precisely a nontrivial almost homogeneous strategically <κ-closed Q∈Vθ of the forcing ground with Q≅Q×Q, as verified above; see [arXiv:1307.3486v2, Theorem 8, pp. 14–15](https://arxiv.org/pdf/1307.3486v2#page=14). It excludes Σ₃-extendibility of κ to θ in W and hence excludes Vκ ≺ Vθ. This proves (1).

For 1-extendibility at λ, the source V_{κ+1} still satisfies the exact tree-property sentence. But V_{λ+1}^W fails it: the tree T can be ordinal-coded, gives a counterexample in the rank segment, and has no branch in W. Thus no 1-embedding to λ is possible.

Every putative 1-target ν>λ is inaccessible in W by the same rank argument of Section 1, hence in particular is a 0-target via restriction to Vκ. It has already been excluded by (1). If ν<λ, the entire V_{ν+1} and V_{κ+1} and every graph of an embedding between them have ranks below the inaccessible λ, so no new graph has been added, and elementarity for the unchanged structures is absolute. Exactly the ground witnesses persist at such ν. This proves (2).

Finally any positive-degree embedding restricts to a 1-extendibility embedding at the same target: for degree >1 the rank V_{κ+1} is an element of the source structure, represented as the powerset of Vκ, and is mapped to the actual V_{j(κ)+1} in the target. Restrict and relativize the elementary map. Thus (2) excludes all positive degrees at λ and larger, proving (3). Choosing the least λ gives the conclusion. □

## Scope and attribution

This is set forcing and preserves the largest retained 0-target exactly, while killing the next degree. The part eliminating strictly larger targets is a direct application of the explicitly credited BHTU theorem; the additional point is to preserve the rank Vλ but alter the next rank enough to eliminate the 1-embedding even at λ itself, using the standard Kunen tree forcing.

The earlier repository result problems/extendibility-target-soft-killing/PaperProof.md treats 0<η<κ and supplies a finite-width degree reduction, not this exact 0-to-1 boundary. This supplement is not an additional original-question count. It does not claim any positive η-to-(η+1) separation, nor settle degrees η≥κ.

Bounded primary-source checking of Carmody Q28, the BHTU definitions and Theorem 8, and Kunen's forcing as restated by Cheng–Friedman–Hamkins confirms the quoted ingredients; targeted searches for a forcing explicitly preserving 0-extendibility while destroying 1-extendibility at its former target yielded no matching mathematical statement beyond these ingredients and the earlier repository finite-width result. This is not a guarantee of priority. Private paper-proof candidate; independent audit pending.


Independent internal paper audit passed (not Lean or external review). Individual endpoint assessment 3.10/5; included in the combined assessment of the same Q28 contribution, not counted separately.
