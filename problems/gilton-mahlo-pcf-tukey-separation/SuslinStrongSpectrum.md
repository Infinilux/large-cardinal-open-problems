# A Souslin-tree obstruction to absence from the Tukey spectrum at regular limits

**Status.** Partial progress relevant to Gilton, Question 6.6, not an answer to its full relative-consistency question. The theorem below is a ZFC statement. It requires no cardinal-arithmetic assumption. The consistency lower bound in Question 6.6 remains open in general.

**Source.** Thomas Gilton, *PCF theory and the Tukey spectrum*, Fund. Math. 265 (2024), 15–33, DOI [10.4064/fm254-1-2024](https://doi.org/10.4064/fm254-1-2024), [arXiv:2211.13361v1](https://arxiv.org/pdf/2211.13361v1). Proposition 4.1 shows that a stationary set of regulars below a Mahlo cardinal supplies a Tukey-spectrum witness; Theorem 4.2 excludes the regular limit from the spectrum of a nonstationary cofinal set at a weakly compact cardinal; Corollary 4.3 preserves this exclusion by adding Cohen reals. Question 6.6, arXiv p.17, asks whether a weakly compact cardinal is needed for the consistency of a regular limit cardinal κ with a nonstationary unbounded set A of regular cardinals below κ and κ outside spec(A).

## Theorem

Let κ be a regular uncountable cardinal. If there is a κ-Souslin tree, then for **every** unbounded set A of infinite regular cardinals below κ,

\[
\kappa\in\operatorname{spec}^*(A),
\]

where the strong Tukey spectrum is defined in Gilton Definition 5.2: some family F⊆ΠA of size κ has the property that every κ-sized F'⊆F has unboundedly many unbounded coordinates. In fact our theorem supplies the stronger *tail-surjectivity* property: for every κ-sized F'⊆F, there is η<κ such that \(\{f(a):f\in F'\}=a\) for every a∈A above η. This implies κ∈spec(A) according to Definition 2.6 and Remark 2.7. In particular, any example as sought in Question 6.6 rules out κ-Souslin trees.

### Proof

Let T be a κ-tree with no chains or antichains of cardinality κ. Prune T to the nodes with extensions at unboundedly many heights below κ (keeping the tree order). Every level of this subtree is nonempty, and each node of it has a descendant in it at every later level: otherwise its extensions at a fixed later level, of which there are fewer than κ, would all have bounded continuation heights, hence by regularity their heights would have a common bound. Retain the notation T for this pruned tree. Each cone in T splits into two incomparable descendants, as otherwise that cone would be a chain of size κ.

**1. Large labelled levels.** Fix a∈A. Choose a strictly increasing sequence of levels θ_i (i≤a) with θ_0=a such that every node on level θ_i has two distinct extensions on level θ_{i+1}, for i<a. This is done by choosing witnesses for the nodes of each level and passing to a common level above all these witnesses; at a limit step take the supremum. All the suprema are below κ by regularity, because each level has size <κ and a<κ. Put θ(a)=θ_a.

Every node s at level a has at least a distinct descendants at level θ(a). To see this, fix a descendant r there. For each i<a, choose a node at θ_{i+1} extending the θ_i-predecessor of r but different from its θ_{i+1}-predecessor. This alternate node has a descendant on level θ(a). The descendants chosen for different i are distinct, since they diverge from r's path at different stages. (For i<j the alternate at step i is incomparable with r's later predecessors through θ_j.)

Choose a function ℓ_a from T_{θ(a)} to a whose restriction to the descendants of every single level-a node is onto a. This can be done independently in the pairwise disjoint cones rooted at level a, by the preceding cardinality bound and Choice.

**2. A cofinal downward subtree contains a cone.** Suppose S⊆T is downward closed and meets unboundedly many levels. If S contains no entire cone, T\S is dense in T under the extension ordering: every node has some higher extension outside S. Choose a maximal antichain B of nodes from T\S. It is predense in T (density of T\S and maximality there). By Souslinity, |B|<κ. Hence some η<κ is above the heights of all its members. Every node of height at least η is compatible with some b∈B; in a tree compatibility implies comparability, and the height inequality makes the node an extension of b. As S is downward closed and b∉S, that node lies outside S. This contradicts the unbounded height of S. Therefore S contains the entire cone above some node r.

**3. Tukey witness.** Choose one t_ξ∈T at each level ξ<κ. Define f_ξ∈ΠA by

\[
f_\xi(a)=
\begin{cases}
\ell_a(t_\xi\!\upharpoonright\!\theta(a)), & \xi\ge\theta(a),\\
0,&\xi<\theta(a),
\end{cases}
\]

where restriction to the level equal to the height of a node is the node itself.

Fix any X⊆κ of cardinality κ. The downward closure of {t_ξ:ξ∈X} has unbounded height, so contains the cone above some r by Step 2. For every a∈A with a>ht(r), choose a node s of height a extending r in T. For each b<a choose a descendant u of s at θ(a) with ℓ_a(u)=b. Because u belongs to the cone, it is in that downward closure, and therefore is extended by some t_ξ with ξ∈X. The definition gives f_ξ(a)=b. Thus {f_ξ(a):ξ∈X}=a for every a∈A above ht(r). This gives the asserted tail-surjectivity, hence in particular unboundedness in the pointwise product.

The set F={f_ξ:ξ<κ} has size κ: otherwise regularity of κ would give a κ-sized fibre of the map ξ↦f_ξ, contradicting the preceding conclusion for that fibre. For a κ-sized subfamily F'⊆F, choose one representing ξ for each member (for example the least one); the resulting X has size κ. The preceding conclusion shows F' has tail-surjectivity, so κ∈spec*(A)⊆spec(A). ∎

## Consequences and exact limits

1. **Exact characterization in L.** In V=L, for any regular limit cardinal κ and nonstationary unbounded A⊆κ∩Reg, κ∉spec(A) iff κ is weakly compact. For the forward implication use Jensen's κ-Souslin tree theorem for regular uncountable κ not weakly compact in L, followed by the theorem just proved. (In L a regular uncountable limit cardinal is strongly inaccessible.) The reverse implication is Gilton Theorem 4.2. Jensen's primary source is *The fine structure of the constructible hierarchy*, Ann. Math. Logic 4 (1972), 229–308, at the end of the paper: [paper scan](https://www.math.cmu.edu/~laiken/papers/FineStructure.pdf#page=64), the AH_κ↔SH_κ↔weak compactness equivalence in L. A modern primary reference is Rinot–Yadai–You, *The vanishing levels of a tree*, Canadian J. Math. (2025/26), [DOI landing article](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/vanishing-levels-of-a-tree/1DD73E5E382D8E294671B81D71E975DC), Corollary 3.11 (in L, κ non-weakly compact implies existence of a κ-Souslin tree, even with vanishing levels meeting any given stationary set).
2. **A reduced consistency upper bound for the two spectrum separation questions Q6.1 and Q6.3.** From the consistency of one inaccessible it follows that there is a model of ZFC with a set A of regular cardinals and κ∈spec*(A) ∖ pcf(A). To see this, pass to L and let κ be its first inaccessible, which is not weakly compact. Let A consist of the infinite successor cardinals below κ: it is unbounded and avoids the club of infinite limit cardinals. Our theorem and Jensen give κ∈spec*(A); Gilton Lemma 4.4 then gives κ∉pcf(A) (using strong inaccessibility and nonstationarity). Thus the existence of a separating example at a regular uncountable limit κ, with A⊂κ∩Reg nonstationary and unbounded, is equiconsistent with a strongly inaccessible cardinal. Indeed, in any model with such a κ, the inner model L regards κ as regular (a ground cofinal map of length <κ would also exist in the outer universe) and a limit cardinal (every cardinal of the outer universe remains a cardinal in L); GCH in L now makes κ strongly inaccessible there. This sharpness assertion is only for the stated regular-limit configuration, not for unrestricted Q6.1/Q6.3. This improves the Mahlo-based relative consistency answer in the earlier repository proof, without using Donder regularity of uniform ultrafilters. It does not settle the progressive-set Question 6.2, since |A|=κ. The result also realizes the separating configuration at a nonstationary set of regular cardinals proposed by Cummings and discussed in Gilton Section 4, without forcing over a Mahlo ground.
3. **κ-Knaster preservation.** Let P be κ-Knaster over a ground with a κ-Souslin tree. Then P×T is κ-cc: a putative size-κ antichain of pairs can be thinned to pairwise compatible P-coordinates, leaving a size-κ antichain of tree-coordinates, impossible. Thus P forces that T remains κ-cc. P is κ-cc and preserves regularity of κ; T remains pruned and splitting, so cannot acquire a size-κ branch: along such a branch choose an increasing κ-sequence of splitting stages, obtaining pairwise incompatible off-branch nodes, contrary to κ-cc. Therefore T remains κ-Souslin, and the theorem applies in the extension to all unbounded sets A of regulars, including new ones. In particular any example for Q6.6 in a κ-Knaster extension of L has κ weakly compact in L. Here we use that if κ is a regular limit cardinal in the extension, it was a regular uncountable limit cardinal in L: cardinals in the extension are ground cardinals and cofinality cannot increase.
4. **Not a full consistency lower bound.** In a general universe a κ-Souslin tree of L may fail Souslinity, and κ-cc forcing alone need not preserve it (forcing with the tree itself adds a branch). The implication proved above does not show that κ is weakly compact in L in arbitrary models satisfying κ∉spec(A). It does not answer the original question fully, and is not to be counted as a full solution.

## Bounded prior-art check

As of 2026-12-30, searches combining Gilton, Tukey spectrum, κ-Souslin, calibre, products of regular cardinals, and Question 6.6 yielded Gilton's original paper and standard Souslin-tree literature, but no directly matching theorem. Gilton's source Section 4 supplies the Mahlo/stationary case and weakly compact/nonstationary exclusion, not the universal unbounded-set result from Souslinity. The proof above uses standard pruned-tree consequences and Jensen's classical theorem only for the corollary in L. This is a bounded search, not a claim of guaranteed novelty. The repository snapshot 2497e14 contains the earlier Gilton Q6.1/Q6.3/Q6.4 work but no file for this argument. Independent internal mathematical audit passed on the frozen proof (no Lean or peer review). This is a supplement to [the earlier Q6.1/Q6.3 paper](PaperProof.md), not an additional count of either solved original question.


**Independent assessment of the strengthened contribution, v1.3.** K=4.0 (the spectrum separation and consistency-bound problem); A=3.1 (new scoped Q6.6 conditions and exact regular-limit nonstationary configuration; old Q6.1/Q6.3 negative answers retained); effective A=3.1; I=3.8 (Souslin tree construction gives eventual fullness and removes Mahlo from the specified upper bound); D=2.8 (exact constructible characterization and forcing-persistence consequence, not general Q6.6 lower bound); T=3.5 (reusable tail-surjective witness for every unbounded set below a regular κ). Exact updated assessment 3.44/5, interval 3.10–3.80. Previous contribution score 3.20 retained in the rating history; no extra full-question count.
