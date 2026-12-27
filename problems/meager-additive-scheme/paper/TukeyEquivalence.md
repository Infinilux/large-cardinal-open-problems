# All directed meager-additive scheme ideals have the same Tukey type

**Source:** Miguel A. Cardona, Diego A. Mejía, Ismael E. Rivera-Madrid, *Directed schemes of ideals and cardinal characteristics, I: the meager additive ideal*, Comptes Rendus Mathématique 364 (2026), 107–125, [DOI 10.5802/crmath.807](https://doi.org/10.5802/crmath.807), [arXiv:2512.00235v3 §3 Question 3.10](https://arxiv.org/html/2512.00235v3#S3). The original asks whether I⊑I' implies M_{I'}≤_T M_I for the associated σ-ideals ordered by inclusion. We show the stronger statement M_I≅_T M for every I, without requiring a relation between the partitions. Here the Tukey types are those of the directed ideal preorders, not the covering relational systems.

Let I=(I_k) be an interval partition of ω, I^1 the singleton partition, and C_I the class of partitions J each of whose intervals is a union of complete I-intervals (in fact we use exact coarsenings, including the initial block). The basic sets of the paper are
```
A^I_{J,y} = {x∈2^ω : for all sufficiently large n,
                     ∃k with I_k⊂J_n and x|I_k=y|I_k}.
```
The preorder of their containment is exactly the relation of Definition 3.4/Main Lemma 3.6. Theorem 3.7 identifies the ideal with that directed preorder in Tukey type.

**Common cofinal index set.** For any interval partition J construct K∈C_I successively, starting at 0 and choosing its next endpoint to be an endpoint of I far enough to contain a whole J-interval whose left endpoint is at or beyond the current one. Do this with the selected J-indices tending to infinity. Then A^I_{J,y}⊂A^I_{K,y}: a matching full I_k in each selected large J-interval also lies in its enclosing K-interval. This holds even if some original basic set is empty. Likewise A^{I^1}_{J,y}⊂A^{I^1}_{K,y}, by the same argument. Thus both directed ideals M_I and M_{I^1} have cofinal families indexed by exactly C_I×2^ω (the former cofinality is also noted in the source Corollary 3.8).

**Identical containment preorders on these families.** If J,K∈C_I, the condition from Main Lemma 3.6 for A^I_{J,y}⊂A^I_{K,z} is that for all sufficiently large n there is an ℓ such that J_ℓ contains at least one I_k and every I_k⊂J_ℓ is contained in K_n and y,z agree there. Every J_ℓ is a nonempty union of whole I_k, so this is exactly
```
for all sufficiently large n there exists ℓ with
        J_ℓ ⊂ K_n and y|J_ℓ=z|J_ℓ.
```
Applying the very same containment lemma with I^1 in place of I yields exactly this condition, because the constituent I^1-blocks are singletons. Therefore for J,K∈C_I and all y,z the two basic-set inclusion relations coincide. The two cofinal preorders are isomorphic as indexed preorders; if different index pairs represent equal basic sets, quotient both sides by mutual containment. Cofinal directed suborders have the same Tukey type as the entire order. Thus M_I≅_T M_{I^1}, and M_{I^1}=M by Lemma 3.12(a).

As a result M_I≅_T M_{I'} for every pair of partitions I,I', proving Q3.10 affirmatively. This does **not** assert literal equality of the ideals or equality of their covering relational systems Cv_{M_I}: these use the underlying points of Cantor space as the other side of the relation and need not have the same type.

**Priority and scope.** The paper provides the key containment lemma, cofinality and equality with M for the singleton partition; the extra observation is applying the same coarsening index set to both directed orders. The paper itself asks Q3.10, with only the stronger hypothesis ⊑^+ supplied in Fact 3.11. Its cardinal-number comparisons in Theorem 3.17 are consistent with the stronger Tukey equivalence above. Source and most recent revision (v3, March 2026), the later Part II arXiv:2612.07515, actual WRS/IIS/Transoperability indexes, ordinary source ID, author and topic searches on 2026-12-27 did not disclose a direct prior answer. This short proof is a candidate answer with full attribution of the paper's lemmas, pending external review; not an absolute priority claim.