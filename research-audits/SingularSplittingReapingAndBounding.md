# Reaping and bounding in the singular splitting-gap model

**Review draft (待审稿). Not externally reviewed.** Companion to [the construction answering Uribe–Zapata Q3.25](SingularSplittingExactConsistency.md). This note records the consequences of the matrix for generalized reaping and bounding in the *same* final model. It is not a priority claim for the separate consistency of the two characteristics being unequal.

## Setting

Let θ be regular uncountable, θ^{<θ}=θ, λ=θ⁺, and χ≥θ^{++}. Start with P=Fn(θ×χ,2,<θ), with generic matrix g. After P let Q have size at most λ and preserve θ, θ⁺, θ^{++} and χ as cardinals. For the bounding conclusion also require P to force that Q is λ-cc. The generalized reaping number r_θ is the least size of a family of θ-sized subsets of θ with no common splitter. The bounding number b_θ is the least size of a family of functions θ→θ unbounded for eventual domination.

**Theorem.** In the final model, r_θ≥χ. Under the additional λ-cc hypothesis, b_θ=λ (and the same argument also gives d_θ≥χ for the dominating number). For Q3.25 take θ=μ⁺ and χ=(μ^{+μ})^V. The Ben-Neria–Gitik forcing used there has size ≤λ, is λ-cc, and preserves the relevant cardinals. Consequently that construction gives, simultaneously,
```
s_χ = μ⁺ < μ⁺⁺ ≤ s_cf(χ)
b_μ⁺ = μ⁺⁺ < χ⁺ = d_μ⁺ = r_μ⁺ = 2^(μ⁺).
```
Cohen splitting families and negative polarized relations have earlier precedents, e.g. [Garti–Shelah, *Combinatorial aspects of the splitting number*](https://shelah.logic.at/files/95870/962.pdf). The point here is their joint application in the specific two-stage large-cardinal construction.

## Reaping: uniformization of the bad columns

The companion matrix lemma says that, even after Q, a pattern on θ many rows cannot have θ^{++} matching columns. In particular no θ × θ^{++} monochromatic submatrix appears. For A⊆θ of size θ, a column that does not split A has a majority bit and agrees with it on A beyond some α<θ: the exception set has size <θ and θ is regular. If θ^{++} columns failed to split A, then, by regularity of θ^{++}, θ^{++} of them would have the same bit and cutoff, producing the forbidden rectangle on A minus that cutoff. Thus each A rules out at most θ⁺ columns. A family of size τ<χ rules out at most τ·θ⁺<χ columns (for an empty family any column works), so one remaining column splits all of it. This proves r_θ≥χ and does not need Q to be λ-cc.

## Bounding: a reserve of θ⁺ independent ground Cohen coordinates

Code Q by an ordinal domain contained in λ and its order. Nice P-names for this domain and relation can be supported on a ground set D⊆χ of at most λ columns: there are λ many membership/order questions, each has a deciding antichain of size at most θ, and each condition mentions fewer than θ columns. Use the resulting P_D-name for Q. The full forcing is equivalent to
```
(P_D * Q) × P_{χ∖D},
```
where the right-hand poset is the **ground** Cohen poset on the remaining columns. The code of Q is evaluated in the left factor, not in a model containing the remaining columns. Fix a ground reserve J⊆χ∖D of size λ.

The whole forcing is λ-cc by the two-step chain-condition theorem for regular λ (P is λ-cc, and forces that Q is λ-cc). Work in the displayed product, refining any condition as needed to that presentation. A name for f:θ→θ has, for each argument, a maximal antichain deciding its value, of size ≤θ. The right components of all these antichains together mention at most θ columns. Names originally forced total only below some condition can be replaced by names everywhere total by using the zero function elsewhere. Therefore f is already in an intermediate extension using the left factor and at most θ other columns. For any column ξ outside those supports and D, the ξ-coordinate is generic for its ground poset over the extension by all other factors, which contains f.

To make a θ-valued function from column ξ, use a fixed ground bijection θ×θ↔θ to regard that one binary column as θ many rows of length θ. Let h_ξ(α) be the least β where its α-row has a 1. Totality follows from density. Over the intermediate model containing f, fix any ground ξ-condition, and any cutoff γ<θ. Pick α≥γ whose entire row is unused by the condition (it touches fewer than θ rows). Put a 0 at every position below f(α)+1 in that row and a 1 at f(α)+1. This is an extension in the ground poset: the extra data are defined from ground ordinals and have size <θ. The extension forces h_ξ(α)>f(α). Hence h_ξ is not eventually dominated by f. This density argument does **not** require the reordered ground Cohen factor to retain an independently established chain condition or closure in the new intermediate model.

For every f there is such a ξ∈J, so {h_ξ:ξ∈J} is unbounded. The standard diagonal bound b_θ>θ follows by dominating the first α+1 entries of any θ-long list at argument α, using regularity of θ. Thus b_θ=θ⁺. Finally, for any family of fewer than χ proposed dominating functions, the union of the right-coordinate supports of names for its members has size less than χ. Choose one ξ outside this union and D. The same ξ-function escapes domination by every member. This proves d_θ≥χ; no computation of 2^θ is needed.

## Exact values in the Q3.25 model

In this application the ground model satisfies GCH, χ is singular of cofinality μ<θ, and the forcing preserves all cardinals and this cofinality. The ground P has size at most (2^χ)^V=χ⁺, since a condition is coded by a subset of a set of size χ. The two-step forcing has a dense subset of size at most χ⁺ by deciding the Q-condition to be an ordinal below λ in the fixed coding. The λ-cc gives nice names for subsets of θ using at most θ conditions from this dense set, so there are at most (χ⁺)^θ=χ⁺ such names in the GCH ground. The χ distinct original columns remain distinct, giving 2^θ≥χ. König's theorem requires cf(2^θ)>θ, whereas cf(χ)=μ<θ; thus 2^θ=χ⁺.

For regular θ, cf(d_θ)>θ: if a dominating family is the union of ≤θ many subfamilies strictly smaller than d_θ, choose one function escaping each subfamily and diagonally dominate these ≤θ witnesses. The resulting function escapes the whole family, a contradiction. Since χ≤d_θ≤2^θ=χ⁺, this gives d_θ=χ⁺.

If r_θ=χ, then cf(r_θ)=μ<θ, so [Fischer–Soukup, Theorem 3.11](https://arxiv.org/pdf/1802.02791#page=10) gives d_θ≤r_θ, a contradiction. As χ≤r_θ≤2^θ=χ⁺, it follows that r_θ=χ⁺. In particular the equality for reaping uses this extra ZFC theorem, not just the monochromatic-rectangle argument.

Finally s_μ≥μ⁺⁺ implies weak compactness of μ and then s_χ>μ by [Uribe–Zapata, Theorem 3.15](https://arxiv.org/html/2611.15620v2#S3). The matrix upper bound s_χ≤μ⁺ is therefore sharp. Neither this computation nor the other invariants require an exact value of s_μ after both forcings.
