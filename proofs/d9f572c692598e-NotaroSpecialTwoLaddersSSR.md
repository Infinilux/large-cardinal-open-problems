# Semi-stationary reflection rules out special (2,ℵ₁)-ladders of size ℵ₂

**Status: complete paper proof for the special variant, pending independent review.**

This answers the **special** variant of Question 2 in Lorenzo Notaro, [*Ladders and squares*, §8](https://arxiv.org/html/2505.00414v2#S8), Advances in Mathematics **485** (2026), 110714, [journal DOI](https://doi.org/10.1016/j.aim.2025.110714). It does not answer the same question with “special” omitted. This is not Ditor's first or second problem, nor a question from Notaro's separate *A solution to Ditor's problem*.

**Theorem.** If the Semi-Stationary Reflection Principle (SSR) holds, there is no special (2,ℵ₁)-ladder of cardinality ℵ₂. Such a ladder does exist in L. Consequently, relative to the consistency of a supercompact cardinal (or more generally to the consistency of SSR), existence of a **special** (2,ℵ₁)-ladder of cardinality ℵ₂ is independent of ZFC.

## The bridge from ladders to colorings

Use Notaro's Definition 16: a (2,ℵ₁)-ladder is a lattice with countable principal ideals and no join-subsemilattice consisting of three different incomparable elements whose pairwise join is the same fourth element. By Definition 27 and the observation immediately following it, a special one has the form γ×β, where γ is an ordinal and β≤ω₁ is a nonzero ordinal viewed as a chain, with comparison determined by a map ρ:[γ]²→β. For a pair with α<α′, its comparison is

    (α,i) ≤ (α′,j)  iff  i≤j and ρ(α,α′)≤j.

In one fiber use the ordinary chain order. The cardinality assumption implies |γ|=ℵ₂, so restrict ρ to [ω₂]² and include its range in ω₁. Write c for the resulting map. By Notaro's Proposition 24, c satisfies both subadditivity inequalities

    c(α,γ′) ≤ max(c(α,β′),c(β′,γ′)),
    c(α,β′) ≤ max(c(α,γ′),c(β′,γ′))

whenever α<β′<γ′<ω₂, and D_i(α)={ξ<α:c(ξ,α)≤i} is closed in α. These are the “subadditive” and “closed” conditions used in the indexed-square literature. For i in the target chain β, the members of D_i(α) give distinct predecessors (ξ,0) of (α,i), so D_i(α) is countable. In fact β=ω₁: otherwise ω₁ is a union of countably many countable sets D_i(ω₁) as i ranges over β. Thus every i<ω₁ gives a countable closed D_i(α).

For any H⊂ω₂ of size ℵ₂ and any i<ω₁, choose α∈H with uncountably many members of H below α. Those predecessors cannot all lie in D_i(α), so some ξ<α in H has c(ξ,α)>i. This is exactly U(ω₂,2,ω₁,2).

## Reflection and independence

By Lambie-Hanson and Rinot, [*Knaster and friends III: Subadditive colorings*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/knaster-and-friends-iii-subadditive-colorings/FAD1D5E3AC82C4C78729E4EBD196325C), Theorem A and journal Theorem 4.4, a closed, subadditive witness to U(ω₂,2,ω₁,2) implies weak indexed square, boxminus^ind(ω₂,ω₁). By Lambie-Hanson, Rinot and Zhang, [*Squares, ultrafilters and forcing axioms*, Theorem 3.5](https://arxiv.org/html/2401.15693#S3), SSR rules out boxminus^ind(κ,ω₁) at every regular κ≥ω₂. This is a contradiction. Their result concerns full closure of the coloring, not merely closure at cofinalities ≥ω₁, which they show can coexist with Martin's Maximum.

SSR is a consequence of Martin's Maximum, which gives the negative consistency direction relative to a supercompact. For the positive direction, Jensen square in L and Notaro's Theorem 29, with κ=ω₁ and n=1, give the **special** ladder of size ℵ₂.

## Exact coloring characterization (converse bridge)

Conversely suppose c:[ω₂]²→ω₁ satisfies both displayed inequalities and all its sets D_i(α) are countable closed subsets of α. Change c(0,α) to zero for every α>0; this preserves both inequalities, closure and countability. Put c(α,α)=0. On ω₂×ω₁ define (α,i)≤(β,j) iff α≤β, i≤j and c(α,β)≤j; transitivity follows from the first inequality.

For α≤β, the join of (α,i),(β,j) is (β,max{i,j,c(α,β)}): the second inequality gives c(α,β)≤k whenever (γ,k) is a common upper bound. For the meet choose the greatest δ in the intersection of

    {ξ≤α:c(ξ,α)≤i}  and  {ξ≤β:c(ξ,β)≤j}.

This intersection contains 0 and is closed in α+1, so it has a greatest element. The meet is (δ,min{i,j}). In fact, for any common lower bound (ξ,h), ξ≤δ; apply the second inequality with upper endpoint α and with upper endpoint β to get c(ξ,δ)≤i and c(ξ,δ)≤j. The cases of repeated endpoints follow directly from c(α,α)=0. Principal ideals are countable by the assumed sizes of D_i. If three distinct proper elements had pairwise join the same (β,j), then at least two of them would have first coordinate β (the first coordinate of a join is the maximum). Those two are comparable and cannot have that pairwise join. Hence this is a special (2,ℵ₁)-ladder. This converse is the corresponding specialization of Notaro's Proposition 24 and makes clear that the required local smallness is stronger than unboundedness alone.

## Ordinary 3-ladders do not imply the special case

In a model of Martin's Maximum, the special ladders above do not exist. In the same model there is an ordinary 3-ladder of size ℵ₂: Martin's Maximum implies MA(ℵ₁), and Wehrung's positive construction needs only the restriction of MA(ℵ₁) to forcings of precaliber ℵ₁, as recalled in [Notaro, §1](https://arxiv.org/html/2606.28844v1#S1). Thus an ordinary 3-ladder need not imply the existence of a special (2,ℵ₁)-ladder. This does not settle the non-special comparison in Notaro's Question 3.
