# Strong reflection with a non-dense nonstationary ideal need not give unbounded diagonal reflection

**Question.** Fuchs and Sakai, [*Fragments of SRP, the nonstationary ideal, and diagonal reflection*, Question 4.19](https://arxiv.org/html/2610.17547v1#S4.SS3), ask whether SRP together with the assertion that the nonstationary ideal on ω₁ is not ω₁-dense implies (exact) uDSR(1, S^ω₂_ω).

**Proposed theorem (relative consistency).** Given a model of Martin's Maximum, there is a cofinality-preserving forcing extension satisfying all of the following:

1. SRP (in fact SRP^FA in the sense of Fuchs and Sakai);
2. NS on ω₁ is saturated but not ω₁-dense;
3. even ordinary uDSR(1, S^ω₂_ω) fails.

In particular, consistency of a supercompact cardinal suffices for the consistency of a countermodel to the proposed implication. This is not a construction in arbitrary models of ZFC, and makes no claim about optimal consistency strength.

**Idea.** The original preservation proof chooses a common stage for all stationary slices by testing an ω₁-sized dense family of slices. Such a family is precisely what cannot be used here. Instead, represent all the good slices at a given stage by one element of the saturated quotient algebra. The elements increase with the stage, and their sequence must stabilize before ω₂.

## Proof

Write λ=ω₂, E={ν<λ : cf(ν)=ω}, and I=NS on ω₁. A subset X of [H]^ω is *projective stationary* if, for every stationary U⊆ω₁, the slice X|U={M∈X : M∩ω₁ is an ordinal belonging to U} is stationary in [H]^ω. It is harmless throughout to intersect with the club of countable Skolem-closed sets; we use δ(M)=M∩ω₁ there. Density and the order of B=P(ω₁)/I always refer to inclusion modulo I, and saturation of I means the λ-chain condition of B.

**1. The ground model and forcing.** Work in V⊨MM. Its ideal I is saturated (Foreman–Magidor–Shelah) but not ω₁-dense (Larson, *Separating stationary reflection principles*, Theorem 6.4 and the observation following Definition 2.4; see also Fuchs–Sakai immediately before Definition 4.12). Here λ^<λ=λ: MM implies SRP, and the resulting cardinal arithmetic 2^ω₁=ω₂ is sufficient.

Use the forcing P in the proof of Fuchs–Lambie-Hanson, *Separating diagonal stationary reflection principles*, Theorem 3.10, at λ. Its conditions are initial segments of a λ by λ matrix. In W=V[G] the rows yield pairwise disjoint stationary Sη⊆E∖(η+1), for η<λ. For each ρ<λ of uncountable cofinality, the set of η<ρ such that Sη∩ρ is stationary in ρ is bounded in ρ. These facts are the condition requirements, density of arbitrarily long initial segments, and Claim 3.12 of that paper. The sequence therefore witnesses failure of ordinary uDSR(1,E). P is λ-strategically closed for the game of length λ (Claim 3.11) and has size λ, so preserves cofinalities. For each α<λ, set Dα=⋃{Sη:α≤η<λ}; let Tα be the forcing to shoot a club in λ disjoint from Dα. The iteration P*Tα has a dense λ-directed closed subset in V (Claim 3.13); Tα is λ-distributive in W by that claim and the factorization. These forcing facts do not require an assumption on the density of I. When a stationary subset of E outside Dα is wanted, take α≥1 so that S₀ is disjoint from Dα.

**2. The ideal in the intermediate model.** P adds no sequences of ordinals of length less than λ. In particular subsets and clubs of ω₁ do not change, nor do ω₁-sequences of subsets of ω₁ (code each family by a single subset of ω₁×ω₁). Non-ω₁-density therefore persists. We separately prove that saturation persists; it is not enough simply to note that there are no new subsets of ω₁.

Suppose p forces that a name enumerates a λ-sequence of pairwise incompatible elements of B represented by positive sets. In V play the full strategic-closure game on P following the winning strategy for the player responsible for limits. Start the free player below p and use successively its λ many turns to decide one further named subset of ω₁ as an actual ground-model Aξ. This decision is dense below the preceding move because P adds no subsets of ω₁. The strategy supplies continuations at each limit less than λ; no lower bound at λ is used. Each Aξ is stationary in V and for ξ<η the intersection Aξ∩Aη is nonstationary in V: the later move forces the two assertions about the now fixed sets, and no subsets or clubs of ω₁ can change. This is a λ-sized antichain in the ground-model quotient, a contradiction. Thus in W the quotient still has the λ-chain condition.

**3. A uniform stage from exact stationary supports.** Work in W. Fix a regular θ≥λ, and a projective stationary X⊆[Hθ]^ω. Define
```
Yα = {M∈X : sup(M∩λ)∉Dα}.
```
These sets increase with α. For every stationary U⊆ω₁ there is some α with (Yα)|U stationary. Here is the short diagonal argument (Fuchs–Lambie-Hanson, Claim 4.5). If not, choose for every α a club Cα avoiding (Yα)|U. Choose M∈X|U in the diagonal intersection of those clubs, Skolem-closed so that M∩λ has no greatest point. For each ξ∈M∩λ, M∈Cξ, hence σ=sup(M∩λ) belongs to Dξ. Membership for one such ξ places σ in one of the Sη. By pairwise disjointness, the same η must witness membership in Dξ for every ξ∈M∩λ. Hence η≥σ; this contradicts σ∈Sη⊆λ∖(η+1).

By [Feng–Jech–Zapletal, *On the structure of stationary sets*, Corollary 6.3](https://personal.science.psu.edu/txj1/preprints/fjz-publ.pdf#page=11), under saturation each stationary Y⊆[Hθ]^ω has a stationary A⊆ω₁ such that Y is projective stationary above A and Y|(ω₁∖A) is nonstationary. Their statement for [κ]^ω applies by coding Hθ with a bijection fixing the distinguished ω₁ (or identifying the club of models closed under the coding and decoding). Consequently there is an element b(Y)∈B characterized by
```
for all U⊆ω₁,             Y|U stationary  ⇔  [U] ∧ b(Y) ≠ 0 .
```
Indeed take b(Y)=[A]: the forward direction uses the nonstationary slice off A and that the lift of a nonstationary subset of ω₁ is nonstationary; the reverse direction applies projective stationarity above A to U∩A. Put b(Y)=0 if Y is nonstationary. The characterization gives uniqueness and monotonicity under inclusion.

The elements bα=b(Yα) form a nondecreasing λ-sequence. Such a sequence in a λ-cc Boolean algebra at regular λ must eventually be constant: otherwise recursively choose λ many pairwise successive disjoint intervals witnessing strict increases, and their Boolean differences are a λ-sized antichain. Write b* for the eventual value. If b*≠1, choose U representing ¬b*, a nonzero element. By monotonicity [U]∧bα=0 for every α. This contradicts the preceding diagonal argument. Thus b*=1, and there is a fixed α≥1 for which Yα is projective stationary. This is the point that removes, rather than assumes, the small dense family used in Fuchs–Sakai Theorem 4.18.

**4. Return SRP to W, where the counterexample lives.** In W let Q=P_X be the poset of increasing continuous ∈-chains through X of successor length below ω₁, ordered by end-extension (Fuchs–Sakai Definition 2.6). Their Lemma 5.1 (or Lemmas 4.4–4.5) gives that Q×Tα is stationary-set preserving: its projective stationarity condition is exactly the just-proved projective stationarity of X∖lifting(Dα)=Yα, and Tα is countably distributive with unbounded complement to Dα. Now invoke Fuchs–Sakai Theorem 4.1 with the forcing class SSP, using the ground-model axiom MM=FA_{ω₁}(SSP). Its closure-under-restrictions and inclusion of ω₂-directed closed forcings are immediate. P is stationary-set preserving. Below a condition p∈G deciding the fixed ordinal α and the needed product-SSP assertion for the names, (P↓p)*(Q×Tα) is therefore SSP. The restriction of the λ-directed closed dense subset for P*Tα to the cone below (p,1) is dense and still λ-directed closed there. These are the two hypotheses of that theorem. Hence in W there exists a filter on Q meeting any prescribed family of ω₁ dense subsets. This works for every such X, yielding SRP^FA and in particular SRP. At regular θ below λ the only possible uncountable case requiring separate mention is θ=ω₁, if included in the convention; alternatively lift X to a larger Hθ' and project a chain down. Fuchs–Sakai use regular θ>ω₁ in their SRP convention.

The failures of density and of unbounded diagonal reflection obtained in steps 1–2 both hold in this same W. This finishes the negative answer for ordinary uDSR and therefore also for its stronger exact form. ∎

## Sources and scope of originality

- G. Fuchs and H. Sakai, [arXiv:2610.17547v1](https://arxiv.org/abs/2610.17547), Question 4.19, Theorem 4.1, Lemmas 4.4–4.5 and 5.1, Theorem 4.18. Their earlier proof of the separation uses **ω₁-density**, the opposite of the assumption in the open question.
- G. Fuchs and C. Lambie-Hanson, [*Separating diagonal stationary reflection principles*](https://www.math.csi.cuny.edu/~fuchs/DSR.pdf), §3.3 (Claims 3.11–3.13), §4 (Claim 4.5, Theorem 4.4 and Corollary 4.7). Their λ>ω₂ case does not settle the stated λ=ω₂ problem.
- Q. Feng, T. Jech and J. Zapletal, [*On the structure of stationary sets*](https://personal.science.psu.edu/txj1/preprints/fjz-publ.pdf), Corollary 6.3. The existence of exact stationary supports is theirs; the application to stabilization of the entire ω₂-indexed tail family is the proposed new step.
- P. Larson, [*Separating stationary reflection principles*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/separating-stationary-reflection-principles/4ACAB46ABB58D7ACBC5AAC66A040B975), Theorem 6.4; M. Foreman, M. Magidor, S. Shelah, [*Martin’s Maximum, saturated ideals, and nonregular ultrafilters I*](https://annals.math.princeton.edu/1988/127-1/p01).

This is a paper argument, internally cross-checked against the cited source statements and forcing construction, not a Lean result or external peer review. The forcing, the support theorem, and the transfer theorem are existing results, not new contributions. As of 2026-12-29 a bounded check of the original article, its cited precursors, arXiv/web and Hexagon searches, and the current project tree found no earlier exact Q4.19 answer; this is not a universal priority claim.
