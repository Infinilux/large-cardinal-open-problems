# Ramsey M-rank under approximation and cover: an optimal truncated theorem and a counterexample to Question 4.8 as printed

**Source.** Erin Carmody, Victoria Gitman and Miha E. Habič, *A Mitchell-like order for Ramsey and Ramsey-like cardinals*, Fundamenta Mathematicae 248 (2020), 1–32, [doi:10.4064/fm701-3-2019](https://doi.org/10.4064/fm701-3-2019). [Author's published-format PDF, p. 28](https://victoriagitman.github.io/files/MitchellOrderRamseyCards.pdf#page=28), Theorem 4.7 and Question 4.8; [arXiv:1609.07645](https://arxiv.org/abs/1609.07645), preprint p. 20. Numbering below is the journal numbering. The question asks whether the hypothesis of no new countable sequences of ground-model elements can be omitted from their rank-preservation theorem. For the literal ordinal-valued inequality in the question, the answer is **no**, even with that hypothesis: the maximal possible rank depends on the model's successor cardinal. We also prove an optimal corrected theorem, which removes the countable-sequence hypothesis altogether once this cardinal issue is accounted for. In particular, the no-new-Ramsey-cardinals assertion of Theorem 4.6 holds without that hypothesis.

## 1. The cardinal issue: relative counterexample to the printed statement

Assume ZFC with a supercompact cardinal `κ`. Begin in `V`. Let `ρ=(2^{ℵ_0})^+` (so `ω_1≤ρ<κ`) and force first by `R=Add(ω_1,1)`, with countable conditions. This is nontrivial, countably closed, of size at most `ρ`, and small relative to `κ`. In particular, it preserves `ρ,ρ^+`, and the supercompactness of `κ`.

In `V[g]`, perform a delayed Laver preparation of `κ` that is trivial through `ρ^+`. The standard Laver preparation can start above any predetermined ordinal below `κ`: in the usual construction, discard all bounded initial stages (equivalently, truncate the Laver function there). For a supercompactness embedding with critical point `κ`, its value at `κ` is unaffected by this truncation, and the target starts above the same fixed bound. The usual Laver lifting argument therefore still gives indestructibility by all `<κ`-directed-closed posets. Use the usual Easton-support version, whose nontrivial stages are `<α`-directed closed at their inaccessible stage `α`. Since all active stages here are above `ρ^+`, the entire delayed iteration is `≤ρ`-closed (indeed `<ρ^+`-directed closed); union of at most `ρ` supports respects Easton support at all later inaccessible cut points. See Laver, *Making the supercompactness of κ indestructible under κ-directed closed forcing*, Israel J. Math. 29 (1978), 385–388; and Hamkins, *Destruction or preservation as you like it*, APAL 91 (1998), 191–229, [arXiv:1607.00683](https://arxiv.org/abs/1607.00683), discussion of partial Laver preparations and gaps.

In the indestructibility extension force with `Coll(κ,λ)`, where `λ=(κ^+)^V`. Here this is the poset of partial functions from `κ` to the ordinal `λ` of size less than `κ`, ordered by extension. It is `<κ`-directed closed and forces a surjection `κ→λ`. It preserves the prepared supercompactness of `κ`. It is harmless if some earlier stage already collapsed `λ`; in either case, in the final extension `V'`, the ordinal `λ` is no longer a cardinal greater than `κ`, whereas `κ` remains supercompact. Forcing cannot make any old noncardinal into a cardinal, since old bijections persist. Hence

\[
(\kappa^+)^{V'}>(\kappa^+)^V.
\]

The whole forcing factors as the nontrivial `R` of size at most `ρ` followed by a `≤ρ`-closed tail (the delayed preparation followed by the final collapse). Thus it has a closure point at `ρ` in the sense of CGH Definition 4.1 and Theorem 4.2, p. 22. Hamkins's approximation-and-cover lemma gives the `ρ^+`-cover and `ρ^+`-approximation properties, with `ρ^+<κ` still regular. The first factor and the tail add no countable sequences of ordinals. Consequently `V'` has no new countable sequences of elements of `V` either: the ranks of such a sequence are bounded, so use a ground-model set well-ordering to code its terms by ordinals. No assertion is made here that small forcing alone preserves indestructibility; the Laver preparation is performed *after* the small forcing.

By CGH Theorem 3.19(1), p. 19, every strongly Ramsey cardinal has maximal Ramsey M-rank, equal to the successor of the cardinal computed in the relevant model. Supercompact cardinals are strongly Ramsey. Therefore

\[
o_{\mathrm{Ram}}^{V'}(\kappa)
=(\kappa^+)^{V'}
>(\kappa^+)^V
=o_{\mathrm{Ram}}^V(\kappa).
\]

For the exact set-model hypotheses of Theorem 4.7, choose a common ordinal `Θ` that is a sufficiently large regular cardinal in `V'`, and let `M=H_Θ^V`, `M'=H_Θ^{V'}`. Choose `Θ` to contain in both models all the rank initial segments and witness collections used in the definition of the relevant M-rank (CGH Definition 3.13 and the paragraph immediately following it, p. 14). These are practical models for `κ`, with the same ordinals, and their rank computations are the indicated class computations. CGH Lemma 4.3 passes the cover and approximation properties to this pair. Closure under countable sequences from the old model continues to hold because `Θ` is regular in each model and no such sequences have been added. Thus every hypothesis of the *printed* Theorem 4.7 holds, but its conclusion fails. In particular the literal Question 4.8 has a negative answer. The same example exhibits the successor-cardinal issue in Theorem 4.5 for the stronger ranks, using Theorem 3.19(2)–(3) and the fact that a supercompact is super Ramsey and measurable.

This counterexample concerns absolute ordinal comparison of ranks when the successor cardinal is collapsed, not creation of new Ramsey cardinals. The positive theorem below repairs precisely that issue for the Ramsey rank.

## 2. The corrected, sharp statement

**Theorem.** Suppose `M⊆M'` are practical models for `κ` with the same ordinals, as in CGH Definition 3.13, such that the pair has the `δ`-cover and `δ`-approximation properties for a regular cardinal `δ` of `M'`, with `κ>δ`. Then, with all values computed in the indicated models,

\[
o_{\mathrm{Ram}}^M(\kappa)\ \ge\
\min\bigl(o_{\mathrm{Ram}}^{M'}(\kappa),(\kappa^+)^M\bigr).
\]

In particular, no new Ramsey cardinal is created above the approximation-and-cover threshold, regardless of whether new countable sequences occur. If the two models agree on `κ^+`, the full intended rank monotonicity inequality holds without the extra countable-sequence hypothesis. The example in §1 shows that the truncation cannot in general be removed.

If δ≤ω, the approximation property alone gives M=M': by induction on membership, an x∈M' whose elements all belong to M has all its finite ground approximations in M and hence is in M. Thus assume δ>ω. We use the definitions, elementary-embedding characterization, and rank characterization of CGH; for clarity we give the missing ground-model extraction in full.

## 3. A certified measure extraction lemma

Suppose `κ` is Ramsey in `M'`. Work in `M'`. Choose an `M_W`-Ramsey measure `W` (small-universe measure in CGH's terminology), with associated transitive weak `κ`-model `M_W` and ultrapower `j:M_W→N_W`. In addition to `V_κ^M` and `V_κ^{M'}`, require that `M_W` contain ground Mostowski subset-of-κ codes for any desired fixed finite collection of parameters from `H_{κ^+}^M` (hence the parameters themselves). Suppose also we have specified finitely many `W`-large subsets of `κ` belonging to `M`, and include them among the parameters.

Let `N=j(V_κ^M)` and `N'=j(V_κ^{M'})=V_{j(κ)}^{N_W}`. These are the two transitive models in CGH's proof of Theorem 4.6, pp. 27–28. The proof preceding the final paragraph of that theorem does not use the assumption of no new countable sequences. We recall its conclusions, and the facts needed for our replacement of that paragraph:

* `N⊆N'` have the `δ`-cover and approximation properties and the same ordinals (by elementarity, applied to the structures of height `κ`, with the ground-model cover/approximation properties already holding there). Also `V_κ^N=V_κ^M`.
* Claim 4.6.1 gives `P(κ)^N=M∩P(κ)^{N'}` and `H_{κ^+}^N⊆M`. For the first direction, a subset of `κ` from `N` has all its small ground-model approximations in `V_κ^M`; the approximation property puts it in `M`. For the converse, a ground subset of `κ` in `N'` has small `N`-approximations of bounded rank below `κ`, and the `N⊆N'` approximation property puts it in `N`. For the hereditary-size conclusion, use well-founded Mostowski codes on `κ`. The specified old codes lie in `M_W`, hence are subsets of κ in `N'` by weak amenability. Claim 4.6.1 puts the codes in `N`. Decoding there puts the parameters in `H_{κ^+}^N`. More generally every object of `H_{κ^+}^{N'}` is in `M_W`, since it has a subset-of-κ code in `N'⊆N_W`, and `P(κ)^{M_W}=P(κ)^{N_W}`.
* `\bar W=W∩N` is a weakly amenable `N`-ultrafilter. Indeed, for an `N`-set `S⊆P(κ)^N` of size at most κ in N, S belongs to `H_{κ^+}^N⊆H_{κ^+}^{N'}⊆M_W`. An N-enumeration witnessing its size belongs to the same hereditary-size structures. Hence by weak amenability `S∩W∈M_W`, and this trace is also in `N'` (its rank is below `j(κ)`). For `x⊆S` of size less than δ in N, let `x^*=x∪{κ\B:B∈x}`. It and its small enumeration are in `M_W`. The trace `x^*∩W∈M_W` by weak amenability; the internal κ-completeness of W gives a point ζ below κ in every member of this trace. Since exactly one of B and its complement is in W, `x∩W={B∈x:ζ∈B}∈N`. This is the weak-amenability argument in CGH p. 28. Thus `S∩W` has every small `N`-approximation in `N`, and belongs to `N`. Normality holds relative to all `κ`-sequences in `N'` whose members are subsets of `κ`: such a sequence is coded by a subset of `κ`, and the original weak amenability gives `P(κ)^{M_W}=P(κ)^{N_W}`, so the sequence belongs to `M_W`.
  
Inside `M'`, carry out the construction in CGH Lemma 2.10, now over `H_{κ^+}^N`. It yields an increasing elementary chain of transitive weak `κ`-models `m_n≺H_{κ^+}^N` and filters `u_n=m_n∩\bar W` with `m_n,u_n∈m_{n+1}`. The models have size `κ` in `N`, include `κ∪{κ,V_κ^M}`, and include the prescribed parameters initially. The usual elementary hull in `H_{κ^+}^N` of `κ` and the indicated finitely many objects can be taken in `N`, and is transitive because every object of that structure has hereditary size at most `κ` and the hull contains every ordinal below `κ`. By weak amenability, each `u_n` is a set in `N`. Each `m_n,u_n` is in `H_{κ^+}^N⊆M`; choose an enumeration `e_n:κ→u_n` in `H_{κ^+}^N`, which is likewise in `M`. The countable sequence of these triples exists in `M'`; the goal is to avoid assuming it belongs to `M`.

### The small cover and unbounded repetition

By `δ`-cover for `M⊆M'`, there is a set `Y∈M` of cardinality less than `δ` in `M` containing all triples `(m_n,u_n,e_n)`. In `M`, discard any triple `y=(m_y,u_y,e_y)` that does not have the following local properties: `m_y` is a transitive weak `κ`-model of size `κ` with `κ` its largest cardinal and containing `V_κ^M`; `u_y` is an `m_y`-normal nonprincipal ultrafilter on `κ`; and `e_y:κ→u_y` is surjective. All actual triples satisfy these requirements, and the structural properties (apart from size, for which the actual triples have corresponding bijections in `H_{κ^+}^N⊆M`) are absolute as assertions about the displayed set structures.

For each remaining `y∈Y`, put

\[
D_y=\{\zeta<\kappa:\ \forall i<\zeta\ (\zeta\in e_y(i))\}.
\]

These are all ground-model sets. For the actual triples `y_n=(m_n,u_n,e_n)`, we have `D_{y_n}∈W` by normality: each value of `e_n` is `W`-large and `e_n` is a κ-sequence belonging to the original measure model, since it is in `H_{κ^+}^N⊆H_{κ^+}^{N'}` and can be coded there by a subset of `κ`. Here it is important that `W` is a Ramsey measure, not just a weakly amenable measure with well-founded first ultrapower.

As `W` is `ω_1`-intersecting in `M'` and contains every tail of `κ`, the set
\[
D=\bigcap_{n<\omega}D_{y_n}
\]
is unbounded in `κ`. For `\zeta∈D`, define the ground subset
\[
Y_\zeta=\{y∈Y:\zeta∈D_y\}.
\]
It includes every `y_n`. The possible values `Y_\zeta` all belong to `P(Y)^M`. As `κ` was inaccessible in `M'`, it is inaccessible in `M` as well. The power set of Y in M exists even in ZFC^-: transport subsets along an M-bijection from an ordinal ν<δ onto Y, and use P(ν)^M∈Vκ^M and Replacement. Thus `|P(Y)^M|^M<κ`, and there are fewer than `κ` possible values even in `M'`. By regularity of `κ` in `M'`, one ground set `Y^*⊆Y` occurs on an unbounded subset of `D`. In particular, `Y^*` includes every actual triple.

The set
\[
I^*=\{\zeta<\kappa:Y_\zeta=Y^*\}
\]
is in `M` and is unbounded there, since it is unbounded in `M'` and unboundedness of a fixed ordinal subset is absolute. For every `y∈Y^*` and every `B∈u_y`, pick an index `i<κ` with `e_y(i)=B`. The implication `\zeta∈I^*\setminus(i+1)⇒\zeta∈B` follows immediately from the definition of `D_y`. Thus **all filter sets in all of the candidates in `Y^*` contain tails of a single unbounded ground set**.

### A branch already in the ground

Build in `M` the tree of finite sequences from `Y^*` such that:

1. successive models are elementary in the later models, `m_i,u_i∈m_{i+1}`, and `u_i=u_{i+1}∩m_i`;
2. the initial model contains the specified parameters, including `V_κ^M`, and its filter contains all the specified `W`-large ground sets.

All tests are set-structural conditions in `M` and are absolute for the actual triples. Those actual triples give an infinite branch of the tree in `M'`.

An `ω`-height ground tree with an infinite branch in `M'` has an infinite branch in `M` when the tree is of finite sequences and an actual branch means an infinite chain of strict extensions. Otherwise the reverse proper-extension relation is well-founded in `M` and has an ordinal rank function in `M`, by well-founded recursion in `ZFC^-`. The rank function would rule out the displayed branch in `M'`. This uses no absoluteness for branches of uncountable length.

Take such a ground branch and form its union model `m=⋃_{n<ω}m_n^*` and filter `U=⋃_{n<ω}u_n^*`. These are sets in `M`. The model is transitive, of size `κ`, and satisfies `ZFC^-` by elementary union; `κ` is its largest cardinal, and `V_κ^m=V_κ^M`. The filter is an `m`-normal ultrafilter by coherence and the properties of the stages. It is weakly amenable: for any `S∈m` of the required size, choose `n` with `S∈m_n^*`, so `S⊆m_n^*` by transitivity and `S∩U=S∩u_n^*∈m_{n+1}^*`. Every set in `U` contains a tail of `I^*`. Conversely, for a subset B of κ belonging to m but not U, its complement belongs to U and hence contains a tail of I*, so B cannot contain a tail of the same unbounded set. Thus `U` is certified by `I^*` in the exact sense of CGH Definition 3.10, and in particular is `ω_1`-intersecting (indeed `κ`-intersecting in `M`). The ultrapower is well-founded. Because `m` has largest cardinal `κ` and contains `V_κ^M`, it is the small-universe model `M_U` recovered from the `P(κ)` decision codes as in CGH Definition 3.1: all its elements admit Mostowski codes on κ by its largest-cardinal property, all those codes are decided by U, and decoded sets belong to m by its internal collapse theorem. The extracted measure has all the prescribed parameters and contains every prescribed large set.

This completes the extraction. It also proves the unconditional no-new-Ramsey assertion by taking an arbitrary ground `A⊆κ` as a prescribed parameter.

## 4. Rank descent with the correct ordinal bound

We prove simultaneously for all such practical pairs and cardinals the assertion at each ordinal `α`:

\[
\alpha\le (\kappa^+)^M\ \&\
o_{\mathrm{Ram}}^{M'}(\kappa)\ge\alpha
\quad\Longrightarrow\quad
o_{\mathrm{Ram}}^M(\kappa)\ge\alpha.
\]

The case `α=0` is trivial. Suppose the assertion proved at every smaller ordinal. Fix `β<α` and `A⊆κ` in `M`, so we need a ground `A`-good Ramsey measure whose ultrapower has M-rank at least `β` at `κ` (CGH Corollary 3.16, p. 18).

If `β<κ`, use the constant function `g:κ→κ` with value `β`. Otherwise, because `β<α≤(κ^+)^M`, choose in `M` a well-order `E` of `κ` of order-type `β`, and define
\[
g(\xi)=\operatorname{otp}(E\restriction(\xi\times\xi)).
\]
As noted in CGH p. 15, this is a representing function: the image of `g` evaluated at `κ` in any relevant normal ultrapower containing the parameters is exactly `β`. This follows directly since the restriction of the image of `E` to `κ×κ` is the original `E`. In the constant case, include the tail `\xi>β` whenever necessary below. In both cases, for an inaccessible `\xi<κ` on that tail, `g(\xi)<(\xi^+)^M` and `g(\xi)<α`.

Define in `M`
\[
X=\left\{\xi<\kappa:
\begin{array}{l}
\xi>\delta,\quad\xi\text{ is inaccessible},\\
g(\xi)<(\xi^+)^M,\quad o_{\mathrm{Ram}}^M(\xi)\ge g(\xi)
\end{array}\right\},
\]
also imposing `\xi>β` in the constant case. The rank calculations for inaccessible ξ<κ are local to `V_κ^M`. A small-universe measure on ξ is a family of subsets of ξ, so witness collections are contained already in the rank segment required by practicality at ξ. The recovered transitive models and their ultrapowers have cardinality at most ξ and rank less than ξ⁺, and the countable-intersection tests use only countable sequences of elements of these families. All these codes, well-foundedness witnesses, rank calculations, and relevant sequences are inside Vκ, since κ is inaccessible. The rank segment is the same in any transitive weak κ-model containing Vκ as an element. Consequently that model computes the smaller M-ranks exactly as the ambient practical model. This is precisely the locality ensured by the definition of a practical model; every smaller cardinal has its required `V_{\xi+3}` and relevant witnesses in `V_κ`.

In `M'`, choose by Corollary 3.16 a Ramsey measure `W` with `N_W\models o_{\mathrm{Ram}}(κ)≥β`, good for the parameters `A,E,g,X,V_κ^M,V_κ^{M'}` and the fixed old Mostowski codes of the ground parameters (omit E in the constant case). Finitely many hereditary-size-κ objects can be included by a single subset-of-κ code. By the representing-function observation and Łoś's theorem,

\[
X'=\{\xi<\kappa:o_{\mathrm{Ram}}^{M'}(\xi)\ge g(\xi)\}\in W.
\]

Here the computation in `M_W` is correct about these smaller ranks because it contains `V_κ^{M'}`. Moreover, `W` concentrates on inaccessibles in `M'` (its well-founded powerset-preserving ultrapower sees `κ` inaccessible) and contains all tails. Such inaccessibles are also inaccessible in `M`. For every `\xi∈X'` that is inaccessible and on the specified tail, both models are practical for `\xi`, and the inductive hypothesis for `g(\xi)<α` applied to the same pair `M⊆M'` at cardinal `\xi` gives
\[
o_{\mathrm{Ram}}^M(\xi)\ge g(\xi),
\]
since the chosen ground representing function ensures `g(\xi)<(\xi^+)^M`. Therefore this `W`-large subset of `X'` is contained in the ground set `X`. As `X∈M_W`, it follows that `X∈W`.

Apply the extraction of §3 with `A,E,g,X,V_κ^M` as parameters and `X` as a prescribed large set. The resulting ground certified measure `U` has `X∈U`, and `M_U` contains the entire ground `V_κ^M` and the representing function. It is therefore correct about the smaller Ramsey ranks used in the definition of `X`. Łoś's theorem now yields
\[
N_U\models o_{\mathrm{Ram}}(\kappa)\ge j_U(g)(\kappa)=\beta.
\]
This proves the required clause for arbitrary `A` and `β<α`. Corollary 3.16 completes the induction. Taking `α=min(o_{\mathrm{Ram}}^{M'}(κ),(κ^+)^M)` proves the theorem.

## Scope and prior work

The counterexample is relative to one supercompact cardinal and uses only the standard Laver preparation, small-forcing preservation, the closure-point approximation/cover theorem, and CGH's published maximal-rank theorem. It is not a new forcing construction for large cardinals. The contribution is identifying the missing successor-cardinal qualification in the printed rank claim and removing the countable-sequence condition from the optimal corrected statement via the small-cover/diagonal-repetition lemma. The unranked result and the corrected rank theorem use no extra large-cardinal assumptions beyond the hypotheses of the original implications.

This does **not** answer Question 4.10 for arbitrary α-iterable measures: those measures can fail to be externally countably intersecting, and the common-unbounded-set argument in §3 uses that property essentially.

The journal article's author PDF retains Theorems 4.7 and Question 4.8 with the above hypotheses and no successor-cardinal agreement requirement. The older preprint has the same assertions. A bounded bibliographic search for the exact article title, Question 4.8/4.7, Ramsey rank and successor collapse, approximation/cover and Laver preparation, and the later Gitman et al. work on indestructibility found the original paper and general related forcing tools, but no matching correction or the certified small-cover extraction result. This is a bounded check, not an assertion of global priority.


Additional bounded checks (30 December 2026): direct Hexagon work-search queries for `1609.07645`, `Carmody Gitman Habic Ramsey rank 4.8`, `Ramsey rank successor collapse`, `Mitchell-like order Ramsey`, `Ramsey rank approximation`, and `Ramsey cardinals cover` each returned zero records. Two longer queries exceeded that service's pattern-length limit and were replaced by the shorter successful queries; no inference is drawn from rejected queries. Fresh repository main tree at `803bcffec0945b000860b0352d73c8755b1b28e5` and the current backlog showed no matching existing rank-approximation answer. These database checks remain necessarily bounded. The mathematical proof is independent of this novelty assessment.
