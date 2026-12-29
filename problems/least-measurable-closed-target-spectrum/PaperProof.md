# The exact closed-target image spectrum of the first measurable under UA

**Research proof / scoped strengthening, not a new solution of an already answered source question.** The motivating question is Lubarsky–Perlmutter, *On Extensions of Supercompactness*, author manuscript dated 4 August 2014, §5, Question 5.4, p. 10, published in MLQ 61 (2015), 217–223, DOI [10.1002/malq.201400030](https://doi.org/10.1002/malq.201400030). For `n=1,2` they ask whether there is a finite `k` such that ZFC proves every C^(k)-measurable cardinal is κ-C^(n)-supercompact. The question number is the author's dated manuscript number, as indexed in their [author-hosted paper p. 10](https://www.math.fau.edu/people/faculty/lubarsky/on-extensions-of-supercompactness.pdf#page=10); the final journal pagination is different. Hayut–Magidor–Poveda subsequently obtained a negative answer from a much stronger starting hypothesis in their [Identity crises between supercompactness and Vopěnka's principle, Theorem 1.2](https://arxiv.org/abs/1905.12289), JSL 87 (2022), 626–648, DOI [10.1017/jsl.2020.32](https://doi.org/10.1017/jsl.2020.32). Their theorem is substantially stronger in a different sense: it allows the cardinal to remain fully supercompact. We do not claim the original negative answer as new.

We give an exact image-spectrum theorem under the Ultrapower Axiom and deduce the *optimal relative-consistency strength* of the much weaker measurable-cardinal separation in Question 5.4. The proof is an application of Goldberg's transfinite version of Kunen's iteration theorem followed by an elementary argument excluding infinite iterations even after a factor embedding. No forcing is needed in the canonical one-measure model.

## 1. Setup and statement

For finite `r`, put

    C^(r) = {α : V_α ≺_(Σ_r) V}.

For each fixed `r`, this is the ordinary definable correctness class. A cardinal κ is C^(r)-measurable if some elementary `j:V→M` into an inner model has `crit(j)=κ` and `j(κ)∈C^(r)`. For κ-C^(r)-supercompactness the same conditions hold with `M^κ⊆M` (and `j(κ)>κ`). These are exactly the notions in the source manuscript Definition 4.1 and its following discussion. As usual, the elementary embeddings used in large-cardinal statements are those admitting the requisite set-sized derived extenders; no quantification over arbitrary nonamenable external classes is needed. See Bagaria's *C^(n)-cardinals*, Proposition 1.1, and Tsaprounis, *Elementary chains and C^(n)-cardinals*, Theorem 2.20, for the standard set-extender formulations.

Fix a measurable κ and a normal measure U on κ. Write `(M_α, i_(α,β), U_α)` for its standard iterated ultrapower, with `M_0=V`, `i_α=i_(0,α)`, `U_α=i_α(U)`, and `κ_α=i_α(κ)`. Use the transitive collapses of the well-founded iterations. These exist for all set ordinals by normal-measure iterability. The models are nested: `M_β⊆M_α` for `α≤β`, since the tail is an internal iteration in `M_α` by its measure and iterates. The sequence of image ordinals is strictly increasing, with `κ_ω=sup_(n<ω) κ_n`.

**Theorem.** Either of the following hypotheses suffices:

1. UA holds and κ is the least measurable cardinal (with its unique normal measure U);
2. `V=L[U]`, the canonical model for a normal measure U on κ.

Then among elementary embeddings `j:V→M` of critical point κ with `M^ω⊆M`, the possible values of `j(κ)` are *exactly*

    {κ_n : 0<n<ω}.

The same exact spectrum holds with `M^κ⊆M` in place of countable closure. Every member of this spectrum is strictly between `2^κ` and `(2^κ)^+`, and hence is not a cardinal of V. In particular, κ is C^(r)-measurable but not κ-C^(s)-supercompact for every finite `r` and every finite `s≥1`.

**Optimal consistency corollary.** For each finite `r` and `s≥1`, the theory

    ZFC + “there is a C^(r)-measurable cardinal κ that is not κ-C^(s)-supercompact”

is equiconsistent with ZFC plus one measurable cardinal. The upper bound holds simultaneously for every (standard) finite r and s≥1, as a scheme. In particular it covers both n=1,2 branches of the cited Q5.4. This corollary makes no claim that the separating κ can be fully supercompact from a measurable, nor that UA is consistent with every large-cardinal assertion.

## 2. The canonical hull and the iteration theorem

The key inputs, credited rather than reproved, are these exact prior results from Gabriel Goldberg, *The Ultrapower Axiom*, [author-hosted book manuscript](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf), Chapter 5:

- Theorem 5.1.2 (Kunen), p. 112 (PDF p. 116): if `V=L[U]` for a normal ultrafilter U, then every elementary embedding `j:V→M` is an iterated ultrapower of U.
- Theorem 5.3.18, pp. 127–128 (PDF pp. 131–132): under UA, the least measurable κ carries a unique normal measure U, and all countably complete ultrafilters on κ are RK-equivalent to finite powers of U.
- Theorem 5.3.20, p. 128 (PDF p. 132): under UA, with κ the least measurable and U its unique normal measure, any elementary `h:V→N` satisfying `N=H^N(h[V]∪h(κ))` is the canonical iteration embedding `i_α` for some ordinal α. Here `H` is the elementary hull generated by the displayed parameters; the ordinal h(κ) denotes all its predecessors. This is the precise transfinite analogue of Kunen used below. See also Lemmas 5.3.21–22, where the latter obtains the same conclusion from the finite-power property for all derived ultrafilters, via the increasingly ordered generators of the embedding.

Let `j:V→M` have critical point κ, and set `λ=j(κ)`. We *cannot* apply Theorem 5.3.20 directly to an arbitrary target M, which may have many additional generators. Derive from j the short extender E of length λ, using finite ordinal seeds `a∈[λ]^{<ω}` and the domains `[κ]^{|a|}`. Let

    h:V → N = Ult(V,E)

be the collapsed extender embedding. The factor

    k:N → M,    k([a,f]_E) = j(f)(a)

is well-defined and elementary by the extender ultrapower theorem, and satisfies `k∘h=j`. For this construction the seed domains are correct because j maps κ to λ. Its range is the elementary hull of `j[V]∪λ` in M. Equivalently, `N=H^N(h[V]∪λ)` once we have checked `h(κ)=λ`.

Here are the crucial ordinal details of this factor. Each γ<λ belongs to its range: take the singleton seed γ and the identity coordinate map. By induction on γ<λ, the elementary increasing ordinal map k fixes γ, since γ is in the range and every smaller ordinal is already fixed. Since `k(h(κ))=j(κ)=λ`, order preservation now forces `h(κ)=λ`: it cannot be below λ (then it is fixed to itself), and if it is above λ, monotonicity and `k(λ)≥λ` give a contradiction. Thus k fixes **all ordinals ≤λ**, including λ itself.

This also shows that the seeds in the collapsed extender model are actual ordinals below λ. The standard representation of every element as `h(f)(a)` therefore gives exactly `N=H^N(h[V]∪h(κ))`; no extra generators or closure of N is assumed. One may equivalently verify elementary-hull closure directly by selecting witnesses pointwise over the set-sized domains of the functions f, using ordinary set choice, and applying elementarity. This needs no global choice.

Under hypothesis 1, Goldberg Theorem 5.3.20 implies `h=i_α` and `N=M_α` for an ordinal α. Under hypothesis 2 the same conclusion follows directly from Kunen's Theorem 5.1.2 (and one could instead apply it to j itself). Since `h(κ)=λ>κ`, necessarily α>0. In either case

    λ = κ_α,     j=k∘i_α,     k restricted to λ+1 is the identity.      (1)

## 3. Infinite normal iterations cannot contribute a countably closed target

Suppose in (1) that α≥ω. At the first limit stage of normal iteration,

    κ_ω = sup {κ_n : n<ω}

in the ambient V, since the iterated images are continuous at limit stages by the direct-limit construction. The model `M_ω` sees κ_ω as measurable (by elementarity from V), so κ_ω is regular there. Every later model `M_α⊆M_ω` also sees κ_ω as a regular cardinal: a collapse or a shorter cofinal map in the smaller transitive model would be such a witness in M_ω. This downward absoluteness is about the same ordinal κ_ω, not about any later image of it.

As `κ_ω≤κ_α=λ`, equation (1) implies `k(κ_ω)=κ_ω`. Thus elementarity of k transfers the regularity of κ_ω in `M_α` to M. By `M^ω⊆M`, the actual V-sequence `(κ_n:n<ω)` belongs to M, since every ordinal κ_n is in this inner model. Its supremum is κ_ω by ordinal absoluteness, yielding a cofinal ω-sequence in what M asserts is the uncountable regular κ_ω. Contradiction.

Consequently α<ω. Importantly, no inference that M_α inherits the countable closure of M is made; the proof only transfers a fixed regularity statement along the factor. This is precisely why factoring an arbitrary j through a small generated hull suffices.

## 4. The finite spectrum and why it contains no V-cardinal

For each finite positive n, `κ_n` has cardinality at most `2^κ` in V. A standard finite-iteration computation represents each ordinal η below `κ_n` as

    η = i_n(f)(κ_0,...,κ_(n−1))

for a function `f:[κ]^n→κ` in V, using increasing tuples. For n=1 this is the ordinary normal ultrapower presentation. In passing from n to n+1, an ordinal below `κ_(n+1)` is represented at the last normal ultrapower by a function from κ_n to κ_n in M_n. The finite-iteration presentation of that function as an `i_n`-image evaluated at the previous n seeds gives a ground function on n-tuples whose relevant values are functions κ→κ (modify irrelevant values by a default using Łoś). Evaluating those values at the last variable provides the desired (n+1)-tuple function. Earlier seeds are below the last critical point κ_n, so the final embedding fixes them. This proves the displayed representation inductively. Equivalently, finite iterates are the ordinary finite powers of U. Since `|[κ]^n|=κ`, there are `κ^κ=2^κ` such functions, proving

    κ_n < (2^κ)^+ .

For the lower bound, the first normal ultrapower `M_1` contains every V-subset of κ (indeed it is κ-sequence closed). Thus an M_1-bijection from its internal cardinal `τ=(2^κ)^(M_1)` onto its power set of κ is also an external V-bijection onto the *same* P(κ). It follows that τ≥`(2^κ)^V` as an ordinal. Since κ_1 is inaccessible in M_1, τ<κ_1. The later image ordinals κ_n are increasing, giving

    2^κ < κ_n < (2^κ)^+     (0<n<ω).                         (2)

No GCH assumption is involved. In particular (2) proves that none of these ordinals is a cardinal in V. This directly obstructs belonging to C^(1), whose members above ω are strong-limit cardinals (see Bagaria, *C^(n)-cardinals*, the discussion before Proposition 1.1). Every `C^(s)` with s≥1 is contained in `C^(1)`.

Finally every positive finite n is genuinely attainable by a κ-closed target: the canonical normal iteration embedding `i_n` has critical point κ and image κ_n. Prove κ-sequence closure of M_n by finite induction. It is trivial for V. Within M_n the normal ultrapower by U_n is closed under its κ_n-sequences. A V-sequence of length κ from M_(n+1) is a sequence from M_n, so by inductive closure it belongs to M_n; there one can pad it to length κ_n (or use the shorter closure directly). The internal normal-ultrapower closure puts the sequence in M_(n+1), using restriction to κ. Therefore M_(n+1) is κ-closed externally. This realizes every spectrum member with the stronger closure and completes the exact-spectrum theorem.

## 5. Relative-consistency sharpness and scope

By Bagaria, *C^(n)-cardinals*, Proposition 1.1, every measurable cardinal is C^(r)-measurable for each fixed finite r: choose a sufficiently large cardinal δ in the correctness class C^(r), for which the δ-th normal-measure iteration sends κ to δ. This argument uses a long iteration, not a κ-closed target, so it is fully compatible with the spectrum theorem.

Starting from a measurable cardinal, its canonical one-measure inner model `L[Ū]` (where Ū is the restriction of a normal measure to that model) has a measurable cardinal and satisfies hypothesis 2. The theorem and Bagaria's result there yield the required simultaneous C^(r)-measurability and failure of κ-C^(s)-supercompactness. Conversely the existence of a C^(r)-measurable cardinal implies measurability by deriving the normal measure from its embedding, so the consistency strength cannot be smaller than one measurable. These are the two equiconsistency reductions; there is no extra inaccessible, tallness, strong or supercompact hypothesis.

For attribution, HMP Theorem 1.2 already gives the negative answer even for a cardinal that is fully supercompact (assuming GCH and a supercompact in the ground, obtained in a forcing extension). This note does not replace that stronger identity-crisis theorem. The separate contribution is the *exact closed-target spectrum* under UA (and L[U]), hence the optimal consistency bound for the weaker measurable question. This is not an additional independent answer to the original question if that question is already accounted for.

## Sources and bounded prior audit

- R. S. Lubarsky and N. L. Perlmutter, *On Extensions of Supercompactness*, author draft 2014-08-04, Def. 4.1, Th. 4.5 and Q5.4, p. 10; journal MLQ 61 (2015), 217–223, [DOI](https://doi.org/10.1002/malq.201400030). Author's web-indexed dated draft was inspected; final journal article pagination/question numbering was not independently retrieved.
- J. Bagaria, *C^(n)-cardinals*, Arch. Math. Logic 51 (2012), 213–240, Proposition 1.1, [author manuscript](https://arxiv.org/abs/1908.09664).
- K. Tsaprounis, *Elementary chains and C^(n)-cardinals*, Arch. Math. Logic 53 (2014), 89–118, Theorem 2.20, [author manuscript](https://myria.math.aegean.gr/~ktsap/elementary_chains.pdf#page=15).
- G. Goldberg, *The Ultrapower Axiom*, book manuscript, [Theorem 5.1.2](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf#page=116), [Theorems 5.3.18–20](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf#page=132). We credit the full iteration classification to Kunen and Goldberg. The new inference is that the factor fixing the entire image interval transmits the regularity of κ_ω to the larger target, excluding every infinite iteration under ω-closure.
- Y. Hayut, M. Magidor, A. Poveda, *Identity crises between supercompactness and Vopěnka's principle*, JSL 87(2) (2022), 626–648, [arXiv:1905.12289](https://arxiv.org/abs/1905.12289), Theorem 1.2, [DOI](https://doi.org/10.1017/jsl.2020.32). Prior negative answer credited as explained above.

Bounded web searches combined the exact source title, Q5.4, C^(k)-measurability, κ-C^(n)-supercompactness, L[U], least measurable, UA, strong-limit image and countably closed iteration. They found the above prior ingredients and HMP answer but no exact matching UA closed-target spectrum or optimal one-measurable consistency statement. The current project main tree was checked for corresponding source names and found no entry. Direct Hexagon API searches returned HTTP 200 with zero total results for all eight queries: DOI `10.1002/malq.201400030`, exact source title, `closed target image spectrum`, `least measurable UA closed target`, `C(n)-measurable`, `C(1)-supercompactness`, `C(n)-measurable supercompactness`, and `Kunen finite iterate target`. This is a candidate distinct application of known theorems, not a claim of global priority. No Lean verification and no submission to external parties have been made.
