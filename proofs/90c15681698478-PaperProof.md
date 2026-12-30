# The Sacks-iteration clause of Aguilera–Switzer Conjecture 7.3 is false

**Status:** Complete candidate counterexample, independently audited internally but not externally peer-reviewed. Importance suggested 4.4/5. ZFC, no additional large-cardinal assumption. This falsifies the original universally quantified Sacks clause, and hence the conjunction conjectured in §7.3. The separate Miller and Laver clauses are not decided here and are not counted.

Juan P. Aguilera and Corey Bacal Switzer, *Reflection Properties of Ordinals in Generic Extensions*, [arXiv:2311.12533v1](https://arxiv.org/pdf/2311.12533v1#page=22), §7, Conjecture 7.3, predict preservation of the least Σ¹ₙ- and Π¹ₙ-reflecting ordinals in every countable-support iteration of Sacks forcing over L (and make analogous conjectures for Miller and Laver forcing). We show that in the countable-support iteration of Sacks forcing over L of length

```
λ = (π¹₃)ᴸ
```

the least Π¹₃-reflecting ordinal strictly increases, although ω₁ is preserved. In fact the same argument works for Π¹ₙ for every fixed n≥3, using length (π¹ₙ)ᴸ.

The final journal metadata of the original question is *Annals of Pure and Applied Logic*, 177 (2026), 103765, doi:[10.1016/j.apal.2026.103765](https://doi.org/10.1016/j.apal.2026.103765). The numbered conjecture and definition were checked in both the public arXiv text and [official 2026 journal article, §7](https://www.sciencedirect.com/science/article/pii/S0168007226000485), where Conjecture 7.3 remains unchanged.

## 1. The classical degree structure

If λ is a countable infinite ordinal in L, let S^{*λ} denote the ordinary countable-support iteration of Sacks forcing of length λ, and let M=L[G] be the resulting extension. For reals x,y of M, write x≤c y if x∈L[y], and let [x]c be the equivalence class under mutual relative constructibility. The ordered set of these classes, with its least class of constructible reals, is the wellorder of type λ+1.

This exact degree-type result is a classical theorem explicitly recorded in Jonathan Schilhan, *On Σ¹₃ sets in the Sacks model*, ZML: Zeitschrift für Mathematische Logik und Grundlagen der Mathematik, 72 (2026), 211–223, doi:[10.60866/CAM.263](https://doi.org/10.60866/CAM.263), [published open PDF](https://api-diamond-oa.lib.cam.ac.uk/server/api/core/bitstreams/307e70d7-4749-401b-a9fd-23a7f36f8a84/content#page=4), Fact 12, printed p.214 (Fact 2.4 of [arXiv:2506.15308v1](https://arxiv.org/pdf/2506.15308v1#page=4)). His Fact 10, printed p.213, recalls properness and ω₁ preservation for such iterations. His citation for the degree result is Groszek, *Applications of iterated perfect set forcing*, APAL 39 (1988), 19–53, [doi:10.1016/0168-0072(88)90044-9](https://doi.org/10.1016/0168-0072(88)90044-9), Corollary 14, tracing the result to Miller (1983), together with Kanovei (1999). The degree order type in the finite/countable case can also be seen from the initial-segment correspondence as follows.

In Kanovei, *On non-wellfounded iterations of the perfect set forcing*, JSL 64 (1999), 551–574, [doi:10.2307/2586484](https://doi.org/10.2307/2586484), the [arXiv text](https://arxiv.org/pdf/math/9508206v1#page=3), Theorem 1, properties (2)–(5), give the following description with the iteration reals s_i. For each x, the set I_x={i<λ:s_i∈L[x]} is an initial segment of λ by (2), hence an ordinal η≤λ in L. Because λ is countable in L, (4) gives the entire indexed sequence s↾η in L[x], while (5) implies x∈L[s↾η]. Conversely for each η≤λ the indexed sequence s↾η may be coded by a real using an enumeration of η from L. The resulting degrees are distinct and increasingly ordered, by (3). This confirms λ+1, including both the empty initial segment and the entire length-λ sequence. The present application concerns the standard wellordered countable-support Sacks iteration, precisely the forcing of Schilhan's published Fact 12. We use that fact, not a replacement by a product or a different generalized forcing. In citing Kanovei we only use the preceding correspondence as corroboration, not an unproved equivalence of forcing presentations. Nor do we rely on the indexing/inequality notation in parts of Fact 12 that may contain typographical errors: the asserted order type is explicit and the initial-segment description confirms it.

## 2. A uniform Σ¹₃ test for existence of a long degree chain

Work in M from now on. In each L_β we use full second-order semantics in the precise sense of Aguilera–Switzer §1: real and relation variables need not be elements of L_β but range over the actual appropriate subsets of the domain. Put
```
G₀ := “ω exists and Pairing holds”.
```
For transitive L_β satisfying this first-order guard, its natural numbers and finite sets are correct; arithmetic over its natural numbers is expressible in the first-order matrix by finite-set coding. Real variables restricted to subsets of its ω range over all reals of M. Each Kuratowski pair of elements of L_β belongs to L_β by Pairing; any external graph contained in these pairs is available as a second-order predicate.

We first analyze the following predicate over full second-order arithmetic. The relation x∈L[y] is uniformly lightface Σ¹₂ in the two real variables. For example, it says that there exists a real coding a countable well-founded extensional structure with the indicated reals that satisfies a sufficient fragment of ZFC⁻ and V=L[y]. The existence of such a structure for x∈L[y] follows by taking a countable elementary hull in H_{ω₁}^{L[y]} containing x,y and collapsing it; the hull fixes the two real elements. Conversely, in a well-founded transitive collapse satisfying that fragment, the relative constructible hierarchy gives x∈L[y] in M. The well-foundedness condition is Π¹₁ and the first-order satisfaction predicate for the fixed theory can be included in the real coding and checked arithmetically. This is the standard Σ¹₂ definition of relative constructibility.

Consequently strict comparison x<c y is the conjunction
```
x ∈ L[y]  and  y ∉ L[x].
```
These are Σ¹₂ and Π¹₂ respectively. Their conjunction is Σ¹₃ (indeed Δ¹₃).

For a real w coding a strict order W on ω, define an arithmetic relation W⁺ on ω of order type otp(W)+2 whenever W is wellordered: the indices k≥2 correspond to the original ω indices k−2, followed by 0 and then 1. Thus every k≥2 precedes both 0 and 1, and 0 precedes 1; comparisons among the indices k≥2 are given by W. Given a single real z coding a sequence of reals (z_i)_{i∈ω}, the requirement
```
Chain(w,z) := ∀i,j∈ω [ i W⁺ j → z_i <c z_j ]
```
is uniformly Σ¹₃. For clarity, write the positive and negative comparison components in standard forms ∃a∀b θ(z_i,z_j,a,b) and ∀c∃d ¬θ(z_j,z_i,c,d), with θ arithmetic. The first can be witnessed simultaneously for all required (i,j) by a real A coding the positive witnesses a_{i,j}. The common universal block quantifies arbitrary b,c. In the last existential block, use a real D coding witnesses d_{i,j} for these c for the negative comparisons. The matrix checks both arithmetic conditions for all (i,j) related by W⁺. Countable choice used for these witness sequences is in M, not an axiom of L_β. This is a literal ∃A∀b,c∃D arithmetic normal form, and conversely it gives both components for each pair. All arithmetic and real quantifiers translate as just described into second-order logic over any guarded L_β.

## 3. Encoding the height β rather than assuming an internal enumeration

Let I(w,F) be the first-order assertion with predicate symbols w,F that F is the graph of an order-isomorphism between (ω,W) and the ordinals of the structure, ordered by membership. Explicitly, every natural number and every ordinal has exactly one partner and every order comparison is preserved in both directions. Under G₀ and full second-order semantics, I(w,F) means that the *actual* order (ω,W) is isomorphic to β. An arbitrary external bijection between them is available as a graph F: no enumeration is being assumed to be a set of L_β. We do not need an additional second-order well-foundedness test, since the graph isomorphism to genuine ordinals ensures it.

The formula
```
T := ∃w ∃z ∃F [ I(w,F) ∧ Chain(w,z) ]
```
is Σ¹₃, since its leading existential predicates w,z,F can be combined with the leading existential block of Chain. For every infinite countable β with L_β satisfying G₀,
```
L_β ⊨ T   iff   M has a strictly increasing c-degree sequence of order type β+2.
```
The forward implication takes the isomorphism F and the c-degrees of the z_i. For the reverse implication, choose one real representing each degree of the given sequence. As β is countable in M, the first β representatives can be reindexed by a real coding W on ω, with two further real representatives at the end. Code these reals into z and use the external isomorphism graph F. The matrices of the preceding section then hold. This argument verifies both directions for every guarded smaller L_β; it does not transfer truth from a smaller constructible universe or use internal constructibility in L_β.

In M, with the degree structure λ+1, existence of such a sequence is equivalent to β+2≤λ+1. One implication follows because an increasing injection into a wellorder of type λ+1 has domain of order type at most λ+1; the converse follows by taking an initial segment of the degree order.

## 4. Disproving preservation at the old least Π¹₃ ordinal

Now choose λ=(π¹₃)ᴸ. Aguilera–Switzer Proposition 2.1 gives countability in L. Reflecting ordinals of interest are pairing closed by the convention in their §1. The old least Π¹₃-reflecting ordinal is greater than ω and is a limit: successor heights cannot reflect any true first-order sentence with their last ordinal as parameter, and at ω the parameter-free first-order assertion that every ordinal has a greater ordinal in the structure, together with nonemptiness, fails at any smaller positive finite height. As usual one can use the dummy parameter 0 in an original-definition reflection test. Thus G₀ holds at L_λ.

Consider the single sentence
```
Ψ := G₀ ∧ ¬T.
```
It is Π¹₃, without any non-ordinal parameters. It holds at L_λ in M, because the degree order has type λ+1, so no degree chain of type λ+2 is possible. At every L_β with β<λ it fails: if the guard is false, then Ψ is false by definition; otherwise β is infinite countable, and because λ is a limit, β+2<λ. Thus the chain exists and T is true there.

So Ψ is a genuine failure of Π¹₃-reflection at λ in M. By Aguilera–Switzer Lemma 2.2 all earlier ordinals that failed Π¹₃ reflection in L still fail it in M. Therefore

```
(π¹₃)^L < (π¹₃)^M  and  ω₁^L=ω₁^M.
```

This contradicts the Sacks clause of Conjecture 7.3. For any n≥3 one can take λ=(π¹ₙ)ᴸ, since Ψ is also Π¹ₙ by padding and the same Lemma 2.2 applies. Those are separate instances of the same failed conjecture, not separate question counts.

The exact iteration length matters here; the argument gives no conflict with the single-Sacks-real preservation theorem of the original authors. It also does not claim preservation or nonpreservation for Miller and Laver iterations, whose constructibility-degree structures need not be the Sacks wellorder.

## Source and prior-solution search

The source is the exact Conjecture 7.3 on arXiv v1 §7 p.22. The degree fact and preservation of ω₁ were checked in the full final published Schilhan article, Facts 10 and 12, as well as its arXiv version, and independently against Kanovei's original Theorem 1 initial-segment properties (2)–(5) in his preprint. We do not claim novelty for the classical Sacks degree theorem or its cited original proofs. Carl–Schlicht–Welch, [*Countable ranks at the first and second projective levels*, Remark 4.9](https://arxiv.org/pdf/2207.08754#page=16), also note the varying constructibility-degree prewellorder lengths after iterated Sacks forcing, preserving ω₁. This is related prior work, not the reflecting-ordinal claim proved here. The contribution of this note is the full second-order reflection obstruction of precisely Π¹₃ complexity.

Search strings included “Conjecture 7.3 reflecting ordinals Sacks proof”, “Reflecting ordinals Sacks constructibility degrees Aguilera Switzer”, “Aguilera Switzer Sacks Conjecture 7.3”, and related queries, with no directly matching prior solution found. The four Hexagon Math searches “Aguilera Switzer Sacks Conjecture 7.3”, “reflecting ordinals Sacks iterations”, “Schilhan Aguilera Switzer Sacks reflecting”, and “constructibility degrees reflecting ordinals” each returned no matching works. This is bounded search evidence; the new application was independently cross-checked internally, and external expert review is still required.
