# Q5.2: why forcing an upper regular almost-supercompact is too strong

**Status.** Metamathematical route check, not a proof or disproof of Question 5.2. “Weakly Mahlo” means regular with stationarily many regular cardinals below it, in the original ZF universe. No form of Choice is assumed there.

Let (T) denote first-order ZF plus the sentence “there exists a rank Berkeley cardinal”. If (T) is consistent, it cannot prove the stronger assertion that there are a rank Berkeley λ and a regular almost-supercompact κ strictly above λ. Here almost-supercompact (ASC) is Goldberg's rank-embedding notion; the same obstruction applies to a regular genuine limit of ASCs. This is **nonprovability, not impossibility**: the stronger assertion can be studied as a separate hypothesis.

## Why this gives a model of T

1. Below an ASC κ, no (V_β), β<κ, surjects onto κ. This is exactly the specialization η=δ=κ of [`no_onto_of_almostSupercompactLimit`](Goldberg/RankIndexBound.lean). An alternative literature check is that, above the least rank Berkeley, ASC is equivalent to rank reflection (Goldberg, *Choiceless cardinals and the continuum problem*, [Thm 6.3 in the author’s full version](https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf#page=21)); the proof of Lemma 7.10 in the same paper explicitly uses θ_κ=κ at rank-reflecting κ.
2. For a regular κ, every unbounded subset of κ has increasing order type κ in ZF. Therefore if some function from (V_β) to κ had unbounded range, composition with the inverse increasing enumeration of the range would give a surjection from (V_β) onto κ. This is the mechanism of the already checked [`boundedIndex_of_no_onto`](Goldberg/RankIndexBound.lean). It also bounds every function into κ with domain a subset of (V_β): extend it by the constant 0 on the complement.
3. Consequently the actual rank segment (V_κ) satisfies ZF. The only delicate axiom here is Replacement (or Collection): given an internal total relation on a low-rank set (a), take, in the ambient universe, the **least rank** of a witness for each input, using the satisfaction predicate for the set structure (V_κ). By step 2 these ranks are bounded below κ. One larger rank contains a witness for every input; no choice of witnesses is needed. Rank limits, power sets, separation, infinity and the other ZF axioms are inherited as usual. This argument is uniform in the formula code, not just a separate appeal to reflection for each finite fragment.
4. Since λ<κ, (V_κ) also sees that λ is rank Berkeley. For each height λ<η<κ and critical-point threshold ξ<λ, an ambient rank-embedding witness (j:V_η→V_η) has its graph in (V_κ) (its rank is ≤η plus a fixed finite amount). The smaller rank segment and its first-order satisfaction relation are evaluated correctly there. λ's cardinalhood is inherited as well. Hence (V_κ) is a set model of the same theory (T).
5. The existence of such a model entails `Con(T)` inside (T). Gödel's second incompleteness theorem for this recursively axiomatizable arithmetically sufficient theory now gives the claimed **relative** nonprovability. Steps 3–5 are a paper argument, not Lean declarations in this repository.

There is also a local warning: **the least regular ASC strictly above λ, if one exists, is not itself weakly Mahlo.** By [Goldberg, Prop. 6.1 and Thm 6.3, full version](https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf#page=21), the least rank-reflecting point above any ordinal has cofinality ω. Thus this κ must be a genuine limit of ASCs. The class of ASCs is closed (a limit inherits the defining reflection property, using an ASC above the fixed parameter and below the limit). The ASCs strictly between λ and κ therefore form an ordinary club in κ; by minimality none is regular. This does not decide whether a smaller, non-ASC weakly Mahlo might exist.

## Why this does not decide Question 5.2

Regularity bounds ordinal-indexed maps of length <κ, **not** maps from a possibly non-wellorderable low rank (V_β). For an arbitrary weakly Mahlo κ we do not know the step-1 hypothesis. In particular one cannot assume θ_κ=κ from weak Mahloness and rank Berkeley.

Goldberg's [Cor. 8.4, full version](https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf#page=31) excludes a specific kind of interval: if ε is even and (j:V_{ε+1}→V_{ε+1}) has critical point ν, then there are <ν regular cardinals in ((θ_ε,θ_{ε+1})). A weakly Mahlo δ>ν with (θ_ε<δ≤θ_{ε+1}) would need an unbounded set of regulars in that interval, impossible by regularity of δ. **There is no analogous conclusion here for the odd-to-even interval or its right endpoint.** In fact [Goldberg, *Even ordinals and the Kunen inconsistency*, Thm 4.14](https://arxiv.org/pdf/2006.01084#page=30) obtains regulars unbounded below θ_{ε+2} for even ε under its *additional* Collection and DC hypotheses; it does not obtain stationarity or a result from bare rank Berkeley. Thus this screen is not an argument that every high weakly Mahlo is a θ-fixed point, and gives no incompleteness conclusion for Question 5.2 itself.

### A test any proposed uniform positive proof must pass

Suppose, *metatheoretically*, that T proves the universal affirmative answer for every rank Berkeley λ. Within T, take the **least** weakly Mahlo δ strictly above a given such λ. Then some lower rank must surject onto δ. Otherwise Steps 2–4 show that the set model V_δ satisfies T and still regards λ as rank Berkeley. By soundness, our hypothetical proof applies inside V_δ and produces a weakly Mahlo α with λ<α<δ. For α<δ, cardinalhood, regularity and ordinary-club stationarity are absolute between V_δ and the universe: the relevant subsets and functions have rank bounded by α plus a fixed finite amount, hence are all in V_δ. This contradicts minimality of δ. Thus a putative uniform positive proof must work for a **non-rank-strong first witness**, not merely supply a rank-strong first witness. This conditional argument establishes neither the existence of such a witness nor nonprovability of Q5.2.

The even-to-odd sparsity proof uses a no-generator assertion specific to that parity ([older proof, Lemma 4.4 and proof of Theorem 4.2](https://arxiv.org/pdf/2006.01084#page=25)). Nothing in that argument licenses swapping the parity.

### Exact location of a first candidate that is not rank-closed (paper proof)

In fact every weakly Mahlo δ above a rank Berkeley λ has the following dichotomy:

* θ_δ = δ; or
* there is an even e ≥ λ such that e+2 < δ and **θ_{e+1} < δ ≤ θ_{e+2}**.

Here θ is the [supremum of all ordinal surjective images of lower ranks, Definition 1.2](https://arxiv.org/pdf/2006.01084#page=3). To see the dichotomy:

1. θ_λ = λ. For β<λ choose an elementary self-embedding of a rank well above λ+ω with β<ν=crit(j)<λ. It fixes V_β pointwise. A surjection f from V_β onto ν would give j(f) from that identical domain onto j(ν), but j(f)(a)=j(f(a))=f(a)<ν at every a. Consequently V_β cannot surject onto λ (compose with the retraction of λ onto ν), nor onto any larger ordinal. The lower bound follows since every ordinal below the limit cardinal λ occurs in a low rank. Likewise θ_δ≥δ since δ is an infinite limit cardinal.
2. Suppose θ_δ>δ. The θ sequence is nondecreasing and continuous at limit indices by its definition. There is a least ξ<δ with θ_ξ≥δ, and ξ>λ. It cannot be a limit: fewer than δ ordinals below the regular δ cannot be cofinal in δ. Write ξ=ε+1, where θ_ε<δ≤θ_{ε+1}.
3. If ε were even, get j on V_{ε+1} by rank Berkeley, with ν=crit(j)<λ. By Corollary 8.4 there are fewer than ν regulars strictly between θ_ε and θ_{ε+1}. But the regulars strictly between θ_ε and δ are unbounded in δ by weak Mahloness; their increasing enumeration has order type δ by regularity. This contradicts the bound even when δ equals the upper endpoint. Thus ε is odd, so ε=e+1 for even e≥λ, as asserted.

Hence an affirmative proof in T must, for the **least** witness, reach an odd-to-even band specifically. The argument neither excludes stationarily many regulars in such a band nor produces them. None of this last dichotomy is claimed as an already compiled Lean theorem.
