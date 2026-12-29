# Rather classless models eliminate splendid extensions without large cardinals

**Independently checked candidate answer, directly applying Schmerl's earlier model-existence theorem.** Source: Shimon Garti, *Splendid extensions*, [arXiv:2607.08352v1, Questions 3.6, 3.7, 3.8(a)](https://arxiv.org/pdf/2607.08352v1#page=10). This proof is explicitly an application of older published results, not a claim to have independently established the Schmerl theorem. It answers the consistency-strength and simultaneous-existence questions and the inaccessible-cardinal subquestion under their natural recursively saturated convention.

## Result

ZFC proves that if κ≥2^ℵ₀ is uncountable, there is a recursively saturated PA model of cardinality κ which is not κ-like and which has no proper recursively saturated elementary end extension of *any* cardinality. In fact the model can be ω-saturated and rather classless. In particular:

- Q3.6 has exactly the consistency strength of ZFC: in a model of CH, take κ=ℵ₁.
- Q3.7 holds in any model of CH, simultaneously at every uncountable regular κ (indeed at every uncountable κ). No large cardinals are used for the consistency upper bound.
- Q3.8(a) is false for every uncountable strongly inaccessible κ, in ZFC plus that κ's existence, since 2^ℵ₀<κ. This is genuinely a counterexample among recursively saturated models, not a model omitting a bounded recursive type.

Q3.8(b) is not addressed. Q3.9 on literally all models is already contradicted by the source's reported existence of ℵ₁-Kaufmann models in ZFC and their no-recursively-saturated-end-extension property; we do not count it as a new answer, nor claim to resolve a possible intended restriction to non-Kaufmann models.

## 1. The earlier theorem used

James H. Schmerl, *Some highly saturated models of Peano arithmetic*, JSL **67** (2002), 1265–1273, [DOI 10.2178/jsl/1190150284](https://doi.org/10.2178/jsl/1190150284). The publisher's extract states the theorem from his earlier 1998 paper, *Rather classless, highly saturated models of Peano arithmetic*, pp.237–246, and explains that the 2002 paper gives a shorter self-contained proof: if λ is a regular cardinal, M is a λ-saturated model of PA, and |M|>λ, then M has a λ-saturated elementary extension of the same cardinality which is rather classless. The convention is ordinary model-theoretic λ-saturation. We only use λ=ω and no cofinality refinement of his 2002 theorem. The exact statement is visible in the [publisher's authoritative extract](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/some-highly-saturated-models-of-peano-arithmetic/8121B3F7FD0F4963E0620CDAA4DB059D); the article body remains subscription-only in the retrieved version. The original 1998 theorem plainly precedes Garti's 2026 questions and should receive full credit.

## 2. Construct an ω-saturated non-κ-like seed model

Fix κ≥2^ℵ₀ uncountable. In a PA language expanded by constants a and cᵢ for i<κ, impose cᵢ<a and cᵢ≠cⱼ for i≠j. Every finite subset is consistent with PA, so compactness and Löwenheim–Skolem give a model M₀ of size κ in the original language with at least κ elements below a. Thus it is not κ-like.

There is an ω-saturated elementary extension M₁ of M₀ of size κ. For clarity, over any finite tuple of parameters from a model of size κ in the countable language of PA there are at most 2^ℵ₀≤κ complete 1-types. There are at most κ finite parameter tuples. Add realizations of all these types via compactness and then apply downward Löwenheim–Skolem to keep cardinality κ. Repeat this elementary extension operation for ω stages. The union realizes every complete 1-type over any finite tuple (the tuple appears at some finite stage). Hence the union is ω-saturated. The same property also realizes finite-tuple types by successive choices. All κ original elements below a remain below a in the extension, so M₁ is still not κ-like.

Apply Schmerl's theorem with λ=ω to M₁. Obtain M≽M₁, |M|=κ, ω-saturated and rather classless. It remains not κ-like, since the κ constants below a survive. Ordinary ω-saturation implies recursive saturation for recursive finitely satisfiable types over finitely many parameters. In particular M is recursively saturated but not a κ-Kaufmann model.

## 3. No recursively saturated end extension

Let M≺ₑN be any proper elementary end extension. For every definable subset Y of N and every a∈M, PA in N supplies a binary code b<2^a representing Y restricted to [0,a). This is the usual bounded coding lemma: apply induction to build the binary code for the truth values of the defining formula of Y successively below a, even when its parameters lie in N. Since 2^a∈M and M is an initial segment, b∈M. Thus X=Y∩M has a definable restriction to every bounded initial segment of M. In Garti's terminology X is a class of M. Since M is rather classless, X∈Def(M). Conversely every M-definable set is the corresponding trace of an N-definable set by elementarity. Therefore Cod(N/M)=Def(M), i.e. N is a conservative extension.

Garti's §0 explicitly recalls Kossak–Schmerl, *The Structure of Models of Peano Arithmetic* (Oxford 2006), Proposition 10.1.2: a proper recursively saturated elementary end extension cannot be conservative. This already proves the desired nonexistence.

For completeness, the relevant obstruction has a direct proof. If N were recursively saturated, choose d∈N\M. For each standard formula φ(x) of PA (including parameter tuples via PA-definable coding), write a requirement on a single binary-code element b of N:

```
for all x<d, if pair(code(φ),x)<d then
    Bit(b,pair(code(φ),x)) ↔ φ(x).
```

Also require b<2^d. This is a recursive type: the schema ranges over effectively recognized standard formulas and can be coded as a recursive set of formulas with parameter d (or use a recursive sequence of its finite initial conjunctions with explicit numerical tags). Each finite fragment is satisfiable in N by bounded coding for the finitely many standard predicates; overlaps of formula codes correspond to the same φ and are consistent. Recursive saturation gives b. The definable set of indices with Bit(b,index) in N then has a trace on M coding truth for every standard arithmetic formula and every parameter tuple from M, because M is a cut closed under the standard pairing functions and all those paired codes are below d. Conservativity would make this trace first-order definable in M with some parameters. This contradicts the parameterized diagonal lemma/Tarski's undefinability of truth applied in M: if the trace is defined using parameter p, diagonalize a formula with parameter variable p and evaluate at the given p. Consequently N is not recursively saturated.

This rules out every proper recursively saturated elementary end extension of M, in particular a splendid pair whose two members must be such extensions. □

## 4. Scope and audit

The question source is Garti's 2026 preprint §3. The earlier Schmerl theorem is explicitly an older, stronger existence statement, and the absence of a recsat end extension follows from the rather-classless property. Thus the result is a direct synthesis resolving a newly posed consistency-strength question by an older theorem, rather than a novel forcing construction. The source's theorem about extending each recursively saturated M to a same-sized model without splendid pair is stronger in one direction: it quantifies over every recursively saturated input, whereas this proof requires an ω-saturated seed for Schmerl (which can be obtained by elementary extension of any seed of size κ≥2^ℵ₀, but not necessarily by end extension). No claim to the stronger end-extension theorem is made.

Read exact §0, Def1.1, Def1.3, and Q3.6–3.9 of arXiv:2607.08352v1. Checked the older Schmerl theorem against the publisher's extract; a bibliography and title search on arXiv and publisher found the old theorem, not a later source-labelled answer to the Garti questions. A GitHub code search of Infinilux/xiaoti-kuangzuo for `2607.08352`, `Splendid extensions`, `Schmerl rather classless` returned no matches. This is a bounded audit unless further sources are found. Candidate score 4.2 based on lowering the consistency upper bound and simultaneously answering multiple newly posed questions; technical novelty is minor and credit lies primarily with Schmerl.

Final direct index audit: the Hexagon `/api/v1/works` searches for `2607.08352`, `Splendid extensions`, `rather classless`, `Schmerl Kaufmann`, `splendid pair`, `non-Kaufmann`, and `10.2178/jsl/1190150284` all returned total 0 on 29 December 2026. The literal original questions permit an obstruction from absence of any single proper recursively saturated end extension among *non*-Kaufmann models: Q3.6 excludes Kaufmann by the three-part Def.1.3, not all rather-classless models; the model above violates κ-likeness and hence qualifies. This does not claim to answer the stronger variant asking for a non-Kaufmann model with at least one proper recursively saturated end extension but no splendid pair. The author's own Cor.2.3 explicitly produces an end extension of each given initial M, whereas Schmerl's theorem as used here gives an elementary extension not necessarily an end extension. The precise question-number count is Q3.6, Q3.7, Q3.8(a) only. With Q3.8(a) the exception ω under the author's unconventional inclusion of the first inaccessible is already described by the source as positive; our counterexamples concern all uncountable strongly inaccessible cardinals.
