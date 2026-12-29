# The exact consistency strength of maximal almost-inclusion cofinal type at a measurable cardinal
Internally cross-checked complete candidate paper proof. No claim of firstness or external peer review.

## Source and statement
Benhamou and Dobrinen, *Cofinal types of ultrafilters over measurable cardinals*,
J. Symbolic Logic 90 (2025), Definition 4.14, Theorems 4.17–4.18, Question 4.19, Theorem 6.7,
https://doi.org/10.1017/jsl.2024.12 (arXiv:2304.07214).
Q4.19 asks if a single measurable suffices in consistency strength for an uncountable
κ carrying a κ-complete ultrafilter with ¬Gal*(U,κ,2^κ). It does NOT ask that U be normal.
Here Gal* asks that every 2^κ-sized family in U contain κ members with a common
pseudointersection X **in U** (each difference X minus A bounded in κ).
A normal measure would be the wrong strengthened requirement: it has diagonal intersections and is a p-point.

**Theorem.** Equiconsistent with a measurable cardinal is the existence of such an
ultrafilter. Indeed in a cofinality-preserving GCH extension of a GCH model with a
measurable κ there is a **club-extending q-point** W concentrating on the regulars
which witnesses it. Furthermore, in *any* model the ordinary Tukey type of every
uniform κ-complete U over an uncountable measurable κ is the almost-inclusion Tukey
type of its Fubini square.

## 1. A uniform cylinder transfer (no forcing in this argument)
Let κ be regular infinite; let U be a uniform ultrafilter over κ and V a uniform
ultrafilter over κ. Set H=U·V on κ×κ, so X∈H iff s(X)={i:X_i∈V}∈U. On the
square, almost inclusion means modulo sets of cardinality <κ. If X⊆*Y and i
belongs to s(X), then |X_i minus Y_i|<κ. Since V is uniform, Y_i∈V. Thus s is
monotone from (H,⊇*) to (U,⊇). It is surjective, since s(B×κ)=B for each B∈U,
and hence monotone cofinal. Equivalently, if X∈H and X⊆*(B×κ), then s(X)⊆B.

Suppose (Bξ:ξ<λ) in U witnesses ¬Gal(U,µ,λ). The λ corresponding cylinders now
witness ¬Gal*(H,µ,λ): an H-pseudointersection of µ cylinders would place s(X)∈U
inside all the corresponding Bξ's, impossible. If U,V are κ-complete, H is
κ-complete by first taking <κ intersections of their supports in U and then of
the fibers in V. H is uniform. A bijection κ×κ→κ takes the small-set ideal to the
bounded ideal since κ is regular; it preserves all these conclusions.

For V=U and uncountable measurable κ, Benhamou–Dobrinen Thm 6.7 gives
(H,⊇) ≡_T (U,⊇). Since identity (H,⊇)→(H,⊇*) is monotone cofinal, the sandwich gives
             (U·U,⊇*) ≡_T (U,⊇).
The cylinder argument itself does not depend on Thm 6.7. In particular it
converts any model of the ordinary failure at λ=2^κ to one of the requested
almost failure at the very same cardinal and in the very same universe.

The already published forcing input is Benhamou and Gitik, *On Cohen and Prikry
forcing notions*, JSL, Theorem 2.6 and its proof
(https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/on-cohen-and-prikry-forcing-notions/A5EB53A4D7CD99D91DF751C92FF04192;
arXiv:2204.02860). Start with GCH and measurable κ; the Easton iteration adds
α^+ Cohen functions at inaccessibles α≤κ. This is the GCH-preserving construction,
not their higher-strength 2^κ=κ^{++} theorem. In particular the ordinary
bad κ^+-family has the needed size 2^κ. Benhamou–Dobrinen say this explicitly
in §8 immediately before Theorem 8.10, which also states GCH in this same extension.
GCH+measurable is equiconsistent with a measurable (e.g. the canonical L[U]
inner model). Conversely the witness cannot be principal, a principal ultrafilter
having a singleton common lower bound for every subfamily; a nonprincipal κ-complete
ultrafilter on uncountable κ gives a measurable κ. This proves exact strength.

## 2. A separate diagonal proof retaining the original measure and its q-point property
The forcing input above yields a nonnormal W extending the club filter and
concentrating on the regulars. It has a *strong witness* (Aξ:ξ<κ^+) as defined in
Benhamou–Gitik Definition 2.1. Write j=j_W, t=[id]_W. For every injective
κ-sequence a consisting of distinct witness members we have
              t∉j(a)(ζ) whenever κ≤ζ<t .
Nonnormality and uniform κ-completeness imply κ<t (see also Remark 2.2).
Suppose X∈W were a pseudointersection of such a sequence a. Choose f:κ→κ with
X minus f(i) contained in a(i) for all i<κ. The set C of limit closure points δ
with f[δ]⊆δ is club and C∈W. Therefore t∈j(C), so j(f)(ζ)<t for every ζ<t.
As t∈j(X), elementarity gives t∈j(a)(κ), contradicting the strong witness at
ζ=κ. Thus the original strong witness itself is an almost-Galvin bad family.
Because W contains the club filter it is a q-point by Benhamou–Dobrinen Proposition
2.7(4); concentration on regulars remains exactly as in the forcing theorem.
This matches the q-point part of their Theorem 4.18 with an optimal *consistency*
assumption, not as an absolute implication in every universe containing a measurable.
It also explains why the stronger hypothesis in 4.18 should not be replaced by
simply assuming κ is measurable **in V** without forcing.

Neither proof settles Q4.20, which requires that a single ultrafilter fail the
ordinary property yet *satisfy* the almost property. Neither constructs a new
forcing iteration or proves a statement about normal measures.

## Literature / duplication and provenance (bounded audit, 2026-12-29)
- Checked journal Q4.19 vs Q4.20, Def. 4.14, theorem 4.18, theorem 6.7, §8; checked
  original Benhamou–Gitik Def. 2.1, Remark 2.2, Thm 2.6 versus Thm 3.1.
- Exact question number, arXiv id, almost-inclusion/ordinary Galvin/Fubini
  keywords and searches covering followups checked. Benhamou, *On ultrapowers and
  cohesive ultrafilters*, §§3–4 treats general cohesiveness, and obtains the
  equivalence between the two forms when cf(µ) differs from κ (Lemma 4.6); this
  does not give the target µ=κ. The countable-set Fubini-product work is not the
  measurable Galvin question. Benhamou–Goldberg's Galvin/UA paper concerns
  ordinary Galvin; 2026 *Supercompact Measures and the Galvin Property* answers
  a different question about fine measures on Pκ(λ), not this one.
- Hexagon API: Galvin returned five works, one relevant in subject only (2612.07517,
  about Benhamou–Weltsch Q3.19 for a fixed supercompactness measure); 2304.07214
  and pseudointersection returned zero; cohesive returned four unrelated. Project main 95086bc and fresh head f9517c6: separate non-Galvin *filter* conjecture (not
  an ultrafilter and not Gal*) and normal-measure character project; no source
  ID or matching Q4.19 found. No claim of exhaustive priority. The new paper
  arguments are the row-transfer and diagonal deductions; forcing and ordinary
  Fubini idempotence belong to the original authors.
