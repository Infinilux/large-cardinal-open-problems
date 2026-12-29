# Localization at ineffable cardinals via slim Kurepa trees

Complete candidate paper proof, 29 December 2026. Independently checked internally; no external peer review or Lean verification.

## Source, statement, and precise coverage

Tom Benhamou and Corey Bacal Switzer, *Eventual Capture on a Measurable Cardinal*, [arXiv:2511.07411v2, §§2–4](https://arxiv.org/html/2511.07411v2), revision dated 2 December 2026. Question 3.14 seeks a cardinal property strictly weaker than measurability implying maximal eventual-localization covering number. Question 3.13 also asks whether a completely ineffable cardinal has that same equality. Its second independent question about higher widths remains unaddressed. Question 4.16(1) asks about the bounding number in a larger gap of cardinal notions, naming ineffable and subtle exemplars; our result answers the ineffable exemplar but not the whole gap, and does not settle subtle cardinals. Count Q3.14 and the overlapping first subquestion of Q3.13 as *one* combined result, not as two unrelated discoveries.

**Theorem A.** If κ is strongly inaccessible and there is no slim κ-Kurepa tree, then

    b_κ(∈*) = κ⁺,    d_κ(∈*) = 2^κ.

**Theorem B.** In particular both equalities hold under the strictly weaker-than-measurable large-cardinal assumption that κ is ineffable. Moreover under ineffability a single id-slalom can capture at most κ of one fixed family of 2^κ functions even using club capture. As a consequence the corresponding two club-localization invariants have the same extreme values. This does not require the article's independent club-equivalence theorem in §5.

The original result Theorem 3.1 / Corollary 3.6 assumes measurability. The original Corollary 3.12 already obtains the bounding-number equality under complete ineffability. Our result both weakens that earlier sufficient hypothesis for the bounding number, and supplies the asked-for equality of dominating/localization covering numbers.

## 1. Definitions and a special family of functions

We use the exact Definition 2.1–2.3 of the source. An id- or κ-slalom has domain containing a final segment of κ (for the bounded ideal); at each α in its domain its value is a subset of κ of size |α|. A function f:κ→κ is eventually captured if the set of α in the domain with f(α) outside the slalom value is bounded. For the club variant its domain contains a club, and the failure set is nonstationary. Working with widths at most |α| suffices for the lower bounds; exact sizes can always be obtained by padding for positive constructions. Finitely many initial coordinates play no role.

The bounding number b_κ is the least size of a family of functions not all eventually captured by a single such slalom. The dominating/covering number d_κ is the least number of slaloms capturing every function (each function may choose its own slalom).

For each α<κ choose an injection e_α:P(α)→κ, available since κ is a strong limit. For X⊆κ set

    f_X(α) = e_α(X∩α).

The map X↦f_X is injective, and distinct X,Y give functions with different values at every coordinate after their first disagreement. Thus the family F={f_X:X⊆κ} has cardinal 2^κ.

## 2. Proof from absence of slim Kurepa trees

Fix one id-slalom φ with cobounded domain. Choose δ such that [δ,κ)⊆dom φ. For β≥δ define

    C_β = { X⊆κ : for every α≥β, f_X(α)∈φ(α) }.

If C_β is nonempty, its initial-segment tree consists of all X∩α, X∈C_β, α<κ, ordered by initial segment (formally retain the length α as part of the node, so identical sets at different heights are not duplicate nodes). Equivalently use characteristic functions of length α. For α<β the α-level has size at most 2^|α|<κ; for every α≥β, injectivity of e_α and the slalom bound give

    |{X∩α:X∈C_β}| ≤ |φ(α)| ≤ |α|.

This is a κ-tree of height κ, and it is slim in the usual eventually-small-level sense. Each X∈C_β supplies a distinct cofinal branch. If |C_β|>κ, the tree is thus a slim κ-Kurepa tree, contrary to hypothesis. Hence |C_β|≤κ.

Every eventually captured X is in one C_β (choose β at least δ and past its bounded set of failures). There are only κ many β, so

    |{ X⊆κ : f_X ∈* φ }| ≤ κ.

This is the crucial uniform counting estimate for *every* id-slalom; no restriction on the continuum is made.

Choose any κ⁺ distinct members of F. The estimate implies that no slalom captures them all, giving b_κ(∈*)≤κ⁺. If A is a family of fewer than 2^κ slaloms, the number of members of F which it captures is at most κ·|A|<2^κ, by infinite cardinal multiplication in ZFC, even when 2^κ is singular. Therefore d_κ(∈*)≥2^κ.

For the reverse inequalities use source Fact 2.5: κ⁺≤b_κ(∈*)≤d_κ(∈*)≤2^κ. Here is a direct verification of the two needed bounds: enumerate any family of at most κ functions (repeating if needed) as (f_i:i<κ), and put φ(α)⊇{f_i(α):i<α}, padding φ(α) to size |α|. This catches each f_i on the tail above i. Conversely each function has its own capturing id-slalom (on α≥ω), and there are |κ^κ|=2^κ functions. This proves Theorem A.

Ineffability rules out slim κ-Kurepa trees by the classical Jensen–Kunen theorem. References: Ronald Jensen and Kenneth Kunen, *Some combinatorial properties of L and V*, handwritten notes, 1969, cited in [Lücke–Schlicht, *Descriptive properties of higher Kurepa trees*, p.3 and Ref.6](https://www.ub.edu/saifia/publications/kurepa_images.pdf#page=3); and the primary related paper by Benhamou–Garti–Shelah, [arXiv:2111.11823, p.5](https://arxiv.org/pdf/2111.11823#page=5). Assaf Rinot gives a [complete exposition of the Jensen–Kunen argument](https://blog.assafrinot.com/?p=1964). The next section instead proves the needed combinatorial consequence directly, using that same credited matrix method.

## 3. Self-contained stronger version at an ineffable κ

Recall that an ineffable κ is regular strongly inaccessible and for every list D_α⊆α (α<κ) there exists D⊆κ with {α:D_α=D∩α} stationary.

Fix any id-slalom φ whose domain contains a club. For each infinite α in its domain let

    A_α = {a⊆α : e_α(a)∈φ(α)}.

As |A_α|≤|α|, choose a sequence (a_α^i:i<α) of elements of P(α) covering A_α, using repetitions and/or the empty set as needed. For other infinite α take all rows empty. Bounded finite α can be ignored.

Fix a bijection π:κ×κ→κ. There is a club E of infinite ordinals α<κ for which π[α×α]=α. For example take common closure points of π and its two inverse coordinate functions, using regularity of κ. Encode for each α∈E the row matrix as

    D_α = {π(i,γ): i,γ<α and γ∈a_α^i}⊆α,

and take D_α=∅ otherwise. Apply ineffability. For the resulting D⊆κ define rows a^i={γ<κ:π(i,γ)∈D}, i<κ. There is a stationary S⊆E where D_α=D∩α. For every α∈S, i<α, the bijective encoding therefore gives

    a^i∩α = a_α^i.

We claim any X⊆κ for which f_X is club-captured is among these κ global rows. If not, define d:κ→κ by taking d(i) to be one plus the least ordinal at which X disagrees with a^i. The closure points E_d={α<κ:d[α]⊆α} contain a club (one may use strict closure). Since φ club-captures f_X, there is a club E_X⊆dom φ of α with e_α(X∩α)∈φ(α). Pick α in the intersection of S, E_X, E_d (and a tail above all finite coordinates). The local enumeration at α covers X∩α, so X∩α=a_α^i for some i<α. The global coherence yields X∩α=a^i∩α. But d(i)<α locates a disagreement below α, contradiction.

Thus every club-slalom captures at most κ members of F. The count argument and the explicit lower/upper trivial bounds from §2 apply unchanged to the club restriction definition (tails are clubs). This proves Theorem B, with the ordinary eventual version as a special case. The old Jensen–Kunen coding method is essential background; the application to localization invariants in the named December 2026 revision is the new increment. This argument does not give the same bound for partial slaloms with merely unbounded or stationary domain.

## 4. Strict weakening, limits and possible classification context

Ineffability is strictly lower in the standard large-cardinal hierarchy than measurability. In particular every measurable λ has an ineffable cardinal below it: normal-measure ultrapower closure under λ-sequences implies the ultrapower target agrees about ineffability of λ (the κ-lists and their stationary witnesses are coded by subsets of λ), which holds in the universe by the usual normal-measure argument. Łoś therefore makes the ineffables below λ measure-one, so unbounded below λ. Taking the least measurable and a smaller ineffable gives an actual non-measurable ineffable cardinal, whenever a measurable exists; its rank-initial universe V_λ is a model of ZFC containing an ineffable but no measurable. This establishes the intended weakening, not merely a reformulation of the measurable hypothesis. Every completely ineffable cardinal is ineffable (the standard implication in the large-cardinal hierarchy), so Q3.13's first subquestion is included.

No slim κ-Kurepa tree is an even weaker sufficient condition, as Theorem A proves independently. Theorem A only uses the initial-segment trees arising from our coding, so no converse for existence of arbitrary slim trees is asserted. In particular we do NOT infer that the equality d_κ=2^κ is equivalent to the failure of slim Kurepa, or that either source large cardinal invariant characterizes ineffability. GCH at κ alone makes both cardinal equalities automatic, even where slim Kurepa trees exist.

The two numerical equalities are unconditional under the hypotheses in ZFC, not consistency-only (and no forcing or ultrapower argument is needed for the actual equalities). Q4.16(1)'s general gap and its subtle exemplar, Q3.13's larger-width subquestion, and Q4.16(2) and (3) remain open here. Do not count any of those as solved.

## 5. Bounded prior-solution audit and significance

At 29 December 2026 the latest source checked is arXiv:2511.07411v2 (2 December 2026), exact definitions and numbering; Questions 3.13, 3.14 and 4.16 remain explicitly posed there. Original Theorem 3.1, Corollaries 3.6 and 3.12 distinguish measurable and completely ineffable results; the question text is not a conjecture reconstructed from a summary. Searches combining "slim Kurepa", "localization", "ineffable", "slalom", "Eventual Capture", or arXiv 2511.07411 returned the classical Kurepa obstruction and the source paper but no matching localization result. Hexagon API: Eventual Capture 0; 2511.07411 0; ineffable 0; slalom 1 (unrelated pendulum inverse problem); Kurepa 2 unrelated records, neither relevant. The repository at indexed head f9517c69 and fresh head ac8b047 has an existing proof about consistency strength of no slim Kurepa at inaccessible cardinals, not localization; searches 2511.07411, ineffable+slalom found no prior item, Eventual Capture returned unrelated countable sparse-slalom proofs. No novelty guarantee or external peer review is claimed.

Suggested importance 4.25/5. The problem is a stated large-cardinal lowering question, with both fundamental localization invariants determined outright from a known very weak tree obstruction, and in the ineffable case the stronger pointwise bound under club capture. The proof is short but gives a useful bridge between generalized tree theory and localization cardinal invariants. One combined candidate answer; no Lean verification.
