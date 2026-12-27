# First-order type-omission compactness characterizes huge cardinals

**Candidate complete affirmative answer to Question 4.7** of Will Boney and Jonathan Osinski, [*Model-theoretic characterizations of large cardinals (Re)²visited*, arXiv:2505.15574v2, §4](https://arxiv.org/html/2505.15574v2#S4). The same question appears as Question 7.3.5 in [Osinski's 2024 thesis, p.184](https://www.math.uni-hamburg.de/en/personen/loewe/pdf/jonathan.osinski.pdf#page=184). Work in ZFC. Proof independently checked; external review pending.

**Theorem.** For infinite cardinals κ<λ, ordinary first-order logic is [λ]^κ_*–κ-compact for type omission, in the precise sense of Definition 4.1(iv), if and only if κ is huge with target λ. The forward direction from hugeness to compactness is already an immediate consequence of Fact 4.3 (Boney 2020), so the new candidate argument is the converse.

## 1. Indices and language

Put I={s⊆λ : ot(s)=κ, s\κ≠∅}. This is the exact index set in §4. Every s∈I has |s∩κ|<κ, because s∩κ has proper initial order type in κ. Each α<λ belongs to some element of I: for α≥κ take the interval [α,α+κ)⊂λ; for α<κ take {α}∪[κ,κ+κ), of order type 1+κ=κ. Thus I is κ-robust and its union is λ.

Take a sufficiently large limit rank M=V_γ containing I, λ, every subset of I, every function f:I→λ (encoded as a graph), and all finite set codings required below. For example γ=λ+ω suffices. In the membership language add a constant c_a for every a∈M and a fresh constant d. Let D be the ordinary first-order elementary diagram of M in the constants c_a (without d).

For each α<λ, set
T^α = D ∪ {d∈c_I, c_α∈d}
and also include the sentence ∀z(z∈c_α→z∈d) when α<κ.
Define T_s=⋃_{α∈s}T^α and T=⋃_{s∈I}T_s. The union is increasing and **respects the index** exactly as Definition 4.1(iii) demands. As every s is nonempty and ⋃I=λ, all global clauses occur.

## 2. One indexed unary type, not a collection of types

Let Fun(x,c_I,c_λ) express that x is the graph of a total function I→λ, and Val(x,d,y) express that the ordered pair (d,y) belongs to that graph, using the ordinary first-order set coding. Use the single type p(x)={ψ_α(x):α<λ}, where

ψ_α(x) := Fun(x,c_I,c_λ) ∧ ∃y(Val(x,d,y) ∧ y∈d ∧ y≠c_α).

All these are finitary first-order formulas in the same one free variable. The function condition ensures unique value. For each s, the prescribed local restriction is p_s={ψ_α:α∈s}. The guards are repeated in every formula, so no additional unindexed part of the type is needed.

Define a strong-club witness G on distinct unordered pairs from λ by
G({u,v})=⋃_{z∈{u,v}∩κ} z.
Each value has cardinality strictly below κ, even if κ is singular; the same expression is valid if diagonal pairs are admitted. A member s of the strong club C(G) is infinite and G-closed. Hence for each α∈s∩κ, choose another element of s and conclude α⊆s.

For s∈C(G), expand M by interpreting d=s. All T_s clauses hold: in particular α⊆s whenever required. Every a∈M omits p_s: if a is not the graph of a total function I→λ, or a(s)∉s, every ψ_α fails; otherwise choose α=a(s)∈s, and unique evaluation makes ψ_α(a) false. Thus (M,d=s) models T_s while omitting the required single restricted type.

By the assumed first-order compactness in Definition 4.1(iv), obtain an ordinary model N of T omitting p. **N is not assumed well-founded or transitive.**

## 3. Extract the ultrafilter

For X⊆I define U={X⊆I : N ⊨ d∈c_X}. The elementary diagram contains the first-order membership identities for the actual Boolean operations on subsets of I. In conjunction with d∈c_I these establish all ultrafilter axioms: I belongs, the empty set does not, intersections and complements are evaluated by the corresponding conjunctions and negations, and inclusions are preserved. Fineness follows from c_α∈d for all α<λ and the diagram's membership identity for {s∈I:α∈s}.

For every δ<κ, the extra global clause c_δ⊆d and the diagram's identity for the **ordinal cone** [δ]={s∈I:δ⊆s} give [δ]∈U. We do not assert cones determined by sets of cardinality κ belong to U.

Take any actual function f:I→λ and suppose X_f={s∈I:f(s)∈s}∈U. All of f, X_f and its fibers X_{f,α}={s∈I:f(s)=α} have constants in N. By the elementary diagram, c_f is a total function on c_I and the unique value y of c_f at d lies in d, because d∈c_{X_f}. Since N omits p, there is α<λ such that ψ_α(c_f) fails. The two guards are true, and the value y is unique, so y=c_α. The first-order identity for the fiber now yields d∈c_{X_{f,α}}. Thus X_{f,α}∈U. This is exactly normality, formulated in terms of arbitrary functions f regressive on a U-large set.

To show κ-completeness, suppose δ<κ, each X_i∈U for i<δ, and their intersection is not in U. The case δ=0 is impossible. Then Y=[δ]∩(I\⋂_{i<δ}X_i)∈U. Define f(s) to be the least i<δ with s∉X_i for s∈Y, and 0 outside Y. Since δ⊆s for s∈Y, f is regressive on Y. Normality gives a constant fiber in U, necessarily at some i<δ upon intersecting Y. But that intersection is disjoint from X_i, contradicting X_i∈U. This proves κ-completeness.

This uses only truth of finite first-order diagram formulas in N, never absoluteness of N's set-theoretic semantics.

## 4. Huge embedding

For κ=ω, every s∈I has finite s∩ω. On the U-large set containing 0, the function max(s∩ω) is regressive, so normality gives constant n on a U-large set. Fineness at n+1 contradicts that. Hence the compactness premise cannot hold for κ=ω. Finite κ, if considered, makes C(G) empty because |s|≥ω is explicit in the definition; a contradictory theory respecting the index then violates compactness.

For κ>ω, our ultrafilter is fine, normal and κ-complete over exactly I. The standard huge-measure criterion recalled immediately before Fact 4.3 therefore applies. For completeness, here's its relevant direction: countable completeness gives a well-founded ultrapower j:V→W with transitive W. κ-completeness ensures j fixes all ordinals below κ. Fineness and normality identify [id]_U=j``λ: any member of [id] has a representative whose value is in s on a U-large set and hence equals a constant modulo U. Łoś's theorem gives ot([id])=j(κ), while externally this seed has order type λ. Thus j(κ)=λ>κ and crit(j)=κ.

For any λ-sequence (a_α:α<λ) of elements of W, choose representative functions f_α:I→V in V (using bounded-rank representatives and choice). The function g(s) with domain s and values g(s)(α)=f_α(s) has ultrapower class in W, domain [id]_U. For every α<λ its value at j(α) is a_α, by fineness. W contains the increasing enumeration of [id] of order type λ, so composing gives the entire sequence in W. Hence W^λ⊆W, proving hugeness with the specified target. The reverse implication follows from Fact 4.3 as stated above.

## 5. What the proof changes

The discussion after Fact 4.8 observes that the supercompactness argument does not carry over if one tries to force all cones based on sets of size κ. The present argument forces only ordinal cones below κ, and a single variable ranges over **all** regressive functions. This handles the exact one-type premise and supplies κ-completeness without well-foundedness in the initial model. It does not assert the inconsistency of any large-cardinal axiom, and it does not use I0 or solve the other rank-into-rank questions.

## Source and priority check

Definition 4.1(ii)–(iv), Fact 4.3, Theorem 4.5, Questions 4.7 and the discussion after Fact 4.8 were checked in the current v2. The author's page (updated December 2026) lists the same work as forthcoming in Israel Journal of Mathematics; no newer answer was located. The thesis contains the same explicit question. Searches in the live WRS research-and-answers index (paper ID and "type omission"), TruReTuring current conjecture index, targeted IIS and public author/publisher/source and phrase searches gave no direct prior answer. This is a bounded search, not a guarantee of priority. Known Boney and Hayut–Magidor principles, the standard measure criterion and the original proof's local-club method are cited; the single-type encoding and ordinal-cone workaround are the candidate contribution.
