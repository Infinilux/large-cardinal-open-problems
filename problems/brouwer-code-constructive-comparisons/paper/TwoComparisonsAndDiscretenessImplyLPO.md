# Two Brouwer-code comparisons and standard discreteness imply LPO

Source: M. Escardó, [Compact totally separated types](https://arxiv.org/pdf/2609.10447v4), latest v4 (12 November 2026), Question 6.18 (p. 61) and the explicit open question in Remark 6.5 (p. 55). We prove that **each** of the two comparisons in Q6.18 implies the limited principle of omniscience (LPO), as does discreteness of all standard interpretations. The proof takes place in the author's constructive/univalent type-theoretic setting; no excluded middle, choice, or continuity principle is used. Candidate paper proof, not Agda- or Lean-checked.

## Notation and established tools

We use the source's Brouwer constructors Z, S, L, with standard supremum interpretation sup: Z↦0, S↦successor, L↦sup over natural numbers; the trichotomous sum interpretation Sigma: Z↦0, S↦successor, L↦countable ordinal sum; and the compact interpretations sup^1 and Sigma^1: Z↦1, S↦successor, L↦respectively supremum or lexicographic sum of the extended family over N_infty. Thus Sigma^1 here is the source's **superscript** compact interpretation, not its later fifth interpretation Sigma_1.

For an ordinal comparison A≤B, a simulation is an order-preserving map preserving initial segments (every predecessor of an image is the image of a predecessor). Simulations are unique, injective and reflect order; an order equivalence is a simulation (source §5.1). In particular a simulation identifies the entire initial segment at each point with that at its image.

N_infty consists of decreasing binary sequences (conatural numbers); underline(n) has n initial ones and then zeros. Its finiteness proposition F(u) is the fiber of N→N_infty over u. By source Example 5.18, a strict predecessor v<w includes the witness that v=underline(n) for a finite n, and its predecessor segment is the finite ordinal n. Deciding F(u) for all u is equivalent to LPO (the decreasing sequence is either finite or constantly one). If F(u) holds then a finite witness is available because the fiber is a proposition with unique witness. If not, each digit must be 1: a zero supplies a finite witness by bounded search.

For a family of ordinals alpha_n extended along N→N_infty, its fiber at u is the product over the proposition F(u) of alpha_n, and strict comparison of two partial elements requires a witness of F(u) (source Lemma 5.20). At a finite u the fiber is order equivalent to its original alpha_n (Lemma 5.22). Its supremum has canonical simulations from each fiber, jointly surjective in the propositional-truncation sense (Theorem 5.27). We use their joint surjectivity only to establish propositions (including contradiction or finiteness), so do not eliminate truncated existence into data.

## 1. First Q6.18 comparison: sup≤sup^1 implies LPO

Assume every Brouwer code b admits a simulation from its standard interpretation to its compact supremum interpretation. Use the single code
  b=S(L(n↦S^{n+1} Z)).
Its standard interpretation is omega+1, because sup_n(n+1)=omega. Its compact supremum interpretation is B+1, where B is the extended supremum of the family n↦n+2. (The shift by one comes exactly from compact Z↦1.)

Let i:omega+1→B+1 be the postulated simulation. We claim that the image of the added top of omega+1 is the added point of B+1. The underlying type of the successor is a coproduct, so it is enough to exclude the other branch, say i(top)=z∈B. By the simulation the initial segment at z contains the image of every natural number and is order equivalent to omega. In particular z has a strict predecessor, the image of 0.

Joint surjectivity of the canonical simulations theta_u from the extended fibers identifies z with theta_u(x) for some u and partial element x of the u fiber, inside a proof of contradiction (hence safely eliminating the truncation). Since z has a predecessor, initial-segment preservation of theta_u gives a strict predecessor of x in that fiber. By Lemma 5.20 this comparison supplies a witness F(u). Thus u is a finite n and the entire initial segment at x is a finite ordinal, a segment of n+2, by Lemma 5.22. The simulation theta_u identifies that finite initial segment with the initial segment at z. But the latter is order equivalent to omega, impossible by the finite pigeonhole principle (an injection from omega into any finite natural ordinal is impossible by its restriction to one more point than its size). Therefore i(top) is the added point.

Initial-segment preservation at this added point now gives an order equivalence between omega and B: explicitly i restricts to a surjective simulation on those predecessor types, and is injective. In particular B has a discrete underlying type and a distinguished zero identified with 0 of omega.

Given any conatural u, take the partial element x_u in the u fiber defined by the constant value 1 in its corresponding finite ordinal n+2, for every witness of F(u); this is a well-defined section, even without having a witness of F(u). Put z_u=theta_u(x_u)∈B. Then
  z_u has a strict predecessor iff F(u).
In one direction any predecessor of z_u gives a predecessor of x_u by simulation, and comparison produces a witness of F(u). In the other direction the analogous section constantly 0 is below x_u, witnessed by the given finite point, and theta_u preserves the order.

Under B≃omega the assertion that a point has a predecessor is decidable: it is precisely that its natural-number coordinate is nonzero. Apply this decision to z_u. The displayed equivalence decides F(u); since u was arbitrary, LPO follows.

## 2. Second Q6.18 comparison: Sigma≤Sigma^1 implies LPO

Now assume every code admits a simulation from its trichotomous sum interpretation into its compact extended-sum interpretation. For a given decreasing binary u let
  d_i = S Z if u_i=1, and Z if u_i=0,
  d=L(i↦d_i),
  b=L([L(const Z), S(S d), Z, Z, ...]).
The notation on the last line is a countable family with the displayed first two terms and then constant Z.

In Sigma interpretation the initial first block L(const Z) is empty, all blocks after the second are empty, and the second is the ordinal sum of singleton blocks for just those i with u_i=1, followed by two new points x<y. In particular the initial segment of x is exactly the ordered type of indices i with u_i=1. If u is finite n, Sigma(b) is the finite ordinal n+2, whose last two points are x and y.

In Sigma^1 interpretation the first outer block (at the finite conatural 0) is the extended sum of the constant one-element family, hence is order equivalent to N_infty: a product of singleton types over any proposition is singleton. The first block is an initial segment of the outer sum. Indeed any strict comparison into the block must have outer index strictly below 0, impossible, or equal outer index and a comparison in its fiber. Consequently every natural initial segment inside this block is also an initial segment of the entire ordinal.

Use the postulated simulation f:Sigma(b)→Sigma^1(b). Inspect the first binary digit of the outer index of f(y). It decides whether the index is the finite conatural 0: in a decreasing binary sequence, first digit 0 is equivalent to being constantly 0; first digit 1 excludes this. This uses no undecidable equality of conaturals.

Case 1: f(y) is in the first block 0. Since f(x)<f(y), f(x) must also be in that block (no outer index strictly precedes 0). The two points of the inner N_infty satisfy v<w, so v is a finite point underline(m) by the very definition of strict order. The predecessor segment of f(x) inside the entire Sigma^1(b) is therefore the finite ordinal m. Since f preserves initial segments, every i with u_i=1 injects into this m-element segment. Inspect the first m+1 bits of u. If all were 1, this would inject m+1 distinct predecessors into m, contradicting finite pigeonhole. A bounded search therefore produces an index with zero bit, witnessing finiteness of u.

Case 2: f(y) is not in the first block. Suppose F(u), with witness n. Then Sigma(b)≃n+2. There is a canonical simulation of n+2 into the first block N_infty of Sigma^1(b), mapping j<n+2 to the inner finite conatural underline(j) at outer index 0: every predecessor is exactly one of the smaller such j, and the embedding of the first block is itself initial by the observation above. Compose this with the equivalence from Sigma(b) to n+2. Simulations between ordinals are unique, and so this simulation must equal f. But it maps y to outer index 0, a contradiction. Hence not F(u), which implies u is constantly 1. Thus the two decidable cases provide LPO.

## 3. The separate open question in Remark 6.5: discreteness of all sup interpretations implies LPO

Assume the underlying type of the standard interpretation is discrete for every Brouwer code. For arbitrary u in N_infty let g_i=S Z if u_i=0, and Z otherwise, and a=L(i↦g_i). Let A=sup(a), the supremum of a family of zero or one-element ordinals. Always A≤1.

We have A≃1 iff F(u). If u is finite, one g_i has interpretation 1 and its canonical simulation into A gives 1≤A; with A≤1 this yields A≃1. Conversely, if A≃1, it has a point. By joint surjectivity of the canonical maps from its summands, that point comes from some nonempty summand; this conclusion is used only to show the proposition F(u). Such a summand must have u_i=0, which gives the finite witness.

Form the further code
  c=L([S a, S(S Z), Z, Z,...])
whose standard interpretation C is the supremum of A+1, 2, and otherwise 0. The canonical simulations from A+1 and from 2 map their respective added top points to points y_A,y_1 in C. Their initial segments are respectively A and 1. By well-order extensionality (or the source's injectivity of passing to the initial segment) and univalence,
  y_A = y_1 iff A≃1 iff F(u).
Since C is discrete by the hypothesis, equality of these two specified points is decidable. This decides F(u), hence LPO. No trichotomy or excluded middle has been invoked. This strengthens the surrounding source argument, by using the family 0 or 1 (rather than 1 or 2) to encode finiteness directly.

## 4. Scope and priority

These arguments resolve both explicit comparisons of Question 6.18 by the same taboo LPO, separately from the fifth-interpretation comparison already treated by the source, and answer the explicit open Remark 6.5 about standard discreteness. We count Q6.18 as a single paper question conservatively, plus the independent Remark 6.5 question. The current v4 text and [author's Agda companion](https://martinescardo.github.io/TypeTopology/TypeTopology.CompactTotallySeparatedTypesArticle.html) still list the comparisons as open; no claim is made about having mechanized these proofs. WRS actual papers/answers and TR public open-problems index were searched by ID, author, title, Brouwer-code comparison terms, with no matching prior answer found. Related established ordinal simulation, extended-family and conatural facts are explicitly credited to the source.
