# A classification of invariant determinacy with unrestricted continuous onto coding

**Status:** independently mathematically reviewed candidate complete paper answers to Crone–Fishman–Jackson Question 21 and the subshift question (arXiv Question 22; revised journal author manuscript Question 23), not externally peer-reviewed. Importance 4.5/5. The construction does not resolve the fixed-coding/Turing-determinacy question (journal Question 22).

**Source.** Logan Crone, Lior Fishman and Stephen Jackson, *Equivalence relations and determinacy*, Journal of Mathematical Logic 22(1) (2022), 2250003, [DOI 10.1142/S0219061322500039](https://doi.org/10.1142/S0219061322500039). [arXiv:2003.02238v1, Definitions 2 and 12 and §7](https://arxiv.org/html/2003.02238v1), [later author manuscript, §5 p.7 and §7 pp.12–13](https://par.nsf.gov/servlets/purl/10350249). The arXiv numbered Questions 21, 22, 23 are respectively the later manuscript Questions 21, 23, 24; its Question 22 is an additional question about fixed coding. We use exactly Definition 12, i.e. *every* continuous surjection from Baire space, not just the enumeration-based game of Definition 1.

## 1. Statements

Let Γ be a pointclass closed under continuous preimages and let Γ-det mean determinacy of all Γ subsets of Baire space ω^ω. For a nonempty Polish space X and a Borel equivalence relation E on X, let D_Γ(X,E) denote Definition 12:
for every E-invariant A∈Γ(X) and every continuous onto π:ω^ω→X, the ordinary alternating integer game with payoff π^{-1}(A) is determined. In the Borel-subspace extension of Question 23, X is given its inherited topology and is a nonempty Borel subset of a Polish space, so a continuous onto π still exists.

**Theorem A.** If Γ is closed under Borel substitutions (hence in particular satisfies the hypotheses of Question 21), then for every such Polish X and Borel E,
```
D_Γ(X,E)  iff  ( X/E is countable ) or ( Γ-det ).
```
Here countable includes finite. It follows immediately that the answer to Question 21 is affirmative for every indicated Γ, even when E has uncountable individual classes. In fact, the number of classes, countable versus uncountable, is the only aspect of E relevant to Definition 12 under these pointclass hypotheses.

**Theorem B.** For any reasonable pointclass in the sense of Definition 2 (closure under Δ⁰₆-measurable substitutions and under union/intersection with Δ⁰₆ sets), and any nonempty closed or Borel subshift X⊆ 2^ℤ, with E the restricted shift-orbit relation,
```
D_Γ(X,E)  iff  ( X is countable ) or ( Γ-det ).
```
Thus every uncountable closed or Borel subshift satisfies the implication asked for in arXiv Question 22 / revised manuscript Question 23, for every reasonable pointclass. Countable subshifts have only Borel invariant payoffs and Definition 12 is automatic there. Consequently no countable subshift forces full determinacy uniformly over reasonable pointclasses in contexts where full determinacy can fail (for example ZFC with Γ consisting of all sets). In a setting where Γ-det already holds, both sides naturally hold for countable subshifts as well. We do not assert a classification for arbitrary pointclasses lacking the source's closure hypotheses. The empty subshift trivially satisfies Definition 12 vacuously, if admitted.

We use standard classical descriptive set theory over ZF+DC: the Silver dichotomy for Borel equivalence relations on Polish spaces, Lusin–Souslin for injective Borel maps, the Cantor and Baire-space embeddings, continuous parametrization of nonempty analytic sets, and Martin's Borel determinacy for integer games. These classical coded statements are independent of the determinacy hypothesis being tested. The Borel determinacy use can also be seen by taking a Borel code z, finding a winning strategy in L[z] via ZFC Borel determinacy there, and observing that the existence of a counterplay against that strategy is nonemptiness of a coded Borel set, absolute between L[z] and the ambient universe. DC supplies the ordinary countable-code conventions. No full choice is invoked in the arguments below.

## 2. A padding lemma: surjectivity does not preserve the intended restriction

Let X be any nonempty topological space admitting a continuous surjection ρ:ω^ω→X. Fix A⊆X. Suppose the game on π^{-1}(A) is determined for every continuous onto π:ω^ω→X. Then the same holds for every continuous map ψ:ω^ω→X, onto or not.

If A is empty or all of X the claim is immediate. Otherwise choose b∈X\A. For x∈ω^ω write tail(x)(n)=x(n+2). Define
```
π(x) = ψ(tail(x))   if x(0)=0,
     = b            if x(0)≠0 and x(1)=0,
     = ρ(tail(x))   if x(0)≠0 and x(1)≠0.
```
The three cases partition Baire space into clopen pieces; on each piece the formula is continuous. The third case makes π onto.

In the new game, player I's initial move must be 0 under any winning strategy for I: otherwise II replies 0, making payoff b outside A independently of the rest. With I's initial move 0 the second move is a dummy move by II, and the tail is exactly the original game on ψ^{-1}(A), with the correct alternating parity.

If I wins the padded game, restrict any winning strategy for I to histories starting with (0,0), stripping these first two moves. This wins the original game. If II wins the padded game, let d be II's winning strategy's reply to I's initial 0 and restrict to histories starting with (0,d), stripping the first two moves. This wins the original game for II. Thus determinacy of the onto-coded game implies determinacy of the original, non-onto-coded game.

The converse is immediate. No closure assumption on A or Γ is needed for this padding lemma, since A itself is unchanged. In particular, the onto requirement of Definition 12 is equivalent to quantification over all continuous maps.

The source’s nearby Theorem 14 already uses payoff-dependent padding to convert an onto game on a pruned tree with legal-move rules into an onto game on Baire space. We credit that related technique. Our padding differs by making the coding surjective while retaining the original game on a designated two-move trunk; the non-onto map is absorbed without changing A. This directly addresses the concern raised immediately after Definition 12: the authors explain why permitting non-onto maps would trivialize their general notion but do not provide this conversion of arbitrary continuous maps to onto maps preserving the original payoff game's determinacy. The construction uses their exact generalized coding notion; it does not apply to a prespecified homeomorphism/enumeration.

## 3. General Borel equivalence relations

We prove Theorem A.

If X/E is countable, every E-invariant set is Borel: each class is Borel, and every invariant set is a union of at most countably many classes. Under DC we may choose a countable representative list (or restrict an existing one). Hence every continuous preimage of every invariant payoff is Borel and determined by Borel determinacy. If Γ-det holds instead, D_Γ(X,E) follows from closure of Γ under continuous preimages.

Assume now that X/E is uncountable and D_Γ(X,E) holds. By the Silver dichotomy choose a continuous injective map j:2^ω→X with pairwise E-inequivalent distinct image points. Write P=j[2^ω], a compact perfect set. Fix a countable dense D⊆P such that P\D is homeomorphic to Baire space. Explicitly, in 2^ω the sequences with infinitely many 1's form a copy of ω^ω, by mapping a sequence (n_0,n_1,...) to 0^{n_0}1 0^{n_1}1 ...; the excluded eventually-zero sequences are countable and dense. Transport this through j. Fix a homeomorphism h:ω^ω→C=P\D.

Set
```
R = { (x,c) ∈ X×C : x E c }.
```
This is Borel in X×X. The projection to the first coordinate is injective on R: two points of C in the same E-class are equal because P is an E-antichain. By Lusin–Souslin, S=projection_X[R] is Borel and the inverse of that projection is Borel. Thus the unique selector r:S→C, assigning to x the unique member of C in its E-class, is Borel. This reasoning makes **no countability assumption on entire E-classes**: the relevant vertical sections are singletons precisely because C is an antichain. Equivalently, one can use Lusin–Novikov on R.

Let B be an arbitrary Γ subset of Baire space. If B is empty or full, it is immediately determined. Otherwise fix b_0∈ω^ω\B. Define the total Borel map f:X→ω^ω by
```
f(x) = h^{-1}(r(x))  if x∈S,
     = b_0          otherwise.
```
The set S is E-invariant, and r is constant on every E-class contained in S, so f is invariant. Borel substitution gives A=f^{-1}(B)∈Γ(X), and A is E-invariant. In addition f(h(t))=t for all t∈ω^ω; hence h^{-1}(A)=B exactly. D_Γ(X,E) together with the padding lemma implies determinacy of the game on h^{-1}(A)=B. Since B was arbitrary, Γ-det holds.

Theorem A is proved. In particular, no assumption that Γ contains Borel sets is needed: we use Borel determinacy in the countable case regardless of membership, and Borel substitution on B itself in the uncountable case. If Γ contains only trivial sets the conclusion still holds. The countable-union/intersection closure in Question 21 is not needed.

Since a Borel isomorphism as in Question 21 induces a bijection of the two quotient sets, their countability status agrees. Applying the theorem on both Polish spaces proves the claimed equivalence. This is stronger than merely comparing two particular topologies.

## 4. Low-complexity invariant selector for shift subspaces

For Theorem B, the countable-X and full-determinacy cases follow just as above. Suppose X is uncountable. The orbit relation E has countable classes, so X/E is uncountable by DC. For closed X we can directly apply the Silver dichotomy on X. If X is Borel but not closed, regard it as a standard Borel subspace of 2^ℤ. Extend the shift equivalence on X to the ambient Polish space by making all of 2^ℤ\X into one additional E-class (if nonempty). The extension is Borel and has uncountably many classes. By Silver there is a continuous Cantor E-antichain with at most one point outside X. Restrict it to a nonempty basic Cantor cylinder avoiding that one point if necessary. This gives compact P⊆X whose pairwise distinct points are E-inequivalent, with its inherited topology. Choose D, C=P\D and h as above.

For any subset U of X write
```
Sat(U) = union_{n∈ℤ} T^n(U),
```
where T is the shift on the ambient Cantor space 2^ℤ. Since X is invariant, for U⊆X this saturation lies entirely in X, and it agrees with the saturation for the restricted shift action.

Let S=Sat(C). Since P is an antichain, a class meeting P has exactly one representative there. Therefore
```
S = Sat(P) \ Sat(D).
```
Both sets on the right are F_sigma in the ambient 2^ℤ, the first as a countable union of compact translates and the second as a countable set. Hence S⊆X is ambient Δ⁰₃. Let r:S→C be its unique representative map. For nontrivial B∈Γ(ω^ω) fix b_0∉B and define the total ambient map f:2^ℤ→ω^ω by f=h^{-1} after r on S and f=b_0 everywhere off S.

For any open O⊆ω^ω, h[O] is relatively open in C. Choose an ambient open U⊆2^ℤ with h[O]=(P∩U)\D. Again using the antichain property,
```
Sat(h[O]) = Sat(P∩U) \ Sat(D).
```
The relatively open subset P∩U of the closed metric subspace P is F_sigma in the ambient 2^ℤ. Its translates are F_sigma, and so both terms of this difference are ambient F_sigma. Thus Sat(h[O]) is Δ⁰₃. We have
```
f^{-1}(O) = Sat(h[O])                         if b_0∉O,
         = Sat(h[O]) ∪ (2^ℤ\S)                 if b_0∈O.
```
Finite unions and complements preserve Δ⁰₃. Therefore f is Δ⁰₃-measurable in the concrete sense that every open preimage is Δ⁰₃. In particular it is Δ⁰₆-measurable under Definition 2 and may be used in the source's substitution hypothesis. Notice why this extra argument is relevant: the arbitrary Borel selector in the general theorem need not preserve a fixed finite Borel complexity.

Since b_0∉B, the set A=f^{-1}(B) is actually contained in S⊆X. It belongs to Γ(2^ℤ) by the ambient Δ⁰₃ substitution, so it is a pointclass member both in the ambient and relative-subspace interpretation, by restriction. Since A is E-invariant and h^{-1}(A)=B, the padding lemma and D_Γ(X,E) give determinacy of B. For nonempty Borel X the padding construction is legitimate: X is an analytic subspace of the ambient Polish space, hence has a continuous surjection from Baire space into X with its inherited topology. In the countable-X case no such extension issue affects the result. The proof also applies to any continuous action of a countable discrete group on a Polish space, by replacing shifts with that group's homeomorphisms. If one insists that Definition 12 be read only for Polish presentations of a Borel subshift, equip the subshift with a finer Polish topology inducing its standard Borel structure and making the shift action continuous (the usual Polish realization theorem for countable Borel actions, also noted by the authors in §7). Then the same proof in that topology works for every such continuous-action presentation. For pointclasses closed under arbitrary Borel substitutions, Theorem A moreover makes the particular Polish presentation irrelevant. For the weaker reasonable-pointclass condition we do not assert invariance under arbitrary presentations in which the shift need not be continuous.

This proves Theorem B, including the original question's Borel as well as closed subshift branch. For the empty subshift the universal quantifier over continuous onto maps is empty.

## 5. Consequences for the source's further question about Borel operations

Theorem A provides an exact classification for all Borel equivalence relations, under Borel-substitution closure of Γ, and therefore yields direct answers to the specifically named operations in arXiv Question 23 / revised manuscript Question 24:

* If E is Borel reducible to F, each quotient of E injects into the quotient of F. Hence D_Γ(Y,F) implies D_Γ(X,E): if Y/F is countable, so is X/E; otherwise its determinacy assertion is full Γ-det. This implication has the indicated contravariant direction.
* For two Borel equivalence relations on nonempty Polish spaces, the quotient of their product is the product of quotients and is countable exactly when both quotients are countable. Thus D_Γ(X×Y,E×F) holds exactly when both D_Γ(X,E) and D_Γ(Y,F) hold. The same quotient criterion applies to countable products (which are not simply the conjunction if infinitely many factors have at least two classes).
* For an increasing sequence of Borel equivalence relations E_n on the same space, E=⋃_n E_n is a Borel equivalence relation. Its determinacy is full Γ-det if X/E remains uncountable, and automatic if X/E is countable. If any E_n has only countably many classes, so does E. The converse is false even if every E_n has uncountably many classes. For instance on 2^ω put R_n={x:x(0)=...=x(n-1)=0}\{0^ω}, S_n=2^ω\R_n, and E_n=Δ∪(S_n×S_n). Every E_n has uncountably many singleton classes in the uncountable R_n, whereas ⋃_n E_n is the universal relation.

These are consequences of the theorem under its exact pointclass closure condition, not a claim to settle every possible interpretation of the source's broad “etc.” question or cases with weaker closure.

## 6. Scope and relevance

Both principal answers concern the universal-surjection definition. They do **not** imply that determinacy of E-invariant sets in one fixed game implies full determinacy, including ordinary Turing determinacy and the source's Definition 1. The first two dummy moves and the arbitrarily chosen continuous parametrization are the essential ingredients; neither is available for a prespecified fixed coding. The revised manuscript expressly distinguishes the two definitions (p.7), asks the fixed-game question separately (Question 22), and notes the equivalence for full shifts only using its existing deep theorem. We do not claim to replace that theorem or Harrington/Woodin fixed-coding results. In fact the distinction can be genuine even for smooth Borel relations. On 2^ω let E_odd identify two sequences exactly when all their odd coordinates agree. An invariant payoff is decided entirely by II’s own move sequence. If some odd-coordinate sequence loses for I, II can precommit to it and win; otherwise I wins every play. Thus all invariant fixed games are automatically determined. But E_odd has uncountably many classes, so Theorem A identifies its Definition 12 variant with full Γ-det for Borel-substitution-closed Γ. In ZFC with Γ the class of all sets, ordinary undetermined games exist, making the two notions strictly different. This is an illustrative counterexample to a blanket fixed-coding equivalence, not a complete answer to the revised manuscript’s separate classification question Q22.

The new structural observation is the strategy-preserving onto padding. Coupled with the standard perfect-antichain and unique Borel-selector facts, it collapses the universal-coding notion to full determinacy for every Borel relation with uncountably many classes, independently of its Borel-reducibility complexity. Low-complexity selectors yield the requested arbitrary-subshift answer even under the author's weaker reasonable-pointclass conditions.

## 7. Novelty check

A bounded audit was performed on 29 December 2026: arXiv v1 and the NSF-hosted later author manuscript, exact title/authors, DOI, the numbered questions, “continuous onto” and “surjectivity”, subshift determinacy, and published-source relationships. Search output reproduced the original work and adjacent determinacy literature, but no matching padding/classification result. Four direct Hexagon searches for the arXiv identifier and title/key phrases returned zero works. OpenAlex indexed the DOI under W3009807839 with 3 cites; its citing-work API returned 429, so that listing was not independently checked. The Semantic Scholar citing-work API did return a list of two works (Hamel–Horowitz–Shelah, *Turing invariant sets and the perfect set property*, and a 2024 engineering article on correlated-component process quality). Neither provides the universal-onto classification: the former discusses determinacy for ordinary fixed invariant games and was checked separately. A fresh raw read of the current xiaoti-kuangzuo main backlog and a separate checked local repository grep found no matching source/title/author entry. No claim is made that unindexed or unpublished work cannot exist. Independent mathematical audit passed on 29 December 2026, including the updated ambient Borel-subshift formulation. The source itself observes the non-onto version degenerates by Silver and saturation; we expressly credit that observation, Silver, Lusin–Souslin/Lusin–Novikov, and Martin's Borel determinacy. It is the removal of surjectivity as a genuine obstruction and the ensuing exact classification (including the Δ⁰₃ selector calculation) that are proposed as the complete new answers. No assertion of global first priority.

Independent prior audit confirmed four actual Hexagon queries (source ID, exact title, three authors, invariant determinacy continuous onto) all yielded zero works. Author follow-up and exact question searches did not locate a comparable proof. The relevant NSF author manuscript pages 7, 12, 13 were checked; direct PDF access was intermittent, so no claim of a complete publisher-copy audit is made. Count the two linked principal questions as a single proof milestone; no claim to answer the fixed-game journal Q22 or all of Q24.
