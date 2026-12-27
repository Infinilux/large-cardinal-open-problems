# Strategic preservation has unbounded alternation complexity

**Source.** Noah Schweber, [Which sentences are "strategically preserved"?](https://mathoverflow.net/questions/473435/which-sentences-are-strategically-preserved), MathOverflow 473435, 18 June 2024.

**Status.** Negative answer to the source's explicit second question (no uniform bound on quantifier alternations), using an elementary transformation and Rosen's established hierarchy theorem. Also a negative answer to the conjunction-closure question in a source comment, and an undecidability theorem. The original main question asking for a structural characterization is not claimed solved.

We use the original game. Players 1 and 2 alternate choosing structures \(A_0\subseteq A_1\subseteq\cdots\), with player 1 moving first. Each stage is a model of a fixed first-order sentence \(\varphi\), and all inclusions are induced substructure inclusions. Player 2 wins just when the union is a model of \(\varphi\). The sentence is **strategically preserved** if player 2 has a winning strategy.

All structures have nonempty universes. The constructions below use proper extensions, so they also work if equality is not permitted in a legal move. They apply, in particular, to games using countable structures, as the initial models needed for the satisfiability construction can be chosen countable by the downward Löwenheim–Skolem theorem.

## 1. An arbitrary sentence can be embedded into a strategically preserved sentence

**Lemma.** Let \(L\) be a first-order relational language, let \(\psi\) be an arbitrary \(L\)-sentence, and extend \(L\) by one fresh unary relation \(P\). Then
\[
 \varphi_\psi := \psi\ \lor\ \exists x\,P(x)
\]
is strategically preserved in \(L\cup\{P\}\). Moreover \(\psi\) can be recovered on the structures where \(P=\varnothing\), without losing any lower bound on quantifier alternations.

**Proof.** Upon the first move of player 1, player 2 adds a fresh element \(p\) with \(P(p)\). The old interpretation of each relation on old elements is unchanged, and the interpretation on new tuples can be chosen arbitrarily. The resulting structure is a model of \(\varphi_\psi\) regardless of the truth value of \(\psi\). Every later legal extension preserves \(P(p)\), including the union. Player 2 may extend arbitrarily on their later moves. Consequently this strategy wins.

For the complexity assertion, suppose that \(\chi\) is logically equivalent to \(\varphi_\psi\). Replace all occurrences of \(P(t)\) by \(t\ne t\), obtaining an \(L\)-sentence \(\chi^0\). If working in negation-normal form, simultaneously replace literals \(\neg P(t)\) by \(t=t\). For every \(L\)-structure \(M\),
\[
 M\models\chi^0
 \ \Longleftrightarrow\
 (M,P=\varnothing)\models\chi
 \ \Longleftrightarrow\
 (M,P=\varnothing)\models\varphi_\psi
 \ \Longleftrightarrow\
 M\models\psi.
\]
The substitution introduces no quantifiers and in particular no alternations. \(\square\)

In other words, the game-theoretic property is compatible with the full complexity of arbitrary first-order sentences: a persistent existential witness supplies a winning strategy, but all the complexity of \(\psi\) is still present on expansions with empty \(P\).

## 2. Answer to the quantifier-alternation question

**Theorem 1.** In the fixed finite relational language consisting of one binary relation \(R\) and one unary relation \(P\), for each \(n\ge0\) there is a strategically preserved sentence not equivalent to any sentence having at most \(n\) quantifier alternations. In particular there is no uniform bound as in the source question.

**Proof.** We use the first-order prefix hierarchy theorem of Eric Rosen, [On the First-Order Prefix Hierarchy](https://doi.org/10.1305/ndjfl/1117755146), *Notre Dame Journal of Formal Logic* 46(2) (2005), Theorem 2.5.

For clarity, its relevant statement is: given a finite quantifier word \(p\), there is a first-order sentence \(\psi_p\) over a single binary relation with prefix \(p\), which is not equivalent to any sentence whose quantifier-structure words all omit \(p\) as a subsequence. A quantifier-structure word records the quantifiers on a branch of the negation-normal-form formula (and their subsequences).

Choose a strictly alternating word \(p\) of length \(n+2\). Any word with at most \(n\) alternations omits \(p\) as a subsequence: selecting \(n+2\) alternating quantifiers would require at least \(n+1\) changes of quantifier kind in the original word. Thus \(\psi_p\) cannot be equivalent to any first-order sentence with at most \(n\) alternations in prenex form. The same lower bound holds under the stronger convention counting alternations along each root-to-leaf path in negation normal form, by Rosen's formulation.

Apply the lemma to \(\psi_p\). The resulting strategically preserved \(\varphi_{\psi_p}\) cannot have a logically equivalent sentence of smaller alternation complexity, since substituting \(P=\varnothing\) would yield such an equivalent sentence for \(\psi_p\).

This uses only the fixed vocabulary \(\{R,P\}\), independently of \(n\). \(\square\)

The quantifier hierarchy itself is classical; the new observation for the source question is the marker construction in Section 1.

## 3. Strategic preservation is not closed under conjunction

The source comments ask whether the conjunction of two strategically preserved sentences must again be strategically preserved. It need not be.

First consider the sentence
\[
 \theta := \exists z\,\forall w\ R(z,w).
\]
It is not strategically preserved: player 1 begins, for instance, with a one-element reflexive \(R\)-structure. After each move made by player 2, player 1 adds a new point \(a\), sets \(R(x,a)\) false for every old point \(x\), and sets \(R(a,y)\) true for every point \(y\) of the extended structure, including \(a\). All old-old relations are retained. This is a legal move because \(a\) is a universal row. But every point in the eventual union is already present at some finite stage and is made to fail the universal-row property at a later player-1 move. Therefore the union fails \(\theta\), irrespective of player 2's moves.

Let
\[
 \alpha := \theta\lor\exists x\,P(x),\qquad
 \beta := \forall x\,\neg P(x),
\]
where \(P\) is fresh. The lemma makes \(\alpha\) strategically preserved. Also \(\beta\) is strategically preserved, even preserved by arbitrary unions of chains of models. Yet
\[
 \alpha\land\beta\equiv\theta\land\beta.
\]
All legal moves for this conjunction have \(P=\varnothing\). Player 1's foregoing strategy for \(\theta\) uses no \(P\)-points and remains legal; the union fails the conjunction. Thus strategically preserved sentences are not closed under conjunction, even when both sentences are in a fixed language with one unary and one binary relation.

## 4. The decision problem is undecidable

**Theorem 2.** There is no algorithm to decide whether an arbitrary first-order sentence in the fixed language of one binary relation \(R\) and one unary relation \(U\) is strategically preserved.

**Proof.** Begin with any sentence \(\psi\) in the smaller vocabulary \(\{R\}\). Let \(\psi^U\) be the usual relativization of every quantifier of \(\psi\) to \(U\). When \(U\ne\varnothing\), its truth is equivalent to the induced \(R\)-structure on \(U\) satisfying \(\psi\). Define
\[
 \begin{aligned}
 \eta_\psi :={}&
    \left(\forall x\,\neg U(x)\right)\\
    &{}\lor
    \left[
       \left(\exists x\,U(x)\right)
       \land \psi^U
       \land \exists z\left(\neg U(z)\land
                 \forall w\,(\neg U(w)\rightarrow R(z,w))\right)
    \right].
 \end{aligned}
\]

If \(\psi\) has no model, the second disjunct cannot hold. Hence \(\eta_\psi\) is equivalent to the universal sentence \(U=\varnothing\). It is strategically preserved and has legal nonempty models.

If \(\psi\) has a model, player 1 chooses a structure \(A_0\) with \(U^{A_0}\) carrying such an \(R\)-model and a singleton complement. The complement point is given an \(R\)-self-loop. Cross relations are irrelevant and can be arbitrary. The second disjunct holds, so this is a legal opening move. It also guarantees that \(U\) remains nonempty at all future stages and in the union.

After each move of player 2, use the following strategy. Keep the entire current structure, adding a fresh element \(a\) outside \(U\). Since the existing \(U\)-substructure is unchanged (including the restriction of \(R\)), it still satisfies \(\psi\). Set \(R(x,a)\) false for each old point \(x\notin U\), while setting \(R(a,y)\) true for every complement point \(y\), including \(a\). Other relations on tuples involving \(a\) can be chosen arbitrarily. This is a legal move, because the relativized \(\psi\)-condition is preserved and \(a\) supplies the required universal row on the complement. The same binary symbol \(R\) can serve both roles because the two tests concern disjoint induced substructures: \(U\) and its complement.

In the union, \(U\) is nonempty, so the first disjunct fails. Every complement point appears at some finite stage and is made nonuniversal by one of the later fresh complement points introduced by player 1. The last conjunct in the second disjunct fails permanently in the union. Therefore player 1 wins.

We have constructed effectively, for every \(\psi\),
\[
       \eta_\psi\text{ is strategically preserved}
       \quad\Longleftrightarrow\quad
       \psi\text{ is unsatisfiable}.
\]
The first-order satisfiability problem is undecidable even in the language of one binary relation (the Church–Herbrand theorem; see Boolos, Burgess and Jeffrey, [Computability and Logic, chapter 21, Monadic and Dyadic Logic](https://doi.org/10.1017/CBO9781139164931.022)). This rules out any decision procedure for strategic preservation in the stated fixed finite language. \(\square\)

Furthermore, the set of nonstrategically-preserved sentences in this fixed language is not recursively enumerable. Otherwise the same effective reduction would recursively enumerate the satisfiable sentences in the one-binary-relation language. Since the unsatisfiable sentences are recursively enumerable by first-order completeness, satisfiability would then be decidable, contradicting the same theorem.

Unlike the alternation result, this computational result shows that even semantic classification by an effective decision procedure is unavailable. It is not a complete structural characterization.

## Prior-art and source checks

- The explicit bounded-alternation question and the main characterization problem occur separately in the original source. David Gao's comment suggests a negative answer to the alternation question but expressly notes uncertainty about whether the proposed formulas actually require high alternation. The proof above instead reduces directly from the established hierarchy theorem.
- The conjunction question occurs in a comment by bof. Section 3 answers it explicitly.
- The [LeftToSolve record mo-473435](https://lefttosolve.com/p/mo-473435) lists the Lean result [PR 202022](https://github.com/lefttosolve2/open-math-agents/pull/202022) (6 December 2026) as a proof of a mis-stated version after a community review dated 25 December 2026. Its exact formal theorem proves only the failure of ordinary chain preservation for the introductory motivating example from the source. The review explicitly notes the omission of the strategic game and both posed questions. Our result does not count that motivating example as a new solution or claim to answer the full characterization.
- The original source currently has no posted answer. Exact searches by title and problem ID, the repository, the WRS index and publicly indexed Hexagon/Aixiv results located no proof of the marker construction or these consequences. This is a documented search, not an exhaustive priority assertion.
