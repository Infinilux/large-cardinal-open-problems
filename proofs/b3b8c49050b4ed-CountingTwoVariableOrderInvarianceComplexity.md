# Tight complexity of three invariance problems for two-variable logic with counting

Work over nonempty finite relational structures. The auxiliary vocabulary may contain arbitrarily many unary predicates; where specified, it may also contain arbitrary binary predicates. The distinguished input symbols are either a strict linear order \(<\), its immediate successor \(S\), or both. An input sentence is invariant when its truth on every fixed auxiliary structure is unchanged by the choice of the linear order producing its distinguished symbols. In the successor-only case a choice of order is used to interpret \(S\), but the order itself is not a symbol of the input. Counting quantifiers bind one of the two variable names and may have binary-coded numerical bounds.

**Paper proof for review. Theorem.**

| Distinguished symbols | Auxiliary predicates only unary | Auxiliary unary plus arbitrary binary predicates |
|---|---|---|
| \(S\) only | coNEXPTIME-complete | coNEXPTIME-complete |
| \(<\) only | coNEXPTIME-complete | elementary many-one equivalent to the complement of VASS reachability |
| \((<,S)\) together | coNEXPTIME-complete | elementary many-one equivalent to the complement of VASS reachability |

The last two lower bounds already hold with **one** auxiliary binary predicate alongside the unary predicates. The coNEXPTIME bounds use polynomial-time many-one reductions. The VASS cases are Ackermann-complete in the usual fast-growing complexity convention (under primitive-recursive reductions); the stated elementary interreductions are more explicit.

This sharpens Corollary 4.3 of [Bednarczyk–Kojelis–Szymański, *Two Variables and Two-Dimensional Structures*, arXiv:2610.20937v2 §4](https://arxiv.org/html/2610.20937v2#S4), which establishes decidability of the three counting invariance problems. The proof keeps the auxiliary arities visible throughout.

## 1. Upper bounds: constructing one adjacent swap without constants

We use the adjacent-swap observation of Bednarczyk–Kojelis–Szymański (Observation 4.2). If a sentence \(\varphi\) is not invariant, then in some fixed auxiliary structure two orders giving different truth values are connected by a finite sequence of adjacent swaps. Thus some single swap changes truth, and its orientation can be chosen from truth to falsity. The converse is immediate. This applies also when only the successor is in the input: the two successor expansions are by definition expansions from linear orders, and every intermediate swap still gives an admissible successor.

Use fresh **unary** names \(C,D\) for the two points, add \(\exists^{=1}x\,C(x)\), \(\exists^{=1}x\,D(x)\), and
\[
       \exists x\exists y\,(C(x)\wedge D(y)\wedge S(x,y)).
       \tag{1}
\]
If needed, the checking logic can have both built-in \(<,S\) even for an order-only input. Hence (1) does not require any auxiliary binary relation. In a successor-only check the checking logic itself needs only built-in \(S\).

Define the unary tests
\[
 P(x):=\exists y\,(S(x,y)\wedge C(y)),\qquad
 N(x):=\exists y\,(D(y)\wedge S(y,x)).
\]
They select the predecessor of the old \(C\)-point and the successor of the old \(D\)-point, possibly empty. Write \(U(x)=\neg C(x)\wedge\neg D(x)\). In the reordered structure the distinguished comparison and successor are respectively
\[
\begin{aligned}
 <'(x,y)\;&=\; \big(x<y\wedge\neg(C(x)\wedge D(y))\big)
                         \vee (D(x)\wedge C(y)),\\
 S'(x,y)\;&=\; \big(S(x,y)\wedge U(x)\wedge U(y)\big)
                     \vee (P(x)\wedge D(y))
                     \vee (D(x)\wedge C(y))
                     \vee (C(x)\wedge N(y)).
\end{aligned}
\tag{2}
\]
The old comparison changes only on the swapped pair in either direction. The old path segment \(p\to c\to d\to n\) becomes \(p\to d\to c\to n\); if either endpoint does not exist, the corresponding predicate contributes no edge. This proves (2) also when the pair is at either end of the word.

In \(\varphi\), substitute the formulas in (2) for their same-named atoms and call the result \(\varphi'\). The tests \(P,N\) are unary, so in a formula with both variable names in use, they may bind the other name locally without capturing any variable of a neighboring subformula. This remains valid for repeated arguments such as \(S(x,x)\), by choosing local scopes for each unary test. Therefore the result stays two-variable and changes the length by at most a constant factor. Truth under the reordered expansion agrees with truth of \(\varphi'\) under the old one, by induction on formulas, including counting quantifiers (the satisfying subset of the domain is the same).

Noninvariance is thus polynomial-time reducible to finite satisfiability of \(\varphi\wedge\neg\varphi'\) together with (1) and the two singleton conditions. This reduction uses **only unary auxiliary labels** in addition to the input vocabulary. For the order-only and order-successor cases, apply Charatonik–Witkowski's [*Two-variable Logic with Counting and a Linear Order*](https://doi.org/10.2168/LMCS-12(2:8)2016): with only unary auxiliary relations, one order and its successor have NEXPTIME finite satisfiability (Section 4); with arbitrary auxiliary binary symbols, finite satisfiability for this pair is elementarily reducible to multicounter-automaton nonemptiness (Section 6, Theorem 6.20 and its finite frame enumeration; see also the abstract). The finitely many elementary-bounded guesses in the latter procedure can be taken as one nondeterministic initial choice among the finitely many resulting automata, so the reduction is many-one. Multicounter-automaton nonemptiness is interreducible with VASS reachability. This yields the claimed complement upper bounds.

For the successor-only case we never introduce \(<\) into the checking sentence. Finite satisfiability of \(\mathsf C^2[S]\) with arbitrary auxiliary binary predicates is in NEXPTIME by [Charatonik–Witkowski, *Two-Variable Logic with Counting and Trees*, TOCL 2016](https://doi.org/10.1145/2983622): see also [Charatonik–Guskov–Pratt-Hartmann–Witkowski, *Two-variable Logic with Counting in Forests*, Theorem 1](https://easychair.org/publications/paper/f6fB/open#page=2). A single built-in finite forest suffices; use its child relation for \(S\), and conjoin that exactly one point has no predecessor and that each point has at most one child. A finite forest meeting these conditions is a single directed finite path, exactly an induced successor relation. The underlying forest result allows the remaining binary predicates to be arbitrary (also noted in the introduction of the authors' [linear-order paper](https://arxiv.org/pdf/1604.06038#page=2)). Thus successor-invariance has the coNEXPTIME upper bound even with binary auxiliary relations.

## 2. Lower bounds: adding a movable initial point

Let \(\theta\) be a finite-satisfiability instance in the corresponding distinguished signature (or a sub-signature). Use a fresh auxiliary unary predicate \(M\), and let \(\theta^{\neg M}\) relativize all quantifiers of \(\theta\) to the non-\(M\) points; a counting quantifier counts only its non-\(M\) witnesses. Conjoin that \(M\) marks exactly one point \(m\), that at least one point is unmarked, and that the marked point is first. With the order available, the last condition expresses that the marked point has no strictly smaller point. With successor only it expresses that the marked point has no predecessor. This uses two variables and linear expansion.

When the marker condition holds, removing the first point leaves the original order and successor **restricted to an actual tail**, so the inherited successor is precisely the successor of the remaining order. An ordered model of the new sentence therefore gives a nonempty model of \(\theta\). Conversely a nonempty finite model of \(\theta\) extends by a new marked point placed first, without changing \(\theta\) on the unmarked domain. Holding all auxiliary predicates fixed, place that point last in a different order; the marker condition now fails. Thus:
\[
    \theta\text{ has a nonempty finite model}
        \quad\Longleftrightarrow\quad
    \text{the marked sentence is not invariant}.
\]
This is a polynomial reduction from finite satisfiability to noninvariance. Notice that in the reverse direction, noninvariance gives at least one choice of order making the marked sentence true, hence genuinely gives a model of \(\theta\).

Apply this first to the NEXPTIME-hard finite satisfiability problem for plain \(\mathrm{FO}^2\) with only unary predicates, using none of the distinguished symbols in \(\theta\). See the hardness reference and its formalized use in [Bednarczyk–Kojelis–Szymański v2](https://arxiv.org/pdf/2610.20937v2#page=18). This gives all of the coNEXPTIME lower bounds in the table. In either order-present case, use instead the \(\mathsf C^2[<]\) instances with **one** auxiliary binary predicate from the VASS lower bound of [Charatonik–Witkowski, Theorem 5.4](https://arxiv.org/pdf/1604.06038#page=11). There is no need for these source sentences to mention the successor, even for order-successor invariance. The marked construction adds only one unary predicate. This gives elementary many-one hardness for the complement of VASS reachability, already at one auxiliary binary predicate.

For the fast-growing classification, VASS reachability has the Ackermannian upper bound of Leroux–Schmitz and a matching lower bound (see [Czerwiński–Orlikowski, *Reachability in Vector Addition Systems is Ackermann-complete*](https://arxiv.org/abs/2104.13866)); the deterministic class is closed under complement and under the elementary preprocessing in our reductions. This finishes all cases of the theorem.
