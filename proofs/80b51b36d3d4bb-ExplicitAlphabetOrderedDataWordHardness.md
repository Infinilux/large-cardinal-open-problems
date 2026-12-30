# Two-variable satisfiability on ordered data words is EXPSPACE-complete over a one-letter alphabet

**Paper proof for review. Result.** Finite satisfiability of \(\mathrm{FO}^2\) on data words is EXPSPACE-complete when formulas can use the linear order of positions and the total preorder given by the data values. Hardness holds for a **fixed one-letter alphabet**, with no unary predicate in the formula and no successor relation in either order. The same completeness result holds if the successor of the data values is available. No claim is made for position successor or for injective data words without data-value successor.

This answers the explicit-alphabet question in [Bednarczyk–Kojelis–Szymański, *Two Variables and Two-Dimensional Structures*, arXiv:2610.20937v2](https://arxiv.org/html/2610.20937v2#S7), Section 7, and the corresponding EXPSPACE gap in [Schwentick–Zeume, *Two-Variable Logic with Two Order Relations*, LMCS 8(1:15), 2012](https://doi.org/10.2168/LMCS-8(1:15)2012), Section 5. By a data word we mean a finite sequence with one letter and one datum at each position; repeated data values at distinct positions are allowed. Distinct data values are linearly ordered (they can be natural numbers). The relation \(x\preceq_2 y\) compares data values, not positions. Write \(<_1\) for the strict position order, and
\[
   x\sim_2 y\quad:\Longleftrightarrow\quad
     x\preceq_2 y\ \wedge\ y\preceq_2 x.
\]
We will use no letter tests at all.

## 1. Predicate-free representatives and flags

A position is a *delimiter* when its data value is the minimum value occurring in the word:
\[
 D(z):=\forall w\;(z\preceq_2 w).
\]
There can be many delimiters, all with the same value. A representative of a nonminimal data value is its first occurrence:
\[
 R(z):=\neg D(z)\ \wedge\
       \neg\exists w\;(w<_1 z\wedge w\sim_2 z).
\]
The restrictions of the two orders to the representatives are genuine linear orders, because each value occurs among representatives at most once.

Define the unary formulas \(A_i\) and \(Z_i\) recursively:
\[
\begin{aligned}
 A_0(z)&=(z=z),\\
 A_{i+1}(z)&=\exists w\;(w<_1 z\wedge D(w)\wedge A_i(w)),\\
 Z_i(z)&=A_i(z)\wedge\neg A_{i+1}(z).
\end{aligned}
\]
By induction, \(A_i(z)\) says that at least \(i\) delimiters strictly precede \(z\). In the forward inductive direction a witness \(w\) supplies a last delimiter beyond the \(i\) obtained before it; conversely choose the last of \(i+1\) such delimiters. Hence \(Z_i(z)\) says exactly \(i\) delimiters precede \(z\).

For \(i\ge 1\) use the unary test
\[
 B_i(z):=\exists w\;(w\sim_2 z\wedge Z_i(w)).
\]
On a representative, it says that its data value also occurs in the zone following delimiter \(i\) and before delimiter \(i+1\), with no right boundary when there is no delimiter \(i+1\). Delimiter positions themselves cannot witness \(B_i\) on a representative because the representative has nonminimal value.

All displayed formulas use just two variable names. The letters \(z,w\) are metavariables for the two names \(x,y\); in recursive calls, alternate which is free. In particular, when \(D(w)\) binds the name used for \(z\), the binding is confined to that single conjunct and does not change \(w<_1 z\). On expansion \(|A_i|=O(i+1)\), since the recurrence uses one copy of \(A_i\) and a fixed-size \(D\). Consequently \(|B_i|=O(i+1)\) as well.

## 2. The polynomial-time reduction

Let \(\varphi\) be an \(\mathrm{FO}^2\) sentence with equality, two distinguished true linear orders, and arbitrary overlapping unary predicates \(P_1,\ldots,P_m\) (no constants or further binary predicates are needed for hardness). Translate it into \(\widehat\varphi\) on the target data words as follows:

* keep equality and Boolean operations;
* interpret the first linear order by the position order, and the second by the data order, on representatives; for a strict comparison in the second order use \(z\preceq_2 w\land\neg(w\preceq_2 z)\);
* replace each \(P_i(z)\) by \(B_i(z)\);
* relativize each quantifier to \(R\): \(\exists z\,\theta\) becomes \(\exists z\,(R(z)\wedge\widehat\theta)\), and \(\forall z\,\theta\) becomes \(\forall z\,(R(z)\to\widehat\theta)\).

Conjoin \(\exists x\,R(x)\). Each inserted unary formula has exactly the intended free variable. Its local use of the other bound name does not capture the other variable in any neighboring subformula. Thus the translation stays in \(\mathrm{FO}^2\). Renumber the input predicates in order of first occurrence so that \(m\le|\varphi|\). Each insertion is polynomial length (indeed linear in \(m+1\)), and there are at most linearly many insertions. The translation can be performed in polynomial time even in ordinary, unshared formula syntax.

**From a source model to a word.** Let \(A\) be a nonempty finite model of \(\varphi\). Assign each \(a\in A\) a distinct positive integer \(v(a)\) in increasing order of the second source order. First list one occurrence of \(v(a)\) for each \(a\), in first-source-order order; these occurrences are all the representatives. Then, for each \(i=1,\ldots,m\), append one delimiter with datum \(0\), followed by one occurrence of \(v(a)\) for each \(a\) satisfying \(P_i\), in any order within the zone. If \(m=0\), append a single delimiter with datum \(0\) and no marker positions. Put the same letter at every position. The two orders on the representatives agree with the source, and a representative of \(a\) satisfies \(B_i\) iff \(P_i(a)\) held. By formula induction the constructed word satisfies \((\exists x\,R(x))\wedge\widehat\varphi\).

**From a word to a source model.** In any finite word satisfying the translated sentence, take the nonempty set of representatives as the domain. Use the induced orders and interpret \(P_i\) by \(B_i\) on that domain. Both orders are linear there. The same formula induction, now for arbitrary assignments in this domain, gives \(\varphi\). No assumption that the input word has exactly \(m\) delimiters, exactly one marker in an occupied zone, or all representatives in its initial zone is needed.

We have thus reduced finite satisfiability with two actual linear orders and arbitrarily many unary predicates to the one-letter, successor-free target. The source is EXPSPACE-hard by Theorem 5.1 of [Bednarczyk–Kojelis–Szymański v2](https://arxiv.org/html/2610.20937v2#S5). That theorem already has no constants and no auxiliary non-unary predicates.

## 3. Upper bound, scope, and earlier technique

[Schwentick–Zeume, Corollary 3.2](https://lmcs.episciences.org/715/pdf#page=6) gives an EXPSPACE upper bound over finite data words with position order, data order, and data-value successor. It applies also when the successor is not mentioned: the same finite data word over naturals has that successor interpretation, whether or not the sentence uses it (and any finite abstract ordered list of data values can be realized in the naturals). This establishes completeness in the claimed signature. The successor-free hardness is also a lower bound for the richer signature with data-value successor, by the same observation.

The encoding of unary flags by a datum's presence in zones is adapted from Bojańczyk, David, Muscholl, Schwentick, and Segoufin, [*Two-Variable Logic on Data Words*](https://www.labri.fr/perso/anca/Publications/bdmss11.pdf#page=13), Lemma 18. There it uses repeated occurrences of a designated datum in a direct NEXPTIME lower bound when the logic can test equality of data values but **cannot order them**. In the transfer here, the definable minimum value supplies the delimiters, and the first occurrences simultaneously retain the source position order while their distinct values retain the independent second order. The input alphabet therefore need not grow with the source sentence, let alone enumerate exponentially many truth assignments.
