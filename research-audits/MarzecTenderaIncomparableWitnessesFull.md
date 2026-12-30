# Decidability for two-variable logic with one partial order and incomparable witnesses

**Prior result (29 December 2026).** This note is a direct proof of a fragment already covered by Jakub Michaliszyn's [arXiv:2612.26503v2](https://arxiv.org/abs/2612.26503v2), first submitted 16 December 2026 and revised 27 December. His broader result decides satisfiability with one transitive relation; adding the two-variable sentence \(\forall x\,\neg P(x,x)\) restricts that result to strict partial orders. The question was open in the cited Marzec–Tendera article but is not a new open-problem solution here. The note is retained for its direct fragment argument, not counted as a new result.

**Paper proof for review.** This extends the [unary proof](./MarzecTenderaIncomparableWitnessDecidability.md) to arbitrary additional binary predicates.


**Theorem.** Satisfiability over nonempty structures is decidable for Marzec and Tendera's \(\mathcal{FO}^{2}1\mathrm{PO}_{\sim}\). The distinguished relation is a strict partial order, arbitrary finitely many additional unary and binary predicates are allowed, and two-free-variable existential quantification in negation normal form is guarded by distinct incomparability. This answers the incomparable-witness direction of the Discussion in [Marzec–Tendera, *On two-variable first-order logic with a partial order*, JLC 36(2), exaf068 (2026)](https://doi.org/10.1093/logcom/exaf068), in particular their explicit smallest open fragment (B5b)+(B8). The result applies to unrestricted, potentially infinite models. It does not decide the mixed-witness fragment or the full one-transitive-relation problem.

Write \(x\parallel_P y\) for \(x\ne y\land\neg P(x,y)\land\neg P(y,x)\).

## 1. Normal form and finite tables

Use the paper's special normal form, Definition 1 and Lemma 1, as used for this fragment in its Theorem 9, equation (14). We allow the harmless addition of universal or existential unary conditions. The input is thus
\[
  (\forall x\forall y\,\psi_0(x,y))\;\wedge\;
  \bigwedge_{i=1}^{m}\forall x\left(A_i(x)\ \to\
        \exists y\,(x\parallel_P y\land\psi_i(x,y))\right)
  \tag{1}
\]
together with these unary conditions. The displayed matrices are quantifier-free; \(A_i\) has only \(x\) free. We need no extra restriction on the quantifier-free \(\psi_i\).

For completeness, the needed preservation of witness guards can also be seen directly. In negation normal form, replace quantified subformulas from the inside out. For a quantified subformula with one free variable use a fresh unary name \(B(x)\) and require only the implication from \(B(x)\) to its quantified matrix with earlier subformulas replaced by names. A universal quantifier gives a clause \(\forall x\forall y\); a nonvacuous existential quantifier whose body has both variables keeps the incomparability guard and gives a clause in (1). Vacuous quantification can be deleted because the domain is nonempty. For a quantified subformula with no free variables, guess a Boolean truth flag; if the flag is true, require its replaced body with its quantifier, now a universal or existential unary condition. Keep only guesses for which the fully replaced sentence is true. All occurrences being replaced are positive, since the input is in negation normal form. By induction, a true name or flag implies the original subformula; for the other direction, a model of the original input yields names and flags giving the exact subformula truth values. This is an effective equisatisfiable reduction and keeps the guard on every two-variable existential witness.

A **base color** records the truth values of the unary predicates and of each diagonal atom \(R(x,x)\) for an undistinguished binary \(R\). Let \(C\) be the finite set of all such colors. On a pair of distinct base points \(x,y\), all atomic truth values are specified by their two colors, their order status \(t\in\{<,>,\parallel\}\), and a bit vector \(v\) giving \(R(x,y)\) and \(R(y,x)\) for every \(R\). Call \(v\) *allowed* for \(c(x),c(y),t\) if the resulting two-variable truth table makes \(\psi_0(x,y)\) and \(\psi_0(y,x)\) true. Call it *allowed for request \(i\)* if it is allowed and also makes \(\psi_i(x,y)\) true. These are finite truth tables. Interchanging both points reverses the order status and swaps the two bits for each \(R\); ordinary allowedness is invariant under this simultaneous reversal.

Define \(M(\alpha,\beta)\) to hold when the allowed table for colors \(\alpha,\beta\) has **no** entry of status \(\parallel\). It is symmetric and computable; loops are possible.

## 2. The ordered base and its first-order requirements

In a linearly ordered base \((L,\prec)\), colored by \(C\), define
\[
   E(x,y)\iff x\prec y\land M(c(x),c(y)),
   \qquad Q=E^+ .
   \tag{2}
\]
The color predicates must partition the nonempty base. The relation \(Q\) is always a strict partial order. It has an effective first-order definition over the linearly ordered base. Indeed, if
\(x=x_0 E x_1 E\cdots E x_\ell=y\) is a shortest positive path, the colors of \(x_0,\ldots,x_{\ell-1}\) are distinct. If \(c(x_i)=c(x_j)\) for \(i<j<\ell\), then \(x_i\prec x_{j+1}\) and \(M(c(x_i),c(x_{j+1}))\), so \(x_i E x_{j+1}\) shortens the path. It follows that
\[
                 Q=\bigcup_{k=1}^{|C|} E^k .
   \tag{3}
\]
Each path-length test is first-order using a finite tuple of intermediate points. In (2) **only the base colors** enter \(M\); the auxiliary labels below do not affect it.

Enumerate finitely many guesses specifying, for each base color, whether it is absent, has exactly one point, or has at least two points. A point of a singleton color is called *royal* and has a uniquely defined name \(r_\alpha\) in the base, specified by the formula for its color \(\alpha\). Equivalently existentially bind one variable \(r_\alpha\) with the condition \(c(r_\alpha)=\alpha\land \forall z(c(z)=\alpha\to z=r_\alpha)\).

For each royal name \(r\) and undistinguished binary \(R\), add two unary predicates on nonroyal points to record \(R(x,r)\) and \(R(r,x)\), respectively. For each unordered pair of distinct royal names, guess a finite vector of both directions for all undistinguished binary predicates, using a fixed enumeration of royal colors to specify which direction is first. Thus for each **ordered** pair \(x,y\) with at least one royal endpoint and \(x\ne y\), there is an unambiguous recorded vector: read the unary predicates at the nonroyal point, swapping directions when needed, or read the finite guessed table. The reverse ordered pair always reads the reversed vector.

Require all of the following in the colored linear order.

1. The chosen cardinality conditions on the color classes hold, and diagonal \(\psi_0(x,x)\) holds on every base point; any additional unary conditions also hold.
2. For every distinct pair, determine its status from \(Q\). When at least one endpoint is royal, require its recorded vector to be allowed for that status. Otherwise require the allowed table to have at least one vector for that status and those colors.
3. For each \(i\) and every point \(x\) satisfying \(A_i\), there is a distinct base \(y\) with \(x\parallel_Q y\), and a vector allowed for request \(i\) on this ordered pair. If either endpoint is royal, this vector must be the recorded one. If neither endpoint is royal, it is enough that the table has such an entry.

All three conditions are first-order in \(\prec\) and finitely many unary predicates. In particular, existence of a vector in a finite table is a finite disjunction over bits and colors, not second-order quantification over a binary relation. The recorded-vector tests likewise use finite disjunctions, comparisons with the finitely many \(r_\alpha\), and unary tag tests. Use (3) whenever \(Q\) appears.

## 3. From a poset model to an ordered base

Let \(A\) be a nonempty poset model of (1) and choose a linear extension \(\prec\) of its distinguished order \(P^A\). Use the same domain, base colors, and actual singleton or larger status of each color. If \(E(x,y)\) holds, the pair was comparable in \(A\): otherwise its actual original vector would make the incomparable table nonempty. The orientation of \(E\) agrees with \(P^A\) by the choice of \(\prec\). Thus \(E\subseteq P^A\), and \(Q\subseteq P^A\) by transitivity.

Retain the original pair vector on every pair whose order status did not change. A pair whose status changed is now incomparable. Its colors are not in \(M\), since an \(M\)-pair is comparable in \(Q\) via \(E\); hence there exists an allowed incomparable vector. Use any such vector on that unordered pair, and its reversal for the other argument order. Now use these vectors for the royal records. This supplies the diagonal, pair admissibility, and unary conditions. Every original witness remains incomparable, and its vector was kept unchanged. So all ordered-base conditions hold.

## 4. From an ordered base to a poset model

Let an ordered base meeting the conditions be given. Put \(s=\max(1,m)\). Replace each nonroyal point \(x\) by copies
\[
          x_{\ell,j}\quad(\ell\in\mathbb Z/3\mathbb Z,\quad
                           1\le j\le s).
\]
A royal point keeps just one copy. Every copy inherits its base color, including every undistinguished diagonal bit.

Use \(Q\) on distinct blocks: every copy of \(x\) is below every copy of \(y\) iff \(Q(x,y)\). Inside a nonroyal block of color \(\alpha\), choose either a finite chain or an antichain, as follows. The color class has at least two distinct base points, so condition 2 supplies some allowed vector for a distinct pair of color \(\alpha,\alpha\). If it has incomparable status choose an antichain; if comparable use a chain, reversing that vector if necessary so it applies to an increasing pair. Fix an enumeration of the \(3s\) copies and use the chosen allowed pattern on increasing pairs in that enumeration, with reverse bits on the reverse pairs. This is possible also for the antichain, where the enumeration serves only to select the argument order. Royal blocks have no internal distinct pairs.

The resulting strict order is the lexicographic sum over \(Q\) of these finite strict orders. It is irreflexive. For transitivity if all three block indices agree, use the internal strict order; if the first two or last two agree, use the other cross-block strict comparison; if both consecutive pairs cross blocks, use transitivity of \(Q\). In the latter case the endpoint blocks cannot agree because \(Q\) is irreflexive.

Between distinct blocks with at least one royal endpoint, use their recorded pair vector for all pairs of copies. These choices already satisfy \(\psi_0\). For each base point \(x\) and applicable request \(i\), choose one distinct witness base \(y_i(x)\) and a witnessing allowed vector according to condition 3. If \(x\) or \(y_i(x)\) is royal, the chosen vector is exactly the recorded one. Thus every copy of \(x\) has a valid witness in that target block, independent of other requests.

If neither point is royal, prescribe the chosen vector for each pair
\[
      \big(x_{\ell,j}, (y_i(x))_{\ell+1,i}\big)
              \qquad (\ell\in\mathbb Z/3\mathbb Z,\ 1\le j\le s).
  \tag{4}
\]
The base blocks are distinct, and they are incomparable in \(Q\), so the prescribed status is the right one. No unordered pair is prescribed inconsistently. In the same direction a repeated pair would have the same exact source copy and target slot \(i\), hence would be the same request with its already chosen target and vector. Opposite directions cannot both occur: each prescription increments the layer by one, and two increments do not return to the original layer modulo three. The pairs in (4) have no royal endpoint and are not internal to a block, so they do not conflict with the earlier choices. Every other cross-block pair can receive any allowed vector from condition 2, setting reverse bits accordingly.

This fills the whole binary structure, verifies \(\psi_0\) on the diagonal and both argument orders of every distinct pair, supplies every request for every copy, and preserves all additional unary conditions. It is therefore a model of (1).

## 5. Decision procedure and attribution

The construction gives finitely many effectively computed first-order sentences over strict linear orders with unary labels. The original sentence has a model iff one of these has a nonempty linearly ordered model. When such a sentence has a model, downward Löwenheim–Skolem gives a countable one (apply it to the first-order sentence with named unary predicates and the linear-order axioms). Thus existentially quantifying all unary labels, one can decide satisfiability by testing whether the negation is valid in all countable linear orders. This is Rabin's decidable monadic second-order theory of countable linear orders ([1968 announcement](https://doi.org/10.1090/S0002-9904-1968-12122-6), Theorem 2.1; [1969 full paper](https://doi.org/10.1090/S0002-9947-1969-0246760-1)).

The use of royal types and three cyclic layers follows the familiar two-variable logic method of Grädel–Kolaitis–Vardi ([1997](https://doi.org/10.2307/421196)), also used in Marzec–Tendera's Theorem 9. What gives the decision procedure here is the reduction of the order itself to bounded reachability in a single colored linear extension, followed by an entirely monadic test for the possible remaining pair assignments. It is essential that the witnesses must be incomparable: arbitrary existential comparable witnesses need not survive the initial deletion of noncompulsory comparisons.
