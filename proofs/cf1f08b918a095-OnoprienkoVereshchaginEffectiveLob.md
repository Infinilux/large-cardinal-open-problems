# Effective Löb is not recovered from provability-only axioms

**Status:** Complete paper proofs for items 2 and 3 under the stated calculus, pending independent external review.

This addresses [Onoprienko–Vereshchagin, arXiv:2611.18300v1, §8,
items 2 and 3](https://arxiv.org/html/2611.18300v1#S8). Their two-sorted
language has Boolean propositions \(A,B,\ldots\), intuitionistic problems
\(\varphi,\psi,\ldots\), and two type changes \({!}A\) and
\({?}\varphi\). Put \(\square A={?}{!}A\). Their schemes are
\[
\begin{aligned}
 \mathrm{(A5)}&\quad \sigma\to {!}{?}\sigma
                  &&(\sigma\text{ a }\Sigma\text{-problem}),\\
 \mathrm{(A6)}&\quad {!}(\square A\supset A)\to {!}A.
\end{aligned}
\]
A \(\Sigma\)-problem is generated from \(\varnothing\) and the atoms
\({!}A\) by intuitionistic conjunction and disjunction. Write
(A5□) for \({?}\sigma\supset\square({?}\sigma)\), and (A6□) for
\(\square(\square A\supset A)\supset\square A\). The atomic (A5)
is \({!}A\to {!}\square A\), and the atomic (A5□) is ordinary modal 4.

**Theorem.** Over the internal calculus with (A5),(A6) omitted and
(A1)–(A4),(A7) retained, with both Modus Ponens rules and both sort-changing
rules:

1. Adding (A5□) and (A6□) does not suffice to derive either of the two
   effective schemes (already atomic (A5) fails). Adding (A6) itself
   suffices to derive (A5), while adding (A5) and (A6□) suffices to
   derive (A6).
2. Even over the base extended by **both** (A5□) and (A6□), a fixed-point
   premise \({!}(P\equiv(\square P\supset S))\) does not imply the
   corresponding instance \({!}(\square S\supset S)\to {!}S\) of (A6).
   In particular this is a negative answer to the derivability question
   in §8(3) over the weaker base there.

Here (A1),(A2) are the classical and intuitionistic tautology schemes,
(A3) is \({!}(A\supset B)\to({!}A\to {!}B)\), (A4) makes \(?\) Boolean on
problem connectives, and (A7) is double-negation elimination on
\(\Sigma\)-problems. AtoP denotes the rule from \(A\) to \({!}A\);
PtoA denotes the rule from \(\varphi\) to \({?}\varphi\).

## 1. The proofs about strengthening the axioms

We use a basic transfer: any theorem \(U\supset V\) on the proposition
side gives a theorem \({!}U\to {!}V\) by AtoP and (A3).
Similarly, from \({!}U\) and \({!}V\) one can derive \({!}(U\land V)\)
by AtoP on the standard conjunction tautology and two applications
of (A3).

Suppose first that (A6) is present. Put \(B=A\land\square A\).
The tautology \(B\supset A\) and propositional modal K (from (A3)
using PtoA and (A4)) give \(\square B\supset\square A\).
Consequently the proposition \(A\supset(\square B\supset B)\)
is a theorem. Transferring its implication gives
\({!}A\to {!}(\square B\supset B)\). Apply (A6) at \(B\) and then
transfer \(B\supset\square A\); the result is \({!}A\to {!}\square A\).

This atomic (A5) implies all of (A5) by formula induction.
The case \(\varnothing\) is immediate. For conjunction, use the
induction hypotheses, combine the two conclusions by the
conjunction transfer, and transfer the right-to-left direction
of (A4b). For disjunction, each disjunct separately implies the
proof of the classical disjunction of its two \(?\)-images by
the induction hypothesis and a transferred tautology; combine
the cases inside IPC and transfer the right-to-left direction
of (A4c).

Conversely suppose (A5) and (A6□) are present, and put
\(Q=\square A\supset A\). The atomic (A5) sends \({!}Q\) to \({!}\square Q\).
The transfer of the modal Löb theorem \(\square Q\supset\square A\)
then gives \({!}\square A\). Together with \({!}Q\), (A3) yields
\({!}A\). This proves the effective Löb implication from (A5)
and (A6□). All these implications between problems can equivalently
be written as Hilbert proofs using only MP with the antecedent
as a problem hypothesis and then the ordinary deduction lemma.

## 2. The three-index countermodel

Use the modal indices \(i,j,k\) with the single arrow \(jRk\).
At each index put a one-point intuitionistic frame with marked
point \(p_i,p_j,p_k\), respectively, except that at \(i\) add a
second incomparable point \(c\). Thus **all** points of all
problem frames are maximal. Problem forcing at each of these
points is Boolean for the internal connectives. Use arbitrary
primitive valuations. At each index \(t\), set
\[
t\models {?}\varphi \ \Longleftrightarrow\ (t,p_t)\Vdash\varphi.
\]
Interpret \({!}A\) at a problem point \((t,w)\) as universal truth
of \(A\) on a set \(S_t(w)\). Put \(S_t(p_t)=R(t)\) at every marked
point, but put \(S_i(c)=\{j\}\). Thus at the extra point the set
of indices consulted is not closed under the arrow \(jRk\).

Truth in this argument means truth at all indices for a proposition,
or at all problem points for a problem, under the evaluation in
question. All valuation choices are allowed. This interpretation
verifies all axioms of the weakened base as follows.

* (A1),(A2) hold by their respective connective clauses. For (A3)
  truth of \(A\supset B\) and of \(A\) throughout any
  \(S_t(w)\) implies truth of \(B\) there; at each point the internal
  implications are Boolean. (A4) holds because \(?\) reads the
  Boolean evaluation at a marked maximal point.
* (A7) holds for every problem, since internal negation at every
  point is classical.
* Both MP rules preserve truth. If \(A\) is true at every index,
  \({!}A\) is true throughout every problem frame, and if a problem
  is true at all its points then its \(?\)-image is true at all
  indices. Thus both sort-changing rules preserve truth. This
  argument is pointwise in the valuation and can be used also
  when a fixed hypothesis is true globally in a chosen valuation.
* At the proposition sort, \(\square\) is exactly the box for \(R\).
  Therefore (A6□) holds (the relation is finite, transitive and
  irreflexive). For (A5□) the \(?\)-value of a \(\Sigma\)-problem
  is a positive combination using conjunction and disjunction
  of \(\bot\) and formulas \(\square B\), by (A4). Truth of each
  of these positive combinations is preserved along \(R\) by
  transitivity. This verifies **all** the displayed (A5□) instances,
  not just ordinary 4.

Assign \(A(j)=1,A(k)=0\) to see that \({!}A\) is true at \((i,c)\)
but \({!}\square A\) is false there. This refutes the atomic (A5).
With a different valuation \(A(j)=A(k)=0\),
\(\square A\) is false at \(j\); hence \({!}(\square A\supset A)\)
is true at \((i,c)\), but \({!}A\) is false there. This refutes (A6).
It follows that replacing both schemes by their provability-only
versions does not recover either scheme.

## 3. Adding the fixed-point premise

Use the same frame and put \(S(j)=S(k)=0\) for the proposition \(S\).
Set \(P(k)=0,P(j)=1\), and give \(P(i)\) the same truth value as \(S(i)\).
Then the proposition \(P\equiv(\square P\supset S)\) is true at
**all three indices**: at the two terminal indices its right side
is \(S\), and at \(j\) its right side is true since \(P(k)=0\).
Its \({!}\)-image is therefore true at every problem point, as
required for the given premise. Nevertheless
\({!}(\square S\supset S)\to {!}S\) is false at \((i,c)\):
the sole consulted index \(j\) satisfies \(\square S\supset S\)
but not \(S\). Global truth preservation of the proof rules,
even in this fixed valuation with the premise, establishes
nonderivability of that instance.

The source formulates the fixed-point input as a premise for the
given \(P,S\), not as an axiom saying that arbitrary pairs \(P,S\)
are fixed points. The valuation handles exactly the given premise.
The result does not assert anything about an arithmetic fixed-point
rule with additional transformation data or a different translation.

## Source and scope

Anastasia Onoprienko and Nikolay Vereshchagin, *Arithmetical and
set-theoretic semantics of the logic of problems and propositions*,
[arXiv:2611.18300v1](https://arxiv.org/abs/2611.18300), Definition 8,
Theorem 42, §8 items 2 and 3, Appendix D. The authors already prove
the forward passage from (A5),(A6) to their \(\square\)-versions and
the positive derivation of effective Löb using the fixed point **with**
(A5). The transfer and countermodel above assess the converses and
necessity. Their negative example in the parenthesis of §8(3)
concerns a different external-base question and does not give the
internal fixed-point separation proved here. This is a calculus
result, not a counterexample to Löb's theorem for arithmetic.
The latest listing on 29 December 2026 UTC showed v1; targeted
public primary-source queries and direct repository main snapshot
51aba8d3 showed no duplicate.
