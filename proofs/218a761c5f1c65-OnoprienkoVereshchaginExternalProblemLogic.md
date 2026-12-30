# The external problem calculus: conservativity and independence

**Status:** Complete paper proofs for items 6 and 7, pending independent external review. Item 8 is a source-derived observation with an additional model.

In [Onoprienko–Vereshchagin, arXiv:2611.18300v1, §8, items 6–8](https://arxiv.org/html/2611.18300v1#S8),
the external calculus \(\mathrm{HC}\mathrm E\) has all theorems of
\(\mathrm{HC}\mathrm I\) as axioms, together with
\[
\mathrm{(A8)}\quad \square A\supset A,\qquad
\mathrm{(A9)}\quad {!}{?}\varphi\to\neg\neg\varphi.
\]
It uses Modus Ponens on each sort and the rule from \(\varphi\) to
\({?}\varphi\), but not the rule from \(A\) to \({!}A\). Here \(\square A\)
abbreviates \({?}{!}A\); \(A,B\) are propositions, \(\varphi,\psi\) are
problems, and \(\neg\) denotes intuitionistic negation in problem formulas.
A \(\Sigma\)-problem is built from \(\varnothing\) and problems \({!}A\)
using conjunction and disjunction.

**Results.**

1. The modality-free theorem-problems of \(\mathrm{HC}\mathrm E\) are
   exactly IPC (item 6).
2. The scheme \(\mathrm{(A7)}\), double-negation elimination for
   \(\Sigma\)-problems, is independent in \(\mathrm{HC}\mathrm E\)
   (item 7). In fact its single-\({!}\) part is not derivable when all
   of (A7) is omitted. Its disjunctive part is still not derivable if
   all its single-\({!}\) and conjunction-only cases are retained.
3. For completeness, \(\mathrm{(A9)}\) is not derivable from the
   \(\mathrm{HC}\mathrm I\) theorems and (A8) using the
   \(\mathrm{HC}\mathrm E\) rules (item 8). This last direction is
   already a short consequence of the paper's own syntactic separation
   and its Proposition 11(2); we also obtain a direct model.

These are results about derivability in the specified calculi. In
particular, the first result does not claim anything new about the
modality-free *validities* in the arithmetical semantics \(\mathsf E\).

## 1. A single semantic construction

Use a transitive, conversely well-founded relation \(R\) on a set of
indices \(I\). In particular every nonempty subset of \(I\) has an
\(R\)-terminal element relative to that subset. At each \(i\in I\)
put a nonempty finite intuitionistic Kripke frame \(P_i\), with a
marked maximal point \(p_i\). Propositions have Boolean values at
\(i\), while problems use usual intuitionistic forcing inside \(P_i\)
(in particular implication checks only points above the current point
in that same frame). The problem constant \(\varnothing\) is nowhere
forced and the proposition constant \(\bot\) is false. Primitive
problem valuations on each frame are upward closed.

For \(w\in P_i\) choose a set of indices \(S_i(w)\) satisfying:

* if \(w\le v\) inside \(P_i\), then \(S_i(v)\subseteq S_i(w)\);
* each \(S_i(w)\) is \(R\)-closed toward successors: \(j\in S_i(w)\)
  and \(jRk\) imply \(k\in S_i(w)\);
* \(S_i(p_i)=R(i)=\{j:iRj\}\).

Define the two sort changes by
\[
\begin{aligned}
   (i,w)\Vdash {!}A
     &\quad\Longleftrightarrow\quad
          (\forall j\in S_i(w))\ j\models A,\\
   i\models {?}\varphi
     &\quad\Longleftrightarrow\quad
          (i,p_i)\Vdash\varphi.
\end{aligned}
\]
These are simultaneous recursions on proper subformulas. Problem
forcing is persistent by the first property of \(S_i\).
At \(i\), \(\square\) is exactly the ordinary box of \(R\).

Here **global** truth means truth at every index, and at every
point of its frame for a problem. These models validate globally
(A1)–(A6) and the three internal rules:

* (A1) and (A2) hold by the respective Boolean and intuitionistic
  connectives. (A3) holds since pointwise truth of \(A\supset B\)
  and \(A\) throughout \(S_i(w)\) implies truth of \(B\) throughout it.
  For nested problem implications, check this at each point in their
  Kripke clauses.
* (A4a)–(A4d) hold because forcing at the maximal point \(p_i\) is
  Boolean for all the problem connectives, and does not force
  \(\varnothing\).
* For (A5) let a \(\Sigma\)-problem \(\sigma\) be true at \((i,w)\).
  For any \(j\in S_i(w)\), \(R(j)\subseteq S_i(w)\). Therefore any
  atomic generator \({!}A\) true at \((i,w)\) is true at \((j,p_j)\).
  Induction along conjunctions and disjunctions gives
  \((j,p_j)\Vdash\sigma\). Thus \((i,w)\Vdash {!}{?}\sigma\);
  applying the argument at every point verifies the intuitionistic
  implication in (A5).
* For (A6), suppose \((i,w)\Vdash {!}(\square A\supset A)\). If any
  \(j\in S_i(w)\) falsifies \(A\), choose a relatively \(R\)-terminal
  such \(j\). All its \(R\)-successors belong to \(S_i(w)\) and
  satisfy \(A\), so \(j\models\square A\) but \(j\not\models A\).
  This contradicts the premise. Thus \((i,w)\Vdash {!}A\).
* Both Modus Ponens rules preserve global truth. Truth of \(A\) at
  all indices yields truth of \({!}A\) everywhere. Truth of
  \(\varphi\) everywhere gives truth of \({?}\varphi\) at every index.

When \(S_i(w)=R(i)\) throughout a copy, every \(\Sigma\)-problem is
either true at all its points or false at all its points, so (A7)
holds there. In using \(\mathrm{HC}\mathrm E\) we designate a single
index \(o\). **Designated truth** means truth just at \(o\) for a
proposition, or at all points of \(P_o\) for a problem. Both MP
rules and the rule from \(\varphi\) to \({?}\varphi\) preserve designated
truth. There is no requirement that the rule from \(A\) to \({!}A\)
preserve designated truth. Thus one can check the internal theorems
by global truth, and (A8),(A9) and the external rules by designated
truth only. This is essential to avoid the incompatibility described
in the authors' Remark 16.

## 2. Stabilization at a top index

Take finite levels \(n=0,1,\ldots\) and an additional top level
\(\omega\), with \(R\) connecting each index to all strictly lower
levels. Each level has the same nonempty set \(M\) of tags; a tag is
a chosen maximal point of a fixed finite frame \(P\). Each index
has a copy of \(P\) whose marked point is its tag. Primitive
valuations on \(P\) and primitive proposition valuations repeat
across levels (they may be allowed to depend on the tag).
When establishing full profile stabilization, use \(S_i(w)=R(i)\)
throughout every copy. Put \(d(!A)=d(A)+1\), put \(d(?\varphi)=d(\varphi)\),
and otherwise take the maximum of the immediate subformula depths,
with atoms of depth zero. For either sort, the value of any
formula of depth \(d\) at any fixed tag (and any fixed point of its
copy in the problem sort) is constant on all levels \(h\ge d\),
including \(\omega\).

Indeed, the Boolean or intuitionistic connectives are evaluated
on the same repeated values and the rule for \(?\) uses the same
marked point. In the only depth-increasing case \({!}A\),
every lower level \(k\ge d(A)\) repeats the profile at level \(d(A)\);
hence for \(h>d(A)\) there is a falsifying lower index iff there is
one already by level \(d(A)\). The argument also proves stabilization
if just the marked evaluations are compared: intuitionistic
connectives at a maximal point are Boolean, so those evaluations
only consult others at the marked points of the \(R\)-successors.
In particular changing \(S_i(w)\) at a nonmarked point below the
mark never affects any proposition value (or problem evaluation
at the mark).

We will also use the elementary finite-frame fact
\[
 w\Vdash\neg\neg\varphi
 \quad\Longleftrightarrow\quad
 \text{every maximal point above }w\text{ forces }\varphi.
\tag{*}
\]
A maximal counterexample forces \(\neg\varphi\); conversely if all
maximal successors force \(\varphi\), every successor has such an
extension and cannot force \(\neg\varphi\).

## 3. Conservativity (item 6)

Take an arbitrary finite Kripke countermodel to a non-IPC problem
formula, in a frame \(P\). In §2 let \(M\) be **all** maximal points
of \(P\). Use identical primitive problem valuations on \(P\) for
every tag and level. Use any fixed primitive proposition valuation
repeated across levels. With \(S_i(w)=R(i)\), the whole model
validates \(\mathrm{HC}\mathrm I\). Problem forcing inside each level
is independent of the tag: the valuations of atoms agree, and the
evaluation of \({!}A\) consults exactly the same lower indices for
all the tags at that level. Choose any one top copy as designated.

For (A8), if \(\square A\) holds at the designated index, \(A\)
holds at every finite index of the designated tag, hence at
the top by stabilization. For (A9), if \({!}{?}\varphi\) holds
in the top copy, the proposition \({?}\varphi\) holds at every
finite level at every tag. By stabilization each tagged maximal
point in its own top copy forces \(\varphi\). By tag-independence
all maximal points in the designated top copy force \(\varphi\).
By (*) the conclusion \(\neg\neg\varphi\) holds throughout that
copy. Thus each instance of (A8),(A9) has designated truth.
Both kinds of external rules preserve that truth. The original
modality-free IPC counterexample remains false at the corresponding
point of the designated copy. The converse inclusion is immediate
from (A2). This establishes the exact conservativity claim.

## 4. Independence of (A7) (item 7)

By \(\mathrm{HC}\mathrm I^{-7}\) here we mean the internal calculus
with just (A7) removed; in particular (A6) is kept. Its external
version has all of its theorems as axioms, (A8),(A9), and the same
external rules. Our global soundness argument applies to
\(\mathrm{HC}\mathrm I^{-7}\).

**The single-\({!}\) part.** Use a one-tag chain of copies \(a<b\)
marked \(b\), at all finite levels and the top. Add a distinct
\(R\)-isolated index \(j\), and replace \(S_o(a)\) at the top by
\(R(o)\cup\{j\}\); all other \(S_i(w)\) remain \(R(i)\).
All three conditions of §1 hold. At marked points of the chain
stabilization is unaffected by this change. Thus (A8) is designated
true. If \({!}{?}\varphi\) is true at a top point, by persistence
it is true at \(b\), so all its finite-level marked copies force
\(\varphi\); the top \(b\) therefore forces \(\varphi\). There
is only one maximal point, hence \(\neg\neg\varphi\) holds at
the given point by (*), proving (A9) at the top.

Let \(C\) be a primitive proposition true at every chain index and
false at \(j\). Then \({!}C\) at the top holds just at \(b\), so
\[
       \neg\neg {!}C\to {!}C
\]
is false at \(a\). This (A7) instance is not derivable in the
indicated external calculus without (A7).

**Disjunction is not redundant even over all atomic cases.** Now
use the finite frame with root \(a\) and two incomparable maxima
\(p,q\). Take two parallel chains of copies indexed by \(n<\omega\),
one always marked \(p\), the other always \(q\). Each index relates
to strictly lower levels *of its own chain*. There is one top index
\(o\), marked \(p\), with \(R(o)\) equal to the entire \(p\)-chain.
At lower levels \(S_i(w)=R(i)\) throughout. In the top copy set
\[
 S_o(p)=\text{\(p\)-chain},\quad S_o(q)=\text{\(q\)-chain},\quad
 S_o(a)=S_o(p)\cup S_o(q).
\]
Again the three conditions of §1 hold. All the single-\({!}\)
instances of (A7) hold globally: in the top copy \({!}C\) is true
at \(a\) iff it is true at both maxima, and use (*) there.
Conjunction-only \(\Sigma\)-instances follow as well since
double negation commutes with finite conjunction in IPC, and
\(\varnothing\) is stable.

Use equal primitive problem valuations in all copies and constant
primitive proposition valuations within each chain. Copy the
\(p\)-chain proposition valuations at the designated index.
The top marked evaluation at \(p\) is the stabilized endpoint
of the \(p\)-chain, so (A8) is designated true. At \(q\), problem
forcing is Boolean and for each \({!}A\) it tests precisely all
finite marked \(q\)-chain values of \(A\). Since these values
stabilize and the problem valuation at \(q\) agrees with that
on the \(q\)-chain, every problem formula at the top \(q\) has
the stabilized truth value of its \(q\)-chain marked evaluations.
This also follows by adding a hypothetical top indexed by the
\(q\)-chain, with the matching valuation and tag; its marked
evaluations agree with the actual top at \(q\) by induction,
because at maxima the internal connectives are Boolean and
\({!}A\) tests only the lower \(q\)-chain. Therefore if
\({!}{?}\varphi\) is true at a top maximal point, \(\varphi\) is
true there. If the antecedent is true at \(a\), it is true at
both maxima by persistence. In all cases (*) yields (A9).

Choose primitive propositions \(A,B\) with \(A\) true throughout
the \(p\)-chain and false throughout the \(q\)-chain, and \(B\)
the reverse. Then \({!}A\) holds just at \(p\) and \({!}B\) just at
\(q\) in the top copy. The disjunction holds at both maxima
but not at \(a\); by (*) its double-negation elimination fails
at \(a\). This gives the claimed stronger independence. The
global soundness argument includes all the extra (A7) instances
retained here, so their internal closure under (AtoP) also
causes no issue.

**Exact positive-form frontier.** With all single-\({!}\) cases of
(A7) retained, consider a stability schema for a fixed positive
expression \(F(!A_1,\ldots,!A_n)\) using only \(\varnothing,\land,\lor\)
(and optionally truth). It is derivable exactly when the monotone
Boolean function \(f\) represented by \(F\) preserves binary meets.
If not, there are Boolean vectors \(u,v\) with
\(f(u)=f(v)=1\) and \(f(u\land v)=0\). Interpret the distinct
primitive propositions substituted for the \(A_i\) by these two
vectors on the respective chains. The resulting problems \(!A_i\)
have vectors \(u,v\) at the maxima and \(u\land v\) at \(a\).
Hence the proposed stability fails by (*). Conversely, preservation
of meets means the set of true inputs is either empty or an
upward-closed filter in the finite Boolean lattice, so \(f\)
is constant false or a conjunction of some variables (the empty
conjunction is constant true). Positive distributive normal
form in IPC gives this same identity for \(F\): write the formula
as a disjunction of monomials, absorb the monomials whose variable
sets contain a strictly smaller one, and use their inclusion-minimal
variable sets, which are exactly the minimal true Boolean inputs.
Thus the single-\({!}\) instances, the stability of falsehood and
truth, and the preservation of stability by conjunction suffice.

## 5. Item 8 and scope

Syntactically, adding only (A8) to the \(\mathrm{HC}\mathrm I\) theorems,
and using the external rules, gives no new theorem-problems.
In such a derivation, an added (A8) line is a proposition, and
the only rule producing a problem is MP on two problems.
Thus induction on the derivation puts every theorem-problem back
in \(\mathrm{HC}\mathrm I\), as already indicated in §8(7).
Proposition 11(2) and internal soundness say that, for example,
\({!}{?}\varnothing\to\neg\neg\varnothing\) is not an internal theorem.
This proves the independence in item 8 directly from the source.

The models also provide another direct witness: take §2 with just
one tag \(p\) in a frame with two distinct maximal points \(p,q\),
and \(S_i(w)=R(i)\). Full (A7) holds globally and (A8) at the top
by stabilization. A primitive problem \(\alpha\) true at \(p\) but
false at \(q\) has \({!}{?}\alpha\) true at every top point, whereas
\(\neg\neg\alpha\) is false at \(q\). So (A9) fails at the designated copy.

Source: Anastasia Onoprienko and Nikolay Vereshchagin, *Arithmetical
and set-theoretic semantics of the logic of problems and propositions*,
[arXiv:2611.18300v1](https://arxiv.org/abs/2611.18300), §5.6 Table 1,
Definitions 8 and 10, Remark 16, §8 items 6–8 and Appendices A–C.
Their Appendix A proves modality-free conservativity for the internal
calculus only, and Appendix C proves (A7)-independence for the internal
calculus only. The primary listing showed v1 as current on 29 December
2026 UTC; targeted public primary-source searches and direct repository
main snapshot 51aba8d3 found no duplicate of the top-layer arguments.
