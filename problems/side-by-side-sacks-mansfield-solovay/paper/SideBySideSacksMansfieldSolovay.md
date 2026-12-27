# The Mansfield–Solovay dichotomy in a side-by-side Sacks extension

**Source problem.** Jonathan Schilhan, *On \(\Sigma^1_3\) sets in the Sacks
model*, ZML 72 (2026), 211–223, DOI [10.60866/CAM.263](https://doi.org/10.60866/CAM.263),
Question 43 (p. 222); arXiv:2506.15308v1, Question 7.1 (p. 15).
It asks what becomes of the Mansfield–Solovay theorem when the iterated
Sacks extension is replaced by the side-by-side Sacks model.

**Answer.** In the countable-support product over \(L\) of any infinite
number of copies of Sacks forcing, \(\mathrm{MS}(\Pi^1_2)\) already
fails. Consequently \(\mathrm{MS}(\Sigma^1_3)\) fails, in contrast to
the uncountable-cofinality iteration in the source. In fact the
projective levels for which \(\mathrm{MS}\) holds are exactly
\(\Sigma^1_1,\Pi^1_1,\Delta^1_1,\Delta^1_2,\Sigma^1_2\). The proof
combines the coordinate-deletion criterion of Notaro with the
Groszek–Slaman perfect-set basis theorem; the necessary countable
covering hypothesis of the latter is verified explicitly.

This is a paper proof using established theorems, not a Lean proof.
It addresses the author's real-parameter version of \(\mathrm{MS}\),
not a parameter-free variant. The theorem below is a consequence of
two earlier results and we credit both rather than claiming their
underlying forcing constructions are new.

## 1. Exact formulation

Definition 1 of the published source (Definition 1.1 of v1) quantifies
over every real \(r\) and all \(A\) in the parameterized pointclass
\(\Gamma(r)\). The asserted dichotomy is

\[
 A\subseteq L[r]\quad\text{or}\quad A\text{ contains a nonempty perfect
 subset in the ambient model.}
\]

The pointclass \(\Gamma(r)\) consists of the \(r\)-sections of
\(\Gamma\)-relations, so the definition permits a real parameter even
when \(\Gamma\) is written in lightface notation.

Let \(\kappa\) be an infinite cardinal of \(L\), let \(\mathbb S\) be Sacks
forcing in \(L\), and put

\[
 \mathbb P=\prod_{\alpha<\kappa}^{\mathrm{cs}}\mathbb S.
\]

Every coordinate here is the **ground-model** Sacks forcing. This is
the countable-support product, not an iteration which recomputes the
perfect-tree forcing at successor stages. Let \(G\subseteq\mathbb P\)
be \(L\)-generic, let \(N=L[G]\), and let \(s_\alpha\in2^\omega\) denote
the coordinate reals. For a ground-model \(I\subseteq\kappa\), write
\(G_I\) for the restriction to the complete factor \(\mathbb P_I\).
Work in \(N\).

**Theorem.** For every such \(\kappa\),

\[
 N\models\neg\mathrm{MS}(\Pi^1_2).
\]

We state this for infinite products exactly as in Notaro's coordinate
criterion and the side-by-side model in the question.

## 2. The exact omitted-coordinate set

Fix distinct coordinates \(0,1<\kappa\), set \(r=s_0\), and let

\[
 M=L[G_{\kappa\setminus\{0\}}].
\]

The relation \(r\in L[x]\) on pairs of real variables \((r,x)\) is
uniformly \(\Sigma^1_2\). To recall why, a real in \(L[x]\) appears at
some countable stage of the hierarchy of \(L[x]\), below
\(\omega_1^{L[x]}\leq\omega_1^N\). One may existentially quantify a real
coding a countable constructible hierarchy with parameter \(x\),
together with an element representing \(r\). The explicit
level-by-level construction, coded truth tables for first-order
definability at successor levels, and representation of the two
real parameters are arithmetic checks on the code. Well-foundedness
of its membership and ordinal relations is \(\Pi^1_1\). Together
these give a \(\Sigma^1_2\) condition. Well-foundedness and the
construction clauses ensure that the transitive collapse really
is an initial part of \(L[x]\); hence the converse holds as well.

Define in \(N\)

\[
 A=\{x\in\omega^\omega:r\notin L[x]\}.
\]

Consequently \(A\in\Pi^1_2(r)\), with precisely the allowed parameter
\(r\). The use of Baire rather than Cantor reals does not change
constructibility degrees: the standard recursive coding of Baire
reals by binary reals and its recursive inverse on the image preserve
\(L[x]\).

We now apply Lorenzo Notaro, *Constructibility real degrees in the
side-by-side Sacks model*, arXiv:2504.04902v2 (6 February 2026),
Corollary 10 (p. 7). In the same countable-support product, for
any coordinate \(\alpha\), condition \(p\), and real name \(\dot x\),
the first two equivalent clauses of that corollary are

\[
 \begin{split}
 p&\Vdash s_\alpha\notin L[\dot x],\\
 p&\Vdash \dot x\in L[\dot G_{\kappa\setminus\{\alpha\}}].
 \end{split}
\]
These apply to arbitrary \(p\), so the forcing truth lemma gives
the following equivalence for each real \(x\) in the actual generic
extension:

\[
 r\notin L[x]\iff x\in M.
\]

In particular, our set is **exactly**

\[
 A=(\omega^\omega)^M. \tag{1}
\]

For completeness the required nonmembership of a coordinate real in
the complementary extension follows directly from the product.
Under
\(\mathbb P\cong\mathbb P_{\kappa\setminus\{\alpha\}}\times\mathbb S\),
the coordinate filter is generic for the ground-model partial order
\(\mathbb S^L\) over the complementary extension. For any candidate
old binary real \(b\), the ground-model perfect trees omitting \(b\)
form a dense set in this partial order, as one can restrict any
ground-model tree to an incompatible finite node. Thus its generic
branch is not old. This works even though \(\mathbb S^L\) is not
being assumed equal to the extension's full Sacks forcing.

In particular \(s_0\notin M\). Likewise
\(s_1\notin L[G_{\kappa\setminus\{1\}}]\), and the latter model contains
\(s_0\) and hence \(L[s_0]\). Thus \(s_1\notin L[r]\). On the other
hand \(s_1\in M\). By (1),

\[
 s_1\in A\setminus L[r]. \tag{2}
\]

## 3. Countable covering for the complementary extension

The Groszek–Slaman basis theorem for perfect sets requires more than
just the existence of a real omitted by an inner model. We verify
its hypothesis here:

\[
 \text{Each set of \(M\)-reals countable in \(N\) is covered by a
 countable set of reals belonging to \(M\).} \tag{3}
\]

First, the countable-support product \(\mathbb P\) of Sacks forcings
is proper in \(L\) (Notaro, subsection 2.2, at the beginning of p. 4,
where this property is recalled). In particular, every countable set
of ordinals in \(N\) is covered by a countable set of ordinals in
\(L\). Here is the usual direct consequence of properness. For a
name \(\dot f:\omega\to\theta\) and any condition forcing this, take
a countable elementary submodel of a sufficiently large
\(H_\chi^L\) containing the name, \(\theta\), the condition and the
forcing. A master condition extending that condition forces every
value \(\dot f(n)\) to be in the submodel: use the dense set of
conditions deciding \(\dot f(n)\), or the corresponding maximal
antichain from the submodel. Thus the range is covered by the
ground-model countable set of ordinals in the submodel. Such stronger
conditions are dense below the original condition, so a suitable
ground-model countable cover exists in the actual generic extension.
The same argument applies to finite nonempty sets by enumerating
with repetitions, and the empty set is immediate.

Write \(Q=\mathbb P_{\kappa\setminus\{0\}}\) and
\(H=G_{\kappa\setminus\{0\}}\), so \(M=L[H]\).
In \(L\), fix a well-order
\(\langle\tau_\xi:\xi<\theta\rangle\) of the **set** of all nice
\(Q\)-names for subsets of \(\omega\). Such names are coded by
subsets of \(\omega\times Q\), so there is only a set of them;
the forcing theorem with nice names guarantees that evaluations
include all binary reals in \(M\). If desired, a Baire real can
instead be represented by a binary code for its graph.

Let \(B\subseteq (2^\omega)^M\) be countable in \(N\).
In \(N\), for each \(b\in B\) define

\[
 \xi_b=\min\{\xi<\theta:\tau_\xi^H=b\}.
\]

Every minimum exists because \(b\in M\), the ground well-order
and \(H\) belong to \(N\), and name evaluation is absolute between
\(M\) and \(N\). Therefore
\(I=\{\xi_b:b\in B\}\) is a countable set of ordinals in \(N\).
Choose a countable \(J\in L\) containing \(I\), with \(J\subseteq\theta\),
by the preceding properness consequence. The set

\[
 C=\{\tau_\xi^H:\xi\in J\}
\]

is in \(M\), is countable in \(M\) (evaluate the names along a
ground-model enumeration of \(J\)), consists of binary reals, and
contains \(B\). This proves (3). Notice that properness of the
entire product in \(L\), rather than an unproved assertion about
properness of the quotient \(\mathbb S^L\) in \(M\), is all that
was used. This also avoids assuming CH holds in the intermediate
extension; \(\kappa\) can be arbitrarily large.

## 4. No perfect subset

Use Groszek and Slaman, *A basis theorem for perfect sets*,
Bulletin of Symbolic Logic 4 (1998), 204–209,
DOI [10.2307/421023](https://doi.org/10.2307/421023).
In the authors' available manuscript
[PDF](https://math.berkeley.edu/~slaman/papers/prikry.pdf),
Definition 2.3 and Theorem 2.4 give the precise implication:

If \(M\subseteq N\) are models of set theory, the \(M\)-binary reals
countably cover the \(N\)-countable subsets of those reals, and
\(N\) has a binary real absent from \(M\), then each nonempty perfect
set of binary reals in \(N\) has a member outside \(M\).

Our \(M=L[H]\subseteq N=L[G]\) are transitive ZFC models with
the same ordinals. Countable covering is (3), and \(s_0\notin M\)
was verified in Section 2. Therefore no nonempty perfect subset of
\((2^\omega)^M\) exists in \(N\).

The corresponding conclusion for Baire reals follows without any
absoluteness assumption on a perfect tree code. If a nonempty perfect
subset of \((\omega^\omega)^M\) existed in \(N\), take a Cantor compact
perfect subset by the usual recursive binary-splitting construction
on that closed subset of Baire space. Apply the continuous injective
coding
\[
 (x(0),x(1),\ldots)\longmapsto
 0^{x(0)}1\,0^{x(1)}1\,\cdots
\]
from \(\omega^\omega\) to \(2^\omega\). Its restriction to a compact
perfect subset is a homeomorphism onto a compact perfect subset
of \(2^\omega\); because the coding is recursive, each point in the
image belongs to \(M\). This contradicts the binary-real conclusion.

Using (1), we conclude that \(A\) has no nonempty perfect subset in
\(N\). Together with (2) and \(A\in\Pi^1_2(r)\), this gives the
claimed failure of \(\mathrm{MS}(\Pi^1_2)\). \(\square\)

## 5. Consequences and scope

The same counterexample belongs to each of
\(\Sigma^1_n(r),\Pi^1_n(r),\Delta^1_n(r)\) for \(n\geq3\),
by inserting a vacuous leading projective quantifier and using the
inclusions of pointclasses. Therefore all these Mansfield–Solovay
dichotomies fail in the product. For \(\Sigma^1_2\), the classical
Mansfield–Solovay theorem holds in ZF (Schilhan's Theorem 2,
arXiv v1 Theorem 1.2). It gives \(\mathrm{MS}(\Gamma)\) as well for
any of \(\Sigma^1_1,\Pi^1_1,\Delta^1_1,\Delta^1_2\), which are
subclasses of \(\Sigma^1_2\). This gives the exact answer at the
finite projective levels for the source's real-parameter definition.

In particular the product does **not** share the iteration's
\(\Sigma^1_3\) result. The distinguishing feature exploited here
is that deletion of a coordinate gives the exact inner-model
real set through the constructibility test \(s_\alpha\notin L[x]\).
It is not necessary to prove a new product version of the iterated
generic-perfect-set construction.

No assertion is made here about a different, purely parameter-free
dichotomy omitting the quantification over \(r\), or about the other
questions in Schilhan's Section 7.

## References and search scope

1. J. Schilhan, *On \(\Sigma^1_3\) sets in the Sacks model*,
   ZML 72 (2026), 211–223,
   [published PDF](https://api-diamond-oa.lib.cam.ac.uk/server/api/core/bitstreams/307e70d7-4749-401b-a9fd-23a7f36f8a84/content),
   [arXiv:2506.15308v1](https://arxiv.org/abs/2506.15308v1).
   Definition 1 / v1 Definition 1.1; Question 43 / v1 Question 7.1.
2. L. Notaro, *Constructibility real degrees in the side-by-side
   Sacks model*, [arXiv:2504.04902v2](https://arxiv.org/abs/2504.04902v2),
   subsection 2.2 and Corollary 10.
3. M. J. Groszek and T. A. Slaman, *A basis theorem for perfect sets*,
   Bulletin of Symbolic Logic 4 (1998), 204–209,
   [DOI](https://doi.org/10.2307/421023);
   [author's manuscript](https://math.berkeley.edu/~slaman/papers/prikry.pdf),
   Definition 2.3 and Theorem 2.4.

The original question and accepted published wording were checked.
Searches of the repository backlog, local WRS paper/question indexes,
and public web queries for the source identifiers, authors and
Mansfield–Solovay in the side-by-side Sacks model, including
Hexagon/aiXiv domains, found no exact prior answer to this question
during this search. A later manuscript addressing the single Cohen
real (Schilhan's Question 44) does not by itself answer Question 43.
The underlying coordinate-deletion and perfect-set-covering theorems
are established prior work, explicitly cited above. The conclusion
here is a literature-based proof of the open question as stated;
literature-search absence is not a guarantee of priority.


## Independent AI audit (2026-12-27)

The exact parameterized Definition 1.1 and Question 7.1 were checked in Schilhan v1. Notaro v2 Corollary 10, §2.2 properness, and Groszek–Slaman Theorem 2.4 were checked directly. Importantly, the proof establishes countable covering for the complementary inner model by the ground ordinal-indexed nice-name argument in §3; it does not infer the basis theorem merely from omission of a real. The conclusion is a paper-proof candidate using existing results, not a new forcing theorem or a formalized/peer-reviewed result. Direct Hexagon catalog searches for `Mansfield-Solovay`, `2506.15308`, `side-by-side Sacks`, and `2504.04902` found no works, and `Schilhan`/`Sacks forcing` returned only unrelated works. No exact prior answer was located; priority is not guaranteed.
