# Free extensions of bounded finitely periodic permutation groups

**Source.** Severin Mejak and David Schrittesser, *Definability of maximal
cofinitary groups*, [arXiv:2212.05318v1, §4.1, Question
4.7](https://arxiv.org/html/2212.05318v1#S4.SS1). The question asks whether a
maximal finitely periodic subgroup of \(S_\infty\) can be eventually bounded
(as a subset of \(\omega^\omega\)). The authors conjecture a negative answer and
note that the direct adaptation of the earlier cofinitary-group argument does
not work. We prove a stronger negative answer in ZFC: every eventually bounded
finitely periodic subgroup of \(S_\infty\) has a strictly larger finitely
periodic subgroup, indeed a free extension by one new infinite cyclic factor.

The same result settles the countable and \(K_\sigma\) alternatives proposed
in Schrittesser's [Tianyuan Workshop Problem
11.1, arXiv:2608.26628v1, §11](https://arxiv.org/html/2608.26628v1#S11),
but does not settle the general Borel alternative. The whole Schrittesser
section is absent from the subsequent v2 of the workshop list; therefore
we use the original 2022 paper Q4.7 as the primary, independent source rather
than claiming the later workshop question is present in its current version.

## 1. Preliminaries: the exact boundedness hypothesis

Write \(S_\infty=\operatorname{Sym}(\omega)\). For a permutation \(g\) let

\[
\operatorname{Per}(g)=\{u\in\omega:\exists k\geq1\ g^k(u)=u\}.
\]

This is the union of the finite \(\langle g\rangle\)-orbits. Thus the definition
of finitely periodic in Mejak--Schrittesser is equivalent to requiring
\(\operatorname{Per}(g)\) to be finite for each nonidentity \(g\in G\).
In particular each such \(g\) has finitely many fixed points, and no
nonidentity element of \(G\) can have finite order.

The eventual boundedness assumption means that there is a single function
\(d:\omega\to\omega\) such that for each \(g\in G\) we have \(g(j)<d(j)\)
for all sufficiently large \(j\). Since \(G\) contains inverses, the same
holds for \(g^{-1}\).

For \(n<\omega\) put

\[
K_n=\{g\in S_\infty:\forall j<\omega\
\max(g(j),g^{-1}(j))\leq d(j)+n\}.
\]

These sets are symmetric under inversion, increasing with \(n\), and their
union contains \(G\) because finitely many exceptional coordinate values of
\(g\) or \(g^{-1}\) can be absorbed by one \(n\). They are compact in the
pointwise topology of \(S_\infty\): represent a permutation by
\((g,g^{-1})\); the inverse equations define a closed subset of the compact
product of the finite coordinate ranges given by the bounds. This
representation is a homeomorphism onto its image (inversion is continuous
in \(S_\infty\)).

Adjoin the identity to each \(K_n\), if needed. This leaves symmetry,
monotonicity, compactness and coverage intact. Consequently for each
finite \(F\subseteq\omega\) the set \(K_n[F]=\{g(a):g\in K_n,a\in F\}\)
is finite. Indeed coordinate evaluation is continuous into the discrete
space \(\omega\), and a compact subset thereof is finite.

Conversely, if \(G\subseteq\bigcup_nL_n\) for compact \(L_n\subseteq
S_\infty\), then
\[
d(j)=1+\max\big(\{0\}\cup\{g(j):g\in L_i,\ i\leq j\}\big)
\]
eventually strictly bounds every \(g\in G\). Thus the exact eventual
boundedness in Q4.7 is equivalent to containment in an ambient
\(K_\sigma\) set (not to asserting that \(G\) itself is \(K_\sigma\)).

## 2. Free-extension theorem

**Theorem.** If \(G\leq S_\infty\) is finitely periodic and eventually
bounded, there is \(h\in S_\infty\) such that the natural map
\[
G*\langle t\rangle\longrightarrow S_\infty,\qquad t\mapsto h,
\quad \langle t\rangle\cong\mathbb Z,
\]
is injective and its image is finitely periodic.

**Construction.** Starting with the empty finite partial bijection \(p_0\),
construct \(p_{n+1}\) from \(p_n\) by inserting exactly one ordered pair as
follows. Write
\(D_n=\operatorname{dom}(p_n)\cup\operatorname{ran}(p_n)\).
At even \(n\), let \(a_n\) be the least missing domain point. At odd \(n\),
let \(a_n\) be the least missing range point. Choose
\[
 b_n\in\omega\setminus K_n[D_n\cup\{a_n\}].
\]
The excluded set is finite, and we may take its least complement point.
At even \(n\) add \((a_n,b_n)\); at odd \(n\) add \((b_n,a_n)\).
Call this **edge \(n\)**, with fresh endpoint \(b_n\).
In both cases the new map is a finite partial bijection since
\(b_n\notin D_n\cup\{a_n\}\) (the identity belongs to \(K_n\)).
The alternating domain/range steps guarantee that
\(h=\bigcup_n p_n\) is a permutation of \(\omega\).
The \(b_n\)'s are pairwise distinct because \(b_n\in D_{n+1}\) and
\(D_n\subseteq D_{n+1}\).

We record the key local property:
\[
g(b_n)\notin D_n\cup\{a_n\}
\quad\text{for every }g\in K_n. \tag{*}
\]
Indeed, if \(g(b_n)\) were in this finite set then
\(b_n\in g^{-1}[D_n\cup\{a_n\}]\subseteq K_n[D_n\cup\{a_n\}]\),
contrary to its selection. Symmetry of \(K_n\) is essential here.

**Closed evaluation paths.** Use the standard free-product normal form
in \(G*\mathbb Z\). Every nonidentity word is conjugate either to a
nonidentity element of \(G\), to a nonzero power of \(t\), or to a mixed
cyclically reduced word alternating between nonidentity elements of
\(G\) and nonzero powers of \(t\), with its first and last factors from
different free factors.

Let \(w\) be cyclically reduced and contain \(t\), including the pure
power \(w=t^r\) for \(r\ne0\). In the application order, expand every
\(t\)-power into unit \(t^{+1}\) or \(t^{-1}\) letters. Let \(A\) be the
finite set of nonidentity \(G\)-letters appearing in \(w\), enlarged
to include their inverses. Choose \(N_0\) so all these letters lie in
\(K_n\) for \(n\geq N_0\). Since each \(g\in A\) has finitely many fixed
points, the set \(F=\bigcup_{g\in A}\operatorname{Fix}(g)\) is finite.
The \(b_n\)'s are distinct, so choose \(N\geq N_0\) such that
\(b_n\notin F\) for all \(n\geq N\). Neither \(N\) nor \(F\) depends on
the exponent of a power of \(w\).

Now suppose \(u\) is periodic for the permutation \(w(h)\).
For some \(k\geq1\), applying \(w(h)\) successively \(k\) times to \(u\)
returns to \(u\), yielding a finite closed path of elementary
permutation applications. Cyclically read this path, identifying its
last and first vertex. It contains at least one \(h\)-traversal since
the word contains \(t\). Let \(n\) be the largest insertion index of
any \(h\)-edge traversed (in either direction) on this path.

We show \(n<N\). Suppose otherwise. Select any one occurrence of edge
\(n\) in the cyclic path. The edge can occur arbitrarily many times;
only its maximal index matters. Look at the end \(b_n\) of this
occurrence of the edge. Follow the cyclic path away from that edge
at \(b_n\), either forwards or backwards according as \(b_n\) is its
terminal or its initial vertex, as far as the next \(h\)-traversal
in the chosen direction. Between the two traversals there is
either no intervening letter of \(G\), or exactly one. This holds
also across boundaries between the copies of \(w\): cyclically
reduced normal form ensures that in the mixed case there is
precisely one nonidentity \(G\)-factor between adjacent \(t\)-blocks.
In the pure power case the intervening letter is always absent.

The intervening segment thus applies some \(g\in A\cup\{1\}\) to
\(b_n\) (inverting the one \(G\)-letter if reading backwards). This
\(g\) belongs to \(K_n\). The next \(h\)-traversal uses an edge of
index at most \(n\), and its initial vertex in the chosen direction
is \(g(b_n)\). All endpoints of such edges lie in
\(D_n\cup\{a_n,b_n\}\). By (*) the only possibility is
\(g(b_n)=b_n\). Since \(b_n\) is fresh at stage \(n\), no edge of
index at most \(n\) except edge \(n\) contains \(b_n\). The next
traversal is therefore the same edge in the reverse direction.

If \(g=1\), this would give mutually inverse consecutive
\(t\)-letters in the cyclic expansion of \(w^k\). There are no such
letters: within each nonzero power the unit letters all have the
same sign, and distinct powers are separated by a nonidentity
\(G\)-letter. This also applies to the pure power, and is unchanged
by reading backwards. If \(g\ne1\), the equality \(g(b_n)=b_n\)
gives \(b_n\in F\), excluded by \(n\geq N\). Both cases are
impossible. This proves \(n<N\).

It follows that all \(h\)-traversals of every periodic path for
\(w(h)\) use the same finite set of edges, those of indices
smaller than \(N\). Let \(q\) be the permutation evaluated by
the fixed initial segment of the application-order word \(w\)
just before its first \(t\)-letter (the identity if this is
the first letter). On any periodic path from \(u\), the point
\(q(u)\) is the starting endpoint of an \(h\)-edge from that
finite set. Since \(q\) is bijective, only finitely many \(u\)
can be periodic for \(w(h)\). In particular \(w(h)\ne1\).

In the pure-power case \(A=F=\emptyset\), and we may take \(N=0\).
The argument yields that \(h^r\) has no periodic points for any
nonzero integer \(r\), dealing with either sign and all powers
at once.

Finally, any nonidentity abstract free-product element not itself
cyclically reduced is conjugate to one of the cases already handled.
For any permutations \(v,z\) we have
\(\operatorname{Per}(v z v^{-1})=v[\operatorname{Per}(z)]\), since
all powers are conjugate by the same \(v\). Thus applying the
canonical homomorphism to a conjugate of a nonidentity \(G\)-element
preserves its finite periodic-point property, as does conjugating
a word containing \(t\). We conclude that every nonidentity
abstract word has image with finitely many periodic points. The
identity permutation has infinitely many periodic points, so the
canonical map has trivial kernel. Its image is finitely periodic
and properly contains \(G\). This proves the theorem. \(\square\)

## 3. Consequences: descriptive complexity and cardinal invariants

The theorem directly gives the negative answer to Q4.7, without
assuming the group has infinitely many orbits or assuming the
group itself is countable, Borel, or \(K_\sigma\).

* In particular no countable, no \(\sigma\)-compact, and indeed no
  eventually bounded maximal finitely periodic permutation group exists.
* Let \(\mathfrak a_{\rm fp}\) denote the least size of a maximal
  finitely periodic group (existence in ZFC by the usual Zorn
  argument: a union of a chain of finitely periodic subgroups
  remains finitely periodic). Let \(\mathfrak b\) denote the least
  cardinality of a family unbounded in the eventual order on
  \(\omega^\omega\). Then \(\mathfrak a_{\rm fp}\geq\mathfrak b\).
  Indeed any group of size less than \(\mathfrak b\) is eventually
  bounded and hence has a free proper extension as above. This
  inequality concerns the finitely periodic invariant, not the
  already established bound for maximal cofinitary groups.
* Every eventually bounded finitely periodic \(G\) has a
  finitely periodic extension which is a free product of \(G\)
  with a free group on \(\mathfrak b\) generators. To see this,
  first note that an eventually bounded family of permutations
  together with their inverses generates an eventually
  bounded group: choose a nondecreasing common eventual bound
  \(d\) with \(d(j)>j\). Every particular composition of \(r\)
  permutations from the family is eventually bounded by
  \(d^{\circ r}\), since each intermediate permutation sends
  the argument to infinity as the argument tends to infinity.
  The function \(D(j)=d^{\circ(j+1)}(j)\) then bounds all finite
  compositions eventually. For a transfinite recursion of
  length \(\mathfrak b\), at stage \(\xi<\mathfrak b\) the old
  group \(G\) has one common eventual bound and the fewer
  than \(\mathfrak b\) newly chosen generators and their inverses
  have another by the definition of \(\mathfrak b\).
  Combine these bounds and the preceding observation to apply
  the theorem at that stage. Taking the union yields the stated
  free product: every finite word belongs to a previous stage,
  where freeness and the finite periodic-point property were
  already verified.

This extension argument is uniform over an arbitrary bounded
family of coefficients and over the powers of each fixed word.
It is not a finite-cycle-length or fixed-point-only check.

## 4. Novelty and scope checks (2026-12-29)

* Checked the original [Mejak--Schrittesser arXiv
  paper](https://arxiv.org/abs/2212.05318), §4.1 Q4.7, the author's
  thesis *Definability of maximal discrete sets* (Part III Q4.7
  and later open-question summary), and the versioned 2026
  workshop list above. No matching proof appears in those sources.
* Credit the earlier [Kastermans theorem](https://kasterma.net/papers/pi11mcg.pdf)
  (Theorem 10) for the ordinary cofinitary-group result. Its
  nonmaximality conclusion among cofinitary groups alone does
  not imply the desired nonmaximality among finitely periodic
  groups, and finitely periodic preservation for every power
  of a word is precisely the additional issue.
* Schembecker's recent related
  [arXiv:2512.24318v1](https://arxiv.org/html/2512.24318v1) was
  inspected for the term “finitely periodic”; no matching
  result found there. Standard exact-title/author/wording
  searches and searches for the cardinal bounding number
  together with “maximal finitely periodic” did not return
  a direct earlier solution. The direct Hexagon search UI
  returned zero results under each of the search strings
  “finitely periodic”, “2212.05318”, “Mejak”, and
  “maximal cofinitary”.
* The original preprint's OpenAlex record
  W4311411640 reported five citing works, but the follow-up
  citation-list API query was rate-limited, so this is not
  represented as a complete citation audit. The absence of
  Schrittesser's section from v2 of the 2026 list is noted
  explicitly; the reason for that deletion is unknown.
* Our proof does not address Borel existence (Q4.5) or whether
  a maximal finitely periodic group can fail to be maximal
  cofinitary (Q4.8). No claim of a new answer to the full
  Tianyuan Problem 11.1 should be made.

Status: candidate complete ZFC paper answer to the explicit 2022 Question 4.7, importance 4.2/5. Independent mathematical review passed on 29 December 2026, including the free-product iteration and all periodic powers. This is not Lean-verified or externally peer-reviewed. Bounded novelty checks remain incomplete, including the rate-limited citation list. A fresh repository search at 3541284 found no corresponding project. The fresh-endpoint idea is credited to Kastermans; the maximal-edge closed-path argument is the step uniform in all periods.
