# Unbounded Raisonnier sets in the Cohen and Miller models

**Source.** S. Dialiatsis and Y. Khomskii,
*Combinatorial Properties of the Raisonnier Filter*,
[arXiv:2602.23340v2](https://arxiv.org/abs/2602.23340v2),
Question 8.2 (p. 18). Part (a) asks whether
\(\mathrm{BC}(\mathcal R_u)\) can be separated from
\(\mathrm{BC}(\mathcal{MA})\) and \(\mathrm{BC}(\mathcal{NA})\).
Part (b) asks whether \(\mathrm{BC}(\mathcal R_u)\) holds in
the Cohen, Hechler, and Miller models.

**Answer in the Cohen and Miller models, and one separation.** Every
ground-model member of \(\mathcal R_u\), through its same fixed
set of reals, remains a member after adding any number of Cohen
reals. Since CH supplies an uncountable such set, the standard
Cohen model over a CH ground satisfies
\(\neg\mathrm{BC}(\mathcal R_u)\).
A stronger CH construction below also survives any extension in which
no real dominates all ground-model functions, which includes the
countable-support iterated Miller model. Both standard models thus
satisfy
\(\neg\mathrm{BC}(\mathcal R_u)\).
In particular, the usual Cohen model obtained by adding
\(\aleph_2\) Cohen reals over \(L\) satisfies

\[
     \mathrm{BC}(\mathcal{NA})
       \ \wedge\ \neg\mathrm{BC}(\mathcal R_u).
\]

The \(\mathrm{BC}(\mathcal{NA})\) half in this last display
is a previously known result, explicitly noted in the source,
not a new assertion of this proof.

Thus we answer the Cohen- and Miller-model components of Question 8.2(b),
and separate \(\mathrm{BC}(\mathcal R_u)\) from
\(\mathrm{BC}(\mathcal{NA})\) as asked in part (a).
We do not claim a result about the Hechler model,
or the other separation from \(\mathrm{BC}(\mathcal{MA})\).

## 1. Definitions

Write \(F_X\) for the Raisonnier filter of a set
\(X\subseteq2^\omega\): \(a\in F_X\) if there is a countable
cover \(X\subseteq\bigcup_{j<\omega}Y_j\) such that every two
distinct members of each \(Y_j\) have their least differing
coordinate in \(a\). The source's Definition 4.1 says

\[
   \mathcal R_u=\{X:F_X\text{ is unbounded}\}.
\]

According to Definition 2.3 of the source, a nontrivial such
filter is unbounded if the increasing enumerations of its
members form a family unbounded in
\((\omega^\omega,\le^*)\), where \(\le^*\) is eventual
domination. The trivial filter of a countable set is also
called unbounded (source Note 2.1). This convention is
equivalent to the useful form of Theorem 2.4 in the source:

\[
 X\in\mathcal R_u
 \iff \forall d\ \exists a\in F_X\
      \exists^\infty n\ (a\cap[d(n),d(n+1))=\varnothing),
 \tag{1}
\]
where \(\forall d\) ranges over strictly increasing functions
\(d:\omega\to\omega\) with \(d(0)=0\) and
\(\exists^\infty\) means “there exist infinitely many.”
Finally \(\mathrm{BC}(\mathcal I)\) means that the ideal
\(\mathcal I\) consists exactly of countable sets (Definition 7.1
in the source).

All models and forcing in this note satisfy ZFC.

## 2. Preservation by countable forcing

**Lemma.** A countable forcing notion preserves every
ground-model unbounded family in \((\omega^\omega,\le^*)\).

**Proof.** Let \(V\) be the ground, let
\(\mathcal F\subseteq\omega^\omega\) be unbounded in \(V\),
let \(P\in V\) be countable in \(V\), and suppose

\[
    p_0\Vdash \dot g\in\omega^\omega.
\]

Enumerate all conditions below \(p_0\) as
\(\langle p_j:j<\omega\rangle\) in \(V\) (with repetitions
if necessary). For every \(j,n<\omega\), choose in \(V\) a
condition \(q_{j,n}\le p_j\) and an integer \(a_j(n)\)
such that \(q_{j,n}\Vdash\dot g(n)=a_j(n)\). This is
possible since conditions deciding an integer name are dense.

The ground-model function
\[
      A(n)=\max_{j\le n}a_j(n)
\]
eventually dominates every \(a_j\).
Choose \(f\in\mathcal F\) such that \(f\not\le^*A\), using
the unboundedness of \(\mathcal F\) in \(V\).

For any \(p_j\le p_0\) and \(N<\omega\), there is an
\(n\ge\max(j,N)\) with \(f(n)>A(n)\).
The stronger condition \(q_{j,n}\) forces
\[
      f(n)>A(n)\ge a_j(n)=\dot g(n).
\]
Thus for every \(N\), the conditions forcing
\(\exists n\ge N\ (f(n)>\dot g(n))\) are dense below \(p_0\).
It follows that \(p_0\Vdash f\not\le^*\dot g\).
No name for a total natural-number-valued function can
dominate the entire family. \(\square\)

**Proposition.** If \(X\in(\mathcal R_u)^V\) and \(P\) is
countable in \(V\), then \(X\in(\mathcal R_u)^{V[G]}\).

**Proof.** Countable \(X\) is still countable after forcing and
the assertion follows from the convention about trivial filters.
Assume \(X\) uncountable. Every old \(a\in(F_X)^V\) has its old
countable cover as a witness in the extension: \(X\) has exactly
the same elements, each member of the cover is the same set,
and the least differing coordinate of two fixed distinct binary
reals is absolute. Thus

\[
                 (F_X)^V\subseteq(F_X)^{V[G]}.
\]

The increasing enumerations of the infinite members of the old
filter form an unbounded family in \(V\). They still form an
unbounded family in \(V[G]\) by the lemma, and their members
remain among the enumerations from the new filter. If \(X\)
is now countable we use the trivial-filter convention; otherwise
this directly verifies its new filter is unbounded. Hence
\(X\in(\mathcal R_u)^{V[G]}\). \(\square\)

The argument does not require a particular form of countable
forcing. In fact it applies to any forcing preserving all
ground-model unbounded families.

## 3. An alternative direct preservation via sparse slaloms

This section gives an independent interpretation in the language
of the companion paper answering Question 8.1(a): for every
partition \(d\), membership in \(\mathcal R_u\) is equivalent
to eventual capture by a finite block slalom of width at most
\(n+1\) on one common infinite set of block indices.

Let \(P\) be countable and \(p_0\Vdash\dot d\) is a partition
as above, in particular \(\dot d(0)=0\) and \(\dot d\) is
strictly increasing. Enumerate \(P\upharpoonright p_0\) as
\(\langle p_j:j<\omega\rangle\).
In \(V\), construct a coarse partition \(D\) with \(D(0)=0\).
Once \(D(m)\) is fixed, for each \(j\le m\) choose a natural
number
\[
         n_{m,j}\ge \max(m,D(m))
\]
and then a \(q_{m,j}\le p_j\) deciding the two natural numbers
\(\dot d(n_{m,j})=u_{m,j}\) and
\(\dot d(n_{m,j}+1)=v_{m,j}\).
Since each \(p_j\) forces \(\dot d(n)\ge n\),
we have \(D(m)\le u_{m,j}<v_{m,j}\).
Choose
\[
         D(m+1)=1+\max\{v_{m,j}:j\le m\}.
\]
In particular \(D(m+1)>D(m)\), and each \(q_{m,j}\) forces
that its fine block lies inside the \(m\)-th coarse block.

For the old set \(X\in\mathcal R_u\), choose in \(V\) the
slalom \(\langle S_m:m\in J\rangle\) on an infinite domain
\(J\subseteq\omega\) for this partition \(D\), with
\(|S_m|\le m+1\), eventually capturing every \(x\in X\).
For each \(N<\omega\), the set

\[
    \{r\le p_0:\exists m\in J\
         \exists j\le m\ (m\ge N\ \wedge\ r\le q_{m,j})\}
\]
is dense below \(p_0\). Indeed for any \(p_j\le p_0\), choose
\(m\in J\) at least \(\max(N,j)\); then
\(q_{m,j}\le p_j\) belongs to the displayed set.

Therefore whenever \(G\) contains \(p_0\), in the actual
extension there are infinitely many \(m\in J\) for which
some \(q_{m,j}\) with \(j\le m\) belongs to \(G\).
For each such \(m\), use the least such \(j=j(m)\).
Set \(n_m=n_{m,j(m)}\).
The actual fine block
\([d(n_m),d(n_m+1))\) lies inside
\([D(m),D(m+1))\).
The fine blocks selected for distinct successful \(m\)'s
are disjoint, hence their indices \(n_m\) are distinct and
form an infinite set. Restrict each \(S_m\) to its selected
fine block, obtaining
\[
        T_{n_m}
         =\{s\upharpoonright[d(n_m),d(n_m+1)):s\in S_m\}.
\]
This has size at most \(m+1\le n_m+1\).
For each \(x\in X\), all but finitely many successful \(m\)'s
are old slalom hits; all corresponding fine blocks are
then new slalom hits for \(x\).
Thus we have exactly the required partial slalom for the
new partition \(d\). Since the name \(\dot d\) was arbitrary,
this gives a second proof of the proposition.

## 4. Arbitrarily many Cohen reals

Use the usual
\[
     \operatorname{Add}(\omega,\lambda)
       =\operatorname{Fn}(\lambda\times\omega,2,{<}\omega)
\]
ordered by reverse inclusion. For each set-sized cardinal
\(\lambda\), this is c.c.c.: uncountably many finite domains
have a common-root \(\Delta\)-system, and among them an
uncountable subfamily agrees on the common finite root.
Two such conditions are compatible.

Let \(G\) be generic for this full forcing. Every real in
\(V[G]\) is in \(V[G_I]\) for some ground-model countable
\(I\subseteq\lambda\). For example, a nice name for a
subset of \(\omega\) uses, for each natural number, an
antichain of conditions determining its membership.
Each antichain is countable by c.c.c., and every condition
uses finitely many coordinates in \(\lambda\).
The union of all these coordinate sets over the countably
many antichains is therefore a countable \(I\in V\).
The name is a name for the complete factor
\(\operatorname{Add}(\omega,I)\).
A partitioning real can equivalently be coded by a subset of
\(\omega\), so the conclusion applies to its name too.

Fix any \(X\in(\mathcal R_u)^V\).
Given an arbitrary partition \(d\in V[G]\), choose such a
countable \(I\) with \(d\in V[G_I]\).
The partial order \(\operatorname{Add}(\omega,I)\) is
countable in \(V\); hence by Section 2
\(X\in(\mathcal R_u)^{V[G_I]}\).
In this subextension apply (1) to \(d\), obtaining an
\(a\in(F_X)^{V[G_I]}\) and infinitely many omitted
\(d\)-blocks. The witness to \(a\in F_X\) is a countable
cover of precisely the fixed set \(X\), which stays a
countable cover in the full extension. The splitting points,
intervals, and infinitude of the set of omitted natural-number
indices are absolute. Hence the same \(a\) witnesses (1) for
\(d\) in \(V[G]\).
This answers every new partition, proving:

\[
     X\in(\mathcal R_u)^V
          \Longrightarrow X\in(\mathcal R_u)^{V[G]}
          \qquad\text{for every }\operatorname{Add}(\omega,\lambda).
          \tag{2}
\]

We used no assertion that all names for sets of reals have
countable support; it suffices that the individual new test
partitioning reals do.

## 5. A stronger uncountable member of \(\mathcal R_u\) under CH

Here is a direct construction in a CH ground; in particular
we need not assume the stronger null-additive conclusion.
Enumerate all partitioning reals in \(V\) as
\(\langle d_\alpha:\alpha<\omega_1\rangle\),
and simultaneously all members of \(\omega^\omega\cap V\) as
\(\langle f_\alpha:\alpha<\omega_1\rangle\).
Recursively choose infinite sets \(a_\alpha\subseteq\omega\)
so that:

* \(a_\beta\subseteq^*a_\alpha\) whenever \(\alpha<\beta\);
* \(a_\alpha\) omits infinitely many entire \(d_\alpha\)-blocks;
* the increasing enumeration of \(a_\alpha\) dominates
  \(f_\alpha\) pointwise;
* \(a_\alpha\ne a_\gamma\) for every \(\gamma<\alpha\).

At stage \(\alpha\), there are countably many earlier sets
and they have the strong finite intersection property
because they are descending modulo finite sets. There is an
infinite pseudointersection \(b_\alpha\): enumerate the earlier
sets and choose a strictly increasing element of their first
\(n\) intersections at step \(n\). With no earlier conditions
use \(b_\alpha=\omega\).
Since all blocks of \(d_\alpha\) are finite,
\(b_\alpha\) meets infinitely many such blocks.
Choose an infinite subset \(c_\alpha\subseteq b_\alpha\) which
omits infinitely many of those blocks, by alternately keeping
and omitting occupied blocks and selecting one element from
each kept block. Thin \(c_\alpha\) further by choosing its
\(n\)-th selected element at least \(f_\alpha(n)\), and strictly
larger than all previously selected elements. This is possible
by infinitude. The increasing enumeration of every infinite
subset of this final thinning still dominates \(f_\alpha\)
pointwise. There are uncountably many such subsets; choose
\(a_\alpha\) to be one different from all earlier
\(a_\gamma\). This preserves the required modulo-finite
containment, infinitely many omissions, and pointwise bound.
The construction is possible at every countable ordinal.

Regard these sets through their characteristic functions as
reals and let \(X=\{a_\alpha:\alpha<\omega_1\}\).
We show \(a_\alpha\in F_X\) for every \(\alpha\).
Partition the tail \(\{a_\beta:\beta\ge\alpha\}\) by
the value of the finite set \(a_\beta\setminus a_\alpha\).
There are only countably many possible finite values.
Two distinct members of one piece agree at every coordinate
outside \(a_\alpha\); consequently their first difference
lies in \(a_\alpha\).
The countable initial segment \(\{a_\gamma:\gamma<\alpha\}\)
is covered by singleton pieces, whose splitting-point sets
are empty. We have obtained a countable cover witnessing
\(a_\alpha\in F_X\).

For each partition \(d_\alpha\), this filter element omits
infinitely many complete blocks by construction. The list
contained every partitioning real in the CH ground, so (1)
implies \(X\in\mathcal R_u\).
The chosen \(a_\alpha\)'s are pairwise distinct; hence
\(|X|=\aleph_1\). Moreover, we have established the following
stronger property of this particular old family:
\[
  \forall f\in(\omega^\omega)^V\ \exists a\in(F_X)^V\cap[\omega]^\omega\
      (f\leq^*\operatorname{enum}(a)). \tag{3}
\]
Here \(\operatorname{enum}(a)\) denotes the increasing enumeration
of \(a\). We only need (3) in the Miller argument. We have
proved it directly, rather than assuming that all unbounded
families are preserved by Miller forcing.

## 6. The Cohen-model conclusion

Start in a CH ground and add \(\aleph_2\) Cohen reals.
The forcing is c.c.c., so the set \(X\) from Section 5
remains uncountable. By (2) it remains in \(\mathcal R_u\).
Therefore the usual Cohen model satisfies
\(\neg\mathrm{BC}(\mathcal R_u)\).
The same negative conclusion holds for any number of Cohen
reals added over a CH ground.

To give the separation in Question 8.2(a), we may take
the CH ground specifically to be \(L\), and add its
\(\aleph_2\) Cohen reals.
Dialiatsis–Khomskii already recall in Section 7, p. 17:

\[
 \text{The Cohen model satisfies }
      \mathrm{dBC}\text{, hence } \mathrm{BC}(\mathcal{NA}).
\]
Here \(\mathrm{dBC}\) is the assertion that all strongly
meager sets are countable; \(\mathcal{NA}\) is a subclass of
the strongly meager sets (source Definition 2.9 and discussion).
The cited earlier result about the Cohen model is due to
Carlson (1993), and the assertion specifically for
null-additive sets is also recalled by Shelah (1995) as
Judah's result for adding more than \(\aleph_1\) Cohen reals
to \(L\).

Thus in this standard Cohen model
\[
        \mathrm{BC}(\mathcal{NA})\text{ holds while }
        \mathrm{BC}(\mathcal R_u)\text{ fails}.
\]
This separates the two assertions without claiming the other
separation requested in part (a). We now turn to the Miller component of part (b).

## 7. The Miller-model conclusion

Call a forcing weakly \(\omega^\omega\)-bounding if in its
generic extension the ground-model functions
\((\omega^\omega)^V\) remain an unbounded family. Equivalently
no new function eventually dominates all old functions. This
is weaker than preservation of every old unbounded family
and weaker than the usual \(\omega^\omega\)-bounding property.

For the special \(X\) of Section 5, (3) implies that such a
weakly bounding forcing preserves \(X\in\mathcal R_u\).
In fact each old \(a\in(F_X)^V\) remains a filter member,
as in Section 2. If in the extension the old family of
increasing enumerations were bounded by a new \(g\), then
for every old \(f\) we could choose \(a\) by (3), and obtain
\(f\leq^*\operatorname{enum}(a)\leq^*g\). This would
dominate all old functions, contrary to weak bounding.
Thus the old enumeration family is still unbounded and
so is the new filter.

The **classical** Miller forcing of superperfect trees on
\(\omega^{<\omega}\) is proper and almost
\(\omega^\omega\)-bounding. These statements are given in
A. Dow, *More set-theory for topologists*, Topology and its
Applications 64 (1995), 243–300. In
[the author's manuscript](https://webpages.charlotte.edu/adow/Ftp/More.Set.Theory/SetTh.ps),
Lemma 8.13 gives the almost-bounding property explicitly:
for a name for a function \(\dot\tau:\omega\to\omega\)
and a condition \(p\), there is a ground function \(g\)
such that for each prescribed infinite ground set
\(A\subseteq\omega\) there is \(q\le p\) forcing
\(\dot\tau(n)<g(n)\) for infinitely many \(n\in A\).

The same manuscript, Proposition 8.21 (author manuscript
p. 46), states the iteration theorem in exactly the form
needed: if
\(\langle P_\xi,\dot Q_\xi:\xi<\eta\rangle\)
is a countable-support proper forcing iteration and
\[
  P_\xi\Vdash\dot Q_\xi\text{ is almost }\omega^\omega
               \text{-bounding}\quad(\xi<\eta),
\]
then
\[
  P_\eta\Vdash(\omega^\omega)^V
               \text{ is unbounded under eventual domination}.
\]
In particular there is no extra restriction on \(\eta\)
in this statement. At each stage the iterand is **the
Miller forcing of the current model**, so each \(P_\xi\)
forces the properness and almost-bounding assertion by
the same ZFC single-stage result. Hence the length-\(\omega_2\)
countable-support iteration of Miller forcing over CH is
proper (and hence preserves \(\omega_1\)) and is weakly
\(\omega^\omega\)-bounding. No assertion of full bounding
or preservation of arbitrary unbounded families by this
iteration is needed.

Apply this to the specially chosen \(X\) of Section 5.
It remains uncountable and, by (3) and the weak-bounding
argument, remains in \(\mathcal R_u\). This proves
\[
       \text{Miller model}\models
                \neg\mathrm{BC}(\mathcal R_u).
\]

Moreover Dialiatsis–Khomskii, Section 7, explicitly record
that \(\mathrm{BC}(\mathcal{NA})\) holds in the iterated
Miller model, citing Cieślak's result and independently
deducing it from their Lemma 7.2 and the known absence of
nontrivial rapid filters in that model. Hence the Miller
model is another witness to the same one-sided separation
\(\mathrm{BC}(\mathcal{NA})\wedge
\neg\mathrm{BC}(\mathcal R_u)\).

The Hechler model adds a dominating real and so is not
covered by the weak-bounding preservation proof; the
Hechler component of Question 8.2(b) remains unaddressed here.
The implication \(\mathrm{BC}(\mathcal{MA})\Rightarrow
\mathrm{BC}(\mathcal R_u)\) is already known from containment
of ideals; we do not establish a counterexample to its converse.


## Sources and priority

1. S. Dialiatsis and Y. Khomskii,
   *Combinatorial Properties of the Raisonnier Filter*,
   [arXiv:2602.23340v2](https://arxiv.org/abs/2602.23340v2),
   Definitions 2.3, 2.10–2.11, 4.1, 7.1,
   Note 2.1, Theorem 2.4, Section 7, Question 8.2.
2. T. J. Carlson, *Strong measure zero and strongly meager
   sets*, Proceedings of the American Mathematical Society
   118 (1993), 577–586, cited as [6] there.
3. S. Shelah, *Every null-additive set is meager-additive*,
   Israel Journal of Mathematics 89 (1995), 357–376,
   [author's PDF](https://shelah.logic.at/files/95476/445.pdf),
   p. 2 of the PDF (earlier Judah result for the Cohen model).
4. A. Dow, *More set-theory for topologists*, Topology and its
   Applications 64 (1995), 243–300,
   [DOI](https://doi.org/10.1016/0166-8641(95)00034-E);
   [author's manuscript](https://webpages.charlotte.edu/adow/Ftp/More.Set.Theory/SetTh.ps),
   Lemma 8.13 and Proposition 8.21.
5. The companion proof answering Question 8.1(a), *A
   sparse-slalom characterization of the unbounded Raisonnier
   ideal* (Section 3 above uses that result only for the
   alternative preservation proof).

Public searches for the exact Question 8.2, the source
identifiers, and Cohen/Miller preservation of the unbounded
Raisonnier ideal, plus the available WRS indexes and the
repository backlog, did not reveal an exact earlier answer
in this search pass. The earlier Cohen-model result for
\(\mathcal{NA}\) is explicitly credited. Searches alone
cannot establish mathematical priority.


## Independent AI audit (2026-12-27)

Candidate paper proof, not Lean-verified or peer-reviewed. The exact Q8.2 and its prior BC(NA) results for Cohen and Miller were checked in arXiv v2 §7. The countable-forcing argument produces a ground function dominating the chosen countably many decision sequences and preserves every old unbounded family; for an arbitrary Cohen product, each individual new test partition has a countably supported nice name. The CH construction was checked for pseudointersections, thinning to omit blocks, pointwise enumeration domination, distinctness, and the countable partition by finite differences showing that the old sets remain filter members. Dow's author manuscript Lemma 8.13 and Proposition 8.21 were inspected, including the weakly bounding conclusion for proper countable-support iterations with almost-bounding iterands. This does not assert that arbitrary Miller extensions preserve all unbounded families. The two model counterexamples and the BC(NA) one-sided separation are the claims here; Hechler and the BC(MA) separation are not. The direct Hexagon catalog searches for `Raisonnier`, `Raisonnier Cohen`, `Raisonnier Miller`, and `2602.23340` found no works; the broad `Borel conjecture` search did not identify an exact answer. Priority remains unverified.
