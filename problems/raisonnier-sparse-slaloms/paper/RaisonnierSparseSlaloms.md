# A sparse-slalom characterization of the unbounded Raisonnier ideal

**Source.** Spyridon Dialiatsis and Yurii Khomskii,
*Combinatorial Properties of the Raisonnier Filter*,
[arXiv:2602.23340v2](https://arxiv.org/abs/2602.23340v2)
(8 November 2026), Question 8.1(a), p. 18, asks for a combinatorial
description of the ideal \(\mathcal R_u\) that eliminates the
Raisonnier filter, for example through slaloms.

**Answer.** This ideal is precisely the class of sets that can be
eventually captured by a finite binary block slalom on one common,
infinite subsequence of blocks, for every partition into finite
intervals. The slalom width bound may be \(n+1\) or, more generally,
any prescribed unbounded function of the block index. This differs
from the source's characterization of the rapid Raisonnier ideal:
only the infinite subsequence of selected blocks is constrained.

We give a paper proof in ZFC. It answers part (a) of Question 8.1.
It does not claim an answer to the separate cardinal-invariant
questions in part (b), nor to Questions 8.2–8.3.

## 1. Definitions and the statement

Use the source's notation: a partitioning real \(d\in\omega^\omega\)
is strictly increasing with \(d(0)=0\), and

\[
 I_n^d=[d(n),d(n+1)).
\]

For distinct \(x,y\in2^\omega\), the splitting point \(h(x,y)\) is
their least differing coordinate. For \(Y\subseteq2^\omega\), let
\(H(Y)=\{h(x,y):x,y\in Y,\ x\ne y\}\).

The Raisonnier filter of \(X\subseteq2^\omega\), including the trivial
filter when \(X\) is countable, consists of the subsets \(a\subseteq
\omega\) for which there is a countable cover \(X\subseteq
\bigcup_{j<\omega}Y_j\) such that \(H(Y_j)\subseteq a\) for every
\(j<\omega\) (source Definition 2.11). The source defines

\[
 \mathcal R_u=\{X:F_X\text{ is unbounded}\}
\]
in Definition 4.1. Its Theorem 2.4 gives the equivalent condition

\[
 X\in\mathcal R_u
 \iff
 \forall d\ \exists a\in F_X\
 \bigl|\{n:a\cap I_n^d=\varnothing\}\bigr|=\aleph_0. \tag{1}
\]

We retain its convention (Note 2.1) that the trivial filter is
unbounded. In particular (1) remains valid for countable sets.

A finite binary block slalom for \(d\) on an infinite
\(A\subseteq\omega\) is a collection of finite sets

\[
 S_n\subseteq 2^{I_n^d}\qquad(n\in A).
\]

It eventually captures \(X\) on \(A\) if

\[
 \forall x\in X\ \exists N<\omega\
 \forall n\in A\ (n\ge N\ \Longrightarrow\
 x\upharpoonright I_n^d\in S_n). \tag{2}
\]

Crucially, \(A\) is common to all \(x\); only the finite exception
threshold \(N\) can depend on \(x\). The quantifier over the choice of
\(A\) cannot be moved inside the quantifier over \(x\).

**Theorem.** Fix any unbounded \(b:\omega\to\omega\) (not necessarily
monotone). For every \(X\subseteq2^\omega\), the following are
equivalent:

1. \(X\in\mathcal R_u\).
2. For every partitioning real \(d\), there exists an infinite
   \(A\subseteq\omega\) and a finite binary block slalom
   \((S_n:n\in A)\) satisfying (2) and
   \[
      |S_n|\le b(n) \quad(n\in A).
   \]

In particular one may choose \(b(n)=n+1\) once and for all. Point 2
contains no filters, covers by arbitrary sets, or splitting-point
condition. Thus it is the requested slalom characterization.

## 2. From unboundedness to sparse localization

Assume \(X\in\mathcal R_u\) and fix an arbitrary partition \(d\).
The following preliminary coarsening is what permits the very small
slalom width bound, despite the possibly numerous prefixes of a block.

Construct integers \(k_m\) and \(n_m\) recursively. Starting with
\(k_0=0\), put \(D(m)=d(k_m)\). Since \(b\) is unbounded, choose

\[
 n_m\ge k_m\quad\text{with}\quad
 b(n_m)\ge (m+1)\,2^{d(k_m)}.
\]

Then set \(k_{m+1}=n_m+1\). This yields a new partitioning real
\(D\); the fine block \(I_{n_m}^d\) is a subinterval of
\(I_m^D\), and the sequence \(n_m\) is strictly increasing.
The existence of \(n_m\) uses only the fact that the values of an
unbounded function are unbounded on every tail of \(\omega\);
it does not require monotonicity.

By (1) applied to \(D\), choose \(a\in F_X\) and an infinite set
\(J\subseteq\omega\) such that

\[
 a\cap I_m^D=\varnothing \qquad(m\in J).
\]

Unpack the definition of \(F_X\) once to obtain a countable cover
\(X\subseteq\bigcup_{j<\omega}Y_j\) with \(H(Y_j)\subseteq a\) for
all \(j\). It follows that

\[
 H(Y_j)\cap I_m^D=\varnothing\qquad(j<\omega,\ m\in J). \tag{3}
\]

Fix \(m\in J\) and \(j\le m\). For any initial segment
\(s\in 2^{D(m)}\), there is at most one string on \(I_m^D\) that
extends this segment to the restriction of a member of \(Y_j\).
Indeed, two distinct such extensions would give members of \(Y_j\)
with their first difference somewhere in \(I_m^D\), violating (3).
Thus the set of restrictions of members of \(Y_j\) to \(I_m^D\)
contains at most \(2^{D(m)}\) strings. This remains true after
restricting all those strings to the smaller block \(I_{n_m}^d\).

Set

\[
 A=\{n_m:m\in J\},\qquad
 S_{n_m}=
 \bigcup_{j\le m}\{y\upharpoonright I_{n_m}^d:y\in Y_j\}.
\]

The previous counting gives

\[
 |S_{n_m}|\le(m+1)2^{D(m)}\le b(n_m)
 \qquad(m\in J).
\]

For each \(x\in X\), choose a \(j<\omega\) with \(x\in Y_j\). All
\(m\in J\) with \(m\ge j\) then satisfy
\(x\upharpoonright I_{n_m}^d\in S_{n_m}\).
Only finitely many \(m\) violate \(m\ge j\), and the \(n_m\) are
strictly increasing. We have proved (2), with a common infinite
\(A\). This establishes point 2.

## 3. A finite branching count

We need a simple combinatorial fact about finite blocks.

**Lemma.** Let \(I=[s,t)\subseteq\omega\) be a finite interval and
let \(S\subseteq2^I\) be finite and nonempty. Then the set of first
difference positions of distinct members of \(S\),

\[
 D(S)=\{\min\{i\in I:u(i)\ne v(i)\}:
           u,v\in S,\ u\ne v\},
\]
has cardinality at most \(|S|-1\).
Put \(D(\varnothing)=\varnothing\).

**Proof.** The finite prefix trie of \(S\) has \(|S|\) leaves, all
at the full interval length, and each internal node has one or
two children. Let \(B\) be its number of binary-branching nodes.
Counting edges in a finite rooted tree (or inducting on the number
of nodes), \(B=|S|-1\). Each first difference position of two distinct
strings occurs at the level of a binary-branching node of the trie.
Several branching nodes may have the same level, which can only
decrease the number of distinct first difference positions. Hence
\(|D(S)|\le B=|S|-1\). \(\square\)

It is the first difference positions that matter here. The set of
**all** coordinates on which distinct strings differ might be much
larger than \(|S|-1\), and is not what is counted.

## 4. From sparse localization to unboundedness

Assume point 2 of the theorem, and fix an arbitrary target partition
\(f\). We must produce the witness in (1) for \(f\).

Construct a coarsening \(D\) of \(f\) by setting \(k_0=0\) and

\[
 k_{m+1}=k_m+b(m)+1,\qquad D(m)=f(k_m).
\]

Then every \(D\)-block \(I_m^D\) is the union of exactly \(b(m)+1\)
consecutive, nonempty \(f\)-blocks.

Apply point 2 to this partition \(D\). We obtain an infinite
\(J\subseteq\omega\) and finite sets \(S_m\subseteq2^{I_m^D}\)
of size at most \(b(m)\), for \(m\in J\), that eventually capture
\(X\) on \(J\).

For each \(m\in J\), consider the positions \(D(S_m)\) from the
lemma. If \(S_m\) is nonempty, this set has size at most
\(|S_m|-1\le b(m)-1\); if \(S_m\) is empty, the set is empty.
In either case fewer than \(b(m)+1\) of the constituent \(f\)-blocks
can meet these positions. Choose the least index \(\ell_m\) of
an \(f\)-block inside \(I_m^D\) which avoids them altogether:

\[
 I_{\ell_m}^f\subseteq I_m^D,\qquad
 I_{\ell_m}^f\cap D(S_m)=\varnothing . \tag{4}
\]

Since the \(D\)-blocks are disjoint, these selected \(f\)-blocks
are distinct, so \(K=\{\ell_m:m\in J\}\) is infinite.

For each integer \(q\), define

\[
 X_q=\{x\in X:\forall m\in J,\ m\ge q
               \ \Longrightarrow\ x\upharpoonright I_m^D\in S_m\}.
\]

These sets cover \(X\) by eventual capture. Refine each \(X_q\)
into finitely many pieces by the initial segment of length \(D(q)\):
for \(s\in2^{D(q)}\), let

\[
 Y_{q,s}=\{x\in X_q:x\upharpoonright D(q)=s\}.
\]

Altogether \(\{Y_{q,s}:q<\omega,\ s\in2^{D(q)}\}\) is a countable
cover of \(X\).

We claim every one of these pieces avoids every selected
\(f\)-block in its **splitting points**. Take distinct
\(x,y\in Y_{q,s}\), and suppose for a contradiction that their first
difference \(h(x,y)\) belongs to \(I_{\ell_m}^f\) for some \(m\in J\).

* If \(m<q\), then \(I_{\ell_m}^f\subseteq I_m^D\) lies entirely
  below \(D(q)\). The two points agree there by membership in the
  same prefix piece, a contradiction.
* If \(m\ge q\), then both block strings
  \(x\upharpoonright I_m^D\) and \(y\upharpoonright I_m^D\)
  are in \(S_m\). Because the global first difference
  \(h(x,y)\) is inside \(I_m^D\), it is also the first difference
  of those two block strings. It therefore belongs to \(D(S_m)\),
  contrary to (4).

The claim follows. Consequently

\[
 a=\omega\setminus\bigcup_{m\in J}I_{\ell_m}^f
\]

contains \(H(Y_{q,s})\) for every piece of a countable cover of \(X\),
so \(a\in F_X\) by the definition of that filter. It misses
infinitely many complete \(f\)-blocks. Since \(f\) was arbitrary,
(1) implies \(X\in\mathcal R_u\).
This completes the proof of the theorem. \(\square\)

## 5. Relation to the source and priority

The source's Definition 5.2 concerns slaloms, its subsequent
definition of binary block slaloms and Theorem 5.11 characterize
the *rapid* filter ideal \(\mathcal R_r=\mathcal{NA}\) through
eventual block capture without passing to a common sparse
subsequence. The formulation here requires eventual capture only
on an infinite subsequence \(A\) common to all members of \(X\).
This is precisely the weaker property corresponding to *unbounded*
rather than rapid filters, and answers the separate Question 8.1(a).

The coarsening in Section 2 uses the filter characterization and
the unique extension observation already present in the source's
proof of Theorem 4.4. The reverse implication is the additional
argument: the finite first-difference count identifies a whole
target block avoiding the splitting points of each slalom, and the
finite initial-segment refinement builds one countable cover that
avoids all those blocks simultaneously. Thus the theorem supplies
both directions of a filter-free characterization.

The exact question was checked in the latest publicly indexed
arXiv v2. Searches of the repository backlog, the available WRS
question and paper indexes, and public searches including the
source identifiers, authors, slalom terminology, Hexagon and
aiXiv domains found no identical prior answer in this research pass.
This is a statement about the search, not a guarantee of priority.

**Reference.** S. Dialiatsis and Y. Khomskii,
*Combinatorial Properties of the Raisonnier Filter*,
[arXiv:2602.23340v2](https://arxiv.org/abs/2602.23340v2),
Definitions 2.2, 2.10, 2.11, 4.1; Note 2.1; Theorems 2.4, 4.4,
5.11; Question 8.1(a).


## Independent AI audit (2026-12-27)

Candidate paper proof, not Lean-verified or peer-reviewed. The exact Q8.1(a), definition of the Raisonnier filter, and Talagrand block characterization were checked in arXiv v2. The source's Theorem 5.11 characterizes the rapid ideal using full block capture; it does not give this sparse common-subsequence formulation. The forward coarsening uses the unboundedness of the width function on every tail. For the reverse implication the finite trie counts first differences only, and the common-prefix refinement accounts for early exceptions simultaneously. The empty slalom case is included. Direct Hexagon searches for `Raisonnier`, `2602.23340`, `Dialiatsis`, `Khomskii`, `binary slaloms`, and `sparse slalom` found no works. No matching answer was located; priority is not guaranteed. The separate invariant and Borel conjecture questions are not claimed here.
