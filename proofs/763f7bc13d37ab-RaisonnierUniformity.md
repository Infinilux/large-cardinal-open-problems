# The uniformity of the unbounded Raisonnier ideal

**Source.** S. Dialiatsis and Y. Khomskii,
*Combinatorial Properties of the Raisonnier Filter*,
[arXiv:2602.23340v2](https://arxiv.org/abs/2602.23340v2),
Question 8.1(b) (p. 18), asks about the cardinal invariants of
\(\mathcal R_u\).

**Answer for the uniformity.** In ZFC,

\[
             \boxed{\operatorname{non}(\mathcal R_u)
                     =\mathfrak e_{\mathrm{ubd}}.}
\]

Here \(\mathfrak e_{\mathrm{ubd}}\) is the established evasion
number for families on products of varying finite alphabets,
introduced by Brendle. We use the previously proved sparse binary
slalom characterization in the companion paper
*A sparse-slalom characterization of the unbounded Raisonnier ideal*
(answer to Question 8.1(a)), which we restate below.

This identifies exactly the uniformity number. The separate
additivity, covering, and cofinality problems of Question 8.1(b)
are not claimed to be solved here. In particular an equality
\(\operatorname{non}(\mathcal R_u)=\aleph_1\) does not by itself
settle \(\mathrm{BC}(\mathcal R_u)\).

## 1. The two invariants

For a function \(h:\omega\to\{2,3,\ldots\}\), let

\[
 P_h=\prod_{n<\omega}h(n),
\]
where \(h(n)\) denotes the finite ordinal
\(\{0,1,\ldots,h(n)-1\}\).

An \(h\)-predictor is a pair
\(\pi=(D,\langle\pi_i:i\in D\rangle)\) with \(D\subseteq\omega\)
infinite and

\[
 \pi_i:\prod_{j<i}h(j)\longrightarrow h(i).
\]

It predicts \(f\in P_h\) if

\[
 \forall^\infty i\in D\quad \pi_i(f\upharpoonright i)=f(i).
 \tag{1}
\]
The quantifier means all but finitely many \(i\) in its fixed
domain \(D\). The domain and functions must be common to the
family being predicted; the finite exceptional set may depend
on \(f\).

The cardinal \(\mathfrak e_h\) is the least cardinality of a
subset \(F\subseteq P_h\) for which every \(h\)-predictor is evaded
by at least one \(f\in F\). The unbounded evasion number is

\[
 \mathfrak e_{\mathrm{ubd}}=
     \min\{\mathfrak e_h:h\in\{2,3,\ldots\}^{\omega}\}.
\]

These are exactly the definitions in Brendle, *Evasion and
prediction — the Specker phenomenon and Gross spaces*,
[arXiv:math/9309204v1](https://arxiv.org/abs/math/9309204v1),
Section 3.1, p. 13. Although the name is “unbounded evasion
number,” the individual spaces \(P_h\) have finite alphabets
at each coordinate. The adjective distinguishes the varying
alphabet sizes from uniformly bounded alphabet sizes. The
invariant is not the ordinary evasion number on \(\omega^\omega\),
nor the finite evasion number for a fixed finite alphabet.

For an ideal \(\mathcal I\) on \(2^\omega\),
\(\operatorname{non}(\mathcal I)\) denotes the least cardinality
of a subset of \(2^\omega\) outside \(\mathcal I\).

Recall the companion theorem: for \(X\subseteq2^\omega\),

\[
 X\in\mathcal R_u
 \iff
 \begin{gathered}
 \text{for every strictly increasing \(d\in\omega^\omega\), \(d(0)=0\),}\\
 \text{there exist an infinite \(A\subseteq\omega\) and}\\
 S_n\subseteq2^{[d(n),d(n+1))},\quad |S_n|\le n+1\quad(n\in A),\\
 \text{such that }\quad
 \forall x\in X\ \forall^\infty n\in A\
       (x\upharpoonright[d(n),d(n+1))\in S_n).
 \end{gathered} \tag{2}
\]

All the following applications use exactly this common-domain
and eventual-capture formulation.

## 2. The lower bound

We prove every set of size less than
\(\mathfrak e_{\mathrm{ubd}}\) belongs to \(\mathcal R_u\).

Let \(X\subseteq2^\omega\) satisfy
\(|X|<\mathfrak e_{\mathrm{ubd}}\), and fix any desired partition
\(d\) as in (2). We first coarsen it, explicitly retaining one
carefully chosen fine block in each coarse block.

Set \(k_0=0\). Inductively, given \(k_m\), choose
\[
       n_m\ge k_m,\qquad n_m+1\ge 2^{d(k_m)},
\]
and set \(k_{m+1}=n_m+1\). Write
\[
       E(m)=d(k_m).
\]
Thus the \(m\)-th coarse block
\([E(m),E(m+1))\) contains the fine block
\([d(n_m),d(n_m+1))\), and \(n_m\) is strictly increasing.
In particular,
\[
       2^{E(m)}\le n_m+1.                       \tag{3}
\]

Let \(g(m)=2^{E(m+1)-E(m)}\), so every \(g(m)\) is an integer
at least \(2\). Fix a bijection, for each \(m\), between the
binary strings on this coarse block and the finite alphabet
\(g(m)\). For \(x\in X\), denote by \(\widehat x\in P_g\) the
sequence of codes of its coarse blocks. Since
\[
       |\{\widehat x:x\in X\}|=|X|
            <\mathfrak e_{\mathrm{ubd}}\le\mathfrak e_g,
\]
one \(g\)-predictor
\(\pi=(D,\langle\pi_m:m\in D\rangle)\) predicts every
\(\widehat x\).

For \(m\in D\), the number of possible complete previous histories
in \(P_g\) is exactly
\[
       \prod_{j<m}g(j)
       =\prod_{j<m}2^{E(j+1)-E(j)}
       =2^{E(m)}.                              \tag{4}
\]
This includes \(m=0\), where the empty product is \(1\). For each
possible history, \(\pi_m\) outputs one member of \(g(m)\).
Consequently the set of binary coarse-block strings that occur
as decoded predictor outputs has size at most \(2^{E(m)}\).

Let \(S_{n_m}\) be the set of restrictions of those decoded
outputs to the selected fine block \([d(n_m),d(n_m+1))\).
Let \(A=\{n_m:m\in D\}\). By (3)–(4),
\[
       |S_{n_m}|\le 2^{E(m)}\le n_m+1
                     \quad(m\in D).
\]
Identity (1) for each \(\widehat x\) ensures that for all but
finitely many \(m\in D\), the actual coarse-block string is one
of the outputs defining \(S_{n_m}\). Restricting it to the fine
block therefore puts its fine-block string in \(S_{n_m}\).
Thus the same infinite domain \(A\) works for all \(x\in X\),
with the individually permitted finite exceptions.

We have verified (2) for arbitrary \(d\). Hence \(X\in\mathcal
R_u\), and
\[
        \operatorname{non}(\mathcal R_u)
                   \ge\mathfrak e_{\mathrm{ubd}}.           \tag{5}
\]

## 3. The upper bound

Fix \(h:\omega\to\{2,3,\ldots\}\) and an evasion family
\(F\subseteq P_h\) of size \(\mathfrak e_h=\mathfrak
e_{\mathrm{ubd}}\).

We code each element of the finite alphabet \(h(i)\) injectively
by a binary word of a fixed positive length \(L_i\), with
\(2^{L_i}\ge h(i)\). For example one may choose the least positive
\(L_i\) satisfying this inequality, use the usual binary
representation padded by leading zeros, and fix the bit order.
Every valid digit then has exactly one such word. Binary words
of length \(L_i\) that do not code any valid digit are allowed
to exist but are never produced by this coding.

Set \(t(0)=0\) and \(t(i+1)=t(i)+L_i\), and let
\(\Phi:P_h\to2^\omega\) be the injective concatenation map
that places the code of \(f(i)\) on
\([t(i),t(i+1))\). Put \(X=\Phi[F]\). In particular
\(|X|=|F|=\mathfrak e_{\mathrm{ubd}}\).

Suppose, towards a contradiction, that \(X\in\mathcal R_u\).
Choose a partition of the original digit positions into finite
intervals
\[
       J_m=[a_m,a_{m+1}),\qquad a_0=0,\qquad
       a_{m+1}=a_m+(m+2).
\]
Each \(J_m\) has \(m+2\) positions. The corresponding partition
of the binary coordinates has endpoints
\[
       d(m)=t(a_m).
\]
This is a legitimate partitioning real: \(d(0)=0\) and it
is strictly increasing because every \(L_i\ge1\).

Apply (2) to \(d\). It gives an infinite \(A\subseteq\omega\)
and block slaloms \((S_m:m\in A)\), \(|S_m|\le m+1\),
eventually capturing every encoded real.

For each \(m\in A\), discard from \(S_m\) every string which
contains an invalid digit code when split at the prescribed
boundaries \(t(i)\), \(i\in J_m\). Decode the remaining strings
into digit tuples. We obtain a finite set
\[
       W_m\subseteq\prod_{i\in J_m}h(i),
       \qquad |W_m|\le m+1.
\]
The coding injectivity ensures the cardinal bound.
Furthermore for every \(f\in F\),
\(f\upharpoonright J_m\in W_m\) for all but finitely many
\(m\in A\): every hit of its encoded real in the original slalom
has only valid codes and therefore is not discarded.

We use the following multi-alphabet version of the finite trie
count from the companion theorem. If \(W\) is a nonempty finite
set of strings of length \(\ell\) over possibly varying
finite alphabets, at most \(|W|-1\) positions can be first
difference positions between two of its strings. Indeed the
prefix trie has \(|W|\) leaves, and the identity
\[
       \sum_{\text{internal nodes }u}(\deg^+(u)-1)=|W|-1
\]
follows by counting edges. Every genuine branching node
contributes at least one to this sum; each first difference
position comes from a branching node. For \(W=\varnothing\) the
set of first difference positions is empty, likewise for a
singleton. This argument covers alphabets with more than two
symbols, unlike a formula specifically counting binary
branching nodes.

Since \(|W_m|\le m+1\), when \(W_m\) is nonempty at most \(m\)
positions of \(J_m\) can be occupied by first differences.
The interval \(J_m\) has \(m+2\) positions. Hence in every case
we can choose a position \(i_m\in J_m\) that is **not** a first
difference position of two tuples in \(W_m\).

This allows us to define a single predictor on \(P_h\), whose
domain is \(D=\{i_m:m\in A\}\). The intervals \(J_m\) are
disjoint, so \(D\) really is infinite. For a prefix
\(p\in\prod_{j<i_m}h(j)\), define \(\pi_{i_m}(p)\) as follows:

* If some \(w\in W_m\) agrees with \(p\) on the already known
  positions \(J_m\cap i_m=[a_m,i_m)\), use \(w(i_m)\).
* If no such tuple exists, use the default output \(0\in h(i_m)\).

The first clause gives a unique digit independent of the possible
choice of \(w\). Two agreeing tuples with different digits at
\(i_m\) would have their first difference there, contrary to
the choice of \(i_m\). This construction also handles an empty
\(W_m\), through the second clause, or the case \(i_m=a_m\), when
the restricted prefix is empty. Each predictor is a total function
on the **complete** prior prefix space \(\prod_{j<i_m}h(j)\);
it is permissible to use only the indicated subinterval of that
prefix.

For every \(f\in F\) and every \(m\in A\) with
\(f\upharpoonright J_m\in W_m\), the tuple
\(w=f\upharpoonright J_m\) is a witness in the first clause, giving
\[
       \pi_{i_m}(f\upharpoonright i_m)=f(i_m).
\]
Since each \(f\) has only finitely many exceptions to slalom
capture on \(A\), it has only finitely many exceptions on \(D\)
to this predictor. Thus \(\pi\) predicts the whole family \(F\),
contradicting the definition of \(F\).

It follows that \(X\notin\mathcal R_u\), which proves
\[
       \operatorname{non}(\mathcal R_u)
                     \le |X|=\mathfrak e_{\mathrm{ubd}}.
\]
Combined with (5) this establishes the stated equality. \(\square\)

## 4. Consequences and priority

The equality makes available established results about the evasion
numbers for the uniformity of the ideal in the source.

For example Brendle's Theorem C distinguishes the ordinary evasion
number, \(\mathfrak e_{\mathrm{ubd}}\), and the finite evasion
number. Thus this identification relates the new ideal to an
invariant whose forcing behaviour has already been studied for
decades; it does not claim that those earlier cardinal-characteristic
results themselves are new. If
\(\mathfrak e_{\mathrm{ubd}}>\aleph_1\), then every set of size
\(\aleph_1\) is in \(\mathcal R_u\), so \(\mathrm{BC}(\mathcal R_u)\)
fails in that model. Conversely, the equality
\(\mathfrak e_{\mathrm{ubd}}=\aleph_1\) only produces an uncountable
set outside the ideal; it does not rule out others inside it.

No exact equality is asserted for
\(\operatorname{add}(\mathcal R_u)\),
\(\operatorname{cov}(\mathcal R_u)\), or
\(\operatorname{cof}(\mathcal R_u)\).
The original broadly phrased part (b) therefore receives the
explicit uniformity calculation, not a purported solution to
every requested invariant.

The source definition and latest v2 Question 8.1(b) were checked.
Brendle's original paper defines \(\mathfrak e_{\mathrm{ubd}}\)
as above. Public searches and the available WRS indexes for the
source paper, original question, and links between the Raisonnier
ideal and evasion numbers did not reveal an existing proof of
this precise equality in this research pass. This is not a proof
of novelty.

### References

1. S. Dialiatsis and Y. Khomskii, *Combinatorial Properties of the
   Raisonnier Filter*, [arXiv:2602.23340v2](https://arxiv.org/abs/2602.23340v2),
   Question 8.1(b).
2. J. Brendle, *Evasion and prediction — the Specker phenomenon
   and Gross spaces*, [arXiv:math/9309204v1](https://arxiv.org/abs/math/9309204v1),
   Section 3.1 and Theorem C.
3. Companion proof, *A sparse-slalom characterization of the
   unbounded Raisonnier ideal*, answering Question 8.1(a).


## Independent AI audit (2026-12-27)

Candidate paper proof, not Lean-verified or peer-reviewed. The exact uniformity question is one part of Q8.1(b); the companion slalom theorem is [here](RaisonnierSparseSlaloms.md). Brendle's §3.1 was checked for finite varying alphabets and full prior-prefix prediction on an infinite domain common to a family. The lower-bound history count is exactly 2^E(m), and for the upper bound invalid binary codes can be discarded without losing any hit on a genuine encoded member. The multi-alphabet trie argument supplies an unused first-difference position and hence a well-defined total predictor on complete prefixes. Theorem C concerns the already-established evasion invariants, not a new consistency theorem here. Hexagon catalog searches for `evasion number`, `unbounded evasion`, `Raisonnier`, and `Brendle` found no works, with source-identifier and author searches previously checked for the companion proof. No exact prior answer was located; this does not guarantee priority. The other cardinal invariants remain open in this note.
