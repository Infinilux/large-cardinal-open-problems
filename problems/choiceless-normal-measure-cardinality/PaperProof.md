# A non-well-orderable family of normal measures with a well-orderable power set of the measurable cardinal

## 1. Question and answer

In [Asaf Karagila's open-problem list, Problem 7](https://karagila.org/problems)
(posted September 21, 2020), the author asks several questions about the
set of normal measures on a measurable cardinal in ZF. One explicit
subquestion is whether that set must be well-orderable.

**Answer to the well-orderability subquestion (relative consistency).**
Assume the consistency of ZFC with a supercompact cardinal. Then it is
consistent with ZF that an uncountable measurable cardinal \(\kappa\)
has a non-well-orderable set of normal measures, even though
\(\mathcal P(\kappa)\) is well-orderable. More precisely, there are
two symmetric-extension variants of the construction below:

1. With \(\theta=\kappa^+\), one model satisfies
   \(\mathrm{DC}_{<\theta}\) and contains a set \(\mathcal B\) of
   normal measures on \(\kappa\) such that every ordinal \(<\theta\)
   injects into \(\mathcal B\), but \(\theta\) does not inject into
   \(\mathcal B\). In particular, the set of all normal measures
   is not well-orderable.
2. Another model contains an infinite Dedekind-finite set
   \(\mathcal B\) of normal measures on \(\kappa\), and again
   \(\mathcal P(\kappa)\) remains well-orderable and the set of
   all normal measures is not well-orderable.

The set of all normal measures is linearly orderable in both of
these examples. Thus this is a negative answer to the separate
well-orderability question, not to the linear-orderability
question and not a construction of an amorphous set of *all*
normal measures.

The main idea is to code individual newly added subsets of
\(\kappa^+\) into **normal** measures without adding any subsets
of \(\kappa\). The code is evaluable in the choiceless model
without invoking Łoś's theorem there.

## 2. A uniform code from an ordinary normal measure

Work first in a ZFC model \(W\) in which \(\kappa\) is supercompact,
and let \(\theta=\kappa^+\). Fix for each \(\alpha<\theta\)
a well-order \(R_\alpha\) of a subset \(D_\alpha\subseteq\kappa\)
of order type \(\alpha\). For \(\xi<\kappa\) set
\[
 f_\alpha(\xi)
 =\operatorname{otp}\bigl(R_\alpha\restriction(D_\alpha\cap\xi)\bigr).
 \tag{1}
\]
This is \(<\kappa\), since the restricted well-order has cardinality
at most \(|\xi|<\kappa\). The sequence \((f_\alpha)_{\alpha<\theta}\)
is chosen once in \(W\).

In any ZFC extension of \(W\) that adds no subsets of \(\kappa\)
and preserves these cardinals, the same maps still have the following
property for every normal measure \(U\) on \(\kappa\):
\[
 j_U(f_\alpha)(\kappa)=\alpha,\qquad \alpha<\theta .
 \tag{2}
\]
Indeed, the normal ultrapower \(j_U\) has critical point \(\kappa\)
and \(j_U(D_\alpha)\cap\kappa=D_\alpha\). On \(\kappa\times\kappa\),
the relation \(j_U(R_\alpha)\) agrees with \(R_\alpha\), by
elementarity on each pair of ordinals below the critical point.
Evaluating the image of (1) at \(\kappa\) gives the same well-order
of type \(\alpha\) inside the transitive ultrapower. Its order type
is absolute. Normality is what identifies the class of the identity
function with the seed \(\kappa\).

For a function \(\ell:\kappa\to V_\kappa\) and a normal measure
\(U\), define the set
\[
 C(\ell,U)=
 \left\{\alpha<\theta:
    \{\xi<\kappa:f_\alpha(\xi)\in\ell(\xi)\}\in U
 \right\}.
 \tag{3}
\]
This is an ordinary separation definition from sets. It still makes
sense with exactly the same meaning in the symmetric models below.
In a ZFC universe where the ultrapower is available, (2) and the
ordinary ultrapower computation give
\[
 C(\ell,U)=j_U(\ell)(\kappa)\cap\theta.
 \tag{4}
\]

### The supercompact guessing fact

In ZFC, if \(\kappa\) is supercompact and \(x\subseteq\theta\),
there are a function \(\ell:\kappa\to V_\kappa\) and a normal
measure \(U\) on \(\kappa\) with
\[
 C(\ell,U)=x.
 \tag{5}
\]
To verify this from Laver's classical theorem, choose a supercompactness
embedding \(j:W\to M\) such that \(M^\theta\subseteq M\),
\(j(\kappa)>\theta\), and \(j(\ell)(\kappa)=x\), for a Laver
function \(\ell\). Let
\[
 U=\{a\subseteq\kappa:\kappa\in j(a)\}
\]
be the derived normal measure and \(j_U:W\to M_U\) its ultrapower.
The usual factor map
\[
 k:M_U\longrightarrow M,\qquad
 k([g]_U)=j(g)(\kappa)
\]
satisfies \(k\circ j_U=j\) and \(k(\kappa)=\kappa\).

Both \(M_U\) and \(M\) contain the ground universe's subsets of
\(\kappa\): the normal-measure ultrapower is closed under
\(\kappa\)-sequences of its elements, and the supercompactness
target is closed under \(\theta\)-sequences. Consequently they
have the correct \(\kappa^+\). For clarity, they contain all ground
well-orders on subsets of \(\kappa\) and compute their order
types correctly, and they cannot have a well-order of a subset
of \(\kappa\) whose type reaches the ground \(\kappa^+\).
Elementarity then gives \(k(\theta)=\theta\). Also \(k\) fixes
each ordinal below \(\theta\): every such ordinal is the order
type of a well-order on a subset of \(\kappa\) in \(M_U\), and
\(k\) fixes that relation because it fixes all its possible
ordered-pair members and its domain is below the fixed cardinal
\(\kappa\).

Put \(y=j_U(\ell)(\kappa)\). Then
\[
 k(y)=k(j_U(\ell))(\kappa)=j(\ell)(\kappa)=x.
\]
Since \(x\subseteq\theta=k(\theta)\), elementarity gives
\(y\subseteq\theta\). For each \(\alpha<\theta\),
\(k(\alpha)=\alpha\), so \(\alpha\in y\) iff
\(\alpha\in x\). Thus \(y=x\), proving (5) using (4).
This proof takes place in ZFC only.

Here the large-cardinal input is the standard Laver function
theorem, not a new fine-structural or measure-counting theorem.
See R. Laver, *Making the supercompactness of \(\kappa\)
indestructible under \(\kappa\)-directed closed forcing*,
Israel J. Math. **29** (1978), 385–388,
[DOI 10.1007/BF02761175](https://doi.org/10.1007/BF02761175).

## 3. One-coordinate names assigning measures to new subsets

Starting from a supercompact cardinal, perform the Laver preparation
and let \(W\) now denote the prepared ZFC ground, so that \(\kappa\)
is indestructibly supercompact under \(<\kappa\)-directed-closed
set forcing. Work with \(\theta=(\kappa^+)^W\) and fix (1) in \(W\).

Let \(Q=\operatorname{Add}(\theta,1)\), taking conditions to be
partial maps from \(\theta\) to \(2\) of size \(<\theta\), ordered
by reverse inclusion. Write \(\dot x\) for the name for its
generic subset of \(\theta\).

The forcing \(Q\) is \(<\theta\)-closed and
\(<\kappa\)-directed-closed: a directed family of \(<\kappa\)
conditions consists of compatible functions and its union is a
condition. Thus \(\kappa\) remains supercompact in any
\(W[x]\) obtained by forcing with \(Q\). The forcing adds no
sequences of ground ordinals of length \(<\theta\);
in particular \(V_\kappa\), \(\mathcal P(\kappa)\), and
\(\kappa^+\) are unchanged. Every function
\(\ell:\kappa\to V_\kappa\) in \(W[x]\) belongs to the fixed,
well-orderable ground set
\[
 \Lambda=({}^\kappa V_\kappa)^W.
\]
For the last assertion choose a ground well-order of \(V_\kappa\)
and use \(<\theta\)-distributivity on the resulting \(\kappa\)-sequence
of ordinal indices.

By (5), applied in the ZFC extension \(W[x]\), there are
\(\ell\in\Lambda\) and a normal measure \(U\) on \(\kappa\) with
\(C(\ell,U)=x\), using the same ground sequence (1).
Hence in \(W\), the forcing theorem and maximum principle give
\(Q\)-names \(\dot\ell,\dot U\) such that
\[
 1_Q\Vdash
 \dot\ell\in\check\Lambda,\quad
 \dot U\text{ is a normal measure on }\check\kappa,\quad
 C(\dot\ell,\dot U)=\dot x .
 \tag{6}
\]
Choose \(p\in Q\) and \(\ell_*\in\Lambda\) with
\(p\Vdash\dot\ell=\check\ell_*\). Then
\[
 p\Vdash C(\check\ell_*,\dot U)=\dot x .
 \tag{7}
\]
Only this one fixed ground function will be used for all later
coordinates. In particular, no assumption that the originally
prepared Laver function is still a Laver function for newly added
sets is required.

## 4. The symmetric extension

Let \(I=\theta\), and let
\[
 P=\operatorname{Add}(\theta,I)
\]
consist of partial functions \(I\times\theta\to2\) of size
\(<\theta\), ordered by reverse inclusion. Let \(G\subseteq P\)
be generic over \(W\), and let \(x_i\subseteq\theta\) be the
Cohen subset at column \(i\).

Use the group of all ground permutations \(\pi\) of \(I\),
acting by permutation of columns:
\((\pi q)(\pi(i),\xi)=q(i,\xi)\). For \(S\subseteq I\), write
\(\operatorname{fix}(S)\) for its pointwise stabilizer.
Use either of the two normal filters generated by these groups
for, respectively,
\[
 |S|<\theta
 \quad\hbox{or}\quad |S|<\omega .
 \tag{8}
\]
Let \(N\) denote the corresponding hereditarily symmetric extension.
By the symmetric extension theorem, \(N\) is a transitive model
of ZF with \(W\subseteq N\subseteq W[G]\).
Every \(x_i\) and the whole one-coordinate extension \(W[x_i]\)
are contained in \(N\): a \(Q\)-name translated to column \(i\)
and all its subnames are fixed by \(\operatorname{fix}(\{i\})\).

In the \(<\theta\)-support version, the normal filter is
\(\theta\)-complete (a union of fewer than \(\theta\) ground
supports of size \(<\theta\) has size \(<\theta\), since \(\theta\)
is regular). The forcing \(P\) is \(<\theta\)-closed. Therefore
\[
 N\models\mathrm{DC}_{<\theta}.
 \tag{9}
\]
For this we can use A. Karagila, *Preserving Dependent Choice*,
Bull. Polish Acad. Sci. Math. **67** (2019), 19–29,
[arXiv:1810.11301](https://arxiv.org/pdf/1810.11301), Lemma 3.1
([DOI 10.4064/ba8169-12-2018](https://doi.org/10.4064/ba8169-12-2018)).
The lemma uses the \(<\theta\)-closure of forcing and
\(\theta\)-completeness of the normal filter to show closure of
the symmetric extension under sequences of length \(<\theta\)
in the full extension: successively decide a name for each value
in a hereditarily symmetric name, take a common stronger
condition, and intersect their stabilizers. This gives one
hereditarily symmetric name for the sequence. The full extension
satisfies Choice, so that closure implies (9).

Both \(P\) and \(Q\) add no sequences of ground ordinals of length
\(<\theta\). Thus \(N\), every \(W[x_i]\), and \(W[G]\) have exactly
the same subsets of \(\kappa\) as \(W\), and \(\theta\) is still
\(\kappa^+\) in these models. A normal measure in \(W[x_i]\) is
still a normal measure in \(W[G]\), and hence also in \(N\) if it
belongs there. For detail:

* Its domain \(\mathcal P(\kappa)\) has not changed.
* A sequence of length at most \(\kappa\) of subsets of
  \(\kappa\) can be coded as a subset of
  \(\kappa\times\kappa\); no such subset is new.
  Thus neither a failure of \(<\kappa\)-completeness nor a
  counterexample to closure under diagonal intersections is
  introduced in \(W[G]\).
* These assertions about \(U\) and the common domain persist
  to the inner model \(N\).

In particular the subsets of \(\kappa\) have the ground
well-order in \(N\), even though there will be a non-well-orderable
family of subsets of that power set.

## 5. An internal injection into the normal measures

For each \(i\in I\), translate the ground \(Q\)-name \(\dot U\)
from (6) to its copy \(\dot U_i\) over column \(i\). Let \(p_i\)
be the copy of \(p\) on that column. Put
\[
 A_p=\{x_i:i\in I,\ p\subseteq x_i\}.
 \tag{10}
\]
Here \(p\subseteq x_i\) means that the characteristic function of
\(x_i\) extends the partial function \(p\). Equivalently,
\(p_i\in G\). A translated single-column name has support
\(\{i\}\), and translation commutes with every column permutation.

Consider the following name, using the ordinary canonical
ordered-pair name notation:
\[
 \dot F=
 \{\,(\langle\dot x_i,\dot U_i\rangle^\bullet,p_i):
     i\in I\,\}.
 \tag{11}
\]
It has empty support: a column permutation carries its pair at
\(i\) exactly to its pair at \(\pi(i)\).
All pair subnames are hereditarily symmetric since they come from
a single column. Thus \(F=\dot F^G\) is an element of \(N\), and
its domain is \(A_p\in N\).

For \(i\) with \(p_i\in G\), the value \(U_i=\dot U_i^G\)
belongs to \(W[x_i]\), so it is a normal measure in \(N\) by
Section 4. Equation (7) gives
\[
 C(\ell_*,U_i)=x_i .
 \tag{12}
\]
The set of ordinals on the left is defined by (3). All its parameters,
the family (1), the function \(\ell_*\), and the measure \(U_i\),
are in \(N\). Evaluation of (3) is absolute here: its inner subsets
of \(\kappa\) are computed from ground functions, and membership
in the given set \(U_i\) is unchanged. Therefore (12) holds
*inside \(N\)* without using an internal ultrapower or any
choiceless version of Łoś's theorem.

The \(x_i\)'s are pairwise distinct: for two different columns it
is dense to give them opposite bits at a previously unused
coordinate. Equation (12) with the same \(\ell_*\) implies that
different \(i\)'s satisfying (10) give different measures \(U_i\).
Consequently (11) is the graph in \(N\) of an injection
\[
 F:A_p\hookrightarrow \mathrm{NM}_\kappa^N.
 \tag{13}
\]
Its image \(\mathcal B\) is a set of actual normal measures in
\(N\), and \(F\) is a bijection between \(A_p\) and \(\mathcal B\).

## 6. Non-well-orderability and the two stronger variants

We give the support argument also for the restricted family \(A_p\).
For any ground set \(S\subseteq I\) of size \(<\theta\), the set
of conditions that force \(p\subseteq x_i\) for some
\(i\notin S\) is dense. Indeed, given \(q\in P\), its set of
mentioned columns has size \(<\theta\); choose a fresh
\(i\notin S\) outside those columns and take the condition
\(q\cup p_i\). More generally, the conditions that do this on
\(\eta\) distinct fresh columns are dense for each
\(\eta<\theta\), since the union of \(\eta\) many copies of
\(p\) and \(q\) still has size \(<\theta\).
In particular \(A_p\) is infinite, also in the finite-support
variant.

Suppose \(b:\delta\to A_p\) belongs to \(N\) for some ordinal
\(\delta\). Choose a hereditarily symmetric name \(\dot b\)
with support \(S\) of the permitted size in (8).
We claim that
\[
 \operatorname{ran}(b)\subseteq\{x_i:i\in S\}.
 \tag{14}
\]
Otherwise \(b(\gamma)=x_i\) for some \(\gamma<\delta\) and
\(i\notin S\). By the forcing theorem in \(W[G]\), choose
\(q\in G\) forcing that \(\dot b\) is a function and
\(\dot b(\check\gamma)=\dot x_i\). We can strengthen \(q\)
within \(G\) to include \(p_i\), since \(x_i\in A_p\).

Choose a fresh \(j\notin S\) distinct from \(i\) and outside
all columns mentioned by \(q\); this is possible since
\(|I|=\theta\). Let \(\pi\) exchange \(i,j\) and fix all
other columns. Then \(\pi\dot b=\dot b\) by its support,
and \(\pi\dot x_i=\dot x_j\), so \(\pi q\) forces
\(\dot b(\check\gamma)=\dot x_j\). The two conditions
\(q,\pi q\) are compatible: off these two columns they
are identical, and the original \(q\) is empty at column \(j\).
Their union has size \(<\theta\), and forces equal values for
the same function argument. Extend this union by choosing a
fresh ordinal coordinate and assigning different bits on the
two columns. The stronger condition forces
\(\dot x_i\ne\dot x_j\), a contradiction. This proves (14).

The density argument preceding (14) now shows that no such
ordinal-domain function can enumerate \(A_p\); it always misses
some \(x_i\) with \(i\notin S\) and \(p\subseteq x_i\).
Thus \(A_p\) is not well-orderable in either model.

In the \(<\theta\)-support version, (14) excludes
any injection \(\theta\to A_p\) (it would also be an injection
in \(W[G]\) into a set of size \(<\theta\), contrary to the
preservation of \(\theta\)). On the other hand for each
\(\eta<\theta\) there is a well-ordered sequence of \(\eta\)
distinct columns satisfying \(p_i\in G\) in the full
extension, by the density argument. The sequence of their
indices is a length-\(\eta\) ordinal sequence, hence in \(W\).
The canonical name for the sequence of those \(x_i\)'s is
hereditarily symmetric, with support the set of its indices
of cardinality \(<\theta\). Therefore \(N\) contains an
injection \(\eta\to A_p\). Transferring by (13) proves
the claimed cardinal behavior of \(\mathcal B\), together
with (9).

In the finite-support version, (14) makes the range of every
ordinal-indexed map into \(A_p\) finite. In particular there
is no injection \(\omega\to A_p\). Since \(A_p\) is infinite,
it is Dedekind-finite, and so is its bijective image
\(\mathcal B\) in (13).

Finally, in either version, if the set of all normal measures
were well-orderable, then its subset \(\mathcal B\) would be
well-orderable, a contradiction.

## 7. Limits and attribution

These models do not refute the separate linear-orderability
question: because \(\mathcal P(\kappa)\) has a ground well-order,
all of its subsets can be linearly ordered lexicographically
using the least differing coordinate, and the set of normal
measures inherits that order. We assert only an infinite
Dedekind-finite *subfamily* in the finite-support model, not
Dedekind finiteness or amorphousness of the entire set of
normal measures.

The ordinary Laver preparation and normal-measure factor map,
the standard symmetric Cohen construction, and preservation
of dependent choice are existing tools. Their combination
uses uniform measure-decoding (3) and the invariant graph
(11) to exhibit the family of normal measures inside the actual
choiceless universe. A normal measure on a single intermediate
extension is used only because the subsequent forcing genuinely
introduces no new subsets or relevant sequences on \(\kappa\).

The exact question is from Karagila's still-public 2020 problem
list, not a claim that all aspects of Problem 7 have been solved.
Public literature searches (including the author's list, WRS's
answer and paper indexes, and publicly indexed preprint sites)
found results on possible **well-ordered numbers** of normal
measures, and various positive well-orderability results under
stronger choiceless large-cardinal hypotheses, but no matching
negative answer to this subquestion. This is a relative
consistency candidate paper proof, not a claim of Lean or human
peer-review verification.
