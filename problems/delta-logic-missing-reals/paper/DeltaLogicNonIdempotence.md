# A homogeneous forcing model for two Delta-logics, and simultaneous failure of provable idempotence

## Questions and result

J. Väänänen and U. Ya'ar, *Inner models from extended logics and the
Delta-operation*, [arXiv:2508.07892v3](https://arxiv.org/pdf/2508.07892v3#page=15),
Questions 34(2)--(3) and 35 (pp. 14--15), ask about the Axiom
of Choice, containment of all reals, and idempotence of the inner
models \(C(\Delta(Q_1))\), \(C(\Delta(Q_1,W))\). Their
Theorem 16 codes a Cohen real using independent Suslin trees;
the paragraph preceding Question 35 explicitly proposes that
its construction might give failure of idempotence, but the
authors do not know whether the coded facts can be recovered
without their witnesses.

We prove the following, using a homogeneous variant of that
coding method. We use the universally valid guarded Delta
definition from the companion note [*Two nontrivial Delta-logic
inner models which omit reals*](DeltaLogicMissingReals.md) (which also gives an independent
shorter answer to Question 34(3) using Laver's theorem).

**Theorem.** Relative to ZFC, there is a universe \(W\) which
is a set-forcing extension of \(L\), and a Cohen real \(a\)
over \(L\), for which
\[
 C(\Delta(Q_1))^W=C(\Delta(Q_1,W))^W
 =\mathrm{HOD}^W=L[a].
 \tag{1}
\]
Here the \(W\) inside the expression \(\Delta(Q_1,W)\) denotes
the well-ordering quantifier, not the universe \(W\). In addition,
\(W\) has another real \(b\notin L[a]\).
Recomputing the two logics and their constructible hierarchies
inside their common inner model gives
\[
 C(\Delta(Q_1))^{L[a]}=C(\Delta(Q_1,W))^{L[a]}=L
 \subsetneq L[a].                                  \tag{2}
\]
Thus neither model operator is provably idempotent in ZFC,
even when its first iterate is nontrivial and satisfies AC
(and in this particular example both operators agree).
This also shows that both may satisfy AC without containing
all reals. We do not claim to decide universal AC, or
consistency of nontrivial idempotence for both operators,
or whether the two operators can be distinct.

The main point is to arrange that all forcing **after** the
first coded Cohen real is weakly homogeneous. A single
specializing forcing is not assumed weakly homogeneous:
global color permutations alone need not align the colors
of two conditions on their common domain.

## 1. Independent homogeneous Suslin trees in \(L\)

We first give the tree construction so that no homogeneity
assumption on the specific trees in the source Theorem 16
is needed.

In \(L\), use a diamond sequence
\(\langle D_\alpha:\alpha<\omega_1\rangle\),
\(D_\alpha\subseteq\alpha\). Construct normal binary trees
\(T_n\subseteq 2^{<\omega_1}\), \(n<\omega\), with the following
properties:

1. For every \(n,\alpha\), the level \((T_n)_\alpha\) is a
   single orbit under finite bit flips on \(\alpha\). In
   particular it is nonempty and countable.
2. Every node has both immediate successors, and every node
   can be extended to any higher level.
3. For every nonempty finite \(I\subseteq\omega\), the
   synchronized product
   \[
      T_I=\bigcup_{\alpha<\omega_1}
         \prod_{n\in I}(T_n)_\alpha
   \]
   is Suslin (ordered by coordinatewise extension).

Start all trees at their empty roots. At a successor level,
put both one-bit extensions of each node in the new level,
which is again one finite-flip orbit.

For diamond guessing, as level \(\gamma\) is constructed,
choose an injection of all pairs \((I,\vec t)\), with
\(I\subseteq\omega\) nonempty finite and
\(\vec t\in\prod_{n\in I}(T_n)_\gamma\), into the ordinal
block \([\omega\cdot\gamma,\omega\cdot\gamma+\omega)\).
This is possible since that family is countable. Use
constructible choices throughout the construction.
There is a club of limit \(\alpha\) with
\(\omega\cdot\alpha=\alpha\); at such \(\alpha\) all the codes
of nodes of lower levels, and only those level blocks,
lie below \(\alpha\).

At a nonzero limit stage \(\alpha<\omega_1\), we have already
constructed countable normal truncated trees. We will choose
branches \(b_n\) of length \(\alpha\) through them and take
\((T_n)_\alpha\) to be the orbit of \(b_n\) under finite flips.
If \(D_\alpha\) decodes as a maximal antichain \(A\) of some
synchronized product \(T_I\restriction\alpha\), with
a single nonempty finite \(I\), impose the following
additional requirement. For a family \(F=(F_n:n\in I)\) of
finite subsets of \(\alpha\), flipping the bits in \(F_n\)
is an automorphism \(\pi_F\) of the truncated product, since
all earlier levels are finite-flip invariant. Thus the set
of nodes extending some element of \(\pi_F^{-1}[A]\) is
dense in this product. There are only countably many such
\(F\), as \(\alpha\) is countable. The level-reaching
requirements are also countable and dense by normality.
Choose a descending sequence of conditions (in the forcing
order, so nodes increase by extension) meeting all these
dense sets. Its coordinate unions \(b_n\), for \(n\in I\),
are branches of length \(\alpha\). At the other coordinates
choose arbitrary branches of length \(\alpha\) by
the countable recursion through higher levels. If there
was no valid diamond guess, choose arbitrary branches at
all coordinates.

The new level is countable, finite-flip closed, and
downwards coherence is preserved: any restriction of
\(b_n\) is already in the earlier levels, which are invariant
under finite flips. For any earlier node \(s\) of height
\(\eta<\alpha\), \(s\) and \(b_n\restriction\eta\) differ on
only finitely many coordinates, by the orbit property
on level \(\eta\). Hence some finite flip of \(b_n\) extends
\(s\). This proves the asserted extension/normality
properties inductively. If \(A\) was guessed, every tuple
at the new level in \(T_I\) is a finite flip \(\pi_F\) of
the chosen base tuple of branches. The dense requirements
ensure that the base tuple extends some node of
\(\pi_F^{-1}[A]\), so every new tuple extends a member of
\(A\). We say that \(A\) is sealed at level \(\alpha\).

For a maximal antichain \(A\) of the final \(T_I\), for club
many limit \(\alpha\) the restriction \(A\cap(T_I\restriction
\alpha)\) is maximal in the truncated tree. Indeed choose
for each \(t\in T_I\) a compatible member \(a_t\) of \(A\);
close \(\alpha\) under the heights of these witnesses for
every \(t\) of height \(<\alpha\). Countability of all
initial segments of levels supplies the club of closure
points. Compatibility here is comparability, since
synchronized nodes with a common extension are ordered
by height and one extends the other.
Intersect this club with the club of coding-block closure
points and use diamond on the set of codes of \(A\).
At the resulting stage \(\alpha\), the antichain restriction
is guessed and sealed. Every node at level \(\alpha\) or
higher extends an element of \(A\) at a level below \(\alpha\).
So no member of the antichain \(A\) itself can be at or above
\(\alpha\), and \(A\) is countable.
Every uncountable antichain extends to a maximal one,
so \(T_I\) is ccc.

Also \(T_I\) is a normal splitting \(\omega_1\)-tree:
its levels are countable and simultaneous extension is
possible in finitely many coordinates. An uncountable chain
would give a cofinal branch (by taking all its predecessors).
At each of uncountably many levels choose an immediate
successor off that branch; these successors form an
uncountable antichain. Thus ccc precludes an uncountable
branch, and \(T_I\) is Suslin. The synchronized product is
dense in the ordinary finite product of the tree forcings
because nodes at different heights can all be extended to
a common height.

Finally each \(T_n\) as a forcing notion is weakly
homogeneous. Given any two nodes \(p,q\), extend them to
nodes \(p',q'\) of one common level. Their difference is
finite; flipping just those coordinates on every level
is a tree automorphism sending \(p'\) to \(q'\). It sends
\(p\) to a node compatible with \(q\). This proves weak
homogeneity, while condition (3) gives independence.

## 2. A genuinely homogeneous coding forcing

We use the usual Baumgartner--Malitz--Reinhardt specializing
forcing \(S(T)\) for an \(\omega_1\)-Aronszajn tree \(T\):
conditions are finite partial functions \(p:T\to\omega\)
which take different values on distinct comparable nodes,
ordered by reverse inclusion. The BMR theorem says that
\(S(T)\) is ccc. Every finite product of copies of
specializing forcings on finitely many Aronszajn trees is
ccc: it is the specializing forcing of the finite disjoint
forest. To apply the tree theorem literally, add a common
root to the disjoint forest. The resulting tree is
Aronszajn, countable-level and height \(\omega_1\); incompatibility
of conditions with no root entry is the same as
incompatibility of their finite restrictions to the
forest. An uncountable antichain in the finite product
would therefore be an uncountable antichain of the
specializing forcing for this tree.

Define, instead of a single specializing forcing,
\[
       S^\infty(T)=\prod_{k<\omega}^{\mathrm{fs}}S(T).
\]
Every finite subproduct is ccc by the preceding argument;
the Delta-system lemma on finite supports gives ccc for
the entire product. (Indeed the same conclusion holds for
any set of coordinates under the finite-subproduct
hypothesis.) The generic in any one coordinate supplies a
specializing function on \(T\).
Moreover \(S^\infty(T)\) is weakly homogeneous: permute
its infinitely many identical coordinates to move the
finite support of one condition off the finite support of
the other condition. This preserves the forcing and makes
the two conditions compatible, independently of the
internal structure of \(S(T)\). This argument avoids any
unjustified homogeneity claim about \(S(T)\) itself.

Now let \(a\subseteq\omega\) be Cohen generic over \(L\),
and set \(M_0=L[a]\).
The constructible independent \(T_n\)'s still satisfy
their independence in \(M_0\).
For any finite product tree in \(L\), the product of its
ccc forcing with the countable Cohen forcing is ccc.
The elementary product lemma says that for ccc
\(P,Q\), \(P\times Q\) is ccc if and only if \(P\)
forces that \(\check Q\) is ccc (equivalently the reverse).
Consequently finite mixed tree products remain ccc in
\(L[a]\), and since normality and splitting are absolute,
they remain Suslin. The tree automorphisms from \(L\)
continue to prove weak homogeneity for each single
\(T_n\).

Work in \(M_0\). Put
\[
 P_n=
 \begin{cases}
   T_n,& n\in a,\\
   S^\infty(T_n),& n\notin a,
 \end{cases}\qquad
 R_a=\prod_{n<\omega}^{\mathrm{fs}}P_n .
 \tag{3}
\]
This is ccc. Here is the full finite-product check, which
also explains independence preservation. In a model where
all untouched finite synchronized products are Suslin,
forcing with one untouched tree \(T_n\) leaves the finite
products \(T_J\) not using \(n\) ccc, by independence and
the product lemma. If instead forcing with
\(S^\infty(T_n)\), first consider forcing with \(T_J\):
by independence this leaves \(T_n\) ccc and therefore
Suslin (and in particular Aronszajn), using the
normal-splitting argument above. Thus \(T_J\) forces
\(S^\infty(T_n)\) to be ccc by the finite forest argument.
The finite conditions of \(S^\infty(T_n)\) are absolute
between these universes, which have the same ordinals
and the same fixed ground-model tree as a set. The product
lemma now implies that \(S^\infty(T_n)\) forces \(T_J\)
to be ccc. In both cases the untouched product tree
remains normal splitting with countable levels, hence
Suslin. Induction over a finite list of selected indices
therefore gives ccc for every finite product of the
factors in (3). The fixed finite direct products are
forcing equivalent to the corresponding finite iterations
with checked next posets. Applying the Delta-system
lemma to the finite supports proves ccc of \(R_a\).

All factors of (3) are weakly homogeneous by Section 1
and the infinite-copy argument, so the finite-support
product is weakly homogeneous: use coordinatewise
automorphisms on its finitely many shared support
coordinates to make the conditions compatible.
Add also an independent Cohen factor
\(\operatorname{Add}(\omega,1)\). The product
\[
          P_0=R_a\times \operatorname{Add}(\omega,1)
\]
is still weakly homogeneous and ccc. (The extra Cohen
poset is countable.) In any corresponding extension of
\(M_0\), the added Cohen real \(b\) is not in \(M_0\), and
the following equation holds:
\[
       a=\{n<\omega:T_n\text{ has a cofinal branch}\}.
 \tag{4}
\]
For \(n\in a\) the generic branch witnesses the bit, and
for \(n\notin a\) a generic specializing function witnesses
its negation. Both kinds of witnesses persist in further
\(\omega_1\)-preserving extensions.

The remaining step is to make every Aronszajn tree special
without losing weak homogeneity of the entire forcing over
\(M_0\). For this purpose the usual arbitrary Martin's-axiom
iteration need not be used.

## 3. A canonical homogeneous iteration for special Aronszajn trees

In any ZFC universe with the given \(\omega_1\), let
\(\mathcal A\) be the set of all relations on domain
\(\omega_1\) which are Aronszajn tree orders of height
\(\omega_1\) with countable levels. Define
\[
           Q_{\mathrm{sp}}
          =\prod_{(T,k)\in\mathcal A\times\omega}^{\mathrm{fs}}S(T).
 \tag{5}
\]
This is a set forcing, canonically definable from
\(\omega_1\) (indeed parameter-free if \(\omega_1\) is
defined), with no-choice-of-bookkeeping involved. It has
three properties in every such universe:

* it is ccc, because any finite subproduct specializes
  a finite disjoint forest, and finite support gives
  ccc by the Delta-system lemma;
* it is weakly homogeneous: for each \(T\) appearing
  in the supports of both of two given conditions,
  permute its countably many \((T,k)\) coordinates
  to make those supports disjoint; no tree label
  needs to be changed;
* it makes all currently existing Aronszajn trees
  special, since every such tree is isomorphic to
  a tree order on \(\omega_1\), and the generic at
  any copy of the corresponding coordinate supplies
  the specializing function.

Let \(\lambda=\omega_2^{M_0}\).
After the initial \(P_0\) of Section 2, perform a
finite-support iteration of length \(\lambda\), taking
at each successor step the forcing (5) computed in the
then-current forcing extension. More explicitly use
\(P_{\alpha+1}=P_\alpha*\dot Q_{\mathrm{sp},\alpha}\)
for \(\alpha<\lambda\), and the finite-support direct
limit at limits, with \(P_0\) the initial complete
forcing. The actual iterands are set-sized because
\(\mathcal A\subseteq\mathcal P(\omega_1^2)\) in each
stage. The usual finite-support ccc iteration theorem
shows that \(P_\lambda\) is ccc; in particular all
cardinals including \(\omega_1,\lambda\), and regularity
of \(\lambda\), are preserved.

We verify that \(P_\lambda\) is also weakly homogeneous
over \(M_0\), including the issue of lifting
automorphisms through a name depending on earlier
forcing. Work with the Boolean completions
\(B_\alpha=\mathrm{RO}(P_\alpha)\) and their canonical
complete embeddings; the finite-support iteration
has the dense usual two-step and finite-support
representations. At a successor step the name of (5)
is forced to be the unique set forcing defined by
its fixed formula and checked \(\omega_1\):
under every automorphism \(\pi\) of \(B_\alpha\),
\[
         \Vdash_{B_\alpha}
          \pi(\dot Q_{\mathrm{sp},\alpha})
                     =\dot Q_{\mathrm{sp},\alpha}.
 \tag{6}
\]
This follows from invariance of forcing under
automorphisms and uniqueness of the indicated
definition; the checked ordinal is fixed.
We can equivalently use the uniquely defined
Boolean completion of (5), which also satisfies (6).

Consequently any automorphism \(\pi\) of \(B_\alpha\)
lifts to the two-step Boolean extension by sending
\((p,\dot q)\) to \((\pi(p),\pi(\dot q))\) in its
dense representation (names equal when forced equal
are identified). The inverse comes from \(\pi^{-1}\).
Also, any \(B_\alpha\)-name \(\dot\tau\) forced to be
an automorphism of the second forcing induces an
automorphism above the identity on \(B_\alpha\),
\((p,\dot q)\mapsto(p,\dot\tau(\dot q))\), with the
named inverse. These are order- and
incompatibility-preserving bijections of the
two-step forcing up to forcing equivalence and
therefore give automorphisms of its Boolean completion.

If \(B_\alpha\) is weakly homogeneous, given two
nonzero two-step conditions, first use a lifted
automorphism to make their \(B_\alpha\) coordinates
compatible. Choose a common nonzero lower bound
\(r\) of those coordinates. Below \(r\) the second
forcing is weakly homogeneous, so below \(r\) an
automorphism makes the two second coordinates
compatible. Use the forcing maximum principle
and mixing to choose a name for such an
automorphism below \(r\) and for the identity
on the complement of \(r\). Its induced
automorphism of the two-step forcing makes the
whole two-step conditions compatible, possibly
after restricting to a nonzero refinement of
\(r\). This proves weak homogeneity at the
successor; arbitrary positive Boolean values
are handled by choosing positive two-step
conditions below them.

At a limit stage \(\eta\), the union of the
canonically embedded \(B_\alpha\)'s,
\(\alpha<\eta\), is dense in \(B_\eta\):
each finite-support condition has bounded
coordinate support, with all its names
belonging to the earlier forcing at the
coordinates in that support. Any previously
chosen automorphism of \(B_\alpha\) can be
extended through all later successor stages
by the first lift above. At limit stages a
coherent family of extensions defines an
automorphism on the dense direct union and
thus on its Boolean completion. Given two
positive elements in \(B_\eta\), take positive
approximations from a common earlier
\(B_\alpha\); weak homogeneity there, followed
by these compatible lifts to \(B_\eta\),
makes them compatible. This proves the
limit case and the claimed weak homogeneity
of the entire iteration, because \(P_0\)
is weakly homogeneous by Section 2.

Let \(W\) be the resulting extension of \(M_0\).
Every Aronszajn tree in \(W\) is special.
Indeed, code the tree as a relation on \(\omega_1\).
A ccc nice name for this subset of \(\omega_1^2\)
uses at most \(\omega_1\) many conditions:
there are \(\omega_1\) possible pairs and at
most countably many deciding conditions
per pair. Each condition in the finite-support
representation has bounded support. As
\(\lambda\) is regular and \(>\omega_1\),
the entire name has appeared at some stage
\(\alpha<\lambda\).
There the tree is already Aronszajn: the
tree order, its predecessor order types,
and its height are absolute downwards
from \(W\) between these models of ZFC
when the order relation and nodes are fixed,
and the common \(\omega_1\) has not changed.
An uncountable level or cofinal branch in
the earlier model would persist to \(W\),
so neither existed at the earlier stage.
Equivalently the earlier model has all
the same level sets by computing
predecessor order types, and cannot
see an earlier-countable level become
uncountable or an earlier-uncountable
level become countable in this ccc
extension. Thus it is one of the trees
specialized by the next iterand (5).
The specializing function remains in \(W\),
proving the assertion.

## 4. Exact identification of the two inner models

Equation (4) still holds in \(W\), because all later
forcing is ccc. Every tree in its constructible
sequence has the same levels and height as in \(L\)
and \(\omega_1^W=\omega_1^L\). Since all Aronszajn
trees are special in \(W\), the guarded complementary
Delta-definition from the companion note applies:
\[
     a\in C(\Delta(Q_1))^W.
\]
For precision its only hypotheses are that the ambient
universe is ZFC, every ordinary Aronszajn tree is special,
and the tree codes and their level maps belong to the
inner model hierarchy with the true \(\omega_1\).
The guard reduces arbitrary interpreted (possibly
non-well-founded) level orders to a countable-level
\(\omega_1\)-tree of predecessor histories, so validates
the two reduct classes on **all** structures.
It does not assume that the branch or specializing
function is present in a given transitive level.
All tree and level-map codes here lie in \(L\), hence
in the relevant inner model. The formula at a level
containing the codes defines the real \(a\).

Any transitive inner model of ZF containing all
ordinals and the set of ordinals \(a\) contains
the relativized constructible universe \(L[a]\),
by its usual absolute recursive construction.
The source's Fact 7 gives these inner-model
properties for both Delta-logics. Fact 8
and the finite syntactic codes for \(L(Q_1)\)
and \(L(Q_1,W)\) give
\[
       L[a]\subseteq C(\Delta(Q_1))^W
       \subseteq C(\Delta(Q_1,W))^W
       \subseteq \mathrm{HOD}^W.                   \tag{7}
\]

For completeness, weak homogeneity of the whole
set forcing \(P_\lambda\in M_0\) implies
\(\mathrm{HOD}^W\subseteq M_0=L[a]\), with no
ordinal-definability requirement on \(P_\lambda\)
in \(M_0\). To see this, first observe that
every ordinal-definable subset \(A\) of a fixed
ordinal in \(W\) is in \(M_0\). Just as in
the companion note, automorphisms fix checked
ordinal parameters, hence any sentence with
only those parameters is decided by the top
condition. Using the ground-model forcing
relation one recovers \(A\) in \(M_0\) by
Separation. To pass from ordinal subsets to
arbitrary \(x\in\mathrm{HOD}^W\), the
transitive closure of \(\{x\}\) has a
canonical ordinal-definable well-order in
\(W\): use any definable global well-order
of the individual ordinal-definable sets,
restricted to this set (the set itself
is ordinal-definable from parameters
defining \(x\)). Encode its membership
relation by a subset of the square of the
well-order's ordinal order type, hence
by an ordinal subset, and record the
ordinal index of \(x\). This code is
ordinal definable, so belongs to \(M_0\).
Its relation is well-founded extensional
in \(M_0\) (well-foundedness is downwards
absolute and extensionality is bounded).
The Mostowski collapse in \(M_0\)
agrees with the collapse in \(W\), by
uniqueness. Its distinguished element
is \(x\). This gives \(x\in M_0\), as
required.

Combining (7) with this upper bound proves (1).
The additional Cohen real \(b\) is not in
\(M_0\) and persists in \(W\), so the common
inner model misses a real. It satisfies AC
because it is \(L[a]\).
Finally, in \(M_0=L[a]\), the same weak-homogeneity
argument for Cohen forcing over \(L\) gives
\(\mathrm{HOD}^{M_0}\subseteq L\). Since both
Delta logic inner models computed there
contain \(L\) and are contained in
\(\mathrm{HOD}^{M_0}\), each is \(L\).
This proves (2), and \(a\notin L\) ensures
strict failure of idempotence. \(\square\)

## Sources and scope

* Väänänen--Ya'ar, [arXiv:2508.07892v3](https://arxiv.org/pdf/2508.07892v3),
  Definitions 1, 6, Facts 7--8 (pp. 2--4), Fact 17, Lemma 18,
  Theorem 16, Claim 19 (pp. 6--8), and Questions 34--35
  (pp. 14--15). The construction here is a homogeneous
  modification of the independent-Suslin-tree approach
  from their proof.
* J. Baumgartner, J. Malitz and W. Reinhardt,
  *Embedding Trees in the Rationals*, Proc. National
  Acad. Sci. USA **67** (1970), 1748--1753
  ([DOI 10.1073/pnas.67.4.1748](https://doi.org/10.1073/pnas.67.4.1748)).
  We use the classical ccc finite specializing forcing
  theorem for Aronszajn trees, as recalled in the
  source's §3; the finite product/disjoint-forest
  application is explained above.
* Standard ZFC forcing results used are Jensen's
  diamond in \(L\), the ccc product lemma (the
  source's Fact 17), the finite-support ccc
  iteration theorem, and the basic forcing
  theorem including the maximum principle.
  The required family of independent weakly
  homogeneous Suslin trees is constructed in §1
  rather than assumed as a strengthening of
  the source's citation.
* The source also proves in Theorem 24 that if
  \(0^\sharp\) exists, it belongs to
  \(C(\Delta(Q_1,W))\). In the universe
  \(L[0^\sharp]\) this implies the latter
  operator is idempotent and nontrivial, since
  the inner model contains its entire
  relativized constructible universe. This
  is a direct consequence of the source under
  the stated existence hypothesis, not a
  new proof of consistency of idempotence
  for \(C(\Delta(Q_1))\).
* Question 35's provable-idempotence alternative
  is therefore answered negatively for both
  operators. The theorem does not settle its
  relative consistency question for both
  simultaneously; the other questions remain
  circumscribed as stated above.
* Public searches by arXiv identifier, authors,
  Delta-inner-model terminology and Question 35,
  including Hexagon/aiXiv indexed results, and
  the WRS answer/paper indexes, did not locate
  a corresponding answer. The source v3
  explicitly retains the question. This is
  not a certification of priority. The independent Hexagon catalogue search on 2026-12-27 for `Delta idempotence`, `Delta logic non-idempotence`, `2508.07892`, `homogeneous Suslin trees` and `Väänänen Ya’ar` returned no works. This is a complete candidate mathematical proof and not yet a formalized or peer-reviewed result.
