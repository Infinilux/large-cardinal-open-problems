# Projective type exactly characterizes dual Dedekind infinitude of the power set of an amorphous set

## Problems and result

Yifan Hu, Ruihuan Mao and Guozhen Shen, *Amorphous sets and dual
Dedekind finiteness*, Annals of Pure and Applied Logic **177**
(2026), 103723, [DOI 10.1016/j.apal.2026.103723](https://doi.org/10.1016/j.apal.2026.103723),
[arXiv:2510.13508v1](https://arxiv.org/pdf/2510.13508v1#page=9),
Questions 6.1 and 6.2, asks whether an amorphous set with dually
Dedekind infinite power set must be of projective type, and whether
there can be a sequence of amorphous sets \(A_n\) such that
\(\mathcal P(A_n)^n\) is dually Dedekind finite but
\(\mathcal P(A_n)^{n+1}\) is dually Dedekind infinite.

We give an affirmative answer to Question 6.1 and a negative answer
to Question 6.2, by proving the following in ZF.

**Theorem.** If \(A\) is an amorphous set which is not of projective
type, then \(\mathcal P(A)^n\) and \(\operatorname{fin}(A)^n\) are
dually Dedekind finite for every finite \(n\). In fact, for every
amorphous \(A\) and \(1\le n<\omega\), the following are equivalent:

1. \(A\) is of projective type.
2. \(\mathcal P(A)\) is dually Dedekind infinite.
3. \(\mathcal P(A)^n\) is dually Dedekind infinite.
4. \(\operatorname{fin}(A)^n\) is dually Dedekind infinite.

The implications from (1) to (2) and (4) use the source's Theorem
3.2, which already proves that a projective-type amorphous set has
dually Dedekind infinite \(\operatorname{fin}(A)\) and power set.
The new implication from (3) or (4) to (1) is proved below.

Recall that amorphous means that \(A\) is infinite but every subset
of \(A\) is finite or cofinite; dually Dedekind finite means that
every surjection of the set onto itself is injective. We write
\(\operatorname{fin}(A)\) for the finite subsets of \(A\).

We use the exact definition of projective type in §3 of the source.
A pregeometry on \(A\) is a function
\(\operatorname{cl}:\operatorname{fin}(A)\to\operatorname{fin}(A)\)
which is an extensive, monotone, idempotent closure operator, satisfies
exchange, and has the following local homogeneity property: whenever
finite closed \(S\subseteq T\) and \(a,b\in T\setminus S\) are given,
there is a permutation of \(T\) preserving the closure of all
finite subsets of \(T\), fixing \(S\) pointwise, sending \(a\) to \(b\),
and extensible to a closure-preserving permutation of each finite
closed \(U\supseteq T\).
It is degenerate if for every nonempty finite \(S\),
\(\operatorname{cl}(S)=\bigcup_{a\in S}\operatorname{cl}(\{a\})\).
An amorphous set is of projective type if it admits a nondegenerate
pregeometry.

The argument below is entirely internal to ZF; in particular it
does not invoke compactness, saturation, a monster model, or a
simultaneous countable choice of parameters or enumerations.

## 1. Algebraic closure in a countable-language structure on an amorphous set

Fix an amorphous \(A\). Let \(M\) be any first-order structure on
domain \(A\) in a language with a specified enumeration of its
symbols and finite arities (the language used in §3 below has
natural-number codes). Algebraic closure is calculated in this
particular structure:
\[
 \operatorname{acl}(S)=
 \{a\in A:\text{some formula with parameters in } S
                 \text{defines a finite set containing }a\}.
\]
We claim that its restriction to finite \(S\) is a pregeometry
in the source's exact sense, including local homogeneity.
Here are the choice-free details.

**Finite ranges.** Every function \(A^k\to\omega\), for finite
\(k\), has finite range.
For \(k=0\) this is trivial. For \(k=1\), an infinite range would
be an infinite subset of \(\omega\); partition that range into two
infinite sets using its unique increasing enumeration. Their
nonempty-fiber preimages give two disjoint infinite subsets of
\(A\), contradicting amorphousness.
For the induction step, a function on \(A^k\times A\) has finite
nonempty range in its last coordinate for each fixed first tuple.
Taking the maximum of that finite range is a function \(A^k\to
\omega\); the induction hypothesis bounds those maxima and hence
the original range. This argument uses no choice of elements
from any of the fibers.

In particular, for each formula \(\varphi(x,\bar y)\) with one
object variable \(x\), its unary instances have finite or
cofinite solution sets, and there is a uniform natural-number
bound on the sizes of all the finite sides. Indeed the size of
the finite side of an instance is a uniquely defined integer
depending on the finite parameter tuple, so the preceding
finite-range observation gives a uniform bound. We may use
the same assertion with some fixed finite parameters included
in the formula.

**Finiteness of closure.** A countable sequence of finite
subsets of \(A\) has finite union. Otherwise, on that union the
map sending a point to the least index of a set containing it
would have infinite range: finite range would make the union
a finite union of finite sets. Split the infinite subset of
\(\omega\) in the range into two infinite sets as before;
the preimages contradict amorphousness.
For finite \(S\), choose any one enumeration of \(S\), and
enumerate the formulas with parameters from that finite list.
The set of formula codes is countable by construction; there
is no appeal to countable choice here. Keep the solution set
of each formula if it is finite, and the empty set otherwise.
The resulting sequence is canonically specified once the
finite parameter enumeration is fixed. Its union is exactly
\(\operatorname{acl}(S)\), which is finite by the observation
just proved.

Algebraic closure is extensive and monotone. To see idempotence,
let \(a\in\operatorname{acl}(\operatorname{acl}(S))\). Choose a
formula \(\psi(x,\bar b)\) defining a finite set containing
\(a\), where the finite tuple \(\bar b\) is from
\(\operatorname{acl}(S)\). For each of its finitely many
entries \(b_i\), choose a finite \(S\)-definable set \(B_i\)
containing it. If the given finite fiber of \(\psi\) has size
\(m\), form the \(S\)-formula saying that there exists a tuple
\(\bar y\in\prod_i B_i\) such that the fiber
\(\psi(M,\bar y)\) has size at most \(m\) and \(\psi(x,\bar y)\)
holds. Its solution set is finite, being a union of finitely
many sets of size at most \(m\), and it contains \(a\).
Thus \(a\in\operatorname{acl}(S)\).
All choices in this argument are from a single finite list.

**Exchange.** Let \(S\) be finite, and suppose
\[
   b\in\operatorname{acl}(S\cup\{a\})
            \setminus\operatorname{acl}(S),
      \qquad a\notin\operatorname{acl}(S).
\]
Choose an \(S\)-formula \(R(y,x)\) with \(R(b,a)\) and with
finite \(y\)-fiber at \(x=a\), of size at most \(m\).
Strengthen \(R\) by the condition that the \(y\)-fiber of
\(R(-,x)\) has size at most \(m\). The strengthened
formula, still denoted \(R\), satisfies \(R(b,a)\) and
all its \(y\)-fibers have size at most \(m\).

If its \(x\)-fiber \(R(b,M)\) is finite, this already
witnesses \(a\in\operatorname{acl}(S\cup\{b\})\).
Otherwise that fiber is cofinite, by amorphousness.
By the uniform bound on the sizes of finite unary
instances proved above, let \(N\) bound the finite
\(x\)-fibers of \(R(y,x)\). The set of \(y\)'s
with cofinite \(x\)-fiber is now definable over \(S\):
it is the set of \(y\)'s with at least \(N+1\)
distinct \(x\)'s satisfying \(R(y,x)\).
There can be at most \(m\) such \(y\)'s. Indeed
\(m+1\) cofinite \(x\)-fibers would have a nonempty
common intersection, producing an \(x\) whose
\(y\)-fiber had more than \(m\) elements.
Thus \(b\) belongs to a finite \(S\)-definable set,
contrary to the hypothesis. This proves exchange,
and interchanging the two variables gives the
equivalence required in the definition.

**Types and finite elementary maps.** A partial
elementary map between two finite subsets of the
domain means an injective map that preserves truth
of first-order formulas on all tuples from its
domain, in both directions, in the same structure
\(M\). For finite \(S\), any two points outside
\(\operatorname{acl}(S)\) have the same complete
unary type over \(S\). Indeed every unary formula
with parameters from \(S\) has finite or cofinite
solution set; in the finite case both points lie
outside it, and in the cofinite case both lie
inside it because the complement is finite and
\(S\)-definable.

More generally, suppose \(e:S\to S'\) is a
partial elementary bijection between finite
sets, and \(a\notin\operatorname{acl}(S)\),
\(a'\notin\operatorname{acl}(S')\). Then
\(e\cup\{(a,a')\}\) is partial elementary.
For any unary formula with parameters from
\(S\), both its finite and cofinite properties
are carried by \(e\), since the corresponding
finite-cardinality assertions are first-order.
Consequently the formula is true of \(a\)
if and only if its transport along \(e\)
is true of \(a'\).
Iterating this finite argument allows one
to send an ordered tuple of points successively
independent over \(S\) to any tuple of the same
length successively independent over \(S'\).

We also need an extension result for algebraic
points. Given a partial elementary bijection
\(e:S\to S'\) of finite subsets, it extends
to a partial elementary bijection
\[
       \operatorname{acl}(S)
             \longrightarrow\operatorname{acl}(S').
 \tag{1}
\]
To prove this without a saturation or
compactness argument, first add one
\(a\in\operatorname{acl}(S)\setminus S\).
Fix a formula defining a finite set
\(B\) over \(S\) which contains \(a\).
The transported formula over \(S'\)
defines a finite set \(B'\) of the same
cardinality. For each formula in the
complete type of \(a\) over \(S\),
restrict \(B'\) to the candidates
satisfying that transported formula.
These subsets of the finite set \(B'\)
have the finite intersection property
by partial elementarity of \(e\):
each finite conjunction is existentially
realized together with the formula
defining \(B\) on the original side.
The whole intersection is nonempty,
since otherwise the finitely many
points of \(B'\) would each have an
obstructing formula and a finite
subcollection of those formulas
would already have empty intersection.
Choose \(a'\) in the intersection.
It realizes the transported full type
of \(a\), including all inequalities
to the points of \(S\), so the
extension is partial elementary and
injective. Moreover \(a'\in
\operatorname{acl}(S')\) by the
formula defining \(B'\).

Continue finitely many times to
cover all of \(\operatorname{acl}(S)\),
which is finite. When adding further
points we retain the formula witnessing
algebraicity over the original \(S\),
so every new image remains in
\(\operatorname{acl}(S')\).
If a point of \(\operatorname{acl}(S')\)
were outside the range at the end,
the same one-point extension argument
to the inverse map would produce a
point of \(\operatorname{acl}(S)\)
outside the already exhausted domain.
This is impossible, proving (1).

**Local homogeneity of the closure.** If \(S\subseteq T\)
are finite closed and \(a,b\in T\setminus S\),
extend each of \(\{a\}\) and \(\{b\}\)
to a basis of \(T\) over \(S\).
The elementary finite exchange
argument ensures these bases have
the same cardinality. To recall it,
extend an independent set greedily
inside the finite \(T\) until every
remaining point is in its closure
over \(S\). Any two such generating
independent sets can be compared
by successively inserting each
element of one into the other
generating list and deleting a
dependent old element, by exchange.
In detail, if an independent
list \(b_1,\ldots,b_j\) has
already been inserted into a generating
list \(B\), then the next independent
\(b_{j+1}\) is outside
\(\operatorname{acl}(S,b_1,\ldots,b_j)\).
Among the remaining old generators
choose a minimal subset which,
together with the inserted elements,
generates \(b_{j+1}\) over \(S\).
This subset is nonempty. Removing
one of its elements and inserting
\(b_{j+1}\) preserves generation by
exchange (and leaves all inserted
elements in the list). Thus the
length of any independent list is
at most the length of any generating
list, and the cardinalities of
the two bases agree.

Order the bases with \(a\) and \(b\)
first, respectively. The preceding
argument about independent tuples
gives a partial elementary map fixing
\(S\) and sending one ordered basis
to the other. By (1) it extends to
a partial elementary permutation
\(\pi:T\to T\) with \(\pi(a)=b\).
A partial elementary bijection
between finite closed sets preserves
the closure of every finite subset:
membership in a finite definable set
is preserved by the map and by its
inverse, and the whole algebraic
closure of that subset lies within
the closed domain.
Finally, for any finite closed
\(U\supseteq T\), choose a basis of
\(U\) over \(T\). Extend \(\pi\)
to fix this ordered independent
basis pointwise. The independent-tuple
argument again proves partial
elementarity (now with \(\pi\)
in place of the identity on \(T\)).
Apply (1) to extend it to a partial
elementary permutation of \(U\),
which preserves closure.
This verifies exactly the local
homogeneity required in the source.

We conclude that \(\operatorname{acl}\)
on finite subsets of \(A\) is a
pregeometry. All the preceding
arguments deal with finite sets,
induction on finite sequences,
explicit natural-number codings,
and finite-set intersection
arguments, in ZF.

## 2. The finite-component lemma for a degenerate algebraic closure

Assume now that this particular
\(\operatorname{acl}\) is degenerate.
Write \(O=\operatorname{acl}(\varnothing)\),
a finite set. For \(a\in A\setminus O\)
put
\[
       C(a)=\operatorname{acl}(\{a\})\setminus O.
\]
By exchange these sets partition
\(A\setminus O\): if \(b\in C(a)\),
then \(a\in\operatorname{acl}(\{b\})\),
and idempotence gives equality of their
singleton closures. Every component
\(C(a)\) is nonempty and finite.
Furthermore all components have a
single common size \(d\ge1\).
All points outside \(O\) have the
same unary type over \(O\), so the
one-point elementary map in (1)
extends to a bijection between
\(O\cup C(a)\) and \(O\cup C(b)\)
fixing \(O\), and the sizes agree.

Degeneracy now says exactly that
the closure of finite \(S\) is \(O\)
together with those components
that meet \(S\). This also
holds for \(S=\varnothing\).
Consequently every finite closed
set is \(O\) together with finitely
many entire components; a union
of that form is closed.

We need a uniform way to exchange
two of these components, respecting
a finite coloring of them that will
come from an input of a function.
A finite component is not assumed to
carry the full symmetric group of
its elements; possible finite
internal relations and dependencies
between enumerations must be handled.
We do so using complete types.

**Definability of the component relation.**
Choose \(a_0\in A\setminus O\).
For each element of the finite set
\(\operatorname{acl}(\{a_0\})\)
choose a formula with parameter
\(a_0\) having a finite fiber
containing that element. The
finite disjunction, denoted
\(\psi(x,a_0)\), defines exactly
\(\operatorname{acl}(\{a_0\})\):
its solution set is finite and
contains the whole algebraic closure,
while every solution is algebraic.
For every \(a\in A\setminus O\),
the same parameter template
\(\psi(x,a)\) has a solution set
of the same finite size, since
\(a_0\) and \(a\) have the same
unary type over the empty set.
It is a subset of
\(\operatorname{acl}(\{a\})\)
and the latter has this same
cardinality \(d+|O|\), so equality
holds. Thus
\[
       a,b\in A\setminus O,\qquad \psi(b,a)
 \tag{2}
\]
is a definition of belonging to
the same component, with the
finitely many elements of \(O\)
named to express the exclusions.
In particular being an ordered
enumeration of a component
outside a given finite closed
set is first-order definable with
that finite set as parameters:
require \(d\) distinct elements,
one component under (2), and
disjointness from the given set.

**A maximal finite base of types.**
For a finite closed set \(D\),
consider the complete types over
\(D\) of ordered enumerations of
one component outside \(D\).
These types are sets of formulas
with a fixed finite tuple of free
variables and parameters in \(D\).
In a component there are \(d!\)
enumerations, so there are at
most \(d!\) such types. The
collection of types is exactly
the same for every component
outside \(D\). To see this,
pick points in two such
components, map one to the
other over \(D\) using uniqueness
of the nonalgebraic unary type,
and extend this map by (1).
Under degeneracy this is an
elementary bijection of
\(D\cup C\) with \(D\cup C'\)
fixing \(D\), so it carries
enumerations of one component
to enumerations of the other
with identical complete types
over \(D\). Its inverse gives
the reverse inclusion of types.
Thus the number
\[
 r(D)=\#\{\text{enumeration types
                         of a component outside }D\}
       \quad\text{lies in }\{1,\ldots,d!\}.
\]
There is always a component
outside a finite closed set
because \(A\) is infinite.

Choose a finite closed \(D\)
maximizing \(r(D)\). Such a
choice is a single finite-cardinality
maximization: the set of possible
values is a nonempty subset of
the displayed finite set (it
includes \(r(O)\)).
There is no need to make a choice
of \(D\)'s for infinitely many
structures or functions.

For any finite closed \(D'\supseteq D\),
the enumeration types of a
component outside \(D'\) over
\(D'\) refine the types of that
component over \(D\).
Every \(D\)-type under consideration
is realized in every such
component, as already shown.
Hence restriction of types
from \(D'\) to \(D\) is
surjective between these
finite sets. Its domain has
size \(r(D')\ge r(D)\),
while the maximality of
\(r(D)\) gives the reverse
inequality. The restriction
is therefore a bijection.
In particular:

> If two ordered enumerations of components
> outside \(D'\) have the same complete type
> over \(D\), they have the same complete type
> over \(D'\).

This conclusion holds both
when the enumerations are
from one component and when
they are from different
components, since the collections
of types are independent of
the chosen fresh component.

Each of the finitely many
enumeration types \(\tau\)
over \(D\) can be isolated
among the enumerations of
components outside \(D\)
by a single formula
\(\chi_\tau(\bar z,D)\).
For each other type choose
one formula true in \(\tau\)
and false in the other
type, and take the
conjunction of this finite
list. (When there is only
one type, use a tautology.)
The formula need only
isolate the type among
these enumerations, which
is precisely the range in
which it will be used.

**The component-swap property.**
Let \(T\supseteq D\) be a
finite closed set and
let \(C,C'\) be two
distinct components of
\(T\setminus D\), with
ordered enumerations
\(\bar c,\bar c'\) of the
same type \(\tau\) over \(D\).
We claim that the literal
permutation of \(T\)
which interchanges their
corresponding positions
\[
      c_i\longleftrightarrow c'_i
               \quad(i<d)
\]
and fixes \(T\setminus(C\cup C')\)
pointwise is a partial
elementary map in \(M\).

To verify this, put
\(R=T\setminus(C\cup C')\),
which is finite closed and
contains \(D\) by degeneracy.
Both enumerations are outside
\(R\); therefore
their \(R\)-types are the
same by the maximal-base
property. Hence the map
\(e:R\cup C\to R\cup C'\)
fixing \(R\) and sending
\(\bar c\) positionwise
to \(\bar c'\) is partial
elementary.

It remains to verify that
we may also send \(\bar c'\)
to \(\bar c\) while
preserving elementarity;
this does not follow merely
by knowing the one-component
types. Let \(\bar p\) be a
tuple listing parameters
from \(R\cup C\), and let
\(\varphi(\bar z,\bar p)\)
be any formula true of
\(\bar z=\bar c'\).
We may include all elements
of \(R\cup C\) in the parameter
list as additional unused
variables. Then the following
existential assertion holds
with parameters from \(R\cup C\):
\[
 \exists\bar z\
 \bigl[
 \bar z\text{ enumerates a component disjoint from }R\cup C
 \;\land\; \chi_\tau(\bar z,D)
 \;\land\; \varphi(\bar z,\bar p)
 \bigr].
 \tag{3}
\]
It is first-order by (2),
by the finite given
parameter sets, and
by the isolation formula.
Its witness on this side
is \(\bar c'\).

Transport (3) by the
partial elementary map
\(e\). We obtain an
enumeration \(\bar w\)
of a component outside
\(R\cup C'\), with
\(\chi_\tau(\bar w,D)\)
and
\(\varphi(\bar w,e(\bar p))\).
The isolation formula
ensures that its type
over \(D\) is \(\tau\).
But \(\bar c\) also
enumerates a component
outside the finite closed
\(D'=R\cup C'\) and
has type \(\tau\) over \(D\).
By the maximal-base
property it has the same
\(D'\)-type as \(\bar w\).
Therefore
\(\varphi(\bar c,e(\bar p))\)
holds. The same reasoning
applied to negations
of formulas proves
preservation in both
directions.
Since arbitrary tuples
from \(T\) can be listed
using the points of
\(R\cup C\) and the
enumeration of \(C'\),
this proves the claimed
literal component-swap
map is partial elementary.

Importantly, the finite
base \(D\), the integer
\(d\), and the number
\(r(D)\) depend on the
structure \(M\) but
do not depend on \(T\)
or on the inputs of
the function that will
be considered below.

## 3. Encoding a surjection and bounding all its forward orbits

Let \(n\ge1\) be finite.
Suppose \(A\) is amorphous
and is not of projective
type. We will show that
every surjection
\[
       f:\mathcal P(A)^n
                    \longrightarrow\mathcal P(A)^n
\]
is injective. A completely
identical argument with
only finite parts applies
to \(f:\operatorname{fin}(A)^n
\to\operatorname{fin}(A)^n\).
We give the power-set
version directly, so no
closure-under-unions result
for dual Dedekind finiteness
is needed.

Because \(A\) is amorphous
and infinite, every element
\(S_i\subseteq A\) has a
unique description by a
bit \(\epsilon_i\in\{0,1\}\)
and a finite set \(U_i\):
\(S_i=U_i\) when
\(\epsilon_i=0\) and
\(S_i=A\setminus U_i\)
when \(\epsilon_i=1\).
Thus an input
\(\bar S=(S_i)_{i<n}\)
is represented uniquely
by its bit vector
\(\bar\epsilon\) and
finite subsets \((U_i)_{i<n}\).

Define a first-order relational
structure \(M_f\) on the
domain \(A\) with numerical
relation-symbol codes
\[
   (\bar k,\bar l,\bar\epsilon,\bar\delta,m),
       \quad \bar k,\bar l\in\omega^n,\quad
       \bar\epsilon,\bar\delta\in 2^n,\quad m<\omega.
\]
The arity of that symbol is
\(\sum_{i<n}k_i+\sum_{i<n}l_i\).
Its interpretation is the
relation on tuples
\((\bar u_i,\bar v_i)_{i<n}\)
of the indicated respective
lengths: the tuples have
distinct entries individually
(and can be empty), and
the \(n\)-tuple represented by
\(\bar\delta\) and the finite
sets listed by the \(\bar v_i\)
is exactly the image under
\(f^m\) of the \(n\)-tuple
represented by \(\bar\epsilon\)
and the finite sets listed
by the \(\bar u_i\).
Zero-arity truth symbols,
if both lists are empty,
can simply be included
(or replaced by unary symbols
holding everywhere or nowhere).
The language is explicitly
countable, and the structure
and all these interpreted
relations are sets in ZF,
by the recursion defining
the natural-number iterates
of the given \(f\) and
Replacement. This is not
a simultaneous choice of
any enumerations of subsets
of \(A\).

Apply §1 to this structure.
Its algebraic closure on
finite sets is a pregeometry
on \(A\) in the sense of
the source. By the assumption
that \(A\) is not of
projective type, it must
be degenerate. Apply §2
to this algebraic closure,
with the resulting finite
closed \(D\) and fixed
integers \(d,r(D)\).

Fix any one input \(\bar S\)
represented by
\(\bar\epsilon,(U_i)_{i<n}\)
and let
\[
           T=\operatorname{acl}
               \left(D\cup\bigcup_{i<n}U_i\right).
 \tag{4}
\]
This is a finite closed set
containing \(D\).
For each \(m<\omega\), write
the representation of
\(f^m(\bar S)\) as bits
\(\bar\delta^{\,m}\)
and finite subsets
\((V_i^m)_{i<n}\).

Every \(V_i^m\) is a
finite definable set in
\(M_f\) with parameters
from \(\bigcup_{j<n}U_j\).
For this assertion, fix
this \(m,i\) and take input
enumerations of the
finitely many \(U_j\).
Let \(\bar k\) be their
lengths, \(\bar l\) the
sizes of the output
finite sets, and
\(\bar\delta^m\) the actual
output flags.
Use the relation symbol
with these indices and
the fixed input bits
\(\bar\epsilon\). Existentially
quantify all output
variables except one in
the \(i\)-th output list.
The set so defined is
exactly the finite set
\(V_i^m\), by the
definition of that
relation symbol and
the uniqueness of the
function output. If the
output list is empty,
there is nothing to prove.
This proves
\[
      V_i^m\subseteq
      \operatorname{acl}\left(\bigcup_{j<n}U_j\right)
                      \subseteq T
            \qquad(i<n,\ m<\omega).
 \tag{5}
\]
No enumeration of all
output sets at once
has been chosen.

For this fixed finite
\(T\), choose one
ordered enumeration of
each component outside
\(D\) which occurs in
\(T\); there are only
finitely many such
components, and each
has size \(d\). Give a
component the following
finite label:

* the complete type of its
  chosen enumeration over \(D\);
* the \(n\)-by-\(d\) binary
  matrix specifying, for
  each \(i<n\), which
  positions of the
  enumeration belong to
  \(U_i\).

There are at most
\(r(D)\,2^{nd}\) possible
labels, independently of
the input or of \(T\).
Any two components in
\(T\setminus D\)
with the same label
can be swapped by
corresponding positions,
fixing all other
elements of \(T\), by
the component-swap
property of §2. This
is a partial elementary
permutation of \(T\),
and it fixes each
\(U_i\) setwise
by the membership-matrix
part of the label.

For each \(m,i\), it also
fixes \(V_i^m\) setwise.
Indeed all the input
finite parts and output
finite parts lie in \(T\)
by (4)--(5). Apply the
partial elementary
permutation to the
relation asserting that
their enumerations,
with the specified
input and output bits,
are related by \(f^m\).
The unordered input
finite parts remain
the \(U_i\), so the
represented input remains
\(\bar S\). The represented
output is determined
uniquely by \(f^m(\bar S)\).
Its finite parts must
therefore be exactly
the same \(V_i^m\),
after the swap.

This proves the required
uniform combinatorial
bound: for each output
finite set, membership
on all components
having one label is
determined by at most
\(d\) bits, one for
each corresponding
enumeration position.
Membership in \(D\)
is determined by
\(|D|\) further bits.
The entire \(n\)-tuple
of output finite sets
is determined by at most
\[
      n\bigl(|D|+d\,r(D)\,2^{nd}\bigr)
\]
bits. The output
also has one of the
\(2^n\) possible
cofinite/finite flag
vectors. Consequently,
putting
\[
   N=2^{\,n+n(|D|+d\,r(D)\,2^{nd})},
 \tag{6}
\]
we have, for **every**
input \(\bar S\),
\[
       \left|\{f^m(\bar S):m<\omega\}\right|
                              \le N.
 \tag{7}
\]
The bound \(N\) is a
fixed finite integer,
chosen from the
structure \(M_f\) and
\(D\), and is independent
of \(\bar S\).
In the finite-parts-only
version the same bound
works (one can omit
the \(2^n\) flag factor).

A surjection with (7)
must be injective, by
a purely finite argument.
For any element \(x\)
in the domain, surjectivity
of \(f^N\) supplies one
\(y\) with \(f^N(y)=x\).
Among the first \(N+1\)
members of the forward
orbit of \(y\), two
are equal by (7).
Thus by the \(N\)-th
iterate, \(y\)'s orbit
is already periodic,
so \(x=f^N(y)\) is
periodic. As every
point is periodic,
\(f\) is injective:
if two periodic
points mapped to the
same point, they
would lie on the
same finite cycle,
where there is a
unique preceding
point. This argument
does not choose an
infinite backward
orbit; only a
single finite iterate
and finite repetitions
are used.

It follows that every
surjective \(f\) on
\(\mathcal P(A)^n\)
(and on
\(\operatorname{fin}(A)^n\))
is injective whenever
\(A\) is not of
projective type.
The case \(n=0\)
is also immediate
since the zeroth
power is a singleton.
This proves the
first assertion
of the theorem.

## 4. The two source questions

Question 6.1 has an
affirmative answer:
if an amorphous \(A\)
has a dually Dedekind
infinite power set,
the conclusion of §3
for \(n=1\) precludes
the hypothesis that
\(A\) is not of
projective type.

Conversely the source's
Theorem 3.2 proves
in ZF that if \(A\)
is projective type
then \(\operatorname{fin}(A)\)
and \(\mathcal P(A)\)
are both dually
Dedekind infinite.
For any finite
\(n\ge1\), a noninjective
surjection of either
nonempty set onto itself
gives a noninjective
surjection of its
\(n\)-th power onto
itself by applying
that surjection on
the first coordinate
and the identity on
the others. Thus
(1) implies all
other conditions
in the theorem
and §3 proves the
converses.

It follows that for
every amorphous \(A\)
the status of
\(\mathcal P(A)^n\)
as dually Dedekind
finite or infinite is
constant for all
positive finite \(n\).
In particular no
amorphous set can
have a dually
Dedekind finite
power set but
dually Dedekind infinite
square of its power
set. Taking the
\(n=1\) member of
the proposed family
in Question 6.2
would give exactly
such a set, so the
family is impossible
in ZF. This answers
Question 6.2 in the
negative.

## Source and priority notes

The accessible arXiv
v1 source (15 October
2025), §3, p. 3,
gives the exact local
homogeneity requirement
used in §1.
Theorem 3.2, pp. 4--5,
supplies the reverse
implication from
projective type.
Both questions also
remain explicitly listed
in the journal version
online as of the
source check:
[Annals of Pure and Applied Logic
177 (2026), 103723](https://www.sciencedirect.com/science/article/pii/S0168007226000060).
The proof here generalizes
the source's Theorem
5.3 from strictly
amorphous sets to all
amorphous sets that
are not of projective
type. The only
nontrivial input
from the source
used to obtain the
claimed equivalence
is its established
Theorem 3.2; all
necessity arguments
above were proved
in ZF without
model-theoretic
compactness or any
choice principle.

Title/identifier,
exact-question and
author searches,
including public
Hexagon and aiXiv
web-index queries,
and both WRS answer
and paper indexes,
did not locate a
matching answer
to either question.
This is not a
certification of
literature priority.

## Independent AI audit (2026-12-27)

Candidate paper proof, not Lean-verified or peer-reviewed. A separate review checked the exact arXiv v1 definition of pregeometry and both questions, the finite-range induction, the finite-candidate elementary extension, and maximal-base type stability. The component swap is justified by transporting the existential formula (3), rather than assuming the existence of global automorphisms. All enumerations, basis choices and type separators required in the proof are finite; no countable choice is used. The uniform orbit bound (6) applies to every input, so the finite power of a surjection suffices to establish periodicity. The reverse implication uses the published Theorem 3.2.

The Hexagon catalog was also checked directly on this date: `dual Dedekind`, `2510.13508`, and `Hu Mao Shen` returned no works; `amorphous` and `projective type` returned unrelated works. No matching answer was located, but this is not a guarantee of priority.
