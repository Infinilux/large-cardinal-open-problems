# Finite-index Borel extensions of hypersmooth equivalence relations

**Candidate complete affirmative answer to Question 3.3** of Scott Schneider,
*Borel combinatorics of $\mathbb N^\ell$-shift actions and hypersmooth
equivalence relations*, [arXiv:2611.20267v1, §3](https://arxiv.org/html/2611.20267v1#S3)
(15 November 2026).

**Status.** Paper proof in ZFC, not formally verified in Lean or externally
peer-reviewed. The classical First Reflection Theorem and the
Arsenin–Kunugui theorem are used. In particular, the argument does not
assume that the image of a Borel reduction is Borel, nor that finite-index
quotients of every Borel relation admit Borel representatives.

## 1. Result

Let $X$ be a standard Borel space and $E\subseteq F$ Borel equivalence
relations on $X$. Suppose that $E$ is hypersmooth and every $F$-class
is the union of finitely many $E$-classes. Then $F$ is hypersmooth.

There need not be a common finite bound on the numbers of $E$-classes.
Schneider's Question 3.3 asks precisely this implication. The stronger
hyperselectivity Question 3.4 is separate and is not claimed here.

Write $Y=(2^\omega)^\omega$ and
$$a\,E_1\,b\quad\Longleftrightarrow\quad
\exists n\ \forall k\ge n\ (a_k=b_k).$$
Each $E_1$-class is a countable union of compact sets in the usual compact
Polish topology on $Y$: for a fixed point $a$, it is the union over $n$ of
the closed cylinders where all coordinates from $n$ onward equal those of
$a$.

## 2. A finite-index reflection lemma

We use the dual form of the **First Reflection Theorem** (Kechris,
*Classical Descriptive Set Theory*, Theorem 35.10 and the dual formulation
immediately after it): if a property $\Psi$ of subsets of a Polish space
$Z$ is $\Pi^1_1$ on $\Sigma^1_1$, every analytic subset satisfying
$\Psi$ admits a Borel superset satisfying $\Psi$. The complexity
condition means that for any Polish parameter space $W$ and analytic
$A\subseteq W\times Z$, the set of $w$ with $\Psi(A_w)$ is coanalytic.

**Lemma.** Let $Z$ be Polish, let $G$ be a Borel equivalence relation on $Z$,
let $H$ be an analytic equivalence relation containing $G$, and suppose
each $H$-class consists of finitely many $G$-classes. If $P\subseteq Z^2$
is analytic and $P\cap H=\varnothing$, there exists a Borel equivalence
relation $H^*$ on $Z$ such that
$$G\subseteq H\subseteq H^*,\qquad P\cap H^*=\varnothing,$$
and every $H^*$-class still consists of finitely many $G$-classes.

### 2.1. A Borel pointwise upper bound

For positive integers $n$ let
$$A_n=\{z\in Z: [z]_H\text{ contains at least }n
\text{ pairwise }G\text{-inequivalent points}\}.$$
The $A_n$ are analytic, by existentially quantifying $n$ points and using
the Borel exclusions $\neg G$. They are decreasing, and their intersection
is empty, by the finite-index assumption.

Consider the analytic set $A=\{(n,z)\in\mathbb N_{>0}\times Z:z\in A_n\}$.
The property of a set $D\subseteq\mathbb N_{>0}\times Z$ that
$$\neg\exists z\in Z\ \forall n\ge1\ ((n,z)\in D)$$
is $\Pi^1_1$ on $\Sigma^1_1$: for a parametrized analytic set, the
failure of this property is analytic by closure under countable
intersections and existential real quantification. Thus there is a
Borel set $B\supseteq A$ with the same property. Define
$$b(z)=\min\{n\ge1:(n,z)\notin B\}-1.$$
This is a Borel natural-number-valued function, everywhere defined.
The original $H$-class of $z$ contains at most $b(z)$ distinct
$G$-classes, and $b(z)\ge1$ since $H$ is reflexive. No invariance of
$b$ is needed.

### 2.2. Preserving the upper bound and avoiding forbidden pairs

For $R\subseteq Z^2$, let $K(R)$ be the smallest equivalence relation
containing $G\cup R$. Its pairs are precisely those joined by a finite
path of edges from $G$, $R$, or the converse of $R$ (the path of length
zero is allowed). If $R$ is analytic, $K(R)$ is analytic. Uniformly,
for analytic $D\subseteq W\times Z^2$ on any Polish parameter space $W$,
the set of triples $(w,u,v)$ with $(u,v)\in K(D_w)$ is analytic:
quantify a finite path and its intermediate vertices.

Use the property
$$\Phi(R)\quad\Longleftrightarrow\quad K(R)\cap P=\varnothing
\quad\text{and}\quad
\forall z\in Z\ \bigl|[z]_{K(R)}/G\bigr|\le b(z).$$

It is $\Pi^1_1$ on $\Sigma^1_1$. Indeed, for analytic
$D\subseteq W\times Z^2$, failure at $w$ is the disjunction of:
- there are $u,v\in Z$ with $(u,v)\in P\cap K(D_w)$;
- for some positive integer $k$, some $z\in Z$ with $b(z)=k$, and
  some $z_0,\ldots,z_k\in Z$, all $(z,z_i)\in K(D_w)$ and
  $\neg(z_i\,G\,z_j)$ for all $i<j$.

Both alternatives are analytic uniformly in $w$: in the second one,
membership in the graph of the fixed $b$ and nonmembership in $G$ are
Borel, and a countable union over $k$ preserves analyticity. Thus the bad
parameter set is analytic, as required.

Now $K(H)=H$ and $\Phi(H)$ holds. By the First Reflection Theorem, choose
a Borel relation $R_0\supseteq H$ satisfying $\Phi(R_0)$. Recursively
choose a Borel $R_{m+1}\supseteq K(R_m)$ satisfying $\Phi(R_{m+1})$:
the analytic set $K(R_m)$ has this property because
$K(K(R_m))=K(R_m)$.

Put $H^*=\bigcup_m R_m$. This is Borel and is an equivalence relation.
Indeed, $K(R_m)\subseteq R_{m+1}$ includes all reflexive and reverse
edges and finite path compositions from $R_m$; any finite collection of
edges from the increasing union lies in a single $R_m$. It contains
$H$ and avoids $P$ because each $R_m\subseteq K(R_m)$ avoids $P$.

For any $z$, if $[z]_{H^*}$ contained $b(z)+1$ pairwise $G$-inequivalent
points, the finitely many edges from $z$ to those points would all
belong to one $R_m$. This would contradict $\Phi(R_m)$.
Consequently $|[z]_{H^*}/G|\le b(z)<\infty$. This closes the lemma.

The fixed bound $b$ is essential to the argument. An increasing
sequence of equivalence closures with merely finite, stage-dependent
index would not justify finite index for their union. It is also
essential to iterate reflection: the equivalence closure of a Borel
binary relation need not itself be Borel.

## 3. Transfer to eventual equality

Express $E$ as an increasing union $\bigcup_n E_n$ of smooth Borel
equivalence relations. Choose Borel reductions $f_n:X\to2^\omega$ of
$E_n$ to equality, and put $f(x)=(f_n(x))_{n\in\omega}$. Then $f$ is a
Borel reduction of $E$ to $E_1$. If $xEy$, the pair belongs to one
$E_n$ and hence to every later $E_m$, giving eventual coordinate
equality. Conversely even one equal coordinate implies $xEy$.

Define an equivalence relation $H$ on **all of** $Y$ by
$$a\,H\,b\quad\Longleftrightarrow\quad a\,E_1\,b
\quad\text{or}\quad
\exists x,y\in X\ (xFy\ \wedge\ a\,E_1\,f(x)\ \wedge\ b\,E_1\,f(y)).$$

This is analytic, because $f$ is Borel and the existential quantification
takes place in standard Borel spaces. It is an equivalence relation:
the $E_1$-classes hitting $f[X]$ correspond bijectively to the
$E$-classes of $X$, via the reduction. On these $E_1$-classes the second
clause just identifies those coming from the same $F$-class; the
$E_1$-classes not hitting the image remain separate. In particular
$H$ contains $E_1$ with classwise finite index, and
$$xFy\quad\Longleftrightarrow\quad f(x)\,H\,f(y).$$

For later enlargement, put
$$P=\{(f(x),f(y)):x,y\in X\text{ and }\neg(xFy)\}.$$
This set is analytic (the Borel/non-$F$ pairs have analytic image by the
Borel map $f\times f$) and is disjoint from $H$. Apply the lemma with
$Z=Y$ and $G=E_1$. It gives a Borel equivalence relation $H^*$ on $Y$
containing $E_1$ with classwise finite index and $H\subseteq H^*$ disjoint
from $P$. Thus the **same map $f$ reduces $F$ to $H^*$**, since pairs in
$F$ are preserved through $H$, and original pairs not in $F$ belong to
$P$ and are never added. No Borelness of $f[X]$ is needed.

Schneider's Theorem 3.9 states that exactly such a finite-index Borel
super-equivalence relation of $E_1$ on all $Y$ is hyperselective, hence
hypersmooth. Therefore $F$ is hypersmooth by Borel reducibility.
For completeness, the weaker conclusion needed here has a direct
proof, given next.

## 4. Direct proof of hypersmoothness on $Y$

For any Borel equivalence relation $J\supseteq E_1$ with finite index
on $Y$, the set of possible second coordinates of a pair $(a,c)\in J$
with fixed $a$ is a finite union of $E_1$-classes, hence $K_\sigma$.
Subtracting any finitely many entire $E_1$-classes preserves
$K_\sigma$ of the remainder, because the remainder is also a finite
union of whole $E_1$-classes.

The **Arsenin–Kunugui theorem** (Kechris, Theorem 18.18) yields Borel
domains of nonempty sections and Borel selections for Borel subsets of
a product with $K_\sigma$ vertical sections.

Construct Borel sets $D_i\subseteq Y$ and Borel functions
$s_i:D_i\to Y$ inductively. Let $D_0=Y$ and $s_0(a)=a$. Given
$s_0,\ldots,s_{i-1}$ with nested domains, consider the Borel set
$$U_i=\{(a,c):a\in D_{i-1},\ a\,J\,c,\ 
\forall j<i\ \neg(s_j(a)\,E_1\,c)\}\qquad (i\ge1).$$
Its sections are $K_\sigma$ by the preceding paragraph. Set $D_i$ to
its projection, which is Borel, and choose a Borel uniformization
$s_i:D_i\to Y$. It follows by induction that $D_i$ is precisely the
set of points whose $J$-class contains at least $i+1$ $E_1$-classes;
$s_0(a),\ldots,s_i(a)$ meet that many distinct $E_1$-classes. The disjoint
Borel sets $X_k=D_{k-1}\setminus D_k$, for $k\ge1$, partition $Y$ and are
$J$-invariant.

For $a\in X_k$, define for each $n$ the finite nonempty set of tails
$$V_n(a)=\{(s_i(a)_m)_{m\ge n}:0\le i<k\}.$$
Give the disjoint union of finite subsets of the standard Borel tail
space a standard Borel coding, for example by sorting distinct
members under a fixed Borel linear order. The maps $V_n$ are Borel.
The Borel map $a\mapsto(k,V_n(a))$ defines a smooth equivalence relation
$J_n$ by equality of its values. The relations $J_n$ increase with $n$
because moving from $n$ to $n+1$ applies the same tail-removal map to
each element of a finite set.

If $a\,J_n\,a'$, an enumerated representative in the $J$-class of $a$
has the same tail as one in the $J$-class of $a'$. These representatives
are $E_1$-equivalent, so $a\,J\,a'$. Conversely if $a\,J\,a'$, both
enumerations contain one point from each of the same finitely many
$E_1$-classes. Match them by these classes. Each matched pair eventually
agrees coordinatewise; one common $n$ suffices for all finitely many
pairs. Hence $V_n(a)=V_n(a')$ and $a\,J_n\,a'$.

Therefore $J=\bigcup_n J_n$ is hypersmooth. Apply this to $H^*$ and
pull back the relations $J_n$ along $f$ to obtain the required smooth
increasing approximation to $F$. This finishes Question 3.3.

## 5. Sources and scope

- Scott Schneider, [arXiv:2611.20267v1, §3, Question 3.3 and Theorem 3.9](https://arxiv.org/html/2611.20267v1#S3). Theorem 3.9 solves the case of supersets of the actual $E_1$ on the whole standard tail space; it is expressly credited to the source, not claimed as new here.
- A. S. Kechris, [*Classical Descriptive Set Theory*](https://doi.org/10.1007/978-1-4612-4190-4), Graduate Texts in Mathematics 156, Springer (1995), Theorems 35.10 (First Reflection, including its dual form) and 18.18 (Arsenin–Kunugui).
- Search record (27 December 2026): searched the source arXiv identifier, author and terminology combining hypersmooth/finite index/super-equivalence/reflection, and the two World Research State paper and answer indexes, using the identifier and hypersmooth/hyperselective terms. No matching existing full answer was located; the source latest visible version was v1. This is a limited literature check, not a guarantee of priority.
- The new argument is the general finite-index reflection lemma and its application to the analytic lifting of an arbitrary hypersmooth $E$. There is no claim here about Question 3.4, cancellation of hyperselectivity, or the higher-dimensional shift conjectures.
