# Infinite Ramsey degrees for all finite-field classical spaces

**Candidate negative answer in every field and each of the three families**
to A. Ivanov and F. Jaffrennou, *Ramsey property for spaces with bilinear
forms*, [Question A, end of §1](https://arxiv.org/pdf/2503.08312v1#page=5)
(arXiv:2503.08312v1, 11 March 2025); restated as Question 1.5 in
S. Brenner, J. Hubička, C. Jahel, J. Nešetřil, *Parity obstructions to
precompact Ramsey expansions*,
[arXiv:2611.38698v1, §1](https://arxiv.org/html/2611.38698v1#S1)
(28 November 2026).

**Status.** Complete candidate paper proof in ZFC; no Lean formalization or
external peer review. Brenner et al., Theorem 1.6 and §6, already prove a
stronger statement for symplectic spaces over $\mathbb F_2$. The contribution
here is an obstruction valid for every prime characteristic, all finite
fields, and symplectic, orthogonal and unitary spaces, via integer moments
and the Chinese remainder theorem.

## 1. Statement and conventions

The original question asks whether the age of a countably infinite-dimensional
symplectic, orthogonal or unitary space over a finite field has finite Ramsey
degrees for all members.

**Theorem.** Let $K$ be any finite field, and let $V$ be an infinite-dimensional
nondegenerate space over $K$ with a classical form (alternating symplectic,
symmetric bilinear orthogonal, or Hermitian unitary). In the age of all finite
subspaces with their induced form, at least one of the following two
two-dimensional spaces has infinite **copy** Ramsey degree:

- $A_0$: the totally isotropic plane (zero form);
- $A_1$: the hyperbolic plane.

The same conclusion holds for quadratic orthogonal spaces with nondegenerate
polar form, with finite subspaces carrying the quadratic form.

In particular the answer is negative for every one of the specified
finite-field families, including odd characteristic. We do not claim that
both $A_0,A_1$ must have infinite Ramsey degree in every family. In an age of
a Fraïssé limit for which the usual correspondence applies, the conclusion
also rules out a precompact Ramsey expansion.

A copy of a finite space means an induced finite-dimensional subspace
isometric to it, regardless of its chosen basis. For any copy of a plane,
the number of ordered bases is the constant
$$M=(|K|^2-1)(|K|^2-|K|).$$
The proof uses intermediate colourings of ordered independent isotropic
pairs and converts them to these ordinary copy colourings in §5; it does not
redefine the question using labelled embeddings.

## 2. A residue-spread lemma in every prime characteristic

Fix a prime $p$ and positive integers $t,d$ with $d=2t$, and put $s=d+1$.
For an element $u$ of $\mathbb F_p$, write $[u]$ for its integer
representative in $\{0,\ldots,p-1\}$.

Consider finitely many affine functions $u_i:\mathbb F_p^d\to\mathbb F_p$,
$v_j:\mathbb F_p^d\to\mathbb F_p$, and integer coefficients $m_{ij}$.
Define
$$L(a,b)=\sum_{i,j}m_{ij}[u_i(a)][v_j(b)]\in\mathbb Z,
\qquad a,b\in\mathbb F_p^d.$$
Suppose that for some $c\in\mathbb F_p$,
$$L(a,b)\bmod p=c+\sum_{h=1}^d a_h b_h.$$

**Lemma.** The values $L(a,b)$ occupy more than $t$ residue classes modulo
$p^s$.

### 2.1. Moment divisibility

For $0\le k\le d$ define the ordinary integer moment
$$T_k=\sum_{a,b\in\mathbb F_p^d}L(a,b)^k$$
(with $L^0=1$ even when $L=0$). Then
$$p^{2d-2k}\mid T_k.\tag{1}$$

For $k=0$, the sum is $p^{2d}$. For $k>0$, expand the $k$th power of
the displayed sum for $L$. Each summand is an integer scalar times a
product of at most $k$ functions of $a$ and at most $k$ functions of $b$.
For example its $a$-factor is
$\prod_{\ell=1}^k[u_{i_\ell}(a)]$. The map
$$a\mapsto(u_{i_1}(a),\ldots,u_{i_k}(a))\in\mathbb F_p^k$$
is affine over $\mathbb F_p$, of rank $r\le k$. Every nonempty fibre
has cardinality $p^{d-r}$, divisible by $p^{d-k}$. The displayed
integer product is constant on each fibre, so its sum over all $a$
is divisible by $p^{d-k}$. The same conclusion holds for the $b$-factor.
The two variables range independently, and therefore the sum of the
product is divisible by $p^{2d-2k}$. Summing the expanded terms proves (1).

In contrast to the original parity argument over $\mathbb F_2$, a
least representative $[u_i(a)]$ does not have to be an affine function
of the integer representatives of $a$. It suffices that its value is
constant on affine fibres over $\mathbb F_p$. Thus (1) is an exact
integer divisibility statement, valid for every characteristic,
including carries in coordinate addition.

### 2.2. Cyclotomic interpolation

Let $\zeta$ be a primitive complex $p$th root of unity and work in the
commutative ring
$$R=\mathbb Z[\zeta]/p^s\mathbb Z[\zeta].$$
The class of $\zeta$ is a unit. An ordinary integer not divisible by $p$
is a unit of $R$: Bézout's identity with $p^s$ provides its inverse.

Suppose towards a contradiction that the set $S$ of residues of the
$L(a,b)$ modulo $p^s$, represented by integers between $0$ and $p^s-1$,
has cardinality $N\le t$. Partition $S$ by residue modulo $p$. For each
nonempty group $S_h$ of residue $h\in\{0,\ldots,p-1\}$, put
$$G_h(Z)=\prod_{r\in S_h}(Z-r)\in R[Z].$$

For different $h,h'$, any factor $(Z-r)$ in $G_h$ and any factor $(Z-r')$
in $G_{h'}$ generate comaximal ideals: their difference $r'-r$ is
a unit of $R$. Therefore the principal ideals $(G_h)$ and $(G_{h'})$
are comaximal as well. This follows by repeated use of the elementary
fact that $I+J=I+J'=R[Z]$ implies $I+JJ'=R[Z]$: multiply the two
identities expressing $1$ in the indicated sums. Apply the same fact
to the factors in both products.

The Chinese remainder theorem supplies a polynomial $P(Z)\in R[Z]$
satisfying
$$P(Z)\equiv\zeta^h\pmod{G_h(Z)}$$
for each nonempty $S_h$. By dividing by the monic polynomial
$\prod_hG_h$ of degree $N$ and taking the remainder, we may require
$\deg P<N\le t$ without changing the congruences. Division by a monic
polynomial works over this ring even though it need not be a field.

For every integer $v$ occurring as a value of $L$, let $r\in S$ be its
representative modulo $p^s$. In $R$, the integers $v,r$ are equal,
and $G_h(r)=0$ for $h=r\bmod p$. Hence
$$P(v)=P(r)=\zeta^h=\zeta^v\quad\text{in }R.$$
Writing $P(Z)=\sum_{k=0}^{N-1}P_kZ^k$, equation (1) implies
$$\sum_{a,b}\zeta^{L(a,b)}=\sum_{a,b}P(L(a,b))
=\sum_{k=0}^{N-1}P_kT_k=0\quad\text{in }R,$$
since for $k\le t-1$ we have $2d-2k\ge d+2>s$, using $d=2t$.

On the other hand, in the cyclotomic integer ring before reduction,
the stipulated bilinear congruence modulo $p$ yields the exact sum
$$\begin{aligned}
\sum_{a,b}\zeta^{L(a,b)}
&=\zeta^c\sum_{a\in\mathbb F_p^d}\sum_{b\in\mathbb F_p^d}\zeta^{\sum_h a_hb_h}\\
&=\zeta^c p^d.
\end{aligned}$$
For $a=0$ the inner sum is $p^d$; for any nonzero $a$ it vanishes by
additive character orthogonality (sum over a coordinate with
$a_h\ne0$).

This element is **nonzero** in $R$: multiplication by $\zeta^{-c}$
reduces the issue to the integer $p^d$, and $s=d+1$. The ring
$\mathbb Z[\zeta]$ is free over $\mathbb Z$ with basis
$1,\zeta,\ldots,\zeta^{p-2}$, by the monic cyclotomic polynomial
$1+Z+\cdots+Z^{p-1}$ (irreducible by Eisenstein after translating its
variable). Thus an integer in $p^s\mathbb Z[\zeta]$ is divisible
by $p^s$ as an integer, which $p^d$ is not. This holds also for
$p=2$, where $\zeta=-1$ and the basis is simply $1$.

The contradiction proves the lemma. It bounds the **number of occupied
residues** without claiming a prescribed distribution or that every
residue is occupied. This is sufficient for Ramsey degrees.

## 3. Supply of hyperbolic pairs

For the spaces in the theorem, there are arbitrarily many mutually
orthogonal hyperbolic planes. Here are elementary justifications,
including characteristic two. A hyperbolic plane has vectors $e,f$
with $\beta(e,e)=\beta(f,f)=0$ and $\beta(e,f)=1$; for the quadratic
version we also require $Q(e)=Q(f)=0$ and use its polar form for $\beta$.
An already chosen such plane is nondegenerate, so the ambient vector
space splits into it and its orthogonal complement: solve the two
linear equations for the projection to the plane. The complement is
again nondegenerate and infinite-dimensional, allowing induction.

- **Symplectic.** All vectors are isotropic. Choose any nonzero $e$,
  then $f$ with pairing nonzero by nondegeneracy, and scale $f$
  to get pairing $1$.

- **Symmetric bilinear, odd characteristic.** In a nondegenerate
  space there is a vector of nonzero self-pairing, for otherwise
  polarization with $2\ne0$ gives the zero form. Repeatedly splitting
  off such lines gives three mutually orthogonal vectors with
  nonzero self-pairings $a,b,c\in K$. The two sets
  $\{a x^2:x\in K\}$ and $\{-c-b y^2:y\in K\}$ each have cardinality
  $(|K|+1)/2$, so they intersect. This produces a nonzero isotropic
  vector $e$ in that three-dimensional span (the third coefficient
  is $1$). Pick $f$ with pairing $1$, and replace $f$ by
  $f-\beta(f,f)e/2$ to make it isotropic without changing the pairing.

- **Symmetric bilinear, characteristic two.** Perfection of the finite
  field makes the map $x\mapsto\sqrt{\beta(x,x)}$ a $K$-linear
  functional (symmetry cancels the cross terms). Its kernel $U$ has
  codimension at most one. The form on $U$ is alternating.
  Nondegeneracy on the ambient space implies $\dim U^\perp\le1$,
  because the injective map from vectors to their pairing
  functionals sends $U^\perp$ into the at-most-one-dimensional
  space of functionals vanishing on $U$. As $U$ is infinite-dimensional,
  the restricted form cannot be identically zero. Choose $e,f\in U$
  with nonzero pairing and scale to obtain a hyperbolic pair.

- **Hermitian.** Write $\sigma$ for the order-two automorphism of $K$
  and $K_0$ for its fixed field. Take the convention that the form
  is linear in its first argument and $\sigma$-linear in the second.
  A nondegenerate Hermitian space contains an anisotropic vector:
  if all self-pairings vanished then $\beta(u,v)+\beta(v,u)=0$
  for all $u,v$; scaling $u$ would make every scalar multiple
  of a nonzero pairing have zero relative trace, contradicting
  surjectivity of the relative trace $K\to K_0$. Splitting off
  an anisotropic line and finding another in its infinite
  orthogonal complement yields two perpendicular anisotropic
  vectors. The finite-field norm onto $K_0^\times$ is surjective,
  so scale the second vector so that their two self-pairings
  sum to zero. Their sum is a nonzero isotropic vector $e$.
  Choose $f$ with $\beta(e,f)=1$, and use surjectivity of
  $z\mapsto z+\sigma(z)$ to replace $f$ by $f+ze$ with zero
  self-pairing. Its pairing with $e$ remains $1$.

- **Quadratic form, characteristic two.** If the polar form is
  nondegenerate, first choose two orthogonal nondegenerate polar
  planes. If the restriction of $Q$ to either has a nonzero
  zero, we already have a singular vector. Otherwise every nonzero
  vector in either plane has nonzero value. Since squaring is
  a bijection of $K$, pick one vector in each plane whose $Q$
  values agree. Their sum is a nonzero singular vector $e$, by
  orthogonality. Choose $f$ with polar pairing $1$, and replace it
  by $f+Q(f)e$. This makes $Q(f)$ zero and keeps the polar pairing $1$.
  In odd characteristic a quadratic form with nondegenerate
  polar form reduces to the symmetric bilinear case by polarization.

These arguments establish, for every $d$, the existence in the age of
a fixed target $B$ of dimension $2(d+1)$, the orthogonal sum of
$d+1$ hyperbolic planes. It contains both a copy of $A_0$ (two
independent vectors from the totally isotropic first halves) and
a copy of $A_1$.

## 4. The colouring of any finite host

Fix the prime characteristic $p$ of $K$ and a nonzero
$\mathbb F_p$-linear functional $\tau:K\to\mathbb F_p$. It is onto:
choose a scalar $c\in K$ with $\tau(c)=1$. For a positive integer $t$
set $d=2t$ and $s=d+1$ as in §2, and choose the target $B$ just
described.

Let $C$ be any finite induced subspace in the age (or any isometric
copy of one). Choose a basis of the underlying $\mathbb F_p$-vector
space of $C$. Since the form is bilinear over the prime field,
including the Hermitian case where $\sigma$ fixes $\mathbb F_p$,
there is a matrix $M$ over $\mathbb F_p$ describing the form
$(x,y)\mapsto\tau(\beta(x,y))$ in this basis. The matrix need not
be invertible. Write $x_i,y_j\in\mathbb F_p$ for the coordinates.

Colour every **ordered independent isotropic pair** $(x,y)$ in $C$
by
$$\chi_C(x,y)=\left(\sum_{i,j}[M_{ij}][x_i][y_j]\right)\bmod p^s.$$
For quadratic spaces, isotropic here means singular for the quadratic
form and the matrix is that of its scalar-valued polar form. This
colouring has a fixed finite palette of $p^s$ colours, independent
of the dimension of the host.

Let $B'\subseteq C$ be any isometric copy of $B$. Pick the images of
the fixed hyperbolic basis of $B$, denoted
$$e_0,f_0,e_1,f_1,\ldots,e_d,f_d.$$
For each $a,b\in\mathbb F_p^d$ (regarded as scalars in $K$), put
$$x(a)=e_0+c\sum_{h=1}^d a_h e_h,
\qquad y(b)=f_0+\sum_{h=1}^d b_h f_h.$$

The two vectors are nonzero, linearly independent over $K$ and
isotropic: their spans lie in disjoint totally isotropic halves
of the hyperbolic sum. The scalar $c$ is nonzero. Orthogonality of
the planes and the fact that prime-field scalars are fixed by
the Hermitian involution yield
$$\beta(x(a),y(b))=1+c\sum_{h=1}^d a_hb_h,$$
and thus
$$\tau(\beta(x(a),y(b)))=\tau(1)+\sum_{h=1}^d a_hb_h.$$

After embedding $B$ into $C$, the $\mathbb F_p$-coordinates of $x(a)$
are affine functions of $a$ over $\mathbb F_p$ (multiplication by
$c$ on $K$ is itself $\mathbb F_p$-linear); those of $y(b)$ are affine
functions of $b$. They need not have affine integer lifts. But the
integer lift used in the colour is exactly the sum of products of
their least representatives with fixed integer coefficients,
so the hypotheses of the lemma in §2 apply without requiring any
integer-coordinate compatibility of the embedding.

Consequently, the single colouring $\chi_C$ takes **more than $t$
colours** on the ordered independent isotropic pairs in every
copy $B'$ of $B$.

All these ordered pairs belong to planes from only two isomorphism
types. For a pair $(x,y)$ of independent isotropic vectors the
Gram matrix has zero diagonal. If $\beta(x,y)=0$, the entire
plane has zero form, so it is $A_0$. Otherwise scaling one basis
vector gives a hyperbolic basis and the plane is $A_1$.
In the Hermitian case the opposite off-diagonal entry is the conjugate,
and in the symplectic case it is the negative; both are prescribed by
the form type. In the quadratic case $Q(ux+vy)=uv\beta(x,y)$, so the
same distinction applies to the full induced quadratic form, not just
its polar matrix.

## 5. Conversion to ordinary copy Ramsey degrees

Assume for contradiction that the copy Ramsey degrees $D_0,D_1$ of
$A_0,A_1$ are both finite. For the given field and form family, use
the constant $M=(|K|^2-1)(|K|^2-|K|)$ from §1 and set
$t=M(D_0+D_1)$, which is a positive integer. Use the corresponding
$d,s,B$ defined above.

For every host $C$, give each copy $A'$ of $A_0$ or $A_1$ the colour
$$\operatorname{palette}(A')=
\{\chi_C(x,y):(x,y)\text{ is an ordered independent isotropic
basis of }A'\}.$$
Every such palette is a subset of the same fixed $p^s$-element colour
set, has at most $M$ elements, and is nonempty for these two plane
types. There are finitely many possible palette colours.

If both Ramsey degrees were finite, we could simultaneously bound the
numbers of palettes for both types on some copy of $B$ in a suitable
host. Explicitly, first choose a finite $C_0$ in the age with the
Ramsey-degree property for copies of $A_0$, target $B$, the number
of palette colours, and bound $D_0$. Next choose $C$ with the
Ramsey-degree property for copies of $A_1$, target $C_0$, the same
number of palette colours, and bound $D_1$. For the two palette
colourings of $C$ just defined, find a copy of $C_0$ on which the
$A_1$-palettes take at most $D_1$ values. Within it, find a
copy $B'$ of $B$ on which the $A_0$-palettes take at most $D_0$
values. Restriction cannot increase the number of $A_1$-palettes.

Every ordered independent isotropic pair in $B'$ spans one of these
two plane types. The colours of all such pairs therefore lie in the
union of at most $D_0+D_1$ palettes, each of size at most $M$. There
are at most $t$ colours, contradicting §4, which forces more than $t$
colours in **every** copy of $B$ in **every** host. This proves the
theorem for the ordinary copy notion of Ramsey degree.

## 6. Priority and scope

- Ivanov–Jaffrennou's [2025 source](https://arxiv.org/abs/2503.08312)
  explicitly asks Question A after §1; its failure of the usual Ramsey
  property concerns degree one rather than unbounded degrees.
- Brenner–Hubička–Jahel–Nešetřil's
  [2026 source](https://arxiv.org/abs/2611.38698), Question 1.5,
  Theorem 1.6 and §6, proves the full positive-dimensional classification
  for the $\mathbb F_2$ symplectic case. Their §1 historical discussion
  also reports a related odd-characteristic obstruction for a fixed
  bilinear system, in the work-in-progress companion manuscript
  *Ramsey theory of finite abelian groups and the Baudisch class*.
  We do not claim those cases or results as new. The integer-lift
  matrix approach is inspired by their §6; the CRT step replaces their
  characteristic-two-only exact residue distribution by a support bound
  valid for every prime.
- Search on 27 December 2026: both arXiv records currently show one
  version; the subsequent-source search used both exact titles and
  the combination of *Ramsey degrees*, *orthogonal*, *unitary*,
  *symplectic*, finite fields, and arbitrary/odd characteristic. The
  World Research State paper and answer indexes contained no
  matching original identifiers or matching classical-space
  Ramsey-degree answer. The related companion's full proof was not
  available in these searches. No universal negative theorem for
  all three stated families and finite fields was located; this
  is a limited priority check, not a guarantee of novelty.
- All claims above are about finite ordinary copy Ramsey degrees.
  The stronger problem of determining the degree of each individual
  finite form type over all fields is not answered.
