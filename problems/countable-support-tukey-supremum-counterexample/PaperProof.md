# Countable-support products need not be Tukey suprema

**Question answered.** Tom Benhamou and Hannes Jakob,
[*Stationary Limits of the Point Spectrum*, Conjecture 4.4, p. 7](https://arxiv.org/pdf/2610.38947v1#page=7),
[arXiv:2610.38947v1](https://arxiv.org/abs/2610.38947v1), 28 October 2026.
The conjecture asserts that an ideal-support product is the Tukey
supremum of the support ideal and all full products on allowable supports.
We give a counterexample in ZFC with every factor equal to the ordinarily
ordered natural numbers and with the ideal of countable subsets of any
uncountable set. Neither forcing nor a large-cardinal hypothesis is needed.

We use the source's convention: $P\le_T Q$ means that some map
$Q\to P$ sends every cofinal subset of $Q$ to a cofinal subset of $P$;
equivalently, some map $P\to Q$ sends unbounded sets to unbounded sets
(cf. source Section 2). Products carry the pointwise ordering.

## The counterexample

Let $X$ be any uncountable set, and put

$$
 I=[X]^{\le\aleph_0},\qquad
 P=\{u:X\to\omega:\operatorname{supp}(u)\in I\},\qquad
 D=I\times\omega^\omega,
$$
where $I$ is ordered by inclusion, both function posets by pointwise
comparison, and the support means $\{x:u(x)\ne0\}$.
All are directed.

**Theorem.** $D$ is a Tukey supremum of $I$ and the family
$\{\omega^A:A\in I\}$, but $P\not\le_T D$.
In particular Conjecture 4.4 is false.

*Proof that $D$ is the supremum.* Projection shows
$I\le_T D$. For every $A\in I$, the full product
$\prod_{x\in A}\omega=\omega^A$ is Tukey below $\omega^\omega$:
choose an injection $j:A\to\omega$ and use the monotone surjection
$g\mapsto g\circ j$ from $\omega^\omega$ onto $\omega^A$.
(The empty and finite cases also work.) Thus $D$ is an upper bound.
For some countably infinite $A\subseteq X$, that full product is
isomorphic to $\omega^\omega$. A finite product of directed orders is
their Tukey join: if $Q$ Tukey-dominates both $I$ and $\omega^\omega$,
let $f:Q\to I$ and $g:Q\to\omega^\omega$ be cofinal maps.
For any $(A,v)\in D$, each map eventually dominates its respective
target on a tail of $Q$. Indeed a cofinal map whose values failed to
dominate a fixed target on every tail would send the cofinal set of
points failing to dominate that target to a noncofinal set. A common
upper bound of the two tail thresholds exists since $Q$ is directed.
Consequently $q\mapsto(f(q),g(q))$ is cofinal into $D$.
This proves the minimal-upper-bound assertion.

*Proof that $P\not\le_T D$.* Suppose otherwise, and take a cofinal
map $h_0:D\to P$.

**1. Monotone replacement.** For $d\in D$ and $x\in X$, define
$$
 h(d)(x)=\min\{h_0(e)(x):d\le_D e\}.
$$
The set being minimized is a nonempty subset of $\omega$, and
$h(d)(x)\le h_0(d)(x)$ for every $x$. Hence
$\operatorname{supp}(h(d))\subseteq\operatorname{supp}(h_0(d))\in I$,
so $h(d)\in P$. If $d\le d'$, the set of possible $e$ for
$d'$ is included in the set for $d$; thus $h$ is monotone.

For completeness, for each $u\in P$ there is $d_u\in D$ such that
$h_0(e)\ge u$ for all $e\ge d_u$. Otherwise
$\{e:h_0(e)\not\ge u\}$ is cofinal in $D$, while its image cannot
be cofinal in $P$, contradicting the definition. Coordinatewise
minimization over that tail gives $h(d_u)\ge u$.
Therefore $h$ has cofinal range (and being monotone, it is cofinal).

**2. Eliminate the support parameter in the range.** For
$g\in\omega^\omega$ and $x\in X$, put
$$
 H(g)(x)=\sup_{A\in I}h(A,g)(x).
$$
This is a finite natural number. If the values were unbounded in
$\omega$, choose $A_n\in I$ with $h(A_n,g)(x)\ge n$.
The countable union $A^*=\bigcup_n A_n\in I$, and monotonicity implies
$h(A^*,g)(x)\ge n$ for all $n$, an impossibility.
We have defined a monotone map $H:\omega^\omega\to\omega^X$.
There is no assertion that $H(g)$ is countably supported.
Cofinality of $h$ shows that for every $u\in P$ there is
$g\in\omega^\omega$ with $u\le H(g)$.

**3. A local boundedness fact.** Give $\omega^\omega$ its usual
Baire-space topology, with cylinders $[s]$, $s\in\omega^{<\omega}$.
If $q:\omega^\omega\to\omega$ is monotone for pointwise comparison,
it is bounded on some cylinder around every given
$g\in\omega^\omega$.

Indeed, if $q$ is unbounded on every $[g\upharpoonright n]$, then
there are $g_n\in[g\upharpoonright n]$ with $q(g_n)\ge n$.
For each $k\in\omega$ the values $g_n(k)$ for $n>k$ all equal
$g(k)$. The pointwise supremum
$$
 v(k)=\max\bigl(\{g(k)\}\cup\{g_n(k):n\le k\}\bigr)
$$
therefore belongs to $\omega^\omega$ and dominates all $g_n$.
But $q(v)\ge n$ for every $n$, a contradiction. This local
boundedness requires no continuity or measurability assumption on $q$.

**4. Diagonal obstruction.** Apply the preceding fact to
$q_x(g)=H(g)(x)$ separately for each $x\in X$. For each finite
string $s\in\omega^{<\omega}$ and $k\in\omega$, let
$$
 X_{s,k}=\{x\in X:(\forall g\in[s])\ H(g)(x)\le k\}.
$$
Call a pair $(s,k)$ good when $X_{s,k}$ is uncountable.
The cylinders belonging to good pairs cover $\omega^\omega$:
fix $g$. The countably many sets $X_{g\upharpoonright n,k}$,
as $(n,k)$ vary over $\omega$, cover $X$ by local boundedness.
Since $X$ is uncountable, at least one of these sets is uncountable.
This gives a good pair whose cylinder contains $g$.

There are at most countably many good pairs. Choose distinct
$x_{s,k}\in X_{s,k}$ for them, inductively using the uncountability
of each corresponding set. Define
$$
 u(x_{s,k})=k+1\quad\text{for every good }(s,k),\qquad
 u(x)=0\quad\text{for all remaining }x.
$$
The support is countable, so $u\in P$.
But for every $g\in\omega^\omega$, choose a good $(s,k)$ with
$g\in[s]$. Then
$$
 H(g)(x_{s,k})\le k<k+1=u(x_{s,k}).
$$
Thus no $H(g)$ dominates this $u$, contradicting Step 2.
This contradiction proves $P\not\le_T D$. ∎

## Relation to the source

Taking $X=\omega_1$, the ideal $I=[\omega_1]^{\le\aleph_0}$
is Tukey equivalent to $\omega_1$, via its cofinal chain of countable
ordinal initial segments. The counterexample can therefore also be
stated as the strict Tukey inequality
$$
 \omega_1\times\omega^\omega
 \;<_T\;
 \prod_{\alpha<\omega_1}^{[\omega_1]^{<\omega_1}}\omega.
$$
The reverse domination holds because the support product dominates
the ideal and every fixed countable-support full product (source
Proposition 4.3(2)–(3)); alternatively the map
$u\mapsto(\operatorname{supp}(u),u\upharpoonright A)$ is monotone
cofinal into $I\times\omega^A$ for any fixed infinite countable
$A\subseteq X$, by extending prescribed coordinate values
and taking a maximum with the indicator of the requested support.

This is consistent with their Proposition 4.3(4), which describes only
the regular-cardinal Tukey spectrum. It addresses Conjecture 4.4 itself,
not just spectrum separation. The authors' Example 4.5 concerns failure
of Tukey domination of a direct limit when the proposed upper bound does
not dominate the support ideal. Our example meets the additional ideal
domination hypothesis and shows that even the actual Tukey supremum of
the individual types fails to dominate the support product.

## Audit and prior scope

Importance 4.4/5. Original arXiv:2610.38947v1 §4 Conjecture 4.4 and Example 4.5 were checked directly. The latter lacks the support-ideal domination hypothesis; the present counterexample uses the actual Tukey least upper bound. Exact title, identifier, question-number and countable-support Tukey supremum searches did not find a matching earlier proof; three direct Hexagon queries (2610.38947, Benhamou Jakob, countable-support product) returned zero works, while the broader Tukey query had unrelated results. Repository searches of latest main 574b3e1 found no corresponding item. These are bounded prior checks, not an originality guarantee. Independent mathematical review passed on 29 December 2026, including the monotone replacement, arbitrary uncountable index sets and the exact least-upper-bound statement. No external referee review or Lean verification is claimed.
