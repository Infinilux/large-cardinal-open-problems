# Uniformly cross-intersecting families: the exact answer for intersection size 3

## Source and scope

N. Alon and E. Lubetzky, [*Uniformly cross intersecting families*](https://arxiv.org/abs/math/0608173), Combinatorica 29 (2009), 389–431, DOI [10.1007/s00493-009-2332-6](https://doi.org/10.1007/s00493-009-2332-6). We use the [authors' October 18, 2008 preprint](https://web.math.princeton.edu/~nalon/PDFS/unixinter.pdf), pp. 2–3, Theorem 1.1, and p. 35, §7, its second open problem.

The source considers two families $\mathcal A,\mathcal B\subseteq 2^{[n]}$ such that $|A\cap B|=\ell$ for every pair of members, and asks whether the maximum-product theorem (including the classification of extremal families) for sufficiently large $\ell$ holds for all $\ell$. The introduction explicitly credits earlier work with the value for $\ell=0,1$ and Keevash–Sudakov, JCTA 113 (2006), 1536–1542, with the value for $\ell=2$. We do not claim a new value in these cases. Here we prove the exact value **and every equality case for $\ell=3$**, for all ground-set sizes, establishing a further fixed-intersection-size instance of the source's open problem. The same argument also proves the value and equality characterization for $\ell=1,2$; these are included to identify the full range of the argument, not counted as separate open problems. We do not claim the full arbitrary-$\ell$ conjecture.

Literature and duplicate checks: the authors' theorem is stated only for sufficiently large $\ell$, not specifically for 3, and their §7 expressly asks to remove that restriction. Exact-source and synonymous searches (including the titles of the original conjecture and the later Keevash–Sudakov work), WRS's paper/answer catalogues, and the repository's current main branch did not reveal a later proof of the $\ell=3$ case. The separate recent MathOverflow questions [516995](https://mathoverflow.net/questions/516995/two-sets-with-special-intersection-properties) and [518056](https://mathoverflow.net/questions/518056/size-of-1-meet-family-pairs-in-0-ldots-n) concern intersection size 1, not the size-3 problem. WRS-P005102 answers the former's general structural question; the latter already has a public answer using linear algebra. Neither is counted here. This is a mathematical proof with a limited literature search, not a guarantee of historical priority.

## Result

**Theorem.** For $\ell\in\{1,2,3\}$ and $n\geq\ell$,
\[
P_\ell(n):=\max\{|\mathcal A||\mathcal B|:\mathcal A,\mathcal B\subseteq 2^{[n]},\ |A\cap B|=\ell\text{ for all }A\in\mathcal A,B\in\mathcal B\}
=2^{n-r}\binom r\ell,
\qquad r=\min(n,2\ell).
\]
In particular $P_3(n)=5\cdot 2^{n-4}$ for every $n\geq5$, $P_3(4)=4$, and $P_3(3)=1$. If $n<\ell$, no pair with both families nonempty exists and the maximum product is zero.

For $n\geq 2\ell-1$ all extremal pairs, up to permuting the ground set and interchanging the two families, have exactly the form of Alon–Lubetzky's Theorem 1.1: partition $[n]$ into $\kappa$ blocks $D_1,\ldots,D_\kappa$ of size 1 or 2 and two remaining disjoint private sets $X,Y$, where $\kappa\in\{2\ell-1,2\ell\}$. Then
\[
\begin{split}
\mathcal A&=\left\{S\cup\bigcup_{i\in I}D_i:S\subseteq X,\ I\subseteq[\kappa],\ |I|=\ell\right\},\\
\mathcal B&=\left\{R\cup\{b_1,\ldots,b_\kappa\}:R\subseteq Y,\ b_i\in D_i\right\}.
\end{split}
\]
If $\ell\le n<2\ell-1$, the only extremal pair up to interchange has $\mathcal A=\binom{[n]}\ell$ and $\mathcal B=\{[n]\}$.

These described pairs really are legal: each of the $\ell$ blocks selected by $A$ contributes its unique representative in $B$, and the private sets are disjoint from the other family's members. For $\kappa$ blocks, if $\tau$ of them are pairs, the product is
\[
\binom\kappa\ell 2^{|X|}\cdot2^{\tau+|Y|}
=2^{n-\kappa}\binom\kappa\ell.
\]
Taking singleton blocks with $\kappa=r$ establishes the desired lower bound.

## 1. Affine spaces and a discrete gap lemma

Identify sets with their characteristic vectors in $\{0,1\}^n\subset\mathbb R^n$. We assume both families nonempty and $\ell>0$. Let $U=\operatorname{span}\{a-a_0:a\in\mathcal A\}$ and $W=\operatorname{span}\{b-b_0:b\in\mathcal B\}$ have dimensions $d,e$. The cross condition is $a\cdot b=\ell$. Therefore $U\perp W$ and $U\perp b_0$. Further, $a_0\perp W$ and $a_0\cdot b_0=\ell>0$, so $b_0\notin W$. Hence
\[
d+e\le n-1.\tag{1}
\]
Each affine hull $a_0+U$, respectively $b_0+W$, has an injective coordinate projection to some $d$, respectively $e$, coordinates: choose coordinate functionals forming a basis of the dual of its direction space. Consequently
\[
|\mathcal A|\le2^d,\qquad |\mathcal B|\le2^e.
\]

For a product-maximizing pair, we can assume and in fact must have saturation in each affine hull: every Boolean point of $a_0+U$ has dot product $\ell$ with each $b\in\mathcal B$, by linearity of the cross condition, and similarly for the other hull. Adding any missing Boolean point would strictly increase a positive product.

**Lemma 1 (discrete gap).** If an affine space of dimension $d$ contains fewer than $2^d$ Boolean points, it contains at most $(3/4)2^d$ Boolean points.

Proof. Choose the injective projection onto $d$ pivot coordinates. It is an affine bijection from the hull onto $\mathbb R^d$ by equality of dimensions. All remaining coordinates are affine real-valued functions of the pivot coordinates. If not every one of the $2^d$ Boolean pivot assignments produces a Boolean point, some coordinate function $f(t)=c+\sum_i\alpha_i t_i$ takes a non-Boolean value on the Boolean cube.

If $f$ has no nonzero coefficient, its non-Boolean constant value rejects every assignment. If it has exactly one nonzero coefficient, its two distinct possible values cannot both be Boolean (since at least one is not), so at most half of the assignments are accepted. If there are at least two nonzero coefficients, hold all other coordinates fixed. On the remaining two-bit square the values have the form
\[
u,\quad u+\alpha,\quad u+\beta,\quad u+\alpha+\beta,
\qquad\alpha\beta\ne0.
\]
They cannot all belong to $\{0,1\}$: if $u=0$, the first two increments must both be $+1$, and the fourth value would be 2; if $u=1$, both must be $-1$, and the fourth value would be $-1$. If $u\notin\{0,1\}$ the assertion is immediate. Thus at most three of the four points in each such square are accepted. Summing over the fixed coordinates proves the lemma. $\square$

If both saturated families are non-full in their affine hulls, (1) and Lemma 1 yield
\[
|\mathcal A||\mathcal B|\le (3/4)^2 2^{n-1}=\frac9{32}2^n.\tag{2}
\]
For $n\ge2\ell-1$ and $\ell=1,2,3$, this is strictly less than the constructed lower bounds $(1/2)2^n,(3/8)2^n,(5/16)2^n$, respectively. If $\ell\le n<2\ell-1$ in the range considered, then $n\le4$. A non-full affine hull spanned by its Boolean points must have dimension at least two: an affine hull of dimension zero or one has 1 or at least 2 points respectively and the preceding projection bound forces it full. Thus two non-full saturated hulls would have $d+e\ge4>n-1$, impossible. In every case at least one extremal family is full in its affine hull.

## 2. Counting the partner of a full affine Boolean family

The argument of this section works for *every* positive integer $\ell$ under the additional full-affine-hull hypothesis. Suppose by interchange that $\mathcal A$ is full, with $|\mathcal A|=2^d$. The pivot projection now identifies it with the entire Boolean $d$-cube.

An affine real-valued function taking Boolean values on the entire cube is necessarily constant 0, constant 1, a coordinate bit, or its complement. Indeed the two-bit-square argument of Lemma 1 excludes two nonzero coefficients; for a single nonzero coefficient the two distinct values must be 0 and 1. Therefore there is a disjoint partition of the ground set into a fixed-included set $C$ of size $c$, a fixed-excluded set $Z$ of size $z_0$, and blocks $(P_i,N_i)$, $i=1,\ldots,d$. One independently selects either all of $P_i$ or all of $N_i$ in each block. The two sets in each block are disjoint and their union is nonempty because it contains the corresponding pivot coordinate. Reverse that bit if necessary; we can suppose $p_i:=|P_i|\ge q_i:=|N_i|\ge0$ and $p_i\ge1$. Thus
\[
n=c+z_0+\sum_i(p_i+q_i).
\]

A set $B$ has dot product $\ell$ with the entire family if and only if
\[
|B\cap P_i|=|B\cap N_i|=:j_i\quad(i=1,\ldots,d),\qquad
|B\cap C|+\sum_i j_i=\ell.\tag{3}
\]
Necessity follows by toggling one independent bit and comparing the two dot products, then computing the common value; sufficiency follows by the same common-value calculation. Coordinates in $Z$ are arbitrary. Extremality of the product requires all sets satisfying (3) to belong to $\mathcal B$, because they can individually be added without harming the cross condition. For an upper bound we may count all of them even without assuming extremality.

Use the formal indeterminate $u$. Division by $2^n$ gives
\[
\frac{|\mathcal A||\mathcal B|}{2^n}
\le [u^\ell]\left(\frac{1+u}{2}\right)^c
\prod_{i=1}^d\left(
2^{1-p_i-q_i}\sum_{j=0}^{q_i}\binom{p_i}{j}\binom{q_i}{j}u^j
\right).\tag{4}
\]
In fact equality holds here when $\mathcal B$ is saturated under (3).

For each $p\ge1$ and all $j$ we have $\binom pj\le2^{p-1}$. For $p=1,2$ this is immediate; for larger $p$ it follows also by Pascal's recurrence since the normalized maximum $\max_j 2^{-p}\binom pj$ is nonincreasing in $p$, and already for $p=3$ it equals $3/8<1/2$. Thus coefficientwise, with nonnegative coefficients,
\[
2^{1-p-q}\sum_{j=0}^q\binom pj\binom qj u^j
\preccurlyeq \left(\frac{1+u}{2}\right)^q.
\]
Multiplying these inequalities in (4) preserves them. With $R=c+\sum_i q_i\le n$ we obtain
\[
\frac{|\mathcal A||\mathcal B|}{2^n}\le \frac{\binom R\ell}{2^R}.\tag{5}
\]
A zero binomial is understood when $R<\ell$. For $R\ge\ell$, the ratio of the successive values is
\[
\frac{2^{-(R+1)}\binom{R+1}{\ell}}{2^{-R}\binom R\ell}
=\frac{R+1}{2(R+1-\ell)}.
\]
It exceeds 1 exactly when $R+1<2\ell$, equals 1 when $R+1=2\ell$, and is less than 1 when $R+1>2\ell$. The maximum over $0\le R\le n$ is at $R=\min(n,2\ell)$. This proves the claimed upper bound whenever a family has a full affine hull. Section 1 showed that in the range $\ell=1,2,3$ this applies to every maximizer; the construction proves the theorem's numerical formula.

## 3. Classification of equality

Equality requires saturation in (3), equality in (5), and maximizing $R$ in the preceding ratio. In particular $R\ge\ell$. For every block, every $j\in[0,q_i]$ with $0\le \ell-j\le R-q_i$ contributes positively to the degree-$\ell$ coefficient of the dominating product. Equality therefore forces
\[
\binom{p_i}{j}=2^{p_i-1}
\quad\hbox{for all such }j.\tag{6}
\]
Indeed if this coefficient is strictly smaller in any one factor, multiplying that single strict deficit by the other factors in the *dominating* product produces a strict deficit of the degree-$\ell$ coefficient; the actual product cannot exceed that mixed product.

For $n<2\ell-1$ the maximum requires $R=n$. Since $n-R=z_0+\sum_i p_i$, this requires no variable blocks and no excluded coordinates. Thus $\mathcal A=\{[n]\}$ and (3) gives the unique partner $\binom{[n]}\ell$. The same reasoning applies if $R=n$ at the boundary, consistently with the block template.

Now suppose $n\ge2\ell-1$. Then $R\in\{2\ell-1,2\ell\}$, with $R\le n$. The interval of permitted $j$ in (6) is always nonempty because $R\ge\ell$. Since for $p\ge3$ all binomial coefficients are strictly below $2^{p-1}$, each $p_i\in\{1,2\}$. Blocks with $q_i=0$ have $j=0$ as a permitted degree and hence require $p_i=1$. They are private singleton free coordinates for $\mathcal A$.

For $\ell\ge2$:
* If $p_i=2,q_i=1$, degree zero is permitted since $\ell\le R-1$, and $\binom20<2$, a contradiction.
* If $p_i=q_i=2$, degree two is permitted since $2\le\ell\le R$, and $\binom22<2$, again a contradiction.

Therefore every nonprivate variable block is a pair of singleton sets $p_i=q_i=1$. The remaining included coordinates $C$ are singletons. Equation (3) says that $\mathcal B$ includes a whole pair or none, and takes exactly $\ell$ blocks altogether; $\mathcal A$ selects one from each pair and includes every included singleton. The free singleton variables and $Z$ are the two private sets. After interchanging families this is precisely the stated template with $\kappa=R$.

For $\ell=1$, if every block has $p_i=1$ the same description applies. There are just two further possibilities:
* A block with $p_i=2,q_i=1$ can occur only for $R=1$, since otherwise degree zero is permitted and strict. Then there are no other nonprivate blocks or included coordinates. The full family chooses either its two-element set $P_i$ or its singleton $N_i$; the partner must select one element from each, giving the template with two blocks of sizes 2 and 1 and $\kappa=2$ (without interchanging families).
* A block with $p_i=q_i=2$ can occur only with $R=2$, and no other nonprivate block or included coordinate. The partner chooses one member of each two-element set. The template has two blocks of size 2 and $\kappa=2$.

All private singleton coordinates are independent on their respective sides. In both cases all choices really are available by (3). This exhausts $\ell=1$, and the earlier direct verification proves sufficiency of every described equality configuration. $\square$

## Conclusion

The source's general small-intersection question is not fully settled here. The fixed case $\ell=3$ (the entire extremal-value problem and equality characterization, not merely a construction) is established by the proof above. The decisive simplification is that an extremizer cannot have two non-full affine hulls at this small intersection size; once a single hull is full, the coefficientwise comparison proves the conjectured upper bound for any intersection size. For $\ell\ge4$ the bound for two non-full hulls no longer by itself excludes extremizers, so an additional argument is needed.

## Independent AI audit (2026-12-28)

Candidate paper proof, not Lean-verified or peer-reviewed. The exact 2008 author preprint §7 asks for all intersection sizes; this note proves the specified fixed size 3 (with smaller known numerical cases and equality templates), not the general question. The saturation argument, affine dimension sum, 3/4 gap for any affine coordinate not Boolean on the pivot cube, and positive coefficient comparison were checked independently. The low-n case rules out two non-full hulls by dimension ≥2 each, while the ratio test and strict coefficient deficits force the equality patterns; the size-one exceptional blocks were checked against the stated block construction. The new claim is limited to this fixed-intersection-size instance. Direct Hexagon searches for `uniformly cross intersecting`, `math/0608173`, `Alon Lubetzky`, and `Ahlswede Cai Zhang` found no works; `cross-intersection` returned an unrelated geometry work. No matching size-3 answer was located, but priority remains unverified.
