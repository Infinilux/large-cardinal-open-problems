# Uniformly cross-intersecting families: intersection size 4

## Source, scope, and method

N. Alon and E. Lubetzky, [*Uniformly cross intersecting families*](https://arxiv.org/abs/math/0608173), Combinatorica 29 (2009), 389–431, [10.1007/s00493-009-2332-6](https://doi.org/10.1007/s00493-009-2332-6); see the [authors' October 18, 2008 version](https://web.math.princeton.edu/~nalon/PDFS/unixinter.pdf), Theorem 1.1 on p. 3 and the second open problem in §7 on p. 35. That problem asks whether their exact maximum-product theorem and extremal classification for sufficiently large intersection size extend to all intersection sizes.

This note establishes the complete fixed case of intersection size 4, further extending the size-3 result in this repository. The proof gives a symbolic reduction to a finite coefficient inequality of explicitly bounded size, discharged by the accompanying **integer-arithmetic** checker `ExactFourCrossIntersectionCheck.cpp`. This is a computer-assisted proof of the fixed-`4` case, not a proof of the full conjecture. The numerical calculation is independent of the ground-set size.

The literature and priority searches used for the size-3 result were repeated for size 4, including exact source ID, title, the names Alon–Lubetzky and Ahlswede–Cai–Zhang, size-four/exact-intersection variants, WRS paper and answer records, publicly indexed Hexagon results, and the current repository. They did not reveal a prior solution for this fixed case. The authors explicitly state their theorem only for sufficiently large intersection sizes. This is a proof draft with a finite priority search, not a guarantee of historical novelty.

## Theorem

For finite sets $\mathcal A,\mathcal B\subseteq 2^{[n]}$ such that $|A\cap B|=4$ whenever $A\in\mathcal A,B\in\mathcal B$, the maximum product is zero if $n<4$ and otherwise
\[
P_4(n)=2^{n-R_*}\binom{R_*}{4},
\qquad R_*:=\min(n,8).
\]
In particular $P_4(n)=35\cdot 2^{n-7}$ for every $n\ge7$, while $P_4(4)=1,P_4(5)=5,P_4(6)=15$.

For $n\ge7$ the equality cases, up to interchanging the two families and permuting coordinates, are exactly the Alon–Lubetzky template: choose $\kappa\in\{7,8\}$ pairwise disjoint blocks $D_1,\ldots,D_\kappa\subseteq[n]$ each of size one or two, partition the remaining coordinates into disjoint private sets $X,Y$, and take
\[
\begin{split}
\mathcal A&=\left\{S\cup\bigcup_{i\in I}D_i:S\subseteq X,\ I\subseteq[\kappa],\ |I|=4\right\},\\
\mathcal B&=\left\{R\cup\{b_1,\ldots,b_\kappa\}:R\subseteq Y,\ b_i\in D_i\right\}.
\end{split}
\]
For $4\le n<7$ only the pair $\binom{[n]}4,\{[n]\}$ (up to interchange) attains equality.

The lower bound follows directly from the displayed template, since exactly one representative from each of the four selected blocks lies in the intersection; if $\tau$ blocks are pairs, the product is $\binom\kappa4 2^{|X|+|Y|+\tau}=2^{n-\kappa}\binom\kappa4$. For the smaller ground sets use the displayed singleton-family construction.

## 1. High-density affine hulls

We first handle $n\ge7$. In the main argument we identify each family with its set of characteristic vectors. As in the [size-3 note](../../uniform-cross-intersection-three/paper/ExactThreeCrossIntersection.md), any positive-product extremizer is saturated inside each of its real affine hulls, since every Boolean point of either affine hull satisfies all dot-product conditions with the other family.

Write $d,e$ for the two affine dimensions. The direction space of the first affine hull is orthogonal to the linear span of the second family, whose dimension is $e+1$ (the second affine hull cannot contain zero because its dot product with a fixed first-family vector is 4). Therefore $d+e\le n-1$.

An injective coordinate projection from a $d$-dimensional affine space to $d$ pivot coordinates identifies the affine space with $\mathbb R^d$; the other coordinates are affine functions of the pivots. Its Boolean-point set has size at most $2^d$. If not all Boolean pivot vectors are accepted, its density is at most $3/4$. To see this last assertion, a non-Boolean affine coordinate either has at most one nonzero coefficient (acceptance at most half), or has two nonzero coefficients; on each two-dimensional Boolean face corresponding to those coefficients at least one value is not 0 or 1. For if all four values $c,c+a,c+b,c+a+b$ are Boolean and $a,b\ne0$, the two increments must both equal $+1$ at $c=0$ or both equal $-1$ at $c=1$, making the fourth value illegal.

The preceding size-3 note, Sections 2–3, proves the conjectured bound and its equality cases for **any** positive intersection size when one family has all $2^d$ Boolean points of its affine hull (the equality proof there for sizes at least 2 uses no upper bound on the intersection size). Thus it remains only to rule out a product at least $(35/128)2^n$ if neither affine hull is full. In that case, since each density is at most $3/4$ and $d+e\le n-1$, each density is at least
\[
\frac{(35/128)2}{3/4}=\frac{35}{48}>\frac58.\tag{1}
\]

We need a sharper structural description of an affine hull of density exceeding $5/8$.

**Lemma 1.** Suppose an affine space in $\mathbb R^n$ has a non-full Boolean-point set of relative density $>5/8$ among the assignments to a full set of pivot coordinates. Its Boolean points have the following description:

- Each ordinary free bit may independently be 0 or 1, and coordinates outside the special bits either are constant or copy one such free bit or its complement.
- In addition there is a single special set of $k$ bits $z_1,\ldots,z_k$, where $(k,h)=(3,1)$ or $(4,2)$. The bits range over every Boolean assignment of weight $h$, independently of the ordinary bits. For each original coordinate assigned to these special bits its value is one $z_i$ or $1-z_i$. Each special bit has at least one coordinate assigned to it.

*Proof.* Work in the pivot cube. Consider any coordinate function which is not Boolean-valued everywhere.

It cannot have fewer than two nonzero coefficients by the density assumption and the preceding gap proof. If it has at least four nonzero coefficients, fix all but four. After complementing some of these four bits, all four coefficients are positive. The resulting affine function is strictly increasing under proper inclusion of the support inside the four-bit cube. A maximal inclusion chain can contain at most two points at which this function takes a Boolean value (one at each of 0 and 1). Counting uniformly random maximal chains yields the inequality
\[
\sum_{S\text{ a valid point}}\binom4{|S|}^{-1}\le2.
\]
Eleven valid points would make this sum at least $6/6+5/4>2$, since only six points have weight denominator 6 and every other denominator is at most 4. Thus at most ten out of sixteen choices are valid, on every such four-dimensional face. This contradicts the density $>5/8$. So each non-Boolean coordinate function has exactly two or three nonzero coefficients.

In the two-bit case the four assignments must have three valid values and one invalid. In the three-bit case there must be precisely six valid assignments: there are at most six by the two-bit face argument and more than five by the density assumption. Each of the six two-dimensional faces of the three-bit cube excludes at least one point. The two forbidden cube vertices therefore differ in every coordinate (otherwise both would lie in one face of a complementary face pair, leaving the other face fully valid). Thus the forbidden event always has density $1/4$, and is of one of two types:
1. one specified pattern on two pivot variables;
2. one specified antipodal pair of patterns on three pivot variables.

Two distinct events of these types intersect in density at most $1/8$. Here is a direct check. For equal support the type is determined by the support size; distinct events are disjoint. Two 2-support events on different supports either have incompatible patterns or prescribe at least three bits, giving intersection at most $1/8$. If a 2-support and a 3-support overlap in at least one bit, at most one member of the antipodal pair agrees with the fixed overlap; there are at least three prescribed bits. If their supports are disjoint their intersection probability is $1/16$. For two 3-support events with distinct overlapping supports, each of the two patterns of the first event agrees with at most one of the second on their common bits. There are at least four bits in the union of their supports, giving intersection at most $2/16=1/8$. For disjoint supports the probability is $1/16$.

If two forbidden events were distinct, the union would therefore have density at least $1/4+1/4-1/8=3/8$, so at most $5/8$ of the pivot cube could be accepted. We conclude that every non-Boolean coordinate function has the very same forbidden event, with the same support.

In the two-bit case complement bits so that the forbidden pattern is $(1,1)$. Write the remaining two variables as $x,y$. A non-Boolean coordinate function has both coefficients nonzero, and at the three accepted points the values at $10$ and $01$ must both be the complement of the value at $00$. The coordinate function is therefore either $x+y$ or $1-x-y$. Introduce the third special bit $z_3=1-x-y$ and set $z_1=x,z_2=y$: all accepted patterns are now the weight-one triples. Every such non-Boolean coordinate is the third bit or its complement.

In the three-bit case complement bits so that the excluded patterns are the all-zero and all-one patterns. Every coefficient is $+1$ or $-1$: for a given bit, compare the two accepted vertices where one of the other bits is zero and the other one, and the given bit is flipped. These distinct Boolean function values differ by $\pm1$. All three coefficients have the same sign, because the values at two weight-one vectors would otherwise differ by 2. Consequently the coordinate function is either $x+y+z-1$ or $2-x-y-z$ (these are the only constants giving Boolean values on weights 1 and 2). Define the fourth special bit $z_4=2-x-y-z$ alongside the three pivot bits: all accepted patterns are exactly the weight-two quadruples, and every such non-Boolean coordinate is the fourth bit or its complement.

A coordinate that is Boolean on the entire pivot cube is constant, a single pivot bit, or its complement, by the same two-bit-face argument. Each original special pivot bit occurs in its pivot coordinate, and the additional special bit occurs (possibly complemented) in some non-Boolean coordinate, which exists by non-fullness. This gives nonempty disjoint coordinate groups for all special bits, and independent ordinary bits untouched by the forbidden event. Saturation ensures that all these accepted patterns really are present in the family. $\square$

## 2. Counting the partner of the near-full family

Apply Lemma 1 to the first family using (1). Let $k,h$ describe the special block and let $K=\binom kh$ be its number of states. Every coordinate is a constant 0 or 1, an independent ordinary bit or its complement, or a special bit or its complement.

For each ordinary bit there is a block of positive copies and a block of complemented copies; let their sizes, arranged by interchanging the bit with its complement if necessary, be $p\ge q\ge0$ with $p\ge1$. Counting only sets B which have constant intersection with the full ordinary-bit cube requires equal positive and negative selection counts, as proved in the size-3 note. The normalized generating-polynomial factor after including the two choices for each ordinary bit is
\[
2^{1-p-q}\sum_{j=0}^q\binom pj\binom qj u^j
\preccurlyeq\left(\frac{1+u}{2}\right)^q,\tag{2}
\]
where $\preccurlyeq$ denotes coefficientwise comparison of nonnegative polynomials. This follows from $\binom pj\le2^{p-1}$. Fixed zero coordinates of A contribute a factor 1 after normalization, since membership of B there is arbitrary; each fixed one coordinate contributes $(1+u)/2$.

For special bit $i$ write $p_i,q_i\ge0$ for the numbers of its positive and complemented copies, without requiring an ordering of the two counts. Put $s_i=p_i+q_i\ge1$ and $m=\sum_i s_i$. If $B$ selects $a_i$ and $b_i$ from these two parts, its intersection contribution for special-weight pattern $I\subseteq[k],|I|=h$ is
\[
\sum_i b_i+\sum_{i\in I}(a_i-b_i).
\]
This is constant for every weight-$h$ pattern if and only if all differences $a_i-b_i$ equal a common integer $t$. Indeed any two indices can be exchanged in an $h$-subset because $1\le h\le k-1$. The common value is then $\sum_i b_i+ht$. When $t\ge0$ write $a_i=j_i+t,b_i=j_i$; when $t<0$ write $a_i=j_i,b_i=j_i-t$. In either case the common intersection contribution equals
\[
g(t)+\sum_i j_i,\qquad g(t)=h\max(t,0)+(k-h)\max(-t,0),
\]
a nonnegative integer.

Consequently the special block contributes the following normalized generating polynomial (including the $K$ possible special states of A):
\[
S(u)= K\,2^{-m}\sum_{t\in\mathbb Z} u^{g(t)}
\prod_{i=1}^k\left(\sum_{j\ge0}\binom{p_i}{j+\max(t,0)}\binom{q_i}{j+\max(-t,0)}u^j\right).\tag{3}
\]
As usual a binomial coefficient outside its allowed range is zero, so this is a finite polynomial. The formula counts all possibilities; the common difference and individual minimum counts are determined by the actual B subset, and hence no subset is counted twice.

Let $R$ be the number of fixed one coordinates plus the sum of the smaller sizes $q$ of all ordinary variable blocks. The independent patterns in A and the disjoint groups of B justify multiplying the generating-polynomial factors. In particular, counting even any potentially omitted members of B only increases its size. It follows from (2)–(3) that
\[
\frac{|\mathcal A||\mathcal B|}{2^n}
\le [u^4]S(u)\left(\frac{1+u}{2}\right)^R.\tag{4}
\]

## 3. Uniform finite bounds

Write $M_s=2^{-s}\binom{s}{\lfloor s/2\rfloor}$ for the largest point mass of the fair binomial distribution on $s$ bits. It is nonincreasing in $s$ by Pascal's averaging relation, with $M_s\le1/2$ for positive $s$.

Choose a uniformly random subset of each special group. Its difference $a_i-b_i$, after adding $q_i$, has distribution $\operatorname{Bin}(s_i,1/2)$: count the selected positive positions and the *unselected* negative positions. These are independent fair binary choices. Write $\pi_i(t)=\Pr(a_i-b_i=t)$, so $\sum_t\pi_i(t)=1$ and $\pi_i(t)\le M_{s_i}$ for every integer $t$. Evaluating (3) at 1 gives
\[
S(1)=K\sum_t\prod_i\pi_i(t)\le K\prod_{i\ne j}M_{s_i}
\quad \text{for any }j\in[k].\tag{5}
\]
For both special types $(k,h)=(3,1),(4,2)$, the last expression is at most $K 2^{-(k-1)}=3/4$.

If any $s_i\ge19$, choose an omitted index $j\ne i$ in (5) and apply monotonicity to get
\[
S(1)\le \frac32 M_{19}
=\frac32\cdot\frac{92378}{524288}<\frac{35}{128}.
\]
(The numerical inequality can be checked by integer cross multiplication.) Every coefficient of $((1+u)/2)^R$ is at most 1 and all coefficients of S are nonnegative, so (4) is strictly below the target.

If $R\ge5$, every coefficient in the latter binomial polynomial is at most $M_5=5/16$. By (5),
\[
[u^4] S(u)((1+u)/2)^R\le (3/4)(5/16)=15/64<35/128.
\]
It remains to prove the following bounded assertion only:
\[
\begin{gathered}
(k,h)\in\{(3,1),(4,2)\},\quad 1\le p_i+q_i\le18,\quad 0\le R\le4\\
\Longrightarrow\quad [u^4]S(u)((1+u)/2)^R<35/128.
\end{gathered}\tag{6}
\]

### Finite verification of (6)

A group's possibilities are all $(p,q)\in\mathbb Z_{\ge0}^2$ with $1\le p+q\le18$: precisely 189 possibilities. Their ordered list sorts first by $s=p+q$ and then by $p$. Since (3) is symmetric in the group indices, it suffices to enumerate all multisets of size $k$ from this list. The counts are $\binom{191}{3}=1,143,135$ and $\binom{192}{4}=54,870,480$.

For each multiset first apply (5) with omitted index 1, i.e. the smallest group in the sorted order. If this upper bound is strictly below $35/128$, discard the entire tuple. Otherwise compute the first five coefficients in (3). Because $g(t)\ge |t|$ and every term is nonnegative-degree, only $-4\le t\le4$ and degrees $j\le4-g(t)\le4$ matter for computing the coefficient in (6). Write
\[
c_w=2^m[u^w]S(u),\qquad
N_R=\sum_{w=0}^4 c_w\binom R{4-w}.
\]
The desired coefficient is exactly $N_R/2^{m+R}$. Compute these integers by the following explicit finite recurrence: for a fixed t, start with the degree-zero polynomial 1. For each group convolve it with
\[
\sum_{j=0}^{4-g(t)}\binom{p_i}{j+\max(t,0)}\binom{q_i}{j+\max(-t,0)}u^j
\]
and truncate at degree $4-g(t)$. Shift by $g(t)$, multiply by K, and add into the array $(c_0,\ldots,c_4)$. Repeat for every admissible t. All these operations use integers. In the bounded range $m+R\le4\cdot18+4=76$. Even the products with factors K and 128 are safely within unsigned 128-bit integer capacity: the special count of each coefficient is at most $K2^m\le6\cdot2^{72}$ by its combinatorial interpretation, and the count after multiplying by the ordinary binomial numerator is at most $K2^{m+R}\le6\cdot2^{76}$.

The accompanying `ExactFourCrossIntersectionCheck.cpp` implements precisely this finite recurrence and integer comparison, with no floating-point approximations, external libraries, or search for specific extremal set families. It verifies:

| special type (k,h) | multisets inspected | surviving the mass cap | coefficients checked (R=0,1,2,3,4) | largest exact surviving coefficient |
|---|---:|---:|---:|---:|
| (3,1) | 1,143,135 | 9,504 | 47,520 | 21/128 |
| (4,2) | 54,870,480 | 16,755 | 83,775 | 21/128 |

The maximum column refers only to the tuples surviving the coarse strict cap; for all pruned tuples the analytic bound itself established the required strict inequality. The stronger bound $21/128<35/128$ on the surviving finite list proves (6).

Reproduction (standard C++17 with the widely available GCC/Clang unsigned 128-bit integer type):
```sh
g++ -std=c++17 -O2 ExactFourCrossIntersectionCheck.cpp -o check-four
./check-four
```
Observed output:
```
k=3 r=1 multisets=1143135 surviving=9504 coefficients=47520 maximum=21/128 < 35/128
k=4 r=2 multisets=54870480 surviving=16755 coefficients=83775 maximum=21/128 < 35/128
All integer checks passed.
```

## 4. Completion and equality cases for n>=7

Inequality (4) and Section 3 contradict the assumed product at least $(35/128)2^n$ whenever both families are non-full in their affine hulls. Thus every extremizer of positive product has at least one full affine hull.

The full-hull bound in the size-3 note algebraically gives the claimed bound for intersection size 4. To make the equality argument explicit: the bound for a full hull is $\binom{R}{4}/2^R$, which is at most $35/128$, and equality requires $R=7$ or 8. Each ordinary-block coefficient was bounded using $\binom pj\le2^{p-1}$. Equality in the total degree-four coefficient requires equality in each local coefficient whose degree can occur in that degree. In particular every block with $p\ge3$ is excluded, since all these local inequalities are strict. With $p=2,q=0$ or 1, the degree-zero coefficient can occur (the residual degree-four coefficient of the dominating binomial is positive), and is strict. With $p=q=2$, degree two can occur, and is strict. Hence the only variable block types are $(p,q)=(1,0),(1,1)$. Fixed ones and the latter pairs are the $\kappa=R$ singleton or doubleton template blocks; one side chooses one representative from each pair and all included singletons, and the other side selects four whole blocks. The free singletons of the first family and the fixed-zero coordinates are the disjoint private sets. Every legal choice must be present by extremality. This is precisely the asserted equality classification, and its converse was checked in the lower bound.

## 5. Small ground sets

For $n=4,5,6$ take complement families $\mathcal C,\mathcal D$. The requirement becomes $|C\cup D|=n-4$ for all cross pairs.

If $n=4$, both nonempty families must consist only of the empty set. If $n=5$, all complements have size at most one. If one family is $\{\emptyset\}$, the other consists of at most the five singletons. If instead a family contains the empty set and some singleton, every member of its partner is that same singleton (and the first family has size at most two). With no empty set in either family, every cross pair of singletons must be equal, so both families have size one. These possibilities prove the bound 5 and its unique equality case.

For $n=6$, all complements have size at most two. If the empty set belongs to one family, say $\mathcal C$, every member of $\mathcal D$ is a doubleton containing the union of $\mathcal C$. That union must have size 0, 1 or 2. For size 0 the product is at most 15 and equality requires all doubletons in the other family. For union size 1 the product is at most $2\cdot5=10$; for size 2 it is at most $4\cdot1=4$.

Suppose neither family contains the empty set. If one family consists only of singletons, say t distinct singletons, the other family has at most $6-t$ singletons (they must avoid the t specified points) and its doubletons must contain every one of the t points. There are at most 5 such doubletons if $t=1$, one if $t=2$, and none otherwise. Thus the product is at most 10 for $t=1,2$ and at most 9 for $3\le t\le6$. Finally if both families contain doubletons, they each have exactly one doubleton, the same one on both sides, since any cross pair of doubletons must be equal. Each side's singleton members must be contained in the other side's doubleton, so each family has size at most 3. The product is at most 9. Hence the only equality case at 15 occurs when one complement family is the empty singleton and the other is the family of all doubletons. Taking complements back proves Section 5's claims and completes the theorem. $\square$

## Independent AI audit (2026-12-28)

Candidate **computer-assisted** proof for the fixed size 4, not Lean-verified or peer-reviewed. Reviewed the high-density affine classification, Sperner count on every four-bit face, pairwise forbidden-event intersection bounds, the signed-bit group enumeration, ordinary block coefficient domination, and small complement-union cases $n=4,5,6$. The explicit finite recurrence and its 128-bit safety bound were reviewed; recompiling the accompanying checker independently with `g++ -std=c++17 -O2 -Wall -Wextra` and running it gave exit code 0, with all integer checks passed and the displayed exact counts/maxima. This verifies the bounded coefficient check, not a general symbolic proof for all intersection sizes. Original source and title/identifier/author searches were checked for the size-3 note; additional direct Hexagon search for `intersection size 4` found no works. This does not guarantee literature priority.
