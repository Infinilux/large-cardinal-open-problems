# Uniformly cross-intersecting families: four further fixed cases (sizes 5–8)

## Source and precise scope

N. Alon and E. Lubetzky, [*Uniformly cross intersecting families*](https://arxiv.org/abs/math/0608173), Combinatorica 29 (2009), 389–431, [DOI 10.1007/s00493-009-2332-6](https://doi.org/10.1007/s00493-009-2332-6), Theorem 1.1 and the second problem in §7 of their [2008 manuscript](https://web.math.princeton.edu/~nalon/PDFS/unixinter.pdf), pp. 3 and 35. Their theorem gives the conjectured exact maximum and classification of extremal uniformly cross-intersecting pairs for every sufficiently large intersection size. Section 7 asks to remove that last restriction.

Building on the repository's size-3 and size-4 results, we now prove the conjectured bound for every intersection size in $\{5,6,7,8\}$, including its entire equality characterization. The proof combines the affine-hull reduction and coefficient formula of the earlier notes with a new threshold observation: it is enough for **one** non-full affine hull to be sufficiently dense. An exhaustive, rigorously bounded integer calculation then disposes of the remaining case for all ground-set sizes simultaneously. The proof is computer-assisted and the full arbitrary-intersection-size conjecture remains outside its scope.

Source and priority: we checked the paper's full theorem and §7, earlier work credited by its introduction, searches on the paper title/ID, the Ahlswede–Cai–Zhang conjecture and the fixed sizes 5–8, WRS paper and answer records, publicly indexed Hexagon results, and the repository for matching results. This search did not locate a prior proof of these exact fixed cases. It is not a guarantee of priority.

## Theorem

Let $\mathcal A,\mathcal B\subseteq 2^{[n]}$ satisfy $|A\cap B|=\ell$ for every $A\in\mathcal A,B\in\mathcal B$, where $\ell\in\{5,6,7,8\}$. Then
\[
|\mathcal A||\mathcal B|\le 2^{n-2\ell}\binom{2\ell}{\ell}.
\tag{1}
\]
For $n\ge2\ell-1$ this bound is attained, and every equality case has exactly the structure of Alon–Lubetzky's Theorem 1.1: up to coordinate relabeling and interchanging the families, partition the ground set into $\kappa\in\{2\ell-1,2\ell\}$ blocks $D_1,\ldots,D_\kappa$ of size one or two and two disjoint private sets $X,Y$. Then
\[
\begin{split}
\mathcal A&=\left\{S\cup\bigcup_{i\in I}D_i:S\subseteq X,\ I\subseteq[\kappa],\ |I|=\ell\right\},\\
\mathcal B&=\left\{R\cup\{b_1,\ldots,b_\kappa\}:R\subseteq Y,\ b_i\in D_i\right\}.
\end{split}
\]
For $n<2\ell-1$ inequality (1) is strict; we do not claim the exact smaller maximum in that range. This matches the bound and equality problem in the original theorem.

To check the construction, each of A's $\ell$ selected blocks contributes precisely the representative chosen by B. If $\tau$ blocks are pairs the product is
\[
\binom\kappa\ell 2^{|X|+|Y|+\tau}
=2^{n-\kappa}\binom\kappa\ell
=2^{n-2\ell}\binom{2\ell}\ell,
\]
where the last identity holds for either allowed value of $\kappa$. Taking singleton blocks with $\kappa=2\ell-1$ gives an example whenever $n\ge2\ell-1$.

## 1. Reduction to one sufficiently dense, non-full affine hull

We can assume both families nonempty and take a maximum-product pair on the fixed ground set. It is saturated in each real affine hull: adding any Boolean point of the affine hull of one family preserves its dot products $\ell$ with the other family, so a missing such point would increase the product. We regard characteristic vectors as real vectors.

Let $d,e$ be the affine dimensions. For $\ell>0$ the linear span of the second family has dimension $e+1$, since its affine hull has constant nonzero dot product with a fixed first-family vector, so does not contain the origin. The direction space of the first affine hull is orthogonal to that span. Therefore
\[
d+e\le n-1.
\tag{2}
\]
Projection onto a set of $d$, respectively $e$, pivot coordinates is injective on each affine space, so the two families have size at most $2^d,2^e$. Call the two relative densities in these pivot cubes $\alpha=|\mathcal A|/2^d$ and $\beta=|\mathcal B|/2^e$.

The full-affine-hull case, in which one of $\alpha,\beta$ equals 1, was completely treated in Sections 2–3 of our [size-3 proof](https://github.com/Infinilux/xiaoti-kuangzuo/commit/3d2570d460cb2c76d1d675bcc9d14703607637c1). Its upper bound is valid for every positive intersection size, and its equality argument for sizes at least 2 has no upper restriction. For completeness, this case is also recapitulated at the end of the present note.

Assume then that neither hull is full. Set
\[
b_\ell=2^{-2\ell}\binom{2\ell}{\ell}.
\]
Suppose the product is at least $b_\ell2^n$. If both densities were at most $5/8$, (2) would yield
\[
|\mathcal A||\mathcal B|\le(5/8)^2 2^{n-1}=\frac{25}{128}2^n.
\]
But
\[
b_5=\frac{63}{256},\quad
b_6=\frac{231}{1024},\quad
b_7=\frac{429}{2048},\quad
b_8=\frac{6435}{32768}>\frac{6400}{32768}=\frac{25}{128},
\]
and the sequence of these four central-binomial masses is decreasing. Hence at least one density is strictly greater than $5/8$. Interchange the families if necessary so that this is the first one. This is the new threshold step: there is no need for *both* families to have density exceeding $5/8$.

Our [size-4 proof](https://github.com/Infinilux/xiaoti-kuangzuo/commit/408e258), Lemma 1, classifies every saturated, non-full affine Boolean family of relative density exceeding $5/8$. This lemma is independent of the intersection size. To summarize its exact conclusion and why the hypotheses suffice:

* The Boolean point set is represented by any number of independent ordinary free bits and one special block of $k$ bits ranging over all weight-$h$ states, where $(k,h)=(3,1)$ or $(4,2)$.
* Every original coordinate is constant 0 or 1, a copy/complement of one ordinary bit, or a copy/complement of one special bit. Every ordinary or special bit has a nonempty group of such coordinates.

For the structural reduction, write all nonpivot coordinates as affine functions of the Boolean pivots. A non-Boolean affine function with at least four nonzero coefficients accepts at most ten of every sixteen assignments to those four bits, by the random maximal-chain bound: after changing signs by complementing bits, its level sets for the values 0 and 1 each meet a maximal chain at most once. A non-Boolean function with one or zero nonzero coefficients accepts at most half the assignments. With two coefficients it must accept exactly three of the four assignments; with three coefficients it must accept exactly six of eight, and the two rejected vertices are antipodal because every two-dimensional face must reject a vertex. Thus every non-Boolean affine coordinate rejects a quarter-cube event with support 2 (a single specified pattern) or support 3 (a specified antipodal pair). Distinct such events have intersection density at most $1/8$: on equal supports they are disjoint, and on differing supports one counts the agreeing patterns on their union (two-versus-two gives at most one pattern on at least three bits; two-versus-three gives at most one on at least three bits when they overlap; three-versus-three gives at most two on at least four bits when they overlap; disjoint supports give $1/16$). If two events were distinct, at most $5/8$ of the cube would remain. All these rejection events are consequently the same.

With two special pivots, choose sign conventions so that the rejected pattern is $11$. Every non-Boolean affine coordinate is then $x+y$ or $1-x-y$, since its two nonzero increments must both take the value at $00$ to its complement. Adding the latter bit gives exactly the weight-one triples. With three special pivots, choose the rejected pair to be $000,111$. Every coefficient is $\pm1$ by comparing adjacent accepted vertices, and all coefficients have the same sign by comparing weight-one vertices. The only possible non-Boolean coordinate functions are $x+y+z-1$ and $2-x-y-z$. Adding the latter bit gives exactly the weight-two quadruples. Every everywhere-Boolean affine coordinate is a constant, bit, or complemented bit. The extra special bit occurs because the hull is non-full and the special pivots occur in their pivot coordinates. This proves the structural conclusion used here.

## 2. Counting the partner

The generating-polynomial argument from the size-4 note also works for every intersection size. We reproduce its formula and all bounds needed for the present range.

For an ordinary bit, denote by $p\ge q\ge0$ the numbers of positive and negative copies (reverse the ordinary bit if necessary), with $p\ge1$. A set B compatible with all ordinary-bit choices must select equally many positive and complemented coordinates. Including the two A choices and normalizing by $2^{p+q}$ gives the factor
\[
2^{1-p-q}\sum_{j=0}^q\binom pj\binom qj u^j
\preccurlyeq((1+u)/2)^q.
\]
The inequality is coefficientwise, from $\binom pj\le2^{p-1}$ for all $p\ge1$; all coefficients are nonnegative. Indeed the largest normalized binomial mass is 1/2 for $p=1,2$, and it is nonincreasing by Pascal averaging. Fixed one coordinates give $(1+u)/2$ and fixed zero coordinates give 1. Let $R$ be the sum of the ordinary smaller copy counts q plus the number of fixed one coordinates.

For special bit $i\in[k]$, let $p_i,q_i\ge0$ count its positive and complemented copies, respectively, and set $s_i=p_i+q_i\ge1$, $m=\sum_i s_i$, $K=\binom kh$. We cannot freely reverse these special bits because of their fixed weight constraint, and our enumeration allows every partition of each group into its two types.

If B selects counts $a_i,b_i$, its overlap with the weight-$h$ choice $I\subseteq[k]$ of A is
\[
\sum_i b_i+\sum_{i\in I}(a_i-b_i).
\]
This overlap is constant for all I exactly when the differences $a_i-b_i$ are all equal to a single integer t, by swapping any two indices in a weight-$h$ subset, using $1\le h\le k-1$. With $t_+=\max(t,0),t_-=\max(-t,0)$ one can uniquely write $a_i=j_i+t_+,b_i=j_i+t_-$. The common intersection contribution becomes
\[
g(t)+\sum_i j_i,qquad g(t)=h t_++(k-h)t_-\ge |t|.
\]
There is no duplication of B subsets in this count, since their selections fix the counts and t. The normalized special polynomial, including all K choices of special state for A, is
\[
S(u)=K2^{-m}\sum_{t\in\mathbb Z}u^{g(t)}
\prod_{i=1}^k
\left(\sum_{j\ge0}\binom{p_i}{j+t_+}\binom{q_i}{j+t_-}u^j\right).
\tag{3}
\]
Binomials outside their allowed range are zero. Combining the independent ordinary choices and the special groups, and upper-bounding the number of B members by the number of all compatible B subsets, gives
\[
\frac{|\mathcal A||\mathcal B|}{2^n}
\le [u^\ell]S(u)((1+u)/2)^R.
\tag{4}
\]

## 3. Uniform analytical pruning bounds

Let $M_s=2^{-s}\binom{s}{\lfloor s/2\rfloor}$, the largest point mass of the fair binomial distribution on s bits. It is nonincreasing in s and at most 1/2 for s≥1. In a uniformly random special-group subset the difference $a_i-b_i$ plus $q_i$ is a fair binomial on $s_i$ bits: count the selected positive coordinates and the unselected complemented coordinates. Let $\pi_i(t)$ be the difference distribution. We have $\sum_t\pi_i(t)=1$ and $\pi_i(t)\le M_{s_i}$. Thus
\[
S(1)=K\sum_t\prod_i\pi_i(t)
\le K\prod_{i\ne j}M_{s_i}
\quad\text{for every }j\in[k].
\tag{5}
\]
In particular $S(1)\le K2^{-(k-1)}=3/4$ for both special types.

For any specified group i we may omit a different group j in (5). This yields $S(1)\le\tfrac32 M_{s_i}$, using $K2^{-(k-2)}=3/2$. Also every coefficient of $((1+u)/2)^R$ is at most $M_R$. Hence (4) is at most both $\tfrac32 M_{s_i}$ for every i and $\tfrac34 M_R$.

Since the binomial masses are nonincreasing, the following finite limits suffice; beyond either limit the appropriate analytical bound is strictly below $b_\ell$:
\[
s_i\le S_\ell,\quad R\le R_\ell,\qquad
S_\ell+1=\min\{s\ge1:\tfrac32 M_s<b_\ell\},\quad
R_\ell+1=\min\{R\ge0:\tfrac34 M_R<b_\ell\}.
\]

| intersection size | S limit | R limit | number N of possible individual groups |
|---:|---:|---:|---:|
| 5 | 22 | 4 | 275 |
| 6 | 26 | 6 | 377 |
| 7 | 32 | 6 | 560 |
| 8 | 36 | 8 | 702 |

Here $N=\sum_{s=1}^{S_\ell}(s+1)=S_\ell(S_\ell+3)/2$. The limits are checked by the exact binomial expressions in the accompanying code, not decimal comparisons.

## 4. Finite coefficient calculation

It remains to check that (4) is strictly below $b_\ell$ for every tuple of sizes within the limits above. We supply the complete source `ExactSmallCrossIntersectionCheck.cpp` using integer arithmetic. The order of special-group indices does not affect (3), so the code considers nondecreasing multisets of k groups, sorting each possible group first by size s, then by p, and setting q=s−p.

### Complete pruning of all multiset candidates

A direct traversal could have more than ten billion multisets (when $\ell=8,k=4$). Rather than sampling, we prune entire subtrees analytically by the bound (5), always omitting the first indexed group and thus bounding by
\[
K\prod_{i=2}^k M_{s_i}.
\tag{6}
\]
During a recursive traversal, suppose a prefix of the sorted multiset has been fixed, and the next proposed group has size s. Every as-yet-unfixed group has size at least s and thus has point mass at most $M_s$. Multiply the already determined factors of (6) by $M_s$ for every remaining factor. If this bound is strictly below $b_\ell$, no completion using that next group or any later next group can violate the desired inequality. The entire subtree is discarded. At the first-index choice, there are k−1 remaining factors because that index is omitted; at any later choice the current index contributes one factor as well. All nondecreasing completions are otherwise recursively considered.

For a rigorous coverage counter, when a recursion branch with $a$ positions left rejects the current candidate and all $b$ not-earlier groups, this discards exactly $\binom{a+b-1}{a}$ multisets. These disjoint rejected subtrees together with the surviving leaves are checked to total $\binom{N+k-1}{k}$. At every pruned leaf the bound (6) proves the required strict inequality without further coefficient arithmetic.

### Coefficient recurrence at each surviving leaf

For every surviving tuple use (3). Because $g(t)\ge |t|$ and all polynomials have nonnegative degree, only $-\ell\le t\le\ell$ and the degrees up to $\ell-g(t)$ are relevant. Define $c_w=2^m[u^w]S(u)$. For each admissible t compute the product in (3) by convolution, starting at the constant polynomial 1 and truncating after degree $\ell-g(t)$ at each multiplication. Shift by $g(t)$, multiply by K, and add into $(c_0,\ldots,c_\ell)$. This computes precisely the relevant integer coefficients. For each $R=0,\ldots,R_\ell$ calculate
\[
n_R=\sum_{w=0}^\ell c_w\binom R{\ell-w},
\qquad
[u^\ell]S(u)((1+u)/2)^R=\frac{n_R}{2^{m+R}}.
\]
The exact integer comparison is $n_R2^{2\ell}<\binom{2\ell}\ell2^{m+R}$. There is no floating-point arithmetic.

### Arithmetic safety

The bound comparisons during pruning have dyadic denominator exponent at most $(k-1)S_\ell\le108$ (the cutoff comparisons require even fewer bits). Their numerator is at most $K2^{108}\le6\cdot2^{108}$; multiplying by $2^{2\ell}\le2^{16}$ stays strictly below $2^{127}$. Both sides of every mass-cap comparison therefore fit the code's unsigned 128-bit integers without relying on any leaf-only restriction.

For surviving leaves, the same complete enumeration verifies *before* performing the polynomial products that $m+R_\ell\le50$. The largest such exponent for each type is reported in the table below. All intermediate convolution counts (including the multiplier K) then bound counts of chosen subsets times at most K and fit comfortably into 128 bits: they are at most $6\cdot2^{50}$ even after the ordinary binomial multiplication. Multiplication by $2^{2\ell}$ in the final exact comparison is also safe. Pascal binomial coefficients are precomputed only through n=63 and fit within 128 bits (each is at most $2^{63}$). Coverage counts and their small binomial-coefficient intermediate products fit in unsigned 64 bits, since k≤4, N≤702 and even $(N+k)^4<2^{64}$.

### Exact results

| size | k | total candidate multisets | analytically pruned | surviving | coefficient comparisons | max m+R on survivors | largest surviving coefficient |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 5 | 3 | 3,504,050 | 3,486,365 | 17,685 | 88,425 | 30 | 27/256 |
| 5 | 4 | 243,531,475 | 243,499,950 | 31,525 | 157,625 | 32 | 843/8192 |
| 6 | 3 | 9,001,629 | 8,974,071 | 27,558 | 192,906 | 36 | 51/512 |
| 6 | 4 | 855,154,755 | 855,105,020 | 49,735 | 348,145 | 38 | 393/4096 |
| 7 | 3 | 29,426,320 | 29,381,122 | 45,198 | 316,386 | 42 | 615/8192 |
| 7 | 4 | 4,141,754,540 | 4,141,678,585 | 75,955 | 531,685 | 44 | 4917/65536 |
| 8 | 3 | 57,904,704 | 57,829,587 | 75,117 | 676,053 | 48 | 146529/2097152 |
| 8 | 4 | 10,205,704,080 | 10,205,593,425 | 110,655 | 995,895 | 50 | 146529/2097152 |

In each row every surviving coefficient is strictly below the respective $b_\ell$; every pruned multiset was bounded strictly below $b_\ell$ by (6). Together with Section 3's cutoff bounds this proves (4) is strictly below $b_\ell$ for every special block and ordinary parameter in the near-full, non-full affine case. All candidate counts in the table include both surviving and analytically pruned multisets; nothing is sampled.

Reproduce (standard C++17 compiler supporting unsigned 128-bit integers, without disabling assertions):
```sh
g++ -std=c++17 -O2 ExactSmallCrossIntersectionCheck.cpp -o check-small
./check-small
```
The last line of the observed output is `All integer checks passed.`

## 5. Completion by the full-hull argument and equality

The preceding calculation contradicts every product at least $b_\ell2^n$ for which both affine hulls are non-full. It follows that any putative counterexample and every equality case of (1) must have a full affine hull on one side.

Say that the first is full. As each original coordinate is a Boolean-valued affine function on its entire pivot cube, it is constant zero or one, a free pivot bit, or its complement (the two-coefficient square argument applies). We have disjoint ordinary variable blocks of positive and complemented copy counts $p\ge q\ge0,p\ge1$ and no special block. The same count as in Section 2 without S gives
\[
\frac{|\mathcal A||\mathcal B|}{2^n}
\le [u^\ell]((1+u)/2)^R=2^{-R}\binom R\ell,
\qquad R\le n.
\]
As R increases, the ratio of consecutive positive binomial masses is $(R+1)/(2(R+1-\ell))$. The maximal value is $b_\ell$, attained exactly at $R=2\ell-1,2\ell$. This proves (1) and its strictness for $n<2\ell-1$.

For equality, every local coefficient bound $\binom pj\le2^{p-1}$ that contributes positively to the degree-$\ell$ dominating binomial polynomial must be tight. A strict inequality in such a factor gives a strict total inequality by multiplying the positive coefficient deficit by the other dominating factors. With R as above, every block with $p\ge3$ is excluded because all its local coefficient bounds are strict and at least one of its degrees can occur. For $p=2,q=0$ or $q=1$, local degree zero can occur as the remaining degree-$\ell$ binomial coefficient is positive; this is again a strict local bound. For $p=q=2$, local degree two can occur ($\ell\ge2$ and the residual binomial degree is $\ell-2\le R-2$), and is strict. Thus the only variable block types are $(p,q)=(1,0),(1,1)$. All possible compatible B subsets must be present by maximality. Fixed-one coordinates and $(p,q)=(1,1)$ pairs form $\kappa=R$ blocks; the first family includes every fixed-one singleton and chooses exactly one representative of each pair, whereas the second chooses exactly $\ell$ whole blocks. The remaining free singleton bits and fixed zero coordinates are arbitrarily available to their respective families. After interchanging the two this is precisely the announced template. Its converse was established in the lower bound. $\square$

## Scope of the extension

The original small-intersection question is now verified, by this line of work, for every $\ell=3,4,5,6,7,8$, together with the earlier known numerical cases 1 and 2. This note does not claim new proofs for arbitrary sizes. In particular $b_9=12155/65536<25/128$, so the key threshold used here ceases to force a near-full non-full affine hull at size 9; additional structure is required to extend the method.

## Independent AI audit (2026-12-28)

Candidate computer-assisted fixed-size proof, not Lean-verified or peer-reviewed. The original source asks for all intersection sizes; the threshold argument here extends the verified near-full-hull classification only through size 8. Reviewed the density threshold, special-block formula, monotone binomial mass bounds, recursive rejection of all nondecreasing completions when the cap falls below the target, the multiset coverage identity, exact coefficient arithmetic and the unsigned 128-bit bounds. The checker was independently recompiled with `g++ -std=c++17 -O2 -Wall -Wextra` and run with assertions enabled. Exit code 0; all eight displayed rows (including 10,205,704,080 total size-eight four-group multisets partitioned into 10,205,593,425 pruned and 110,655 surviving, and all 995,895 surviving coefficient comparisons for that row) matched and passed. The fixed-size equality classifications use the full-hull argument. Direct Hexagon searches for `uniformly cross intersecting`, `intersection size 5`, `intersection size 6`, `intersection size 7`, `intersection size 8`, and `Ahlswede Cai Zhang` found no works. This is not a certification of priority, nor an exact small-n maximum for sizes 5–8 below $2\ell-1$.
