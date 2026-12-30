# Odd translates and the exact strength of Straus's coloring theorem

**Status.** Candidate paper proof, pending independent review. This note concerns the prescribed palette in Straus's theorem, not an unrestricted finite number of colors. No formal verification is claimed.

## 1. Questions and result

For a countable abelian group $G$, a nonzero $b\in G$ and $n\ge 1$, call a coloring admissible if
$$
 \sum_{i=1}^n (x_i-y_i)=b,\qquad c(x_i)=c(y_i)\quad(1\le i\le n)
$$
has no solution. Repetitions are allowed. The palette size in the published statement is $2n$ when $b$ has infinite or even order, and $\lceil 2np/(p-1)\rceil$ when $b$ has odd order with largest prime divisor $p$.

[Gabriela Laboska, *On the Effectiveness of Partition Regularity over Algebraic Structures*, JSL, Open Questions 1 and 2](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/on-the-effectiveness-of-partition-regularity-over-algebraic-structures/2216F591FA017F11AE6C75395D7D63FD) asks for the optimal computability bound and the reverse mathematics of the full theorem. Her Theorems 3.2 and 4.3 use the extra condition that some nonzero-step progression of multiples of $b$ through zero be monochromatic. We remove that condition for the prescribed palette. The case $n=1$ was already known.

**Theorem.** For each fixed $n\ge 2$:

1. There is a computable divisible torsion-free abelian group with a specified element $b$ of infinite order such that every admissible $2n$-coloring has PA degree. Conversely every PA degree computes an admissible coloring with the prescribed palette for every computable instance.
2. Over $\mathsf{RCA}_0$, Straus's prescribed-palette principle is equivalent to $\mathsf{WKL}_0$, even if the reversal only uses divisible torsion-free groups with $b$ of infinite order. In particular this answers the question also for the principle quantifying over all $n\ge2$.

The lower bound uses only the weaker avoidance requirement that **all** $2n$ entries of a prohibited solution have one common color. It is not necessary to deduce the extra progression condition on a given coloring.

## 2. A finite density estimate

Fix $n\ge2$ and an odd integer $t\ge1$. Set
$$
 \delta=1/(2n),\quad \epsilon=1/(1000n^3t),\quad
 K=\lceil 8/\epsilon^2\rceil,\quad M=K!,\quad
 h=\epsilon/(2M),\quad w=\epsilon.
$$
For $L>0$ put $I_L=\{0,\ldots,L-1\}$ and $d_L(X)=|X\cap I_L|/L$. Write $nA$ for the $n$-fold sumset. Here all sets under addition are finite sets of integers.

**Lemma 1.** There is a primitive recursively specified $N=N(n,t)>tM$ with the following property. If $I_N$ is colored with $2n$ colors and for every color class $A$ we have
$$
 nA\cap(nA+M)=\varnothing, \tag{1}
$$
then there is a common $L\le N$, with $tM/L\le\epsilon$, such that for each color class
$$
 d_L(nA)\ge n d_L(A)-3n\epsilon. \tag{2}
$$

**Proof.** Set $T=\lceil 4n/(wh^2)\rceil$. We use two windows $I_s,I_L$ with $s/L\le\epsilon$, matching on a finite family of tests. The tests are membership in all Boolean combinations of the sets $A+j$ for each color $A$ and $|j|\le TK$, evaluated as subsets of the integers. There are at most
$$
 B=2^{2^{\,2n(2TK+1)}}
$$
truth tables. Take $R=\lceil 2/\epsilon\rceil$ and $J=(R+1)^B$. Consider the $J+1$ lengths $L_i=L_0R^i$, $0\le i\le J$, with $L_0$ an integer large enough for
$$
 tM/L_0\le\epsilon,\qquad M/L_0\le wh^2/10,\qquad
 K/L_0\le\epsilon,\qquad L_0>tM .
$$
Take the least such $L_0$ and $N=L_J$. At each length record the integers $\lfloor R d_{L_i}(X)\rfloor$ for all tests $X$. Two records agree. Use the smaller of their lengths for $s$ and the larger for $L$. Thus
$$
 |d_s(X)-d_L(X)|\le\epsilon/2
$$
for every test. Put $d=d_L$ and $\eta=K/L$. A shift by $j$ changes density by at most $|j|/L$, by comparing the two windows.

Fix a color $A$; the lengths do not depend on which color is chosen. If $d(A)<\epsilon$ there is nothing to prove. Start with the tuple $(A,\ldots,A)$ of $n$ sets. We transform it while maintaining:

* the sum of the sets is contained in $nA$;
* each component has an element in $I_s$;
* after $r$ steps each component is a Boolean combination of translates of $A$ by integers of absolute value at most $rK$.

Initially the second assertion follows from window matching. Each component $X$ is disjoint from $X+M$, since fixing an element from each of the other components would otherwise contradict (1).

Whenever two components $X,Y$ have densities at least $\epsilon$, their small-window densities are at least $\epsilon/2$. There is an $m$ with $1\le m\le K$ such that both $X\cap I_s$ and $Y\cap I_s$ contain pairs at distance $m$. Indeed, the $K+1$ diagonal translates by $(j,j)$, $0\le j\le K$, of
$$
 (X\cap I_s)\times(Y\cap I_s)
$$
cannot be disjoint: their total cardinality is at least $(K+1)\epsilon^2s^2/4>2s^2$, whereas they lie in a square of size $(s+K)^2\le(1+\epsilon)^2s^2<2s^2$.

Consider the two alternatives for the selected pair:
$$
 \begin{array}{ll}
 X\cup(X+m), &Y\cap(Y-m),\\
 X\cap(X+m), &Y\cup(Y-m).
 \end{array} \tag{3}
$$
Both preserve all three assertions. In the first alternative a summand from $X+m$ can transfer its $m$ to the other summand, which lies in $Y-m$; the second works with signs reversed. Each intersection retains a small-window witness by the diagonal collision.

Let $a=d(X)$ and $u=d(X\cup(X+m))-a$. Put $q=M/m$, an integer since $M=K!$. We have
$$
 X\setminus(X+M)\subseteq\bigcup_{j=0}^{q-1}
   \big((X\setminus(X+m))+jm\big).
$$
The left side is $X$, while $d(X\setminus(X+m))\le u+\eta$. Hence
$$
 a\le q(u+\eta+M/L).
$$
Since $q\le M$ and $\eta\le M/L\le wh^2/10$, $u\ge\epsilon/M-2wh^2/10\ge h$.

For $F(z)=z+wz^2$, use the potential $\sum_i F(d(X_i))$. The two possible new densities for $X$ in (3) are $a+u$ and $a-u+e$ where $|e|\le\eta$, since union and intersection counts add. Their average potential is at least $F(a)+wu^2-2\eta$: use the quadratic identity at $a\pm u$ and the derivative bound $|F'|\le3$ on $[-1,1]$. The same computation for $Y$, with the nonnegative gain from $Y\cup(Y-m)$, gives at least $F(d(Y))-2\eta$. Thus one of (3) increases the potential by at least $wh^2-4\eta\ge wh^2/2$. The potential is at most $n(1+w)<2n$. It follows that the process must stop before $T$ steps, so the matched tests suffice throughout.

At termination at most one component has density at least $\epsilon$. The total of the densities is at least $n d(A)-nw$, since the potential never decreased and its quadratic part is at most $nw$. A component $Z$ of largest density therefore has
$$
 d(Z)\ge n d(A)-nw-(n-1)\epsilon.
$$
Choose an element in $I_s$ from every other component and denote their sum by $v$. Then $Z+v\subseteq nA$ and $0\le v\le(n-1)s$. The loss from this translation is at most $(n-1)\epsilon$, proving (2). ∎

## 3. The obstruction to an odd translate

**Lemma 2.** Under (1) the colors at $0$ and $tM$ are different.

**Proof.** Use the common window of Lemma 1. For any color $A$, disjointness gives $2d_L(nA)\le 1+M/L$. By (2), $d_L(A)\le\delta+4\epsilon$. Since all $2n$ colors partition the window, each has density at least $\delta-8n\epsilon$.

Suppose $0,tM$ belong to one color $A$. Write $S=nA$ and $f=1_S$. By (2),
$$
 d_L(S)\ge 1/2-11n^2\epsilon .
$$
By (1), $g(j)=1-f(j)-f(j+M)$ is nonnegative, with average on $I_L$ at most $22n^2\epsilon+M/L$. For every $j\in A$ both $j$ and $j+tM$ belong to $S$: fill the other $n-1$ positions with zeroes, or with one $tM$ and $n-2$ zeroes. Along the odd number $t$ of steps of size $M$ from $j$ to $j+tM$, consecutive ones are forbidden. As both endpoints have value one, at least one adjacent pair must consist of two zeroes. Thus
$$
 1_A(j)\le\sum_{i=0}^{t-1} g(j+iM).
$$
Averaging yields
$$
 \delta-8n\epsilon\le d_L(A)\le t(22n^2\epsilon+tM/L)
 \le t(22n^2+1)\epsilon,
$$
contrary to the choice of $\epsilon$. ∎

**Corollary.** If $G$ is divisible, $b$ has infinite order, and $c$ is an admissible $2n$-coloring, then $c(x)\ne c(x+tb)$ for every $x$ and every odd positive integer $t$.

Choose $d\in G$ with $Md=b$ and color $j\in I_N$ by $c(x+jd)$. Two sums of $n$ indices from a single color differing by $M$ would give the forbidden equation in $G$; the $n$ copies of $x$ on each side cancel. Lemma 2 applies. Only a single root depending on $n,t$ was needed.

## 4. A computable hard instance

We adapt the same-color-pair diagonalization of Laboska's Theorem 3.2. Let $k=2n$, $r=\binom{k+1}{2}$ and fix a computable bijection from $[0,r)$ to the pairs $0\le i<j\le k$. Work relative to an arbitrary oracle $X$. Begin with the rational vector space of finite formal combinations of a symbol $b$ and symbols $x_{e,i}$ for $e\ge0$ and $0\le i\le k$. For every computation $\Phi_e^X(e)$ halting at stage $a$ (its first halting stage) with output coding $(i,j)$ under this bijection, impose just the relation
$$
 x_{e,j}=x_{e,i}+T_s b,\qquad s=\langle e,a\rangle,\quad T_s=(s+2)!+1 .
$$
Take the quotient by the rational span of the relations. Distinct events have distinct $s$, and there is at most one relation per block $e$. Each $T_s$ is odd. No relation involves a pivot $x_{e,j}$ of another relation. In particular $b$ keeps infinite order, and the group is divisible and torsion-free.

Here is the effective presentation in detail. Clear denominators of a proposed zero vector and let $H$ be the sum of the absolute values of its integer coefficients, including that of $b$. Perform only the indicated substitutions for $s\le H$, a bounded oracle computation. The vector is zero in the quotient exactly when the resulting formal vector vanishes. One direction is immediate. For the converse, any witness of membership in the span uses finitely many relations and the scalar on each is forced by the original coefficient at its pivot. If the greatest index of a relation with nonzero scalar were $s>H$, the term involving $T_s$ in the $b$ coordinate would have absolute value at least $T_s$, while all other contributions, including the original coefficient of $b$, total at most $H T_{s-1}<T_s$. This is impossible. Hence the finite test is exact.

Use the least code in each equivalence class, comparing differences with this test. The domain, operations and designated elements are uniformly computable from $X$; least representatives are found by searching no farther than the original expression's code. If a presentation on all naturals is desired, enumerate the increasing representative codes, using the distinct multiples of $b$ as finite lower-count witnesses.

Given any admissible coloring, output at $e$ the first pair code $i'$ on which the corresponding $x_{e,i},x_{e,j}$ have the same color. Such a pair exists by pigeonhole. If $\Phi_e^X(e)=i'$, these two elements would differ by an odd multiple of $b$, contrary to the corollary. We have uniformly obtained an $r$-bounded diagonally noncomputable function relative to $X$.

## 5. Bounds and scope

With $X$ empty the fixed finite-range DNC characterization of PA degrees (Jockusch, as recalled in Laboska §2) gives the claimed hardness. For the upper bound, for a computable instance and its prescribed palette the tree of finite colorings without a forbidden solution among the colored points is computable, finitely branching and infinite by Straus's theorem. Every PA degree computes a path. This is the instance-by-instance degree bound; we need not uniformly infer the order of $b$ from an index for $G$.

The lower-bound proof relativizes in $\mathsf{RCA}_0$. The window sizes, test records, finite sets, shifts, rational comparisons and bounded iteration in §§2–3 are primitive recursive in $n,t$ (one can store each transformed set inside $[-TK,N+TK]$). In §4 membership in a rational span need only be read as existence of a finite linear-combination witness; the proved bounded test defines the equivalence relation. Closure under the vector operations follows by combining finite witnesses. Neither an infinite basis nor a set of all halting events is required. The coloring thus gives the fixed-$r$ DNC principle for every oracle, equivalent to $\mathsf{WKL}_0$ over $\mathsf{RCA}_0$ by the fixed-bound argument in Laboska §2. Conversely Laboska's Theorem 4.2 provides the full upper bound. This proves the theorem.

The threshold argument uses the exact palette $2n$ essentially: it forces simultaneous near-saturation of the $n$-fold sumsets of **all** colors. It does not assert hardness for an arbitrary larger palette, for any fixed ordinary presentation of the rationals, or for the Leader–Russell question about rings.
