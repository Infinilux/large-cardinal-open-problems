# Constant-time CMSO testing on bounded-degree, bounded-treewidth structures

**Paper proof for review.** This answers the constant-running-time question for the fixed-domain bounded-degree testing model explicitly left open by Isolde Adler and Jenny Stimpson in §5 of [*Constant time testability of first-order logic with modulo counting on finitary graphs*, arXiv:2605.10841v1](https://arxiv.org/html/2605.10841v1#S5). It upgrades [Adler–Harwath, *Property Testing for Bounded Degree Databases*, STACS 2018, Theorem 5](https://doi.org/10.4230/LIPIcs.STACS.2018.6) from polylogarithmic to constant running time. It does not use the variant of the model in which vertices may be inserted or deleted.

## 1. Statement and model

Fix a finite relational signature of positive arities, a degree bound $d$, a treewidth bound $t$, and a CMSO sentence $\varphi$. Let $\mathcal C$ be the class of structures satisfying the two bounds and $\mathcal P=\{A\in\mathcal C:A\models\varphi\}$. An input is an $n$-element structure in $\mathcal C$. The tester is given $n$ and the usual bounded-degree tuple oracle. Distance to $\mathcal P$ is measured by tuple additions or deletions up to isomorphism, with a witness required to have exactly $n$ elements.

**Theorem.** For every fixed $0<\epsilon\leq1$ there is one tester, uniform over all input sizes $n$, which runs in constant time in the uniform-cost RAM model, accepts inputs in $\mathcal P$ with probability at least $2/3$, and rejects inputs that are $\epsilon$-far from $\mathcal P$ with probability at least $2/3$.

This is the uniformity of Adler–Harwath Definition 2: the sentence, the bounds and $\epsilon$ are fixed for the tester; it is not a separate tester for each $n$. Arithmetic, random sampling from the indexed domain and oracle queries have the unit costs used in Adler–Harwath §3 and Adler–Stimpson §2. The algorithm stores $n$ and performs only constant-coefficient arithmetic on $O(\log n)$-bit numbers, with constants depending on the fixed parameters. The claim is not an $O(1)$ binary tape or bit-operation bound.

The usual positive-arity convention makes the locality oracle able to read tuples of every relation. If nullary relations are included and read as finitely many auxiliary bits, the same proof applies. If one instead literally includes hidden nullary bits in the structure under an oracle that only reports tuples containing a queried element, the statement for that convention is false already for one-element structures: the two truth values of one nullary relation are indistinguishable by the oracle, but differ by one tuple. This is an oracle issue, not a change in the fixed-domain distance or in any graph or positive-arity database case.

## 2. The two known ingredients

For fixed $r$, let $k$ be the finite number of rooted radius-$r$ types in the degree-bounded structures and let $h_r(A)\in\mathbb N^k$ be the count vector of these types. Write $H=H_r(\mathcal P)=\{h_r(B):B\in\mathcal P\}$.

1. **Locality.** By Adler–Harwath Theorem 9 and Lemma 11, for the fixed $\epsilon$ there are a radius $r$ and $\lambda>0$ such that if $A\in\mathcal C$ and $B\in\mathcal P$ have the same nonzero size $n$ and $\lVert h_r(A)/n-h_r(B)/n\rVert_1\leq\lambda$, then $A$ is $\epsilon$-close to $\mathcal P$. The prerequisites hold because the bounded-degree, bounded-treewidth input class is closed under tuple deletions and is hyperfinite.
2. **Semilinear spectra.** Adler–Harwath Lemma 13 shows that $H$ is semilinear for this $r$, via Fischer–Makowsky's many-sorted CMSO spectra theorem. The paper explicitly notes after Theorem 5 that the linear generators are computable from the CMSO definition. Thus for a selected radius the finite semilinear data can be prepared before any input structure is supplied.

Choose a fixed rational $\eta=a/b$ with positive integers $a,b$ and $2\eta<\lambda$. As in Adler–Harwath Lemma 10, sampling $s$ uniformly independent vertices for a sufficiently large fixed $s$, and exploring their $r$-neighborhoods, yields counts $u\in\mathbb N^k$ with $\sum_i u_i=s$ and
$$\Pr\big[\lVert u/s-h_r(A)/n\rVert_1\leq\eta\big]\geq 19/20.$$
The exploration costs constant time: the degree and radius bound the number of vertices and tuples that must be queried, and counting and comparing structures of that bounded size also cost constant time. There are only finitely many possible sample vectors $u$, independent of $n$.

## 3. Compiling the approximate realizability check

For each of these possible $u$, define the set of input sizes
$$
S_u=\left\{N>0:\ \exists h\in H,\quad
      \sum_{i=1}^k h_i=N,\quad b\sum_{i=1}^k|s h_i-Nu_i|\leq a s N
      \right\}.
$$
The last inequality is exactly $\lVert h/N-u/s\rVert_1\leq\eta$. The equality of sizes is exact; no vertex insertion, deletion, or rounding of the required size is involved.

For the chosen sample vector $u$, all of $a,b,s,u_i$ are constants. Semilinearity makes $h\in H$ Presburger-definable (use the finite disjunction of linear-set generator equations). The absolute values in this predicate are Presburger-definable, for example by splitting into finitely many sign cases. Thus $S_u$ is an effectively Presburger-definable **unary** set. By Presburger quantifier elimination, it is a Boolean combination of fixed integer linear comparisons and fixed-modulus congruences in $N$. Equivalently, it is ultimately periodic, with a finite table of exceptions below a threshold and a table of accepted residues for larger $N$. Either representation is calculated in advance for every possible $u$.

A single tester now samples, obtains $u$, and accepts precisely when $n\in S_u$. The table selection and membership test take a bounded number of unit-cost operations, independent of $n$. In the periodic version they require a threshold comparison and a fixed-divisor remainder. This replaces the general-purpose binary-encoded ILP call of Adler–Harwath Lemma 16. The precomputation may be large, but is independent of $n$ and is stored in the one tester for the fixed parameters. No per-$n$ nonuniform advice is used.

An alternative without individualized unary periods is to first compute the $k$ integers $x_i=nu_i$ and then eliminate quantifiers from the predicate in the free variables $N,x_1,\ldots,x_k$ with $x_i$ in place of $Nu_i$. It gives the same constant-time bound via a fixed number of linear and congruence tests. This formulation also makes explicit that one is not treating the product of two unbounded variables as Presburger-definable.

## 4. Correctness and uniformity

On the sampling success event, if $A\in\mathcal P$, take $h=h_r(A)$. Its entries sum to $n$, and the sampling inequality witnesses $n\in S_u$, so the tester accepts.

Conversely, if $n\in S_u$, the realizing $h$ comes from a $B\in\mathcal P$ of size exactly $n$. On the same event the triangle inequality gives
$$
\lVert h_r(A)/n-h_r(B)/n\rVert_1
\leq\lVert h_r(A)/n-u/s\rVert_1+
     \lVert u/s-h_r(B)/n\rVert_1
\leq2\eta<\lambda.
$$
By locality, $A$ is $\epsilon$-close to $\mathcal P$. Therefore an $\epsilon$-far input is rejected on the success event. The success probability gives the required two-sided bound. The size-zero case, if admitted, is handled separately by direct evaluation on the unique empty positive-arity structure (and by reading the finitely many nullary bits if that convention is used).

This proves the original per-fixed-$\epsilon$ constant-time claim, with a uniform algorithm in $n$. Once a witnessing locality pair $r,\lambda$ (with $\lambda$ reduced to a rational if needed) is supplied, all remaining preprocessing is effective from the signature, bounds, sentence and chosen error parameters. No stronger claim about a uniform modulus of locality or an optimal dependence on $\epsilon$ is needed for the stated problem.
