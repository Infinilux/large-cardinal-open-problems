# Even factorability of finite abelian groups

**Scope.** In [*A juggler’s dozen of easy problems*, §2, pp. 20–21](https://doi.org/10.1007/s00012-015-0333-4) ([author's full text](https://www.researchgate.net/publication/280590945_A_juggler%27s_dozen_of_easy_problems)), McNulty asks about the limiting fraction of evenly factorable isomorphism classes, counting classes of size at most \(x\). He explicitly lists finite abelian groups as a case that seemed open. The following is a complete paper answer to that case. It does not address nonabelian groups, complemented modular lattices, or labeled counting.

**Theorem.** Write \(E(x)\) and \(O(x)\) for the numbers of isomorphism classes of finite abelian groups of order at most \(x\) with, respectively, an even or odd number of directly indecomposable factors, with repetitions. Then
\[
 E(x)\sim O(x)\sim \frac{x}{2}\prod_{k\ge2}\zeta(k).
\]
In particular, McNulty's limiting fraction for finite abelian groups is \(1/2\).

**Proof.** The elementary-divisor theorem gives a unique multiset of cyclic prime-power groups for each finite abelian group. These are directly indecomposable: a direct decomposition of a cyclic group of prime-power order into two nontrivial groups would, by the same theorem, give at least two elementary divisors. Conversely, any member with two or more elementary divisors is visibly decomposable.

Separate the cyclic summands of order exactly \(p\), for all primes \(p\), from those of orders \(p^k\) with \(k\ge2\). Encode the former by the integer \(m\) whose exponent at \(p\) is the multiplicity of the order-\(p\) summand. Let \(H\) be the group formed by the remaining summands, with the trivial group allowed. We thus have a bijection between group isomorphism classes and pairs \((m,[H])\), with total order \(m|H|\) and parity sign \(\lambda(m)(-1)^{r(H)}\), where \(r(H)\) counts summands and \(\lambda(m)=(-1)^{\Omega(m)}\).

The choices of multiplicities in \(H\) give
\[
 C:=\sum_{[H]}|H|^{-1}
  =\prod_p\prod_{k\ge2}(1-p^{-k})^{-1}
  =\prod_{k\ge2}\zeta(k)<\infty.
\]
These equalities can first be taken over finite sets of pairs \((p,k)\) and then passed to the limit by monotonicity. Convergence follows since \(\sum_{p,k\ge2}p^{-k}=\sum_p 1/(p(p-1))\le1\), and \(-\log(1-t)\le2t\) for \(0\le t\le1/4\).

The total and signed counts satisfy
\[
 E(x)+O(x)=\sum_{[H]}\left\lfloor x/|H|\right\rfloor,\qquad
 E(x)-O(x)=\sum_{[H]}(-1)^{r(H)}\sum_{m\le x/|H|}\lambda(m).
\]
After division by \(x\), the summands of both series are bounded by \(|H|^{-1}\) in absolute value. For each fixed \(H\), the first summand tends to \(|H|^{-1}\); the second tends to zero by the [prime number theorem in Liouville form](https://terrytao.wordpress.com/wp-content/uploads/2008/04/whatsnew_onlineversion1.pdf#page=61), \(\sum_{m\le y}\lambda(m)=o(y)\). To exchange summation and limit, approximate by a fixed finite set of \(H\)'s and bound the tail, uniformly in \(x\), by the tail of the convergent series for \(C\). It follows that \((E(x)+O(x))/x\to C\) and \((E(x)-O(x))/x\to0\), proving both asymptotics. \(\square\)

**Relation to earlier results.** The unsigned asymptotic is classical; see [Menzer and Seibold, *On the average number of direct factors of a finite abelian group*](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.138.pdf). Counting possible direct factors is different from counting the length of the indecomposable decomposition. [Burris's overview](https://www.math.uwaterloo.ca/~snburris/htdocs/DENSITY/overview.pdf#page=5) already treats finite abelian groups in the framework of multiplicative number systems. The argument above uses only the ordinary prime number theorem and does not claim priority over implicit applications of older general theorems. For finite sets the analogous parity statement is exactly the ordinary Liouville mean-zero result. McNulty's added-in-proof separately credits Quackenbush with density zero for the original finite modular-lattice question. Neither of those cases is a new answer here.
