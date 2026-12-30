# Compact two-point spheres do not imply quasialgebraicity

Source: [Finite approximation and quasicontinuity of formal balls with discrete radii](https://arxiv.org/abs/2612.40920), Question 8.1. Negative answer. Paper proof, external review pending.

Let X=Z^N, each Z discrete. Put t_i=4^{-i} for i>=1, S={0} union {t_i:i>=1}, and

    d(x,y)=sum_i t_i min(|x_i-y_i|,2).

Each truncated coordinate distance is a metric, and the bounded weighted sum defines a metric. Its topology is the product topology: fixing a sufficiently long prefix bounds the tail by 2 sum_{j>i} t_j=(2/3)t_i, and d<t_i forces equality on coordinates 1,...,i. Thus cylinders are a clopen basis. Completeness follows because every Cauchy sequence eventually stabilizes at each coordinate, defining a coordinatewise limit to which it converges by the tail bound. No cylinder has compact closure, since varying the next coordinate arbitrarily gives an infinite separated set; in particular X is nowhere locally compact.

For every x and each admissible positive radius t_i, a difference earlier than coordinate i costs more than t_i. If the ith coordinate also agrees, the total tail is <t_i. If the ith coordinate differs by exactly 1, the distance equals t_i iff all later coordinates agree; a difference by at least two costs >=2 t_i. Hence the open ball of radius t_i is exactly the cylinder with prefix x_1,...,x_i and its closed ball is that cylinder together with x+e_i and x−e_i. The corresponding sphere consists of precisely two points, so is compact.

By the source's Theorem 4.3 the formal-ball dcpo B_S(X) is quasicontinuous. If it were quasialgebraic, Theorem 6.2(3) would require finite nonempty unions of closed admissible balls equal to the corresponding unions of open balls in arbitrarily small neighborhoods of every point. No such union exists: lexicographically order Z^N by the first differing coordinate. Each closed t_i ball at x has a greatest element x+e_i, which is strictly larger than every element of the open ball. For a finite nonempty family of balls, the greatest of their individual maxima belongs to the union of closed balls, and is strictly greater than every point of the union of open balls. Consequently those unions cannot coincide.

All hypothesis of Q8.1 hold, yet B_S(X) is not quasialgebraic. This isolates the missing finite-union property even when all admissible spheres have precisely two elements, and does not contradict the locally compact or ultrametric results in the source.

## Same obstruction at the exact dyadic scale

The source frequently uses dyadic radii. The counterexample can retain precisely S+={a_i=2^{-i}:i>=1}. On the same integer sequence space instead use

    d'(x,y)=(8/9)( sup_i a_i min(|x_i-y_i|,3/2) + (1/8) sum_i a_i 1_{x_i!=y_i} ).

The supremum part is a metric (bounded weighted supremum of coordinate metrics), the sum is a metric, and their positive linear combination is a metric. Both are compatible with product convergence and completeness follows from coordinate stabilization as before. A single ±1 shift in coordinate i costs exactly a_i. Any discrepancy in an earlier coordinate j costs at least a_j>a_i. If all first i coordinates agree, the supremum part is <=3a_i/4 and the sum part (including factor 1/8) <=a_i/8, giving d'<=7a_i/9<a_i. If the ith discrepancy has magnitude >=2 then the supremum part alone already costs >a_i. Finally if the ith discrepancy is ±1 and any later coordinate differs, the supremum part is at least a_i and the sum part strictly exceeds a_i/8, so the total is >a_i. Thus open balls again are prefix cylinders, closed balls add exactly the two shifts, and the unchanged lexicographic argument disproves quasialgebraicity at the exact dyadic scale.
