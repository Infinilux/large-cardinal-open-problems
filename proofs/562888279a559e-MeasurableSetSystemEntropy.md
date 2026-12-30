# Entropy exists for arbitrary measurable set systems

This gives an affirmative answer to [Harangi–Niu–Bai, *Generalizing Körner's graph entropy to graphons*, Question 2.4](https://real.mtak.hu/175329/1/Graphon_Entropy.pdf#page=7). It also proves [Conjecture 6.16](https://real.mtak.hu/175329/1/Graphon_Entropy.pdf#page=25). No finite chromatic number or integrability of a reciprocal packing function is required.

Let \((\Omega,\mathcal A,\pi)\) be any probability space, and \(\mathcal I\) any family of measurable sets. Let \(C\) be the \(L^1(\pi)\)-closed convex hull of \(\{\mathbf 1_J:J\in\mathcal I\}\), and let \(C_{\rm cnt}\) consist of countable convex combinations of these indicators. Put \(\phi(a)=\int-\log a\,d\pi\) on functions with \(0\le a\le1\), with \(-\log0=+\infty\). Use the same logarithm base as the entropy, or work in natural logarithms throughout. Write
\[
K=\left\{b:\ 0<b\le1,\quad \int_J b^{-1}\,d\pi\le1\ \text{for every }J\in\mathcal I\right\}.
\]
All function inequalities may be interpreted almost everywhere. If \(\mathcal I=\varnothing\), no positive-measure box covering is possible and the entropy is \(+\infty\); assume below that \(\mathcal I\ne\varnothing\).

**Theorem.** For every allowed error \(0<\lambda<1\), the lower and upper box-covering entropies agree and equal
\[
H(\mathcal I,\pi)=\min_{a\in C}\phi(a)=\inf_{b\in C_{\rm cnt}}\phi(b)=\sup_{b\in K}\phi(b).
\]
All equalities include \(+\infty\). When the value is finite, the unique minimizer on \(C\) is itself a member of \(K\) after choosing its values on a null set, so realizes the dual supremum as well.

### The lower bound, including infinite entropy

On the interval \(0\le a\le1\), the \(L^1\) and \(L^2\) topologies agree, by \(\|a-b\|_2^2\le\|a-b\|_1\le\|a-b\|_2\). The set \(C\) is thus a nonempty bounded closed convex set in the Hilbert space \(L^2\) and is weakly compact. For \(0<\varepsilon<1\) put
\[
\phi_\varepsilon(a)=\int-\log\big(\varepsilon+(1-\varepsilon)a\big)\,d\pi.
\]
Its integrand on \([0,1]\) is convex and Lipschitz; its sublevels in \(C\) are norm-closed convex, hence weakly closed. Choose a minimizer \(a_\varepsilon\in C\) and put \(b_\varepsilon=\varepsilon+(1-\varepsilon)a_\varepsilon\). Varying the minimizer in the direction \(\mathbf1_J-a_\varepsilon\) is allowed by convexity. Since the denominator is bounded below by \(\varepsilon\), differentiation under the integral gives
\[
0\le -(1-\varepsilon)\int\frac{\mathbf1_J-a_\varepsilon}{b_\varepsilon}\,d\pi .
\]
As \(b_\varepsilon\ge a_\varepsilon\), this implies \(\int_J b_\varepsilon^{-1}\,d\pi\le1\), so \(b_\varepsilon\in K\).

Take a sequence \(\varepsilon_j\downarrow0\) and put \(\ell=\sup_j\min_C\phi_{\varepsilon_j}\). Monotone convergence gives \(\phi(a)=\sup_j\phi_{\varepsilon_j}(a)\), so \(\ell\le\inf_C\phi\). If \(\ell\) is finite, the nonempty weakly closed sets \(\{a\in C:\phi_{\varepsilon_j}(a)\le\ell\}\) are nested and have a common point by weak compactness. That point has \(\phi(a)\le\ell\). If \(\ell=+\infty\), then all functions in \(C\) have infinite \(\phi\). In both cases \(\ell=\min_C\phi\), and \(\sup_K\phi\ge\ell\) by the constructed \(b_{\varepsilon_j}\).

### The upper bound via countable mixtures

A countable convex combination lies in \(C\): approximate it by finite combinations by assigning its remaining tail weight to any fixed \(J\in\mathcal I\). Thus \(\inf_{C_{\rm cnt}}\phi\ge\ell\), and when \(\ell=+\infty\) nothing more is needed here. Suppose \(\ell<\infty\), and fix a minimizer \(a\in C\), positive almost everywhere. Choose numbers \(0<\delta,\rho,\eta<1\) and weights \(q_1=1-\rho,\ q_k=\rho\,2^{1-k}\) for \(k\ge2\). For each \(k\) we can choose a finite convex combination \(a_k\) with
\[
\pi\{a_k<(1-\delta)a\}\le\eta 2^{-k}.
\tag{1}
\]
Indeed, first choose \(u>0\) so that \(\pi\{a<u\}\) is less than half the desired bound, then approximate in \(L^1\) so that \(\pi\{|a_k-a|\ge\delta u\}\) is less than the other half.

Let \(\tau\) be the first \(k\) for which \(a_k\ge (1-\delta)a\). Then \(\pi(\tau>k)\le\eta2^{-k}\), so \(\tau\) is finite almost everywhere, \(\pi(\tau>1)\le\eta/2\), and \(\mathbb E(\tau-1)\le\eta\). The countable convex combination \(b=\sum_k q_k a_k\) satisfies \(b\ge(1-\delta)q_\tau a\) almost everywhere. Therefore
\[
\phi(b)\ \le\ \phi(a)-\log(1-\delta)-\log(1-\rho)
           +\tfrac{\eta}{2}\log(1/\rho)+\eta\log 2.
\]
Choose \(\delta,\rho\) small and then choose \(\eta\) small, to make the right-hand side arbitrarily close to \(\ell\). This yields \(\inf_{C_{\rm cnt}}\phi=\ell\).

[Harangi–Niu–Bai, Theorem 2.10](https://real.mtak.hu/175329/1/Graphon_Entropy.pdf#page=9) sandwiches lower and upper entropy, for every \(\lambda\), between \(\sup_K\phi\) and \(\inf_{C_{\rm cnt}}\phi\). The two preceding arguments make these bounds equal, proving the claimed common entropy.

### Dual attainment at a finite minimizer

For \(J\in\mathcal I\) and \(0<t<1\), the feasible point \(a_t=(1-t)a+t\mathbf1_J\) has finite \(\phi\) because \(a_t\ge(1-t)a\). The difference quotient
\[
f_t=\frac{-\log(1+t(\mathbf1_J/a-1))}{t}
\]
has nonnegative integral by minimality and is bounded above by \(-\log(1-t)/t\le2\) for \(0<t\le1/2\). By reverse Fatou, \(\int(1-\mathbf1_J/a)\,d\pi\ge0\), as the integrands tend pointwise to \(1-\mathbf1_J/a\). Hence \(a\in K\) and it attains the dual optimum. The strictly convex function \(-\log\) makes a finite minimizer unique up to null sets. The use of countable mixtures in the upper bound is essential in scope: the theorem does not assert equality with the infimum over finite convex combinations, which can be infinite when there is no finite cover up to null sets. \(\square\)


### Conjecture 6.16 and the packing-set relations

The equality \(H_{\rm full}=H_{\rm cnt}=H\) follows immediately from the same sandwich. If the family has finite chromatic number, take \(g\) to be the average of \(k\) indicators from a finite essential cover, so \(g\ge1/k\). For finite convex combinations \(a_j\to a\) in \(L^1\), the finite convex combinations \((1-u)a_j+ug\) converge in objective to \((1-u)a+ug\) for each \(0<u<1\), by the Lipschitz bound for \(-\log\) on \([u/k,1]\). The limiting objective is at most \(\phi(a)-\log(1-u)\). Letting \(u\downarrow0\) gives \(H_{\rm fin}=H<\infty\), the second part of the conjecture. This finite-cover argument is also the substance of the original Lemma 4.1.

For the relationship issue in Question 2.9, the ordinary packing set, the countable packing set, and the full packing set have the same \(L^p\)-closure \(C\) for every finite \(p\ge1\). To see the only inclusion into \(C\) that is not yet immediate, consider a compatible probability distribution on \(\mathcal I\) as in the original definition, with mean indicator \(b\). For \(N\) independent samples from it, Fubini and the variance of a Bernoulli variable give
\[
\mathbb E\left\|N^{-1}\textstyle\sum_{j=1}^N \mathbf1_{J_j}-b\right\|_2^2
=\frac1N\int b(1-b)\,d\pi\le\frac{1}{4N}.
\]
Thus there are finite averages arbitrarily close to \(b\). Uniform boundedness makes all the stated norm closures identical. The inclusions themselves can each be strict in one system: use Lebesgue measure on \([0,1]\) and \(\mathcal I=\{[0,t]:0<t<1\}\). Mixtures are survival functions \(x\mapsto\Pr(T\ge x)\). An infinite atomic distribution gives a step function with infinitely many jumps; a uniform distribution gives \(1-x\), which is not a countable atomic mixture; and the constant 1 is a limit of individual indicators but not a survival function of a random \(T<1\). A survival function even modulo null sets determines the distribution, since its values at continuity points suffice. This addresses the closure relationship, not a new general definition of compatible probability distributions.

### Related variational results

The fixed-cover variational argument in [Ishiki, §8.3, Theorem 8.20 and Proposition 8.22](https://arxiv.org/html/2612.05613v1#S8.SS3) likewise obtains the reciprocal inequality for the compact-metric small-diameter cover setting, using the standard expected-log inequality. The countable approximation and regularized bound above handle arbitrary measurable set systems and allow infinite entropy.

The same one-sided variation rules out a counterexample in Question 2.17 whenever the minimizing integral is finite, since only convexity and the availability of \(\mathbf1_J\) were used. If the question admits a point of value \(+\infty\) as a minimizer when the entire objective is identically infinite, the answer becomes vacuously affirmative. For instance, use singleton sets on a countable space with all atoms of positive mass and infinite Shannon entropy. One example has \(2^j\) atoms with equal mass \(2^{-j}/[j(j+1)]\) for each \(j\ge1\). For any weights \(q_k\), the cross entropy \(\sum_k\pi_k(-\log q_k)\) is infinite, since the Gibbs inequality on the finite partitions into the first \(N\) atoms and their complement bounds it below by the entropies of those partitions, which diverge. One can choose all \(q_k>0\) but \(q_1<\pi_1\), making the singleton reciprocal integral exceed one.
