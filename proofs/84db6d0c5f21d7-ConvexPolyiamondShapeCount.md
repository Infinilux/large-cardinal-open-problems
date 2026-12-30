# A growing uniform lower bound on the number of convex polyiamonds

Let \(c(k)\) count the non-congruent (rotations and reflections identified) geometrically convex polyiamonds with \(k\) unit triangles. In §10 of É. Roldán, [*The Sophie Taeuber-Arp Problem*](https://arxiv.org/pdf/2612.12915#page=35), the author notes that the paper proves no lower bound growing with \(k\), and cites a square-root lower bound from [OEIS A096004](https://oeis.org/A096004) without proof.

**Theorem.** Uniformly over integers \(k\to\infty\),
\[
\liminf_{k\to\infty}\frac{c(k)\log k}{k}\ \ge\ \frac1{24}.
\]
In particular \(c(k)=\Omega(k/\log k)\), and hence \(c(k)\ge\sqrt{k}/3\) for all sufficiently large \(k\).

This is a quantitative shape-count result only. It does not ensure that the shapes fit simultaneously in a hexagon, nor settle the perfect-partition or bounded-defect questions 10.1–10.3.

## Construction

Use the paper's faithful parametrization in §2.1: each valid quadruple
\[
(s,t,a,d),\qquad s,t\ge1,\quad 0\le a,d\le\min(s,t),
\qquad 2st-a^2-d^2=k>0
\]
specifies an oriented convex polyiamond with side tuple
\[
(a,s-a,t-d,d,s-d,t-a).
\]
Distinct quadruples yield distinct tuples, and a congruence class contains at most 12 distinct oriented tuples, by the dihedral group of six lattice directions.

Fix an odd prime \(p\le\sqrt{k}\) with \(p\nmid k\). Set \(s=p\). We seek integers \(a,d\) with \(0\le a,d<p\) such that
\[
a^2+d^2\equiv-k\pmod p,\qquad a+d\equiv k\pmod2.
\]
Given these, define \(t=(k+a^2+d^2)/(2p)\). It is an integer because \(p\) is odd and \(a^2+d^2\equiv a+d\pmod2\). Moreover
\[
k+a^2+d^2-2pa=(k-p^2)+(p-a)^2+d^2\ge0
\]
and similarly the numerator is at least \(2pd\). Thus \(t\ge a,d\), and \(t>0\) because \(k>0\). Since \(a,d<p=s\), the quadruple is valid, even if \(t<s\).

## Counting the admissible pairs

Let \(\chi\) be the quadratic character of \(\mathbb F_p\), extended by zero at zero. For a nonzero \(c\in\mathbb F_p\) the number of pairs \(x,y\) with \(x^2+y^2=c\) is
\[
p+\sum_x\chi(c-x^2)=p-\chi(-1)\ge p-1.
\]
For completeness, \(\sum_x\chi(x^2-c)=-1\), because \(y^2=x^2-c\) has exactly \(p-1\) solutions by the invertible substitution \((x,y)\mapsto(x-y,x+y)\), whose image consists of pairs with product \(c\).
Apply this to \(c=-k\bmod p\neq0\).

Every solution has at least one nonzero coordinate. Select the first nonzero coordinate, and negate it in \(\mathbb F_p\), leaving the other unchanged. This is a fixed-point-free involution on the solutions, since \(p\) is odd, and the same coordinate is selected after negation. In the representatives \(0,\ldots,p-1\), it sends that coordinate \(j\) to \(p-j\), reversing its parity. Hence it reverses the parity of the sum \(a+d\). Exactly half the solutions meet the required parity condition, giving at least \((p-1)/2\) different admissible quadruples for this prime.

Different primes give different \(s\), hence different quadruples. Dividing by at most 12 for congruence,
\[
c(k)\ge
\frac1{24}\sum_{\substack{p\le\sqrt{k}\\p\ {\rm odd\ prime},\,p\nmid k}}(p-1).
\]

## Uniform asymptotic bound

The prime number theorem with partial summation gives
\[
\sum_{p\le X}p\sim\frac{X^2}{2\log X}.
\]
Take \(X=\sqrt{k}\); then this is asymptotic to \(k/\log k\). Removing \(p=2\) costs at most 2, and removing prime divisors of \(k\) costs at most \(X\log_2 k\), since \(k\) has no more than \(\log_2 k\) distinct prime divisors. This is \(o(k/\log k)\), uniformly in \(k\). Subtracting 1 per retained prime also costs \(o(k/\log k)\). The displayed lower bound now implies the asserted liminf inequality.

No asymptotic upper bound is claimed. The proof uses finite-field arithmetic, the original geometric parametrization, and the classical prime number theorem; no exhaustive enumeration is needed. Paper proof, external review and Lean formalization pending.
