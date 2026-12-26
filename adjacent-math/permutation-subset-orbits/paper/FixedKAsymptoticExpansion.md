# Optimal fixed-k convergence and all-order expansion for orbits of permutation subsets

**Literature audit:** Zixuan He, [WRS-P003163-v1, 4 December 2026](https://worldresearchstate.com/research/papers/WRS-P003163/v/1/), already establishes the fixed-k leading term in Problem 3. This leading term is not counted as new. The all-orders expansion with explicit coefficients requested by Problem 4 is not contained in that earlier report and remains the distinct contribution here.

Source: Bouthat–Tripathi, [Number of orbits of k-subsets of permutations](https://arxiv.org/pdf/2508.07463#page=16), Problems 3 and 4 (2025). For each fixed integer \(k\ge3\), we obtain the exact optimal convergence rate, answering Problem 3, and a full asymptotic expansion with explicit combinatorial coefficients, answering the natural fixed-\(k\) interpretation of Problem 4. The latter wording says “for each fixed \(n\)” while expanding in powers of \(1/n\); an asymptotic expansion in \(n\to\infty\) necessarily fixes \(k\) instead. We make that interpretation explicit and do not assert a uniform full expansion for varying \(k\).

Let \(N=n!\), \(T(n,k)\) be the number of orbits of \(k\)-subsets of \(S_n\) under left-right multiplication by \(S_n\times S_n\), and \(\Lambda_n(k)=\binom Nk/N^2\). Write \(R(n,k)=T(n,k)/\Lambda_n(k)-1\) as in the source. We prove
\[
 \boxed{R(n,k)\sim 2^{k-2}n^{-2(k-2)}.}
 \tag{1}
\]
More precisely, writing \(d=k-2\ge1\), define for \(j\ge1\)
\[
 A_j^{(k)}=
 \sum_{2\le s\le\lfloor j/d\rfloor}
 \ \sum_{\substack{\rho\vdash s\\m_1(\rho)=0}}
 z_\rho^d\,[x^{j-sd}]
   \prod_{i=0}^{s-1}(1-i x)^{-d},
 \tag{2}
\]
where \(z_\rho=\prod_{\ell}\ell^{m_\ell(\rho)}m_\ell(\rho)!\), the centralizer order of a permutation of type \(\rho\). Then for every integer \(J\ge1\),
\[
 \frac{T(n,k)}{\Lambda_n(k)}
 =1+\sum_{j=1}^J A_j^{(k)}n^{-j}+O_{k,J}(n^{-J-1}).
 \tag{3}
\]
In particular \(A_j=0\) for \(j<2d\) and \(A_{2d}=2^d\). All estimates below are for fixed \(k\).

## 1. Reduction to the all-singleton orbit contribution

Use the source's Corollary 2.3 and equation (4.1) (Burnside's lemma grouped by the partition of orbit lengths). For \(\nu,\mu\vdash n\), denote by \(z_\nu,z_\mu\) their centralizer orders in \(S_n\), and \(T_{\nu,\mu}(j)\) the set of permutations whose orbit under the indicated left-right action element has length \(j\). The source divides \(R\) as a sum over \(\lambda\vdash k\), excluding the identity pair of types. The summand indexed by the all-singleton partition \(\lambda=1^k\) is exactly
\[
 R_1(n,k)=\frac{N^2}{\binom Nk}
 \sum_{\nu\ne 1^n}\frac{\binom{z_\nu}{k}}{z_\nu^2}.
 \tag{4}
\]
This uses that fixed points exist only for equal conjugacy types and then their number is the centralizer order (source Lemma 3.2).

We show every other partition contributes faster than any negative power of \(n\). Let \(m=m_1(\lambda)\) and \(c_2=\sum_{j\ge2}m_j(\lambda)\). There are finitely many partitions of fixed \(k\). Use \(\binom{x}{m}\le x^m/m!\), the bound \(|T_{\nu,\mu}(j)|\le N\), and \(\sum_{\nu\vdash n}1/z_\nu=1\) from counting permutations by conjugacy class. Since \(N^2/\binom Nk=O_k(N^{2-k})\):
- If \(m=0\), the contribution is \(O_k(N^{2+c_2-k})\), at most \(O_k(N^{-1})\) when \(k\ge5\), and also for the partition \(4\) when \(k=4\).
- If \(m=1\), equality of types is necessary for a fixed point; the fixed-point factor is \(z_\nu\), so summing \(1/z_\nu\) gives \(O_k(N^{2+c_2-k})\), at most \(O_k(N^{-1})\) for \(k\ge4\).
- If \(m\ge2\) and \(\lambda\ne1^k\), its contribution is \(O_k(N^{2-k+c_2}\sum_\nu z_\nu^{m-2})\). Since \(z_\nu\le N\) and there are \(p(n)\) partitions, this is \(O_k(p(n)N^{m+c_2-k})=O_k(p(n)/N)\), as every nonsingleton consumes at least two positions.

The only remaining partitions are \(2+1\) and \(3\) for \(k=3\), and \(2+2\) for \(k=4\). Use the source's Lemma 3.2 bound on prime orbit lengths:
\[
 |T_{\nu,\mu}(j)|\le j^{\,1-n/j}N\sqrt{z_\nu z_\mu},\qquad j=2,3.
\]
For \(2+1\), the fixed-point factor restricts to \(\nu=\mu\), giving \(O(p(n)2^{-n/2})\). For \(3\), the two-type sum of reciprocal square roots is at most \(p(n)\) after squaring by Cauchy–Schwarz and \(\sum 1/z_\nu=1\); this gives \(O(p(n)3^{-n/3})\). For \(2+2\), the two factors cancel the centralizer denominators, giving \(O(p(n)^2 2^{-n})\). All these terms decay faster than every power of \(1/n\), as \(p(n)=\exp(O(\sqrt n))\).

Now expand the binomial polynomial \(\binom{z}{k}=z^k/k!+O_k(z^{k-1})\) for all integers \(z\ge1\), and \(N^2/\binom Nk=k!N^{2-k}(1+O_k(N^{-1}))\). Since \(k\ge3\), the resulting error summed over all conjugacy types is \(O_k(p(n)/N)\). Hence for some \(\beta>0\), or simply with a remainder smaller than every polynomial order,
\[
 R(n,k)=\sum_{\nu\ne1^n}\left(\frac{z_\nu}{N}\right)^d
         +O_k\!\left(p(n)^2e^{-\beta n}+p(n)/N\right).
 \tag{5}
\]

## 2. Decomposition by size of the moved support and explicit tail bound

For nonidentity type \(\nu\), let \(s=n-m_1(\nu)\) be the number of moved points, and write \(\nu=(1^{\,n-s},\rho)\) with \(\rho\vdash s\) having no 1-parts. Then \(s\ge2\) and
\[
 z_\nu/N=z_\rho/(n)_s,\quad (n)_s=n(n-1)\cdots(n-s+1).
\]
Thus the main sum in (5) is
\[
 \sum_{s=2}^n\ \sum_{\substack{\rho\vdash s\\m_1(\rho)=0}}
       \left(\frac{z_\rho}{(n)_s}\right)^d .
 \tag{6}
\]
It is important to justify neglecting the unbounded support sizes, not just expand each fixed term.

For every partition \(\rho\) of \(s\) with no 1-parts, \(z_\rho\le s^{s/2}\): each factor \(i^{a_i}a_i!\le(i a_i)^{a_i}\le s^{a_i}\), and \(\sum_i a_i\le s/2\). For \(s\le n/2\), \((n)_s\ge(n/2)^s\) gives \(z_\rho/(n)_s\le(2\sqrt s/n)^s\le(\sqrt{2/n})^s\). For \(s>n/2\), \((n)_s\ge s!\ge(s/e)^s\) yields \(z_\rho/(n)_s\le(e/\sqrt s)^s\le(e\sqrt{2/n})^s\). Using \(p(s)\le2^s\), it follows for every fixed integer \(L\ge2\) that
\[
 \sum_{s=L}^n\sum_{\rho}
 \left(\frac{z_\rho}{(n)_s}\right)^d
 \le\sum_{s=L}^{\infty}
 \left[2(e\sqrt{2/n})^d\right]^s
 =O_{k,L}(n^{-dL/2})
 \tag{7}
\]
as \(n\to\infty\). The sum over \(\rho\) here and below is restricted to no 1-parts.

## 3. The expansion and its coefficients

Fix \(J\). Choose a fixed \(L>2(J+1)/d\). Formula (7) removes all support sizes \(s\ge L\) with error \(O_{k,J}(n^{-J-1})\). For each of the finitely many remaining \(s\), use
\[
 \frac{z_\rho^d}{(n)_s^d}
  =z_\rho^d n^{-sd}\prod_{i=0}^{s-1}(1-i/n)^{-d}.
\]
This rational expression has a Taylor expansion in \(1/n\) at zero with fixed \(s\). Taylor expansion to order \(J\) for the finitely many terms of (6) gives exactly (2),(3), since terms with \(sd>J\) cannot contribute to coefficient \(j\le J\). The error in (5) is negligible as well.

These coefficients have a direct counting interpretation. For each cycle type \(\rho\) on the \(s\) moved elements, choose a fixed permutation of that type; \(z_\rho^d\) counts ordered \(d\)-tuples of elements of its centralizer. The product \(\prod_{i=0}^{s-1}(1-i x)^{-d}\) counts choices, for each \(i\) and each of \(d\) labeled copies, of a finite word over an alphabet of size \(i\), recording total word length by the exponent of \(x\). The coefficient counts such tuples of words of total length \(j-sd\); at \(i=0\) only the empty word is possible. Thus \(A_j^{(k)}\) is an explicit nonnegative integer with a finite combinatorial interpretation independent of \(n\).

The first possible support size is \(s=2\), only \(\rho=(2)\), whose centralizer size is 2. At \(j=2d\) the word contribution is 1, while no other support size can contribute; hence \(A_{2d}^{(k)}=2^d\) and earlier coefficients vanish. This proves (1), and the term with positive coefficient proves optimality of the rate.

This solves Problem 3 for all fixed \(k\ge3\) and provides the full fixed-\(k\) asymptotic expansion and coefficient interpretation requested in Problem 4. All other partitions are controlled rather than discarded heuristically. Independent mathematical checking completed; external review pending.
