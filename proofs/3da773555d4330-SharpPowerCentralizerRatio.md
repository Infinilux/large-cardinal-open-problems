# Sharp centralizer ratios under arbitrary permutation powers (Problem 5)

**Earlier solution:** Zixuan He, [WRS-P003163-v1, 4 December 2026](https://worldresearchstate.com/research/papers/WRS-P003163/v/1/), already gives the same exact optimization formula for Problem 5. Our independent derivation is retained but not counted as a new answer.

Source: Bouthat–Tripathi, [Number of orbits of k-subsets of permutations](https://arxiv.org/pdf/2508.07463#page=17), Problem 5. We give a sharp multiplicative bound for \(z_{\nu^m}\) in terms of \(z_\nu\), with exact optimization for every \(m,n\). This extends the special cases \(m=2,3\) discussed in the paper to all \(m\ge1\). The usual pointwise formula for power cycle counts is included, but the new step is the sharp reduction of the optimal ratio to permutations of order dividing \(m\).

For a permutation of type \(\nu=1^{a_1}2^{a_2}\cdots\), its \(m\)-th power has \(b_r\) cycles of length \(r\), where
\[
 b_r=\sum_{\ell:\ \ell/\gcd(\ell,m)=r}\gcd(\ell,m)\,a_\ell.
\]
Consequently \(z_{\nu^m}=\prod_{r\ge1}r^{b_r}b_r!\), the standard exact power-cycle formula. We prove the sharp bound
\[
 \boxed{\max_{\nu\vdash n}\frac{z_{\nu^m}}{z_\nu}
 =\frac{n!}{\displaystyle\min_{\substack{a_g\ge0\ (g\mid m)\\
                    \sum_{g\mid m}g a_g=n}}
               \prod_{g\mid m}g^{a_g}a_g!}.}
 \tag{1}
\]
In particular a maximizing permutation can always be chosen with all its cycle lengths dividing \(m\), i.e. its \(m\)-th power equal to the identity.

## An injection on roots of a fixed permutation power

Fix \(x\in S_n\) of type \(\nu\), and put \(q=x^m\). Let \(\mathcal R(q,\nu)\) be the set of \(m\)-th roots of \(q\) which are conjugate to \(x\). This is one orbit of the centralizer \(C(q)\) acting by conjugation: every such root \(y\) is of the form \(hxh^{-1}\), and \(y^m=x^m\) forces \(hqh^{-1}=q\). Conversely such conjugations preserve the root condition. The stabilizer of \(x\) in \(C(q)\) is \(C(x)\) itself. Therefore
\[
 |\mathcal R(q,\nu)|=\frac{|C(q)|}{|C(x)|}=\frac{z_{\nu^m}}{z_\nu}.
 \tag{2}
\]

Choose once and for all a labeling of the cycles of \(q\) of each size \(r\), and a basepoint in each such cycle, identifying its points with \(\mathbb Z/r\mathbb Z\) so \(q\) increments the coordinate. Every root \(y\) commutes with \(q\). On the block system of \(q\)'s \(r\)-cycles it is specified by a permutation \(\pi_r\) of those blocks and a shift \(u_i\in\mathbb Z/r\mathbb Z\) for each block: a point \((i,j)\) goes to \((\pi_r(i),j+u_i)\). This is the standard elementary centralizer representation and follows from commuting with the coordinate increment.

For a cycle of \(\pi_r\) of length \(g\), \(y^m=q\) implies \(g\mid m\). Let \(t\) be the sum of the shifts on that cycle modulo \(r\). Then
\[
 (m/g)t=1\pmod r .
 \tag{3}
\]
Thus the shift sum is uniquely determined by \(m,g,r\) whenever a root exists. When \(r=1\) this is the unique zero residue; the argument still applies.

For each block-cycle modify the outgoing shift of its least-labeled block by subtracting \(t\); leave the other shifts and the block permutation unchanged. Call the resulting permutation \(y'\). Its sum of shifts around each block-cycle is now zero. On that collection of \(g\) blocks of size \(r\), it follows that \(y'\) consists of precisely \(r\) cycles of length \(g\): it returns to its original block for the first time after \(g\) steps and then has zero coordinate displacement. In particular \((y')^m=1\).

This modification is injective for fixed \(q\). Indeed from \(y'\) read its block permutations and their cycles, recover the unique original shift sum \(t\) from (3), and add it back at the least-labeled block. Furthermore the cycle type \(\nu'\) of \(y'\) is constant on \(\mathcal R(q,\nu)\): each cycle of length \(\ell\) in a root \(y\) yields \(g=\gcd(\ell,m)\) cycles of \(q=y^m\) of length \(r=\ell/g\), permuted in one \(g\)-cycle by \(y\). Our operation replaces that root \(\ell\)-cycle by \(r\) cycles of length \(g\). This accounts for every point, and depends only on \(\nu,m\).

Hence \(\mathcal R(q,\nu)\) injects into the single conjugacy class of type \(\nu'\) with all lengths dividing \(m\). By (2) its cardinality is at most \(n!/z_{\nu'}\), which is bounded by the right-hand side of (1). Conversely choose \(x\) of an \(m\)-torsion type whose centralizer order is the minimum in (1). Then \(q=1\), \(z_q=n!\), and its ratio is exactly the right-hand side. This proves equality and sharpness for every \(m,n\).

The remaining minimization uses only the divisors of \(m\), not arbitrary partitions of \(n\), and has the following exact one-dimensional recurrence. List the divisors \(g_1,\ldots,g_s\). Put \(M_0(0)=1,\ M_0(n)=+\infty\) for \(n>0\), and
\[
 M_i(n)=\min_{0\le a\le\lfloor n/g_i\rfloor}
  g_i^a a!\,M_{i-1}(n-g_i a).
\]
Then the denominator in (1) is \(M_s(n)\); this follows by fixing the multiplicity of the last divisor. This gives an exact finite formula for every \(m,n\) and a sharp bound \(z_{\nu^m}\le z_\nu\, n!/M_s(n)\) in terms of the requested cycle counts. There is no search over root permutations in the proof, which is a structural injection.

The pointwise cycle formula is standard and explicitly acknowledged as known in the source; the sharp optimizing reduction and general bound are the asserted results. Independent mathematical checking completed; external review pending.
