# The density-one endpoint of the thickly syndetic prime-witness question

**Status:** Complete candidate proof of the density-one endpoint of the unnumbered question between Theorems B and C in §1.4 of Bienvenu–Griesmer–Le–Lê, *Intersective sets for sparse sets of integers*, [ETDS (2025)](https://doi.org/10.1017/etds.2024.73), [arXiv:2401.07758](https://arxiv.org/abs/2401.07758). This is a supplementary literature-based application, not another numbered question; AI-assisted, internally checked, not peer-reviewed or Lean-verified.

Theorem B obtains \(A\subseteq\mathbb P\) with relative density one such that \(\mathbb N\setminus(A-A)\) is thick. The authors ask about upgrading the obstruction to thickly syndetic, and their Theorem C obtains this after reducing the required relative density to \(1-\varepsilon\). We show the density-one endpoint cannot be attained.

**Theorem.** If \(A\subseteq\mathbb P\) has asymptotic relative density one, then
\[
|\{h\le H: h>0,\ h\equiv 0\pmod2,\ h\notin A-A\}|=o(H)
\quad(H\to\infty).
\]
If instead \(A\) has upper relative density one, this conclusion holds along some sequence \(H_j\to\infty\). In either case \(A-A\) is piecewise syndetic, and consequently no thickly syndetic subset of positive integers can be disjoint from \(A-A\).

## Proof

Take large \(X\) and \(H=\lfloor\sqrt X\rfloor\). We use the unconditional averaged correlation estimate of Matomäki–Radziwiłł–Tao, *Correlations of the von Mangoldt and higher divisor functions I. Long shift ranges*, [arXiv:1707.01315](https://arxiv.org/pdf/1707.01315#page=8), Theorem 1.3(i). With fixed \(\varepsilon=1/10\), error exponent \(2\), and center \(h_0=0\), its range \(X^{8/33+\varepsilon}\le H\le X^{1-\varepsilon}\) contains our choice for large \(X\). For all but \(O(H/\log^2 X)\) integers \(1\le h\le H\),
\[
\sum_{X<n\le2X}\Lambda(n)\Lambda(n+h)=\mathfrak S(h)X+O(X/\log^2X).
\]
For even \(h>0\), the prime-pair singular series satisfies
\[
\mathfrak S(h)=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
\prod_{\substack{p\mid h\\p>2}}\frac{p-1}{p-2}\ge c_0>0 .
\]
Here \(c_0\) is absolute. Both endpoints of each pair considered are at most \(3X\). The number of proper prime powers (powers of exponent at least two) up to \(3X\) is \(O(\sqrt X\log X)\); their total contribution at either endpoint to the weighted correlation for any fixed shift is \(O(\sqrt X\log^3X)=o(X)\). A prime-pair term has weight at most \(\log^2(3X)\). Thus each nonexceptional even \(h\) has at least \(cX/\log^2X\) ordered pairs \((p,p+h)\) of primes with \(X<p\le2X\), for some absolute \(c>0\) and all sufficiently large \(X\).

Let \(B_X=(\mathbb P\setminus A)\cap[1,3X]\). Relative density one implies by the prime number theorem that \(|B_X|=o(X/\log X)\). The same bound holds along \(X_j=\lfloor M_j/3\rfloor\) when the upper relative density is one and \(M_j\to\infty\) attain that limsup, since \(3X_j\le M_j\) and \(X_j\sim M_j/3\).

Across all \(1\le h\le H\), sum the number of pairs involved above that were lost by deleting a prime in \(B_X\). For each deleted prime \(p\), the other endpoint of such a pair must be a prime in one of two intervals of length \(H\) adjacent to \(p\). The uniform \(q=1\) Brun–Titchmarsh bound gives \(O(H/\log H)\) primes in each such interval (H. L. Montgomery and R. C. Vaughan, *The large sieve*, [Mathematika 20 (1973)](https://doi.org/10.1112/S0025579300004708)). Counting both endpoints may overcount some losses, which is harmless. Hence the total number of lost pairs is at most
\[
O(|B_X|H/\log H)=o(XH/\log^2X),
\]
as \(\log H\sim\frac12\log X\).

If a nonexceptional even shift \(h\le H\) is missing from \(A-A\), every one of its at least \(cX/\log^2X\) prime pairs must be among those lost. Pairs for distinct shifts are distinct. Dividing the total lost-pair bound by this lower bound shows that the number of missing good even shifts is \(o(H)\); the exceptional shifts contribute only \(O(H/\log^2 X)=o(H)\). For density one take \(X=H^2\) for all positive integers \(H\); for upper relative density one use the preceding subsequence \(X_j\).

Consequently there are arbitrarily long strings of consecutive even integers contained in \(A-A\) (for any fixed length \(k\), partition positive even shifts into strings of length \(k\); if no full string exists, a positive fraction are missing). Thus \((A-A)+\{0,1\}\) is thick, so \(A-A\) is piecewise syndetic. Alternatively, the start positions of adjacent pairs contained in a thickly syndetic set \(R\) form a syndetic set on the positive integers. For a sufficiently long string of consecutive even integers in \(A-A\), some such adjacent pair lies inside its spanning interval, and its even member lies in both \(R\) and \(A-A\). This proves the impossibility. \(\square\)

## Scope and checks

The conclusion for full upper relative density one is stronger than the original asymptotic-density-one endpoint. It does not contradict Theorem C, since that theorem allows a positive loss of density depending on \(\varepsilon\), nor does it show that there are no thickly syndetic non-prime-intersective sets. The conclusion exploits only averaged prime-pair correlations, not a fixed-shift Hardy–Littlewood conjecture. The source's §1.4, the correlation theorem and its hypotheses were checked against their primary texts. Focused indexed literature searches did not reveal an earlier answer specifically to the endpoint question; live Hexagon queries were inaccessible, so priority remains unverified. The analytic estimates are established inputs, not claimed new.
