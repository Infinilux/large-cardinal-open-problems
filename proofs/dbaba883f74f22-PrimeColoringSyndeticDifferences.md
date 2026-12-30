# Syndetic recurrent differences in a monochromatic set of primes

**Status:** Complete candidate paper proof answering Question 7.1 in P.-Y. Bienvenu, J. T. Griesmer, A. N. Le and T. H. Lê, *Intersective sets for sparse sets of integers*, ETDS 45 (2025), §7, [arXiv:2401.07758](https://arxiv.org/abs/2401.07758), [DOI](https://doi.org/10.1017/etds.2024.73). AI-assisted and internally reviewed; not Lean-verified or peer-reviewed. The essential analytic input is Tao–Ziegler's published Proposition 3.1, not the Hardy–Littlewood conjecture.

## Result

Let \(\mathbb P=E_1\cup\cdots\cup E_r\) be a finite partition of the primes. Define
\[
D_i=\{d\in\mathbb N:\text{infinitely many }p\text{ satisfy }p,p+d\in E_i\}.
\]
We prove that for some \(i\), \(D_i\) is syndetic in the positive integers: there is a finite bound on the length of intervals of positive integers disjoint from \(D_i\). In particular \(E_i-E_i\) is syndetic in \(\mathbb Z\), since it contains \(D_i\cup(-D_i)\). This answers Q7.1 affirmatively and strengthens the requested conclusion from existence of one prime pair at a distance to infinitely many.

## 1. Analytic input: many groups with two primes

Use Terence Tao and Tamar Ziegler, *Infinite partial sumsets in the primes*, Journal d'Analyse Mathématique 151 (2023), 375–389, Prop. 3.1 and notation §1.1, [arXiv:2301.10303](https://arxiv.org/pdf/2301.10303). Specifically, given an admissible finite tuple of positive integer shifts, split into \(I\) groups of equal size \(J\ge2\), take their parameters \(\theta_i=1/I\). For every sufficiently large \(N\) (depending on the entire tuple and the parameters) the cited result gives a probability measure on integers \(n\in[N,2N]\) such that each shift in a group satisfies
\[
\Pr(n+h\in\mathbb P)\ge a\,\frac{\log J}{IJ},
\]
and each pair of distinct shifts in that same group satisfies
\[
\Pr(n+h,n+h'\in\mathbb P)\le C\,\left(\frac{\log J}{IJ}\right)^2.
\]
Here \(a>0,C>0\) are absolute constants, by their §1.1 convention.

Let \(X_i\) denote the number of primes in group \(i\) of the translated tuple and \(L=(\log J)/I\). Then
\[
\mu_i=\mathbb E X_i\ge aL,\qquad
\mathbb E X_i(X_i-1)\le C L^2.
\]
Choose \(J\) large enough (after \(I\) is fixed) that \(aL\ge4\). Then
\[
\mathbb E X_i^2\le\mu_i+(C/a^2)\mu_i^2\le(1+C/a^2)\mu_i^2.
\]
Also \(\mathbb E[X_i\mathbf1_{X_i\ge2}]\ge\mu_i-1\ge\mu_i/2\). Cauchy–Schwarz therefore gives
\[
\Pr(X_i\ge2)\ge q:=\frac{1}{4(1+C/a^2)}>0.
\]
The constant \(q\) is independent of \(I,J\) and the tuple. By linearity of expectation, some translate has at least \(qI\) groups containing two or more primes. No independence assumption between groups is made.

## 2. Finite hierarchical configuration in thick sets

Suppose toward contradiction that every \(D_i\) is nonsyndetic. Then \(T_i=\mathbb N\setminus D_i\) is thick. Pick an integer \(b>(r-1)/q\), \(b\ge2\), and set \(I=b^{r-1}\). Take \(J\ge2\) with \(a\log(J)/I\ge4\) as above. We build a tuple indexed by
\[
[b]^{r-1}\times[J].
\]
The \(I\) groups are the fibers of the first \(r-1\) coordinates, each of size \(J\). The tuple has the property that two distinct leaves whose first differing coordinate is \(i\) have positive absolute difference in \(T_i\). All shifts are distinct positive multiples of \(P\), the product of the primes at most \(IJ\).

Here is the explicit construction. Work backwards from level \(r\), starting with the singleton offset set \(S=\{0\}\). At a step for coordinate \(i\), assume the lower-level set \(S\) has the desired properties for later coordinates and consists of distinct multiples of \(P\) with minimum \(0\) and diameter \(d\). Make \(k\) copies by translating it by multiples \(z_1=0<z_2<\cdots<z_k\) of \(P\), with \(k=J\) at the last coordinate \(i=r\) and \(k=b\) otherwise. Given \(z_1,\ldots,z_{\ell-1}\), select \(z_\ell\) so large that
\[
[z_\ell-z_j-d,z_\ell-z_j+d]\subset T_i\quad(1\le j<\ell).
\]
Indeed, thickness provides an interval \([U,U+H]\subseteq T_i\) with \(U>0\) and \(H\ge z_{\ell-1}-z_1+2d+P\). The intersection of the required intervals
\([U+z_j+d,U+H+z_j-d]\) has length at least \(P\), hence contains a multiple of \(P\); it also ensures \(z_\ell>z_{\ell-1}+d\). Thus copies are disjoint and ordered, and all differences across different copies lie in \(T_i\). Differences within each copy preserve the induction. After completing the steps, add \(P\) to every offset to make them strictly positive. The result is a tuple \(H\) of \(IJ\) distinct shifts. For primes \(p\le IJ\) all shifts are zero modulo \(p\), omitting the residue \(1\); for \(p>IJ\) there are too few shifts to cover all residues. Thus the tuple is admissible.

## 3. Counting color witnesses

The tuple is fixed. It involves only finitely many positive distances assigned to the \(T_i\). Every such distance admits only finitely many pairs in \(E_i\) (by the definition of \(D_i\)). Hence for all sufficiently large \(N\), and all \(n\in[N,2N]\), among shifts \(n+H\) it is impossible for two primes of color \(i\) to have first differing coordinate \(i\). Taking \(N\) still larger to apply the analytic input, choose a translate having at least \(qI\) groups with at least two primes.

If \(r=1\), these two primes in the sole group have distance in \(T_1\), contradicting that both have color 1. Assume \(r\ge2\). Within a group, distinct leaves first differ at coordinate \(r\), so among its primes at most one can have color \(r\). Each of the at least \(qI\) groups with two or more primes must therefore contain a prime of some color \(i\in[r-1]\). Choose one such prime and label the group by its color \(i\).

Fix a label \(i<r\), and a prefix of length \(i-1\). Within that prefix, all groups labelled \(i\) must occur in at most one \(i\)-th child. Otherwise two chosen primes of color \(i\) from groups in distinct \(i\)-th children first differ at coordinate \(i\), contrary to the property of this large translate. Each permitted child has exactly \(b^{r-1-i}\) groups. There are \(b^{i-1}\) prefixes. Thus the total number of groups labelled \(i\) is at most \(b^{r-2}=I/b\). Summing over all \(r-1\) possible labels bounds the number of labelled groups by \((r-1)I/b<qI\), contradicting the lower bound. The theorem follows.

## 4. Scope and prior work

Bienvenu et al. establish syndeticity of the union \(\bigcup_i(E_i-E_i)\) in Theorem F and ask in Q7.1 if an individual cell suffices. The argument here uses the multi-group form of the Maynard sieve from Tao–Ziegler to guarantee a positive proportion of groups have at least two primes, then imposes a hierarchical difference pattern using thickness. It does not assume a preselected pair of shifts simultaneously produces primes. It does not settle Q7.2–7.4 (in particular the prime-difference recurrence conjecture). Q7.5 and Q7.6 are treated separately in [PaperProof.md](PaperProof.md).

Exact title, author, question number and mathematical-keyword searches on public literature indexes, including indexed WRS and Hexagon results, did not identify a matching proof before this draft (2026-12-29). Direct Hexagon search requests were inaccessible. This is a limited literature check, not a certified novelty or priority claim.
