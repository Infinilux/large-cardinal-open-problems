# Every density-like ideal admits a strongly density-like defining submeasure

**Source.** Adam Kwela and Paolo Leonetti, *Density-like and generalized density ideals*, Journal of Symbolic Logic 87 (2022), 228–251 ([DOI:10.1017/jsl.2021.95](https://doi.org/10.1017/jsl.2021.95), [author PDF](https://mat.ug.edu.pl/~akwela/papers/Density-Like_and_Generalized_Density_Ideals.pdf)), §6, Question 5 (p. 250 in the journal).

**Question.** Does there exist a density-like ideal which cannot be represented as the exhaustive ideal of a strongly-density-like lower semicontinuous submeasure?

**Answer.** No. A concave change of scale converts every density-like lower semicontinuous submeasure into a strongly-density-like one defining the same exhaustive ideal. In fact the new witnessing constant can be taken uniformly to be \(1/4\).

## Definitions

A lower semicontinuous submeasure (lscsm) \(\varphi:\mathcal P(\omega)\to[0,\infty]\) satisfies \(\varphi(\varnothing)=0\), is monotone and subadditive, is finite on singletons, and satisfies
\[
 \varphi(A)=\lim_{m\to\infty}\varphi(A\cap m).
\]
Its exhaustive ideal is
\[
 \operatorname{Exh}(\varphi)=\{A\subseteq\omega:\lim_{m\to\infty}\varphi(A\setminus m)=0\}.
\]
As in the source, \(\varphi\) is density-like if for every \(t>0\) there exists \(\delta>0\) such that for every sequence \((F_k)\) of pairwise disjoint finite subsets of \(\omega\) satisfying \(\varphi(F_k)<\delta\) for all \(k\), there is an infinite \(I\subseteq\omega\) with
\[
 \varphi\left(\bigcup_{i\in I} F_i\right)<t.
\]
It is strongly-density-like if there is one constant \(c>0\) such that the preceding assertion holds for all \(t>0\) with \(\delta=ct\) (Definition 4.4 in the source). A density-like ideal is an ideal of the form \(\operatorname{Exh}(\varphi)\) for a density-like lscsm.

## Theorem

For every density-like lscsm \(\varphi\), there is a bounded strongly-density-like lscsm \(\psi\) with the same exhaustive ideal. One may take \(c(\psi)=1/4\).

**Proof.** For each \(t>0\), let \(\delta(t)>0\) be a threshold supplied by density-likeness; only countably many such choices will be used. Choose a sequence \((r_n)_{n\geq0}\) of strictly positive real numbers by setting \(r_0=1\) and requiring
\[
 0<r_{n+1}<\min\{r_n/4,\delta(r_n)\}
 \qquad(n\geq0).
 \tag{1}
\]
This can also be done by picking the first sufficiently small positive dyadic at each step. Since decreasing a density threshold preserves its witnessing property, no uniform regularity of the function \(\delta\) is assumed. In particular \(r_n\downarrow0\).

Define \(h:[0,\infty]\to[0,1]\) by \(h(0)=0\), \(h(r_n)=2^{-n}\), linear interpolation on every interval \([r_{n+1},r_n]\), and \(h(t)=1\) for \(t\geq r_0\), including \(t=\infty\).

The function \(h\) is continuous (also at \(0\) and \(\infty\)), nondecreasing, positive on positive arguments, and strictly increasing on \([0,1]\). It is concave. Indeed, the slope \(s_n\) on \([r_{n+1},r_n]\) is
\[
 s_n=\frac{2^{-(n+1)}}{r_n-r_{n+1}}.
\]
By (1),
\[
 s_n<\frac{2^{-(n+1)}}{3r_n/4}
      =\frac{2}{3}\frac{2^{-n}}{r_n},
 \qquad
 s_{n+1}>\frac{2^{-(n+2)}}{r_{n+1}}
      >\frac{2^{-n}}{r_n}.
\]
Thus \(s_{n+1}>s_n\); slopes decrease as the argument increases, and the last slope above \(1\) is zero. This proves concavity on \((0,\infty)\), which extends to \(0\) by continuity.

A nonnegative concave function with \(h(0)=0\) is subadditive on nonnegative real arguments: for \(a,b\geq0\) with \(a+b>0\), concavity gives
\[
 h(a)\geq\frac{a}{a+b}h(a+b),\qquad
 h(b)\geq\frac{b}{a+b}h(a+b).
\]
Addition yields \(h(a+b)\leq h(a)+h(b)\). The inequality also holds when one argument is infinite, since \(h(\infty)=1\) is the maximum value.

Set
\[
 \psi(A)=h(\varphi(A)),\qquad A\subseteq\omega.
\]
Monotonicity of \(h\) and its subadditivity, together with those properties of \(\varphi\), give monotonicity and subadditivity of \(\psi\). We also have \(\psi(\varnothing)=0\) and finiteness on singletons. Continuity of \(h\), including the case \(\lim_m\varphi(A\cap m)=\infty\), gives
\[
 \lim_m\psi(A\cap m)=h\left(\lim_m\varphi(A\cap m)\right)=\psi(A),
\]
so \(\psi\) is an lscsm. Because \(h\) is continuous at zero and \(h(u)>0\) for \(u>0\), for any nonnegative sequence \((u_m)\), \(u_m\to0\) if and only if \(h(u_m)\to0\). For the reverse implication, if \(u_m\not\to0\), some positive \(a\) satisfies \(u_m\geq a\) on a subsequence and hence \(h(u_m)\geq h(a)>0\) there. Applying this to \(u_m=\varphi(A\setminus m)\) shows
\[
 \operatorname{Exh}(\psi)=\operatorname{Exh}(\varphi).
 \tag{2}
\]

It remains to establish the strong density condition. Let \(\varepsilon>0\), and suppose \((F_k)\) are pairwise disjoint finite sets with \(\psi(F_k)<\varepsilon/4\). For \(\varepsilon>1\), any infinite set of indices suffices since \(\psi\) is bounded by \(1<\varepsilon\). Suppose \(0<\varepsilon\leq1\). Choose \(n\geq0\) such that
\[
 2^{-n}\leq\varepsilon<2\cdot 2^{-n}.
\]
For every \(k\),
\[
 h(\varphi(F_k))=\psi(F_k)<\varepsilon/4
 <2^{-(n+1)}=h(r_{n+1}).
\]
Since \(h\) is nondecreasing, this implies \(\varphi(F_k)<r_{n+1}<\delta(r_n)\). Apply the original density condition at target \(r_n\) to obtain an infinite \(I\subseteq\omega\) with \(\varphi(\bigcup_{i\in I}F_i)<r_n\). By strict increase of \(h\) on \([0,r_0]\) and \(r_n\leq r_0\),
\[
 \psi\left(\bigcup_{i\in I}F_i\right)
 =h\left(\varphi\left(\bigcup_{i\in I}F_i\right)\right)
 <h(r_n)=2^{-n}\leq\varepsilon.
\]
This is precisely the strongly-density-like property with one fixed witness \(c=1/4\). Together with (2), it proves the theorem. \(\square\)

## Consequences and scope

If an ideal is density-like, apply the theorem to any density-like lscsm representing it. The resulting strongly-density-like lscsm defines the same ideal on the original \(\omega\); no isomorphism of ideals or change of underlying domain is needed. Conversely a strongly-density-like lscsm is density-like by definition. Thus the two representation classes coincide, answering Question 5 negatively.

This does not assert that every density-like lscsm is itself strongly-density-like. The change of scale may be essential, consistently with Example 4.6 in the source. It also does not resolve other questions involving more restrictive representations by sequences of measures, e.g. generalized density ideals.


## Verification status

This is a complete candidate written proof, not a Lean formalization or peer-reviewed result. The published Definitions 1.2 and 4.4 and Question 5 were checked directly. Searches of the public literature and the Hexagon catalogue (density-like, strongly-density-like, Kwela) on 2026-12-27 found no matching answer; this does not establish novelty.
