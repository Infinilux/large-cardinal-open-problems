# Addendum: the one-letter lower bound with distinct data values and data successor

**Paper proof for review.** This is a companion to the [ordered-data-word result](./ExplicitAlphabetOrderedDataWordHardness.md), not a separate solution count. Suppose positions have pairwise distinct data values, and the signature consists of the position order \(<_1\), data order \(\preceq_2\), and data successor \(S_2\). Here \(S_2(x,y)\) means that the integer datum of \(y\) equals the integer datum of \(x\) plus one. Then finite satisfiability of \(\mathrm{FO}^2\) is EXPSPACE-complete even over a fixed one-letter alphabet (and the proof does not use the letter predicate). This does not assert the same restricted-alphabet bound for injective data words when \(S_2\) is unavailable.

**Delimiters.** In an injective word define
\[
 \begin{aligned}
 D_0(z)&:=\forall w\,(z\preceq_2w),\\
 D_1(z)&:=\exists w\,(D_0(w)\land S_2(w,z)),\\
 R(z)&:=\neg D_0(z)\land\neg D_1(z)\land
       \exists w\,(D_0(w)\land z<_1w),\\
 T(z)&:=\neg D_0(z)\land\neg D_1(z)\land
       \exists w\,(D_1(w)\land w<_1z).
 \end{aligned}
\]
The unique minimum-data position is \(D_0\). Demand a \(D_1\)-position and require \(D_0\) to occur before it in position order; \(D_1\) is unique by injectivity. Representatives \(R\) are positions before the first delimiter, and the positions \(T\) after the second delimiter are the true-marker zone. Non-delimiters between the two delimiters comprise the false-marker zone. Both delimiters suffice regardless of the number of encoded predicates.

**Encoding.** Let \(\varphi\) be a source sentence over two true linear orders with overlapping unary predicates \(P_1,\ldots,P_m\), as in [Bednarczyk–Kojelis–Szymański v2](https://arxiv.org/pdf/2610.20937v2#page=10), Theorem 5.1. Replace \(P_i(z)\) by \(F_i(z)\), where
\[
       F_0(z):=T(z),\qquad
       F_{i+1}(z):=\exists w\;(S_2(z,w)\land F_i(w)).
\]
Thus \(F_i\) asks to travel \(i\) increases of one in data value and land at a true marker. Relativize all source quantifiers to \(R\), use the two target orders restricted to \(R\), and demand \(\exists x\,R(x)\). Each displayed unary test is an \(\mathrm{FO}^2\) formula by alternating the two variable names. Expansion of \(F_i\) has linear length in \(i+1\), so the whole translation is polynomial.

For a nonempty finite source model, write \(a_0,\ldots,a_{n-1}\) for its elements in second-order order. Reserve data values \(0,1\) for the delimiters. For each \(a_j\), use distinct values
\[
       b_j=2+j(m+1),\quad b_j+1,\quad\ldots,\quad b_j+m .
\]
The value \(b_j\) is the representative of \(a_j\), and \(b_j+i\) is its marker for \(P_i\). List the representatives first in source position order. Next put delimiter \(0\), then all false-marker positions, then delimiter \(1\), then all true-marker positions. Marker order within each zone is immaterial. Use the same letter everywhere. Every successor needed to reach \(b_j+i\) exists in the constructed word; thus \(F_i\) on \(b_j\) reads exactly the truth of \(P_i(a_j)\). The two restricted orders on the representatives are exactly the two source orders.

Conversely, a word satisfying the translation yields a nonempty domain of representatives; both orders there are true linear orders since the word is injective. Set \(P_i:=F_i\) on that domain. The structural induction for relativization shows this is a source model. The translation does not need to establish that every satisfying word was built from consecutive blocks: the bits \(F_i\) define the source predicates on any witness word satisfying it.

This proves hardness. For the upper bound use [Schwentick–Zeume, Corollary 3.2](https://lmcs.episciences.org/715/pdf#page=6) and add the two-variable conjunct \(\forall x\forall y((x\preceq_2y\land y\preceq_2x)\to x=y)\) to enforce injectivity. If instead data successor means immediate succession among the distinct values present in the word, the hardness construction uses every integer from \(0\) to its maximum datum, so works equally well; the upper bound for that convention follows by compressing any finite strictly ordered data set to consecutive integers and requiring the values to be consecutive when using the arithmetic-successor semantics. Under injectivity, this latter requirement is \(\forall x \big((\exists y\; x\prec_2 y)\to\exists y\,S_2(x,y)\big)\).
