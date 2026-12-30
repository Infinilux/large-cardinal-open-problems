# The selecting number need not equal the ultrafilter number

## Exact source and scope

Damian Sobota, [Selectors for bases of ultrafilters, MathOverflow 301575](https://mathoverflow.net/questions/301575/selectors-for-bases-of-ultrafilters), posted 30 May 2018, defines a family \(\mathcal F\subseteq[\omega]^\omega\) to be selecting for a base \(\mathcal B\) of a free ultrafilter \(\mathcal U\) when every strictly decreasing sequence \(B_0\supsetneq B_1\supsetneq\cdots\) from \(\mathcal B\) admits \(F\in\mathcal F\) satisfying \(|F\setminus B_n|\le n+1\) for all \(n\). He defines \(\mathfrak{sel}(\mathcal U)\) as the least size of a family selecting for some base of \(\mathcal U\), and \(\mathfrak{sel}\) as its minimum over all free ultrafilters. Question 1 asks if \(\mathfrak{sel}=\mathfrak u\) holds in ZFC; Question 2 asks if \(\mathfrak{sel}<\mathfrak u\) is consistent.

We answer **Question 1 in the negative** (relative to consistency of ZFC), by showing in ZFC that
\[
\boxed{\mathfrak d\le\mathfrak{sel}}.
\]
The classical consistency of \(\mathfrak u<\mathfrak d\) then gives models with \(\mathfrak u<\mathfrak{sel}\). We also give an exact characterization of \(\mathfrak{sel}(\mathcal U)\) in terms of a countable-pseudointersection covering number and its specialization to P-points. These results do not settle the source's Question 2.

Here \(\mathfrak d\) is the dominating number, the least size of a family eventually dominating every function in \(\omega^\omega\); \(\mathfrak u\) is the minimum character of a free ultrafilter. The term base is used in its ordinary inclusion sense. Using a base modulo finite would give the same minimum after closing it under finite deletions, but the proof below concerns the original inclusion bases directly.

## 1. Dominating lower bound in ZFC

Fix a free ultrafilter \(\mathcal U\), an arbitrary base \(\mathcal B\) for it, and a family \(\mathcal F\) selecting for \(\mathcal B\). For an infinite set \(F\subseteq\omega\), write \(e_F:\omega\to\omega\) for its strictly increasing enumeration, starting at index zero.

Let \(g:\omega\to\omega\) be arbitrary. Recursively choose a strictly decreasing sequence \(B_n\in\mathcal B\) with
\[
B_n\cap\{0,1,\ldots,g(n)\}=\varnothing.
\]
For \(n=0\), use that the cofinite tail belongs to \(\mathcal U\). At step \(n>0\), take any \(b\in B_{n-1}\); then
\[
B_{n-1}\setminus(\{b\}\cup\{0,\ldots,g(n)\})\in\mathcal U,
\]
so a base element contained in this set gives \(B_n\) with strict containment. This uses the freeness of \(\mathcal U\), not any P-point or selectivity assumption.

Select \(F\in\mathcal F\) for the resulting chain. All elements of \(F\) at most \(g(n)\) lie outside \(B_n\), so there are at most \(n+1\) of them. As the enumeration starts at index zero,
\[
e_F(n+1)>g(n)\qquad(n\in\omega).
\]
Consequently \(\{n\mapsto e_F(n+1):F\in\mathcal F\}\) dominates every function pointwise, and hence eventually. It has cardinality at most \(|\mathcal F|\). Therefore
\[
\mathfrak d\le|\mathcal F|.
\]
Since both the ultrafilter and its chosen base were arbitrary, \(\mathfrak{sel}(\mathcal U)\ge\mathfrak d\) for every free ultrafilter, proving the displayed lower bound.

## 2. Answer to Question 1

Andreas Blass and Saharon Shelah, *Ultrafilters with small generating sets*, Israel Journal of Mathematics **65** (1989), 259–271, prove
\[
\operatorname{Con}(\mathrm{ZFC})\Longrightarrow
\operatorname{Con}(\mathrm{ZFC}+\mathfrak u<\mathfrak d).
\]
See [the published article's abstract and bibliography](https://cris.huji.ac.il/en/publications/ultrafilters-with-small-generating-sets/). In that model the preceding ZFC inequality gives
\[
\mathfrak u<\mathfrak d\le\mathfrak{sel}.
\]
This disproves the claimed ZFC equality (assuming ZFC consistent).

Conversely under CH all three cardinals \(\mathfrak d,\mathfrak u,\mathfrak{sel}\) equal \(\aleph_1\): \(\mathfrak{sel}\ge\mathfrak d=\aleph_1\) by Section 1, and \(\mathfrak{sel}\le\mathfrak c\) since for every descending chain of infinite sets \(B_n\) one can recursively choose distinct increasing \(b_n\in B_n\); then \(F=\{b_n:n\in\omega\}\) has \(|F\setminus B_n|\le n\). The classical bounds \(\aleph_1\le\mathfrak u\le\mathfrak c\) complete the argument.

The consistency result invoked here is established literature; the new reduction is the direct lower bound in Section 1. No forcing construction is claimed to be new.

## 3. Exact characterization using countable pseudointersections

For a fixed free ultrafilter \(\mathcal U\), define \(k(\mathcal U)\) to be the least cardinality of a family \(\mathcal R\subseteq[\omega]^\omega\) such that for every countable subfamily \(\mathcal A\subseteq\mathcal U\), some \(R\in\mathcal R\) satisfies \(R\subseteq^* A\) for each \(A\in\mathcal A\), where \(\subseteq^*\) means containment modulo finite. This is a definition for this note, not an assertion of established notation. Such families exist: the countable finite-intersection property gives an infinite pseudointersection by the standard diagonal choice.

**Proposition.** For every free ultrafilter,
\[
\mathfrak{sel}(\mathcal U)=\max\{\mathfrak d,k(\mathcal U)\}.
\]

**Lower bound.** If \(\mathcal F\) selects for a base \(\mathcal B\), enumerate any nonempty countable family in \(\mathcal U\) as \((A_n)_{n\in\omega}\) (repeat entries if necessary). Choose \(B_0\in\mathcal B\) with \(B_0\subseteq A_0\). Inductively choose \(b_n\in B_{n-1}\) and a base element \(B_n\) contained in \((B_{n-1}\cap A_n)\setminus\{b_n\}\) for \(n>0\). Thus \(B_n\subseteq A_n\) and the chain is strictly decreasing. A selected \(F\in\mathcal F\) satisfies \(F\subseteq^*B_n\subseteq A_n\) for every \(n\). For the empty family any member of \(\mathcal F\) works (a selecting family is nonempty by Section 1). Hence \(|\mathcal F|\ge k(\mathcal U)\), and Section 1 gives the other lower bound.

**Upper bound.** Let \(\mathcal R\) witness \(k(\mathcal U)\). Choose a family \(\mathcal D\subseteq\omega^\omega\) of size \(\mathfrak d\) consisting of strictly increasing functions that dominates pointwise: start with an eventually dominating family of size \(\mathfrak d\), include all its finite modifications (countably many per function), then replace each \(f\) by \(n\mapsto n+\max_{i\le n}f(i)\). The resulting family is at most size \(\mathfrak d\) and dominates pointwise.

For each \(R\in\mathcal R\), enumerate its members as \(r_0<r_1<\cdots\) and put \(F(R,f)=\{r_{f(n)}:n\in\omega\}\) for \(f\in\mathcal D\). Let \(\mathcal F\) comprise all these thinnings. It has size at most \(\max\{\mathfrak d,k(\mathcal U)\}\).

Given a strictly decreasing chain \((B_n)\) from any base of \(\mathcal U\), choose \(R\in\mathcal R\) which is almost contained in every \(B_n\). Each set of indices \(\{i:r_i\notin B_n\}\) is finite. Define
\[
g(n)=1+\max\bigl(\{0\}\cup\{i:\exists j\le n,\ r_i\notin B_j\}\bigr).
\]
For \(f\in\mathcal D\) dominating \(g\) pointwise, and any \(m\ge n\), one has \(f(m)\ge g(m)\ge g(n)\), giving \(r_{f(m)}\in B_n\). Thus \(|F(R,f)\setminus B_n|\le n\), even stronger than the required \(n+1\). This family is selecting for every base of \(\mathcal U\) simultaneously, proving the upper bound. \(\square\)

For completeness let \(\pi\chi(\mathcal U)\) be the least size of a family of infinite subsets (not necessarily members of \(\mathcal U\)) such that each member of \(\mathcal U\) almost contains one of the family. Always \(\pi\chi(\mathcal U)\le k(\mathcal U)\) by considering singletons. If \(\mathcal U\) is a P-point, each countable subfamily has a pseudointersection in \(\mathcal U\) itself; choosing a pi-base element almost contained in that pseudointersection shows the reverse inequality. Therefore every P-point satisfies
\[
\boxed{\mathfrak{sel}(\mathcal U)=\max\{\mathfrak d,\pi\chi(\mathcal U)\}.}
\]
The standard identity \(\mathfrak r=\min_{\mathcal U}\pi\chi(\mathcal U)\) is not needed for Question 1, but would also give \(\mathfrak{sel}\ge\max\{\mathfrak d,\mathfrak r\}\). When considering Question 2, neither an ordinary pi-base alone nor the consistency of \(\mathfrak r<\mathfrak u\) alone supplies the countable-pseudointersection condition. We do not infer a separation in that direction.

## 4. Source and priority check

The source page was directly re-read on 2026-12-27 and displayed no posted answers. The primary Blass–Shelah citation establishes the strict inequality used for the consistency step. Exact-title and MO-number searches, searches combining Sobota, selecting families, and dominating number, and targeted public searches of Hexagon, aiXiv and LeftToSolve found no matching solution; the direct LeftToSolve problem path returned 404. The current project main branch and World Research State paper and answer indices were searched for the question ID, title and author without a matching existing proof. These are limited negative searches, not a claim of comprehensive priority. The question itself dates to 2018; both the source and all standard literature facts are credited. The proposed ZFC inequality and its application to Question 1 are the contribution of this note. Question 2 remains open here.

Direct Hexagon catalog checks: `selectors for bases of ultrafilters`, `selecting number`, `301575`, and `Sobota` each returned zero works. The original Blass–Shelah paper is also available [from Shelah's site](https://shelah.logic.at/files/95299/257.pdf). This is an AI-assisted candidate proof pending independent human review.
