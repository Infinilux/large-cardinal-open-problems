# Random forcing and the two oscillating-density cardinal characteristics

**Status.** Complete relative-consistency argument for the two precise questions listed below, including the two subsidiary random-forcing assertions. The analytic subsequence lemma is classical (Austin's 0–1-valued case of the subsequence strong law, and the more general Komlós theorem); the paper's contribution is its application to the stated density questions. A self-contained bounded-sequence proof is included. Priority limitation: the 2026 journal version of the second source could not be consulted in full; the question is verified in the cited public 2025 preprint, not asserted to remain open in every later version.

**Sources and exact problems.**

* C. Brech, J. Brendle and M. Telles, *Density cardinals*, [arXiv:2410.21102v1, Definition 15 and Question 37, §5, p. 23](https://arxiv.org/pdf/2410.21102v1#page=23); [published version, Journal of the London Mathematical Society, 2025, DOI:10.1112/jlms.70300, §5 Question 37](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70300). They ask if \(\mathfrak{dd}_{\{\mathrm{osc}\},\mathrm{all}}\ge\operatorname{cov}(\mathcal N)\), and explicitly identify the corresponding random-forcing question.
* D. Valderrama, *Splitting families, reaping families, and families of permutations associated with asymptotic density*, [arXiv:2506.21059v1, Definitions 1.2–1.3 and Question 4.4, pp. 1–2, 11](https://arxiv.org/pdf/2506.21059v1#page=11). He asks if \(\mathfrak r_{\mathrm{osc}}\ge\operatorname{cov}(\mathcal N)\), and specifically asks if random forcing adds a set whose relative density oscillates on every infinite-coinfinite ground-model set. The later *Archive for Mathematical Logic* version was published online 11 November 2026 ([DOI:10.1007/s00153-026-01041-3](https://doi.org/10.1007/s00153-026-01041-3)); its full text was not accessible in the present check.

**Main theorem.** There is a random-real extension, relative to ZFC alone, in which
\[
\mathfrak{dd}_{\{\mathrm{osc}\},\mathrm{all}}
=\mathfrak r_{\mathrm{osc}}
=\aleph_1
<\operatorname{cov}(\mathcal N)=\aleph_2=\mathfrak c.
\]
Under CH the two queried inequalities hold trivially, so consequently both are independent of ZFC (relative to its consistency).

## 1. Definitions

For infinite \(R\subseteq\omega\) and \(S\subseteq\omega\), consider
\[
d_{R,n}(S)=\frac{|R\cap S\cap n|}{|R\cap n|}
\]
when the denominator is nonzero. Use the symbol \(\mathrm{osc}\) if the liminf is strictly less than the limsup, i.e. if this bounded sequence has no limit; otherwise write \(d_R(S)\) for its limit. The ordinary density \(d(S)\) is the case \(R=\omega\). In particular \(d_R(S)\ne\mathrm{osc}\) includes convergence to either endpoint 0 or 1. Put \(\mathrm{all}=[0,1]\cup\{\mathrm{osc}\}\).

The definition of \(\mathfrak r_{\mathrm{osc}}\) from Valderrama's Definition 1.3 specializes to the minimum size of \(\mathcal R\subseteq[\omega]^\omega\) such that for every infinite-coinfinite \(S\subseteq\omega\) some \(R\in\mathcal R\) satisfies \(d_R(S)\ne\mathrm{osc}\). We will use only infinite-coinfinite members \(R\), which is stronger than necessary.

Brech–Brendle–Telles's Definition 15 specializes to the minimum size of a family \(\Pi\subseteq\operatorname{Sym}(\omega)\) such that for every infinite-coinfinite \(S\subseteq\omega\) with \(d(S)=\mathrm{osc}\), some \(\pi\in\Pi\) satisfies \(d(\pi[S])\in[0,1]\).

As usual, \(\operatorname{cov}(\mathcal N)\) is the least number of null subsets of the standard fair-coin Cantor space needed to cover it.

## 2. A subsequence lemma for probability spaces

**Lemma 1.** Let \((\Omega,\Sigma,\mu)\) be a probability space and let \((f_n)_{n<\omega}\) be measurable \([0,1]\)-valued functions. There is an increasing sequence \(n_0<n_1<\cdots\), with \(n_{j+1}\ge n_j+2\), and a measurable \(f:\Omega\to[0,1]\) such that
\[
\frac1m\sum_{j<m} f_{n_j}(t)\longrightarrow f(t)
\quad\text{for almost every }t\in\Omega.
\]

The conclusion, in much greater generality and even with hereditary subsequence conclusions, follows from J. Komlós, *A generalization of a problem of Steinhaus*, Acta Mathematica Academiae Scientiarum Hungaricae 18 (1967), 217–229, [DOI:10.1007/BF02020976](https://doi.org/10.1007/BF02020976). The opening of that paper, [p. 217, author archive](https://scholarship.libraries.rutgers.edu/esploro/outputs/journalArticle/A-generalization-of-a-problem-of/991031549979804646), explicitly credits D. G. Austin for the case of measurable 0–1-valued functions and A. Rényi for uniformly bounded functions. For convenience the bounded case needed here has the following elementary proof.

**Proof.** The sequence is bounded in the Hilbert space \(L^2(\mu)\), so it has a weakly convergent subsequence, with limit \(f\in L^2(\mu)\). This uses only weak sequential compactness of a bounded Hilbert-space sequence (one can work inside the separable closed linear span of the countably many \(f_n\)). Moreover \(0\le f\le1\) almost everywhere: if \(\mu\{f<0\}>0\), testing the weak convergence against the indicator of that set contradicts nonnegativity of every \(f_n\), and testing against the indicator of \(\{f>1\}\) proves the upper bound. Choose a \([0,1]\)-valued representative.

Thin the weakly convergent subsequence recursively so that the resulting indices satisfy \(n_{j+1}\ge n_j+2\) and, writing \(g_j=f_{n_j}-f\),
\[
|\langle g_i,g_j\rangle|\le2^{-j}\qquad(i<j).
\]
At a finite stage all previous vectors \(g_i\) are fixed and the remaining candidates converge weakly to zero. Therefore one can choose an index sufficiently large to satisfy every one of the finitely many constraints and the gap requirement. Because \(\|g_j\|_2\le1\),
\[
\left\|\frac{1}{m}\sum_{j<m}g_j\right\|_2^2
\le\frac{m+2\sum_{j<m}j2^{-j}}{m^2}
\le\frac{m+4}{m^2}.
\]
For each \(\varepsilon>0\), the probabilities of deviations of
\(\frac1{k^2}\sum_{j<k^2}g_j\)
from zero by at least \(\varepsilon\) form a summable series in \(k\), by Chebyshev's inequality. The first Borel–Cantelli lemma, followed by the countable intersection over positive rational \(\varepsilon\), yields
\[
\frac1{k^2}\sum_{j<k^2} f_{n_j}(t)\longrightarrow f(t)
\quad\text{a.e.}
\]
For a point \(t\) in this conull set, denote \(A_m(t)=\sum_{j<m}f_{n_j}(t)\). Whenever \(k^2\le m\le(k+1)^2\), the nonnegative summands give
\[
\frac{A_{k^2}(t)}{(k+1)^2}
\le \frac{A_m(t)}m
\le \frac{A_{(k+1)^2}(t)}{k^2}.
\]
Both outer expressions converge to \(f(t)\). This proves the full-sequence conclusion. The gap property guarantees that \(\{n_j:j<\omega\}\) is coinfinite. \(\square\)

Nothing in the lemma assumes independence of the \(f_n\), which is the important feature in the forcing application: arbitrary names for subsets of \(\omega\), not merely the canonical random real, must be handled.

## 3. Random forcing cannot produce a universal relative-density oscillator

Work in a ground model \(V\models\mathrm{ZFC}\). Let \(\mathbb B\) be the measure algebra of a probability space in \(V\), i.e. the complete Boolean algebra of measurable sets modulo null sets. We use its positive elements as forcing conditions. The standard product probability algebras adding arbitrary numbers of random reals are examples.

**Proposition 2.** For every \(\mathbb B\)-name \(\dot S\) with
\(1_{\mathbb B}\Vdash\dot S\subseteq\check\omega\),
there is a single ground-model infinite-coinfinite \(R\subseteq\omega\) such that
\[
1_{\mathbb B}\Vdash d_{\check R}(\dot S)\text{ exists in }[0,1].
\]

**Proof.** For each \(n<\omega\), choose an actual measurable set \(E_n\subseteq\Omega\) representing the Boolean truth value \(\|\,\check n\in\dot S\,\|\in\mathbb B\). Let \(f_n=1_{E_n}\). All representatives and all subsequent choices are made in \(V\).

Apply Lemma 1 in \(V\) and set \(R=\{n_j:j<\omega\}\). The almost-sure conclusion says that the sequence
\[
\frac{1}{m}\sum_{j<m}1_{E_{n_j}}(t)
\]
converges for almost every \(t\). For every finite \(m\), the finite rational averages computed from the Boolean membership values \(\|n_j\in\dot S\|\) are represented by these same finite averages of indicators (finite truth tables). The assertion of convergence is an arithmetic Cauchy assertion built from these finite comparisons by countable conjunctions and disjunctions: for every positive integer \(l\), eventually all pairs of averages differ by at most \(1/l\). Boolean operations on measurable sets, modulo null sets, agree with these countable operations. Consequently the Cauchy assertion has Boolean truth value 1.

The averages over the increasing enumeration of \(R\) and the quotients \(d_{R,n}\) have exactly the same convergence behavior. Indeed the quotient is the average over the first \(|R\cap n|\) members of \(R\); this count tends to infinity and every positive integer count occurs. In the extension, completeness of \(\mathbb R\) makes the Cauchy condition equivalent to existence of the relative density. \(\square\)

A name defined only below a particular condition can be completed to a name for a subset of \(\omega\) by assigning a fixed subset on the Boolean complement of the condition. Equivalently, for an actual subset \(S\subseteq\omega\) in the extension one can take its membership Boolean values and replace its name by the corresponding total subset name. Thus Proposition 2 covers every actual subset of \(\omega\) in every such extension.

In particular, **no random forcing extension has a single set whose relative density oscillates on every ground-model infinite-coinfinite \(R\)**. The entire ground family of such \(R\)'s is an \(\mathfrak r_{\mathrm{osc}}\)-witness in the extension.

## 4. A ground permutation with a convergent ordinary density

For each ground-model infinite-coinfinite set \(R\), fix the following permutation \(\pi_R\). Take a fixed infinite-coinfinite set \(D\subseteq\omega\) of asymptotic density 1, for example \(\omega\setminus\{2^n:n<\omega\}\). Map \(R\) to \(D\) by their increasing enumerations, and map their complements by the increasing enumerations of the complements. This defines a bijection of \(\omega\) in \(V\).

**Lemma 3.** If \(d_R(S)=a\in[0,1]\), then \(d(\pi_R[S])=a\).

**Proof.** Since \(\pi_R\) preserves the order on \(R\), the relative density of \(\pi_R[S]\) in \(D\) equals that of \(S\) in \(R\), through the increasing enumerations. Thus
\[
\frac{|\pi_R[S]\cap D\cap n|}{|D\cap n|}\longrightarrow a.
\]
Multiplying by \(|D\cap n|/n\to1\) preserves that limit, and the remaining contribution to the ordinary initial density is at most \(|n\setminus D|/n\to0\). \(\square\)

This is precisely the implication underlying Valderrama's Lemma 2.2 and Corollary 2.3, which already prove \(\mathfrak{dd}_{\{\mathrm{osc}\},\mathrm{all}}\le\mathfrak r_{\mathrm{osc}}\). Here it also provides an actual permutation in the original ground, as required by the subsidiary forcing question of Brech–Brendle–Telles.

By Proposition 2, for every new set \(S\subseteq\omega\), some \(R\in V\) yields the convergence needed in Lemma 3. Hence some ground-model permutation gives \(\pi_R[S]\) an ordinary density. If \(d(S)=\mathrm{osc}\), this changes the value from \(\mathrm{osc}\) to an element of \([0,1]\). This proves that random forcing does not add a set without ordinary density which remains without density after every ground-model permutation.

## 5. The cardinal bounds in a specific random extension

Take a ground model of ZFC+GCH and put \(\kappa=\aleph_2\). Force with the probability algebra \(\mathbb B_\kappa\) of the fair-coin product on \(2^{\kappa\times\omega}\), completed modulo null sets. Here the product sigma algebra is generated by finite-coordinate cylinders. This is the standard forcing adding \(\kappa\) random reals.

We record the usual cardinal computations and the fresh-coordinate argument explicitly.

* The forcing is ccc: a pairwise incompatible family consists of pairwise essentially disjoint positive-measure sets, and for each positive integer \(n\) at most \(n\) of them can have measure at least \(1/n\). Thus cardinals, notably \(\aleph_1\) and \(\kappa=\aleph_2\), are preserved.
* Each element of the measure algebra has a representative depending on countably many coordinates \(\alpha<\kappa\). Such a representative can be chosen in the uncompleted product sigma algebra: sets depending on countably many coordinates form a sigma algebra containing all the cylinder generators, and completion modulo null sets does not introduce new equivalence classes. It is represented by an ordinary Borel code on its countably many coordinates. By GCH, \(\kappa^{\aleph_0}=\kappa\), so the measure algebra has size at most \(\kappa\). By ccc, every name for a real is equivalent to a countable name using Boolean conditions. There are at most \(\kappa^{\aleph_0}=\kappa\) such names; there are at least \(\kappa\) distinct coordinate reals (each pair is forced distinct by the product measure). Hence \(\mathfrak c=\kappa\).
* Suppose, for a contradiction, that a family of fewer than \(\kappa\) null sets covers \(2^\omega\) in the extension. Enlarge each to a Borel null \(G_\delta\) set and take a name for an enumeration of the resulting codes by an ordinal \(\lambda<\kappa\). Work below a condition forcing that this is an enumeration by null-set codes. For each \(\xi<\lambda\), the corresponding real-code name has countable coordinate support by ccc and the preceding paragraph. The union of these supports, together with the support of the condition, is contained in a ground-model \(J\subseteq\kappa\) of size less than \(\kappa\). Take a fresh coordinate \(\alpha\in\kappa\setminus J\).

  The coordinate real at \(\alpha\) avoids each coded null set. To see the relevant independence directly, each code name is read by a measurable function of its countable coordinate support using the Boolean values of its bits. Nullity of a \(G_\delta\) code is a Borel test: represent it by a sequence of open sets, then the measures of their finite intersections decrease to zero precisely when the intersection is null. Measures of the coded open sets (and finite intersections) are Borel functions of the codes, obtained as suprema of measures of finite unions of cylinders. Membership of a real in such a coded \(G_\delta\) is also a Borel test. Thus below the given condition, for almost every value of the coordinates reading the code, its section on the independent \(\alpha\)-coordinate has measure zero. By Fubini the Boolean event of membership of the \(\alpha\)-real in that coded set, intersected with the original condition, is null. This holds separately for every \(\xi<\lambda\), so the original condition forces that the \(\alpha\)-real avoids all members of the family. This contradicts covering. Therefore \(\operatorname{cov}(\mathcal N)\ge\kappa\); the reverse inequality follows from the continuum computation and singleton null sets.

In the extension the fixed ground family \(\mathcal R_V=\{R\in V:R\subseteq\omega\text{ infinite-coinfinite}\}\) has size \(\aleph_1\), since the ground satisfies CH and cardinals are preserved. Proposition 2 gives \(\mathfrak r_{\mathrm{osc}}\le\aleph_1\), and Lemma 3 gives \(\mathfrak{dd}_{\{\mathrm{osc}\},\mathrm{all}}\le\aleph_1\) using the ground family \(\{\pi_R:R\in\mathcal R_V\}\).

For the lower bounds, the following arguments are in ZFC in any universe. For each fixed infinite \(R\), the set of \(S\in2^\omega\) such that
\[
\liminf_{n\to\infty}d_{R,n}(S)=0
\quad\text{and}\quad
\limsup_{n\to\infty}d_{R,n}(S)=1
\]
is comeager. For each positive integer \(k\ge2\) and each \(N\), the open condition that for some \(n>N\) the relative density is less than \(1/k\) is dense: starting from any finite bit assignment, assign sufficiently many subsequent members of \(R\) the value zero. The analogous open condition that it exceeds \(1-1/k\) is dense by assigning ones. Intersecting these countably many dense open sets proves the claim. Any member of this intersection is infinite-coinfinite. For any countable family of infinite \(R\)'s, another countable intersection then gives one such \(S\) simultaneously oscillating on all of them. (For the empty family any infinite-coinfinite \(S\) suffices.) Thus \(\mathfrak r_{\mathrm{osc}}\ge\aleph_1\).

Likewise the sets \(S\) of oscillating ordinary density form a comeager subset of \(2^\omega\), by the same argument with \(R=\omega\). Every permutation of the natural numbers acts as a homeomorphism of this Cantor space. For a countable permutation family, intersect that comeager set with its inverse images under all the permutations; the resulting comeager set consists of sets whose ordinary densities oscillate both initially and after each proposed permutation. Hence no countable permutation family witnesses \(\mathfrak{dd}_{\{\mathrm{osc}\},\mathrm{all}}\), and it too is at least \(\aleph_1\).

Combining the bounds proves the claimed model:
\[
\boxed{\mathfrak{dd}_{\{\mathrm{osc}\},\mathrm{all}}
=\mathfrak r_{\mathrm{osc}}=\aleph_1<\operatorname{cov}(\mathcal N)=\aleph_2=\mathfrak c.}
\]
Starting in the constructible universe gives the required GCH ground relative to consistency of ZFC. Conversely, CH and the ZFC lower bounds immediately give the queried inequalities in CH models, since \(\operatorname{cov}(\mathcal N)=\aleph_1\) there. This also proves the independence claim, not just the failure of a ZFC lower bound.

## 6. Scope and priority

The result answers negatively the inequality in each source, as a relative-consistency counterexample, and proves the failure of both proposed universal oscillation properties of random forcing. The two inequalities are linked in Valderrama's own text after Question 4.4 and in Corollary 2.3 of that preprint. The analytic subsequence lemma predates these questions; no priority is claimed for it.

Checked on 27 December 2026: the publisher's open full text of *Density cardinals* (first published September 2025) still contains Question 37. The publicly readable preprint of Valderrama contains Question 4.4. The subsequent Valderrama journal version (11 November 2026) is identified above but its full text was not available to verify changes to the question or later added results. Public exact-identifier searches, title/author searches including seminar and poster terms, the available WRS paper/answer indices, and publicly indexed pages of Hexagon and aiXiv produced no matching solution to these two particular questions in the checked results. This is not an exhaustive priority guarantee, especially for the inaccessible journal version and unindexed manuscripts.

No claim is made about the quite different remaining questions on intermediate target densities or unconditional equalities of density cardinals.
