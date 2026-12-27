# Uniform inner approximation is equivalent to finitely many extreme invariant measures

**Source.** [Approximating evalutation maps at open sets over invariant measures](https://mathoverflow.net/q/460313), MathOverflow 460313 (December 2023). For a group of homeomorphisms of a compact metrizable space \(X\), let \(\mathcal M_G(X)\) be the space of invariant Borel probability measures. The source asks when, for every open \(U\subseteq X\) and every \(\varepsilon>0\), some compact \(K\subseteq U\) satisfies
\[
         \mu(U)-\mu(K)\le\varepsilon\qquad
                              (\mu\in\mathcal M_G(X)).
         \tag{1}
\]
The author already notes the sufficient condition of finitely many extreme invariant measures, and asks for broader conditions or obstructions.

**Prior-answer check.** The original question has no posted answers or comments in the Stack Exchange API. Searches for the source, title and relevant invariant-measure terminology, together with WRS and the research repository, found no direct answer to this question. The direct LeftToSolve page was unavailable. The proof below uses classical compactness, regularity and measure singularity facts; it claims no novelty for these ingredients or for the sufficient direction already stated in the source.

## Theorem

Property (1) holds if and only if \(\mathcal M_G(X)\) has finitely many extreme points. The empty invariant-measure space is allowed, with (1) interpreted vacuously and the empty extreme-point set finite.

More quantitatively, if there are infinitely many extreme points, then
\[
       \sup_{U\ \mathrm{open}}
       \ \inf_{\substack{K\subseteq U\\K\ \mathrm{compact}}}
       \ \sup_{\mu\in\mathcal M_G(X)}(\mu(U)-\mu(K))=1.     \tag{2}
\]
Thus no uniform error bound less than \(1\) works for all open sets in this case.

### Finite direction

The invariant measures form a weak-* closed convex set inside the compact metrizable space of all Borel probability measures on \(X\), and hence are weak-* compact and metrizable. Closedness follows because invariance under a fixed homeomorphism is an equality of integrals against all continuous functions, and we intersect these closed conditions over all group elements. Assume the set is nonempty.

If its extreme points are \(\mu_1,\ldots,\mu_m\), Krein–Milman gives
\(\mathcal M_G(X)=\operatorname{conv}\{\mu_1,\ldots,\mu_m\}\), since the convex hull of a finite set is compact. For each \(i\), regularity gives compact \(K_i\subseteq U\) with \(\mu_i(U)-\mu_i(K_i)\le\varepsilon\). The finite union \(K=\bigcup_i K_i\) works for every \(\mu_i\), and linearity gives (1) for every convex combination. This is the sufficient direction already observed in the question.

### Distinct extreme measures are mutually singular

Here is a proof working for any group of homeomorphisms, without countability or amenability of the group. For two extreme invariant probabilities \(\mu,\nu\) consider their positive common part
\[
            \lambda=\tfrac12(\mu+\nu-|\mu-\nu|).
\]
By the Jordan decomposition of the finite signed measure \(\mu-\nu\), or by taking the pointwise minimum of the two densities with respect to \(\mu+\nu\), this is a positive finite Borel measure dominated by both \(\mu\) and \(\nu\). It is zero if and only if \(\mu\perp\nu\). It is invariant under every group element: pushforward by a measurable bijection with measurable inverse commutes with total variation, by uniqueness of the Jordan decomposition.

If \(s=\lambda(X)>0\), then \(s\le1\). If \(s=1\), domination and equal total mass show \(\mu=\lambda=\nu\). If \(0<s<1\), the equality
\[
             \mu=s\,(\lambda/s)+(1-s)\,((\mu-\lambda)/(1-s))
\]
writes \(\mu\) as a convex combination of invariant probabilities, and the analogous equality holds for \(\nu\). Extremality gives \(\mu=\lambda/s=\nu\). Thus distinct extreme invariant probabilities are singular.

### Infinite direction and sharp obstruction

Choose a sequence of distinct extreme invariant probabilities and pass to a weak-* convergent subsequence by compact metrizability. Denote it still by \((\mu_n)_{n\ge1}\), with limit \(\mu\in\mathcal M_G(X)\).

There exist pairwise disjoint Borel sets \(E_n\subseteq X\) with \(\mu_n(E_n)=1\). For completeness, pairwise singularity gives for each \(n\ne m\) a Borel set \(B_{n,m}\) of full \(\mu_n\)-measure and zero \(\mu_m\)-measure. Set \(F_n=\bigcap_{m\ne n}B_{n,m}\), which retains both properties with every \(m\ne n\), and put \(E_n=F_n\setminus\bigcup_{j<n}F_j\). These are disjoint and still have full respective measure.

Because the \(E_n\)'s are disjoint, \(\sum_n\mu(E_n)\le1\), so \(\mu(E_n)\to0\). Fix \(0<\delta<1/2\). By further subselection and relabelling we can arrange \(\mu(E_n)<\delta\,2^{-n-1}\) for each \(n\ge1\); weak-* convergence to \(\mu\) is retained.

By inner regularity of \(\mu_n\), choose compact \(C_n\subseteq E_n\) with \(\mu_n(C_n)>1-\delta\). Since \(\mu(C_n)\le\mu(E_n)\), outer regularity of \(\mu\) gives open \(U_n\supseteq C_n\) with \(\mu(U_n)<\delta\,2^{-n}\). Then
\[
                U=\bigcup_{n\ge1}U_n
\]
is open, \(\mu(U)\le\delta\), and \(\mu_n(U)>1-\delta\) for every \(n\).

For any compact \(K\subseteq U\), Portmanteau for the weak-* convergence gives
\[
       \limsup_n\mu_n(K)\le\mu(K)\le\mu(U)\le\delta.
\]
Therefore
\[
  \sup_{\rho\in\mathcal M_G(X)}(\rho(U)-\rho(K))
       \ \ge\ \liminf_n(\mu_n(U)-\mu_n(K))
       \ \ge\ 1-2\delta.
\]
This holds for **every** compact subset \(K\) of the same open set \(U\). Taking the infimum over \(K\), and then using arbitrarily small \(\delta>0\), proves the lower bound \(1\) in (2). Its reverse bound is automatic for probability measures. In particular (1) fails.

## An equivalent continuity formulation

For reference, in an arbitrary nonempty weak-* compact family \(\mathcal K\) of probability measures on a compact metrizable \(X\), not assumed invariant or convex, property (1) for that family is equivalent to continuity of every open-set evaluation map \(e_U:\rho\mapsto\rho(U)\) on \(\mathcal K\).

If (1) holds, choose \(K_j\subseteq U\) with uniform approximation error at most \(1/j\). The upper semicontinuous functions \(e_{K_j}\) converge uniformly on \(\mathcal K\) to \(e_U\), so \(e_U\) is upper semicontinuous; it is already lower semicontinuous by Portmanteau. Conversely, if \(e_U\) is continuous, approximate \(1_U\) monotonically by continuous functions \(0\le h_n\le1_U\), for example \(h_n(x)=\min\{1,n\,d(x,X\setminus U)\}\) when \(U\ne X\). Then \(\rho\mapsto\int h_n\,d\rho\) is continuous and increases pointwise to \(e_U\). Dini's theorem on \(\mathcal K\) gives uniform convergence. For \(0<\varepsilon<1\), choose \(n\) such that \(\rho(U)-\int h_n\,d\rho<\varepsilon/2\) uniformly, and put \(K=\{h_n\ge\varepsilon/2\}\subseteq U\). This is compact and \(\int h_n\,d\rho\le\rho(K)+\varepsilon/2\), proving (1). The cases \(U=X\) and \(\varepsilon\ge1\) are immediate.

Combining this criterion with the theorem, a nonempty weak-* compact invariant-probability space has all open evaluations continuous exactly when it is a finite-dimensional simplex with finitely many extreme points (the mutually singular extreme probabilities are affinely independent). In particular there is no further infinite ergodic family satisfying the asked uniform approximation property. The condition concerns **all** open sets; a restricted basis of open sets with universally null boundaries is a different and strictly weaker problem: the trivial action on Cantor space has a clopen basis but infinitely many Dirac extreme probabilities.

**Independent review (28 December 2026).** Source by J G, posted 2023-12-13, exact source body verified with Stack Exchange API. Independently checked the Jordan common-part argument, disjoint Borel representatives, weak-* limit construction, Portmanteau and Dini argument. Direct Hexagon searches for `460313`, `invariant measures uniform inner approximation` and `extreme invariant measures` returned no matching works. LTS unavailable; no exhaustive priority claim. AI-reviewed paper proof, not Lean-checked or human peer-reviewed.
