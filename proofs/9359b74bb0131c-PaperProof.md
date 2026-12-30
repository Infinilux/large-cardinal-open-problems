# The proposed global-superstrongness characterization of outward largeness fails

**Candidate negative answer to the first question in Holy–Lücke–Müller, Question 7.3.** Peter Holy, Philipp Lücke and Sandra Müller, *Outward compactness*, accepted for publication in the Israel Journal of Mathematics (2025 author manuscript; [author publications page](https://www.math.uni-hamburg.de/personen/luecke/publications.html)), [arXiv:2402.15788v2, Question 7.3, p.31](https://arxiv.org/pdf/2402.15788v2#page=31), also [latest author PDF, p.31](https://www.math.uni-hamburg.de/personen/luecke/publications/outward.pdf#page=31). There are two separate questions in the paragraph numbered 7.3. We answer the first, whether the stated biconditional is provable in ZFC, negatively relative to the consistency of a globally superstrong cardinal. We do not decide the second, whether the first such outward-large cardinal can be singular.

## 1. Statement

Let \(\Psi_{\rm gss}\) be precisely the authors' proposed measure of closeness, requiring suitability of \((N,M,\mu,\nu,\rho)\) and \(N\cap V_\nu\subseteq M\). Let

\[
 T=\mathrm{ZFC}+\text{“there exists a globally superstrong cardinal”.}
\]

Assume \(T\) is consistent. Then it is consistent that a globally superstrong cardinal \(\mu\) exists, but its successor cardinal \(\mu^+\) is **not** \(\Psi_{\rm gss}\)-large. In fact

\[
 T+\neg\operatorname{Con}(T)\ \vdash\ 
 \forall\kappa\, (\kappa\text{ is }\Psi_{\rm gss}\text{-large}\ \longleftrightarrow\ \kappa\text{ is globally superstrong}).             \tag{1}
\]

Thus the outward-largeness notion in the question is not necessarily upward closed, even in a universe with a globally superstrong cardinal. The proposed equivalence with the existence of a globally superstrong cardinal **less than or equal to** the tested cardinal is not provable in ZFC, assuming the displayed consistency premise. The failure is in that proposed implication from a *smaller* globally superstrong cardinal. The opposite implication, from outward largeness to existence of a globally superstrong cardinal at or below, is not asserted false.

If there is a transitive rank model \(V_\alpha\models T\), there is also a transitive rank-model counterexample to the proposed biconditional. This is an optional stronger hypothesis for obtaining a well-founded countermodel; the basic relative consistency above requires only \(\operatorname{Con}(T)\).

## 2. The consistency obstacle

Recall that \(\kappa\) is globally superstrong if for every ordinal \(\lambda>\kappa\) there is an elementary embedding \(j:V\to M\), where \(M\) is a transitive inner model, \(\operatorname{crit}(j)=\kappa\), \(j(\kappa)>\lambda\), and \(V_{j(\kappa)}\subseteq M\). This is first-order expressible using the appropriate set extenders; specifically, Cai–Tsaprounis, *On strengthenings of superstrong cardinals*, New York J. Math. **25** (2019), 174–194, [Definition 3.1 and p.186](https://nyjm.albany.edu/j/2019/25-9p.pdf#page=13), note that superstrongness above a fixed target bound is \(\Sigma_2\)-expressible, and global superstrongness is \(\Pi_3\)-expressible. In particular \(T\) is a recursive first-order theory with a fixed additional large-cardinal sentence.

We use the following precise consequence of Cai–Tsaprounis, [Theorem 3.8, pp.188–189](https://nyjm.albany.edu/j/2019/25-9p.pdf#page=15):

> If a cardinal \(\gamma\) is \((\gamma+1)\)-extendible (in their convention, there is an elementary embedding \(e:V_{\gamma+1}\to V_\theta\) with critical point \(\gamma\) and \(e(\gamma)>\gamma+1\)), then there is a normal measure on \(\gamma\) concentrating on cardinals which are \(C^{(n)}\)-globally superstrong in \(V_\gamma\), for each fixed finite \(n\). In particular, \(V_\gamma\models T\).

Only the fixed instance \(n=1\) is needed: this implies ordinary global superstrongness internally, the normal measure is proper, and \(\gamma\) is inaccessible, so \(V_\gamma\) is a model of ZFC (the standard uniform set-satisfaction statement for inaccessible ranks, not merely an assertion for each externally listed axiom). This gives the following ZFC implication, using ordinary arithmetized soundness of a set model:

\[
 \exists\gamma\, (\gamma\text{ is }(\gamma+1)\text{-extendible})\quad\Longrightarrow\quad \operatorname{Con}(T).       \tag{2}
\]

No claim that the internally globally superstrong cardinal of \(V_\gamma\) is globally superstrong in the ambient universe is required. Nor is full extendibility, or the differently used notion of “1-extendibility,” assumed in (2). The exact local rank-segment hypothesis of their Theorem 3.8 suffices.

## 3. A local consequence of the precise outward-largeness definition

The authors' Lemma 2.5 ([arXiv pp.7–8](https://arxiv.org/pdf/2402.15788v2#page=7)) translates \(\Psi\)-largeness to existence of actual inner-model embeddings. For the particular measure \(\Psi_{\rm gss}\), if \(\kappa\) is \(\Psi_{\rm gss}\)-large, this gives, for arbitrarily large ordinal bounds \(\lambda>\kappa\), an elementary embedding

\[
 j:V\longrightarrow M,\qquad j(\kappa)>\lambda,\qquad V_{j(\kappa)}\subseteq M.             \tag{3}
\]

Indeed the third and fourth ordinal slots of the translated measure are \(\lambda,j(\kappa)\), respectively. The condition \(V_\vartheta\cap V_{j(\kappa)}\subseteq M\cap V_\vartheta\) for all limit \(\vartheta>j(\eta)\), where \(\eta>\kappa\) is the chosen limit parameter, is precisely the stated rank inclusion. It is the fourth slot, *not* the critical point of \(j\), that controls the required rank inclusion. This distinction is the mechanism behind the result.

Let \(\gamma=\operatorname{crit}(j)\) for any witness (3). Necessarily \(\gamma\leq\kappa\), since otherwise \(j\) would fix \(\kappa\). The critical point is a measurable cardinal, as witnessed by the usual derived normal measure, so it is inaccessible. If \(\gamma<\kappa\), then

\[
  j(\gamma)+1\leq j(\kappa),\qquad V_{j(\gamma)+1}\subseteq M.
\]

As \(M\) is transitive, it computes \(V_{j(\gamma)+1}\) exactly. By restricting \(j\), we get an actual set elementary embedding

\[
 j\restriction V_{\gamma+1}: V_{\gamma+1}\longrightarrow V_{j(\gamma)+1}
\]

with critical point \(\gamma\). Moreover \(j(\gamma)>\gamma+1\), because it is an inaccessible cardinal of \(M\) strictly above \(\gamma\) and hence is a limit ordinal. Thus \(\gamma\) meets the precise \((\gamma+1)\)-extendibility hypothesis of (2).

This argument in particular has a direct formulation in terms of set extenders, using the form of Lemma 2.5 proved by deriving extenders from the authors' set-sized witnesses. It yields in ZFC the implication that a \(\Psi_{\rm gss}\)-large cardinal with a witness (3) having strictly smaller critical point implies \(\operatorname{Con}(T)\). Also, if \(\kappa\) has no \((\gamma+1)\)-extendible \(\gamma<\kappa\), every witness (3) must have critical point \(\kappa\), and arbitrarily large witnesses therefore establish global superstrongness of \(\kappa\) itself. Conversely the authors already observe that a globally superstrong \(\kappa\) is \(\Psi_{\rm gss}\)-large (equivalently substitute its superstrong witnesses into Lemma 2.5).

Consequently, in any model of ZFC with \(\neg\operatorname{Con}(T)\), by (2) no smaller \((\gamma+1)\)-extendible cardinal exists. This proves (1), even without assuming existence of a globally superstrong cardinal for the equivalence there. In particular, **no successor cardinal is \(\Psi_{\rm gss}\)-large in such a model**, since global superstrongness entails measurability and hence inaccessibility. Equivalently, every witness at a successor would necessarily have had a strictly smaller critical point, giving the contradiction directly.

## 4. The relative counterexample

By Gödel's second incompleteness theorem, if the recursive theory \(T\) is consistent, it cannot prove its own usual arithmetized consistency statement. By classical logic and the deduction theorem, \(T+\neg\operatorname{Con}(T)\) is then consistent. In such a model let \(\mu\) be any globally superstrong cardinal guaranteed by \(T\). The proposed right-hand side of the original biconditional holds at \(\kappa=\mu^+\), because \(\mu<\kappa\). However the left-hand side fails by (1), because the successor cardinal \(\mu^+\) is not globally superstrong. It follows that the proposed biconditional is not a theorem of ZFC, assuming \(\operatorname{Con}(T)\).

We emphasize that the consistency argument alone may give a nonstandard model (in particular, its statement \(\neg\operatorname{Con}(T)\) need not be true about the standard natural numbers). This is already sufficient for the question of provability in ZFC. The consistency premise is precisely the natural large-cardinal hypothesis relevant to the proposed biconditional; no additional rank-into-rank or forcing hypothesis is used for this relative counterexample.

For the separate well-founded version, suppose some actual rank segment is a transitive model of \(T\), and choose the least ordinal \(\alpha\) with \(V_\alpha\models T\). If this model contained a \((\gamma+1)\)-extendible cardinal \(\gamma\), then its application of the fixed instance of Cai–Tsaprounis Theorem 3.8 would give \((V_\gamma)^{V_\alpha}\models T\). Because the ambient rank segment is transitive and satisfies ZFC, \((V_\gamma)^{V_\alpha}=V_\gamma\) for \(\gamma<\alpha\), and set satisfaction for every standard formula of \(T\) is absolute. This contradicts minimality of \(\alpha\). Therefore in this transitive rank model there is no \((\gamma+1)\)-extendible cardinal, and the argument of section 3 again makes \(\Psi_{\rm gss}\)-largeness coincide with global superstrongness itself. At the successor of any of its globally superstrong cardinals the proposed biconditional fails, giving the advertised well-founded countermodel under the additional rank-model premise.

## 5. Scope and provenance

The result gives a negative answer to the **first** formally printed question in Q7.3 (whether the displayed biconditional is provable). It does not claim that the other direction is disproved, does not classify all \(\Psi_{\rm gss}\)-large cardinals in general, and does not resolve the separate singular-minimum question. Its new conclusion about the proposed measure comes from combining the exact rank-inclusion clause of the original measure (via their Lemma 2.5) with the local extendibility consistency obstruction of Cai–Tsaprounis Theorem 3.8 and standard incompleteness. Both mathematical ingredients are explicitly credited; no novelty is attributed to them individually.

Bounded prior checks: the accessible accepted author manuscript, still Q7.3 on page 31, and arXiv v2 were checked; both contain the original question. The authors' current publication pages list this work as accepted. Exact searches for the Q7.3 global-superstrongness characterization, successor failure, and consistency-theoretic obstruction yielded the original question, the cited Cai–Tsaprounis background, and no located matching published or preprint answer. Latest repository main tree `e51129cc8cae28dde466f357d116ce99dc7379d2` had only `problems/outward-compactness/paper/FormalStrongCompactnessMeasure.md` for Q7.4, no Q7.3 or global-superstrongness result. Three direct Hexagon searches (`outward compactness Question 7.3`, `globally superstrong outward nonmonotone`, `Psi gss large globally superstrong successor`) each returned HTTP 200 and zero matching works. A bounded search is not a guarantee of worldwide priority. This candidate proof is not Lean-verified or externally refereed.
