# Consistent failure of the remaining supercompact Galvin property at cofinality κ

**Source:** Tom Benhamou and Ben-Zion Weltsch, *Supercompact measures and the Galvin property*, [arXiv:2510.07669](https://arxiv.org/abs/2510.07669), Question 2.19 in §2.4 of arXiv v1 ([PDF](https://arxiv.org/pdf/2510.07669v1#page=11)), renumbered **Question 3.19** in the published *Journal of Symbolic Logic* article ([full text](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/supercompact-measures-and-the-galvin-property/5361A49C5CB8C0042FCDE84CC529476B), [DOI:10.1017/jsl.2026.10216](https://doi.org/10.1017/jsl.2026.10216)). The mathematical wording of the two questions is unchanged.

**Scope (historical, corrected by §7):** A negative answer, relative to a supercompact cardinal, to the first of the two independently phrased questions in Question 2.19, namely whether the Galvin property in question must hold. The construction retains the surrounding arithmetic assumption \(2^{<\lambda}=\lambda\), and uses \(\lambda>\kappa\) of cofinality \(\kappa\). It shows failure for **every** normal fine ultrafilter on the indicated \(P_\kappa(\lambda)\), not merely for a specially chosen measure. The converse question asking whether the property must fail is not answered here; in particular, independence is not established by this note.

## 1. Formulation

For a filter \(U\) on a set \(D\) and cardinals \(\mu\leq\nu\), write \(\mathrm{Gal}(U,\mu,\nu)\) if, for every sequence \(\langle B_\alpha:\alpha<\nu\rangle\) in \(U\), some \(I\in[\nu]^\mu\) satisfies \(\bigcap_{\alpha\in I}B_\alpha\in U\). A normal fine ultrafilter on \(P_\kappa(\lambda)=[\lambda]^{<\kappa}\) here is a \(\kappa\)-complete supercompactness measure.

Benhamou–Weltsch ask whether, when \(\operatorname{cf}(\lambda)=\kappa\) and \(U\) is such a measure, \(\mathrm{Gal}(U,2^\kappa,2^\lambda)\) must hold, or must fail. In the surrounding discussion \(2^{<\lambda}=\lambda\); their Theorem 2.18 proves failure for \((2^\kappa)^+\) in the first slot, and the preceding theorem gives a positive result for \(\kappa\) in the first slot. In the published version these are Theorems 3.18 and 3.16, respectively. The following settles the first alternative negatively, with the same strong-limit arithmetic regime.

**Theorem.** Relative to a supercompact cardinal, it is consistent that there is a supercompact \(\kappa\) with successor continuum value \(2^\kappa\), and that for every singular strong limit cardinal \(\lambda>2^\kappa\) with \(\operatorname{cf}(\lambda)=\kappa\), and every normal fine \(U\) on \(P_\kappa(\lambda)\), one has
\[
\neg\mathrm{Gal}(U,2^\kappa,2^\lambda).
\]
Such \(\lambda\)'s exist; in fact the class of them is unbounded. The main new ingredient in this application is a scale combined with an obstruction to long eventual-domination chains in a Cohen extension.

## 2. A Cohen obstruction

For functions on \(\kappa\) taking ordinal values, \(f<^*g\) means that some \(\xi_0<\kappa\) satisfies \(f(\xi)<g(\xi)\) for every \(\xi\in[\xi_0,\kappa)\).

**Lemma 1.** Suppose in a ground model \(K\) that \(\kappa\) is regular uncountable, \(\kappa^{<\kappa}=\kappa\). Put \(\tau=(2^\kappa)^K\) and \(\theta=\tau^+\), and force with \(\mathbb P=\mathrm{Add}(\kappa,\theta)\), whose conditions are partial functions from \(\theta\times\kappa\) to \(2\) of size \(<\kappa\), ordered by extension. In \(K[G]\),
\[
2^\kappa=\theta,\qquad
\text{there is no strictly }<^*\text{-increasing sequence in }{}^\kappa\kappa
\text{ of length }\theta.
\]

**Proof.** The forcing is \(<\kappa\)-closed and \(\kappa^+\)-cc, the latter by the standard \(\Delta\)-system argument using \(\kappa^{<\kappa}=\kappa\). It preserves cardinals. There are \(\theta\) distinct generic subsets of \(\kappa\), and the number of nice names for subsets of \(\kappa\) is at most \(\theta^\kappa=\theta\) in \(K\). Indeed each name consists of \(\kappa\) many antichains of size at most \(\kappa\); also \(\theta^\kappa=\theta\) because \(\operatorname{cf}(\theta)>\kappa\) and \(\tau^\kappa=\tau\). This establishes the cardinal arithmetic claim.

Suppose toward a contradiction that some \(p\in\mathbb P\) forces a sequence \(\langle\dot h_\xi:\xi<\theta\rangle\) of elements of \({}^\kappa\kappa\) which is strictly \(<^*\)-increasing. We can use for each \(\dot h_\xi\) a name supported on a set \(S_\xi\subseteq\theta\) of size at most \(\kappa\), enlarging it to contain the first-coordinate support of \(p\). To do this, for each argument of the function choose a maximal antichain (below \(p\)) deciding its ordinal value; each antichain has size \(\leq\kappa\), and each condition has size \(<\kappa\). One may make the function name total outside \(p\) by assigning a fixed default value on conditions incompatible with \(p\). The resulting nice names are determined by at most \(\kappa\) many conditions altogether and their chosen values.

Here is the generalized \(\Delta\)-system argument for this particular family. There is a club \(E\subseteq\theta\) such that if \(\delta\in E\), then \(S_\xi\subseteq\delta\) for every \(\xi<\delta\). On the stationary set \(E\cap\operatorname{cof}(\kappa^+)\), the set \(S_\delta\cap\delta\) has size at most \(\kappa\), hence is bounded in \(\delta\). Pressing down gives a fixed bound \(\eta<\theta\) for these intersections on a stationary subfamily. There are at most \(\tau<\theta\) possible intersections lying below \(\eta\), because \(\tau^\kappa=\tau\). By the \(\theta\)-completeness of the nonstationary ideal on \(\theta\), there is a stationary subfamily on which \(S_\delta\cap\delta=R\) is constant. For two members \(\delta<\varepsilon\) of this subfamily, \(S_\delta\subseteq\varepsilon\), so \(S_\delta\cap S_\varepsilon=R\). Thus we obtain \(\theta\) many supports forming a \(\Delta\)-system. The root includes the support of \(p\). This argument also handles repeated supports.

Thin further so every petal \(S_\xi\setminus R\) has the same cardinality \(\leq\kappa\). Relabel each petal by the same fixed indexing set of that cardinality, keeping each member of \(R\) fixed. The resulting local forcing has size \(\leq\kappa\), because its first-coordinate set has size \(\leq\kappa\) and all conditions have size \(<\kappa\). Consequently there are at most \(2^\kappa=\tau\) possible relabeled nice-name tables. By regularity of \(\theta\), two indices \(\xi<\zeta\) in the thinned family have exactly the same table. The permutation of the first coordinates of \(\theta\times\kappa\) swapping their petals according to the relabelings and fixing all other coordinates (in particular \(R\)) induces an involutive automorphism of \(\mathbb P\). It fixes \(p\) and exchanges the two function names, preserving the ordinals in their values. Thus, from
\[
p\Vdash\dot h_\xi<^*\dot h_\zeta
\]
we obtain \(p\Vdash\dot h_\zeta<^*\dot h_\xi\) by applying the automorphism. This contradicts asymmetry of strict eventual domination. \(\square\)

This is a name-symmetry argument, not merely a bound on the continuum or on a cofinality of a product. It excludes all such chains of length \(\theta\), including ones that are not cofinal in \({}^\kappa\kappa\).

## 3. The normal-measure slalom family

We reproduce the standard ingredient of Benhamou–Weltsch Theorems 2.6 and 2.18, using a direct short proof of the required soundness in the present cardinal-arithmetic situation.

**Lemma 2.** Let \(\lambda>\kappa\), \(\operatorname{cf}(\lambda)=\kappa\), and \(2^{<\lambda}=\lambda\). Let \(U\) be any normal fine ultrafilter on \(P_\kappa(\lambda)\). There are families \(\mathcal A_x\subseteq\mathcal P(\sup x)\) for \(x\in P_\kappa(\lambda)\), with \(|\mathcal A_x|<\kappa\), such that, for every \(Y\subseteq\lambda\),
\[
B_Y=\{x\in P_\kappa(\lambda):Y\cap\sup x\in\mathcal A_x\}\in U.
\]

**Proof.** Take the ultrapower \(j=j_U:V\to M\). Its normal fine seed is \(s=j``\lambda=[x\mapsto x]_U\); the target is closed under \(\lambda\)-sequences and \(\lambda<j(\kappa)\). Let \(\lambda^*=\sup s\), so that \(\lambda^*=[x\mapsto\sup x]_U\). The domain points have bounded supremum because \(|x|<\kappa=\operatorname{cf}(\lambda)\).

We need
\[
\mathcal A=\{j(Y)\cap\lambda^*:Y\subseteq\lambda\}\in M,
\qquad M\models|\mathcal A|<j(\kappa).
\]
This is precisely the bounded-powerset soundness used by the authors (Goldberg's *Ultrapower Axiom*, Lemma 4.3.4). Here is a direct verification. The collection \(P_{\rm bd}(\lambda)=\bigcup_{\eta<\lambda}\mathcal P(\eta)\) has size \(\lambda\) by the arithmetic assumption. Fix a bijection \(e:\lambda\longrightarrow P_{\rm bd}(\lambda)\), which belongs to \(M\) by \(\lambda\)-sequence closure and the fact that all bounded subsets of \(\lambda\) belong to \(M\). The increasing enumeration \(\pi:\lambda\longrightarrow s\) belongs to \(M\) and equals \(j\restriction\lambda\). For every bounded \(Z\subseteq\lambda\),
\[
j(Z)=j(e)(\pi(e^{-1}(Z))).
\]
The right side is a computation in \(M\) using the parameters \(j(e),\pi,e\). Thus in \(M\) one can compute \(j(Y)\cap\lambda^*\) for each \(Y\subseteq\lambda\) as
\[
\bigcup_{\eta<\lambda} j(Y\cap\eta).
\]
The equality holds because the ordinals \(j(\eta)\) are cofinal in \(\lambda^*\). In addition, \(\mathcal P(\lambda)^M=\mathcal P(\lambda)^V\), by the same closure. Replacement in \(M\) now gives the entire set \(\mathcal A\). Its size in \(M\) is at most \((2^\lambda)^M<j(\kappa)\) since \(M\) sees \(j(\kappa)\) as a measurable cardinal, hence a strong limit, and sees \(\lambda<j(\kappa)\).

Choose a representing function \(x\mapsto\mathcal A_x\) for \(\mathcal A\). Łoś's theorem gives \(\mathcal A_x\subseteq\mathcal P(\sup x)\) and \(|\mathcal A_x|<\kappa\) on a measure-one set; modify the remaining values to the empty family. Then for every \(Y\subseteq\lambda\), the element \(j(Y)\cap\lambda^*\) belongs to \(\mathcal A\) by its definition. A further application of Łoś gives \(B_Y\in U\). \(\square\)

This proof works directly over the normal fine measure and avoids changing to a Rudin–Keisler-equivalent measure on \(\lambda\).

## 4. Transfer from a long scale

**Lemma 3.** Suppose \(\lambda>\kappa\), \(\operatorname{cf}(\lambda)=\kappa\), \(2^{<\lambda}=\lambda\), and \(2^\lambda=\lambda^+\). Write \(\theta=2^\kappa\). If there is no strictly \(<^*\)-increasing sequence in \({}^\kappa\kappa\) of length \(\theta\), then every normal fine ultrafilter on \(P_\kappa(\lambda)\) fails \(\mathrm{Gal}(U,\theta,2^\lambda)\).

**Proof.** Choose regular cardinals \(\lambda_i<\lambda\) and cardinals \(\nu_i<\lambda_i\), each sequence increasing and cofinal in \(\lambda\) for \(i<\kappa\). We need only a strictly \(<^*\)-increasing family \(\langle f_\alpha:\alpha<\lambda^+\rangle\) in \(\prod_{i<\kappa}\lambda_i\). This follows from the usual scale theorem but does not require the cofinality component of that theorem or any pcf machinery: construct it directly by recursion. At stage \(\alpha<\lambda^+\), choose an injection \(e_\alpha:\alpha\to\lambda\). For each \(i<\kappa\) put
\[
f_\alpha(i)=\sup\{f_\beta(i)+1:\beta<\alpha,\ e_\alpha(\beta)<\nu_i\}.
\]
Take the supremum of the empty set to be zero. Since at most \(\nu_i<\lambda_i\) functions occur here and \(\lambda_i\) is regular, this is below \(\lambda_i\). For each fixed \(\beta<\alpha\), eventually \(e_\alpha(\beta)<\nu_i\), so \(f_\beta<^*f_\alpha\). The preceding recursion establishes the required chain of length \(\lambda^+\). For each coordinate index \(i<\kappa\), choose an injection \(c_i:\lambda_i\to\lambda\) whose range is bounded in \(\lambda\), with these ranges pairwise disjoint. Such injections can be obtained by placing the values for each successive coordinate in disjoint ordinal intervals of lengths \(\lambda_i\). Every partial sum of fewer than \(\kappa\) of these lengths has cardinality less than \(\lambda\), and the full sum has cardinality \(\lambda\); alternatively use separate intervals along any sufficiently spaced cofinal sequence in \(\lambda\). Define
\[
Y_\alpha=\{c_i(f_\alpha(i)):i<\kappa\}\subseteq\lambda.
\]
These sets are distinct. Take from Lemma 2 the sequence \(\langle B_{Y_\alpha}:\alpha<\lambda^+\rangle\) of \(U\)-sets. Its length is \(2^\lambda\).

Suppose that for some \(I\subseteq\lambda^+\) with \(|I|=\theta\),
\[
B=\bigcap_{\alpha\in I} B_{Y_\alpha}\in U.
\]
By fineness, for each \(\eta<\lambda\) there is an \(x\in B\) with \(\sup x>\eta\): intersect \(B\) with a fine-measure set requiring that \(x\) contain a fixed ordinal bigger than \(\eta\). Fix \(i<\kappa\), and choose one such \(x\) with supremum strictly greater than the bound of the entire range of \(c_i\). Then all the traces \(Y_\alpha\cap\sup x\), \(\alpha\in I\), belong to \(\mathcal A_x\), a set of size less than \(\kappa\). Distinct values \(f_\alpha(i)\) give distinct traces because the complete coding interval for coordinate \(i\) lies below \(\sup x\) and codes from the other coordinates do not intersect it. Therefore
\[
D_i=\{f_\alpha(i):\alpha\in I\}\quad\text{has cardinality }<\kappa.
\]
This conclusion holds for every \(i<\kappa\), without needing a uniform bound below \(\kappa\).

Let \(r_i\) be the increasing order isomorphism of \(D_i\) with its order type; this order type is below the initial ordinal \(\kappa\) since \(|D_i|<\kappa\). For each \(\alpha\in I\), define
\[
h_\alpha(i)=r_i(f_\alpha(i))<\kappa\qquad(i<\kappa).
\]
Because each \(r_i\) is strictly order preserving, \(f_\alpha<^*f_\beta\) implies \(h_\alpha<^*h_\beta\) for \(\alpha,\beta\in I\). The increasing enumeration of the first \(\theta\) members of \(I\) thus gives a strictly \(<^*\)-increasing sequence in \({}^\kappa\kappa\) of length \(\theta\). This contradicts the assumption of the lemma. Hence no such \(I\) exists, proving the assertion. \(\square\)

## 5. Relative-consistency construction

Start with any model with a supercompact cardinal \(\kappa\) and perform the ordinary Laver preparation of \(\kappa\). In the resulting model \(K\), \(\kappa\) is indestructibly supercompact under \(\kappa\)-directed closed forcing and strongly inaccessible; in particular \(\kappa^{<\kappa}=\kappa\). Put \(\tau=(2^\kappa)^K\), \(\theta=(\tau^+)^K\), and force with \(\mathrm{Add}(\kappa,\theta)\) over \(K\). This is \(\kappa\)-directed closed (the union of a directed system of fewer than \(\kappa\) compatible partial functions is a condition), so Laver indestructibility preserves the full supercompactness of \(\kappa\). The forcing is also \(\kappa^+\)-cc, and Lemma 1 applies without any initial continuum assumption. In this extension \(2^\kappa=\theta=\tau^+\) and \({}^\kappa\kappa\) has no strictly eventually increasing chain of length \(\theta\). If one starts with a supercompact cardinal satisfying GCH at \(\kappa\), the ordinary size-\(\kappa\) Laver preparation preserves that instance of GCH (by counting names and preserving cardinals), and hence this concrete case yields \(2^\kappa=\kappa^{++}\). The general relative-consistency proof does not require that additional starting assumption.

In the final model, choose a singular strong limit of cofinality \(\kappa\) strictly above \(\theta\); for example, take the supremum of a strictly increasing beth sequence of length \(\kappa\) starting above \(\theta\), continuous at limit indices. Since \(\kappa\) is regular, its cofinality is exactly \(\kappa\), and the beth construction ensures it is a strong limit. It has \(2^{<\lambda}=\lambda\). Supercompactness implies strong compactness, and Solovay's theorem on SCH above a strongly compact cardinal gives \(2^\lambda=\lambda^+\) for any such singular strong limit \(\lambda\). Normal fine measures on \(P_\kappa(\lambda)\) exist by supercompactness. Apply Lemma 3 to every one of them. The reasoning is uniform for all such \(\lambda\), proving the theorem.

## 6. Attribution and exact limits of the result

- Tom Benhamou and Ben-Zion Weltsch, *Supercompact measures and the Galvin property*, [arXiv:2510.07669](https://arxiv.org/abs/2510.07669), Theorems 2.6 and 2.18 and Question 2.19; [author PDF](https://sites.math.rutgers.edu/~tb822/Ben_Tom.pdf#page=11). The slalom construction and the natural bound \((2^\kappa)^+\) are theirs (the latter proof credited by them to Goldberg).
- Gabriel Goldberg, *The Ultrapower Axiom*, [book text](https://math.berkeley.edu/~goldberg/Papers/UABook.pdf), Lemma 4.3.4 (bounded-powerset soundness). Lemma 2 gave an explicit proof of the special case needed here.
- Richard Laver, *Making the supercompactness of κ indestructible under κ-directed closed forcing*, Israel Journal of Mathematics 29 (1978), 385–388. The original preparation theorem supplies preservation through the Cohen forcing.
- Shelah’s classical scale theorem at a singular cardinal (see Shelah, *Cardinal Arithmetic*, Oxford Logic Guides 29, Oxford University Press, 1994) motivates the encoding; our proof gives the required strictly increasing family directly, without assuming cofinality of that family or any goodness of a scale.
- Robert Solovay's SCH theorem above a strongly compact cardinal (*Strongly compact cardinals and the GCH*, in *Proceedings of the Tarski Symposium*, Proc. Sympos. Pure Math. 25, AMS, 1974, 365–372) supplies \(2^\lambda=\lambda^+\).

The additional observation is to use a scale instead of an arbitrary enumeration of all subsets of \(\lambda\). A common measure-one intersection for \(2^\kappa\) many chain-coded subsets would produce a small-coordinate eventually increasing family of that exact length. The Cohen automorphism obstruction rules out this family. The first alternative of Question 2.19 therefore has a negative relative-consistency answer at the precise missing cardinal, with \(\lambda\) strong limit and without a degenerate \(\lambda=\kappa\) example.

This note does not show consistency of the positive Galvin property at \(2^\kappa\); it is a complete answer only to the first, independently phrased "must hold?" question. It does not establish the authors' independence conjecture, or claim a lower consistency-strength bound.

**Bounded literature check (29 December 2026).** The current published Cambridge text explicitly retains the problem as Question 3.19, with the independence conjecture, and the authors' university-hosted manuscripts retain the arXiv numbering 2.19. Searches combining the exact title, authors, both question numbers, and terms `Cohen`, `scale`, `eventual domination`, and `singular cofinality` returned the source, its mirrors, and related but different Galvin-property literature (e.g. failures for club filters), with no matching answer using the long-chain obstruction. Hexagon Math queries `2510.07669`, `Benhamou Weltsch Galvin`, `supercompact Galvin Cohen`, `Galvin Question 3.19`, `Galvin eventual domination`, and `supercompact Galvin scale` each returned zero indexed matches. The known ingredients are credited above; the claim is an application answering the specified alternative, not an assertion of exhaustive priority or that Cohen name symmetry and the slalom method are new in themselves.

**Independent paper audit of the original candidate (historical; novelty rating superseded by §7).** A separate reader checked the pressing-down Δ-system and name-relabeling argument, the bounded-subset soundness slalom, explicit increasing chain, and the preservation of a supercompact cardinal with the stipulated strong-limit arithmetic. No specific gap was found. Importance 4.6/5 for the first independently phrased question only, not the full independence conjecture. No Lean or external review completed.


## 7. Prior-art correction and a uniform fine-cone strengthening (2027-01-02)

A further search located a prior public candidate solution of **both** alternatives: Serafim Batzoglou, [*The Galvin Property Can Change for a Fixed Supercompact Measure*, Hexagon 2612.07517v1](https://hexagonmath.org/2612.07517v1), posted 2026-12-25, [PDF](https://hexagonmath.org/pdf/2612.07517v1). Theorem 1.1 claims relative independence from two supercompact cardinals with the same measure in both models; Corollary 6.3 claims failure at \(\kappa^+\) from one supercompact cardinal for a fixed pair, without a hypothesis on \(2^\kappa\). The manuscript reports Lean checking and partial human understanding, not independent expert verification. It predates our 29 December note. Consequently this repository note **must not be counted as the original solution of Q3.19's first question or as a still-open independence problem**. The earlier selection score 4.6 and provisional result score interval [2.90, 3.54] (K=4.3, A=4.0, I=3.6, D unassessed with range [0,2], T=3.2) are archived here, not current novelty ratings.

The prior negative proof uses a forced good scale at a chosen pair, while §§2–5 here use a single Cohen forcing at \(\kappa\) and a name-symmetry obstruction. That difference and the uniform quantification over all sufficiently high strong limits are worth retaining as a separate *scope comparison*, not a priority claim. Here is a shorter strengthening of our actual proof, using the cone coding in Batzoglou Proposition 2.2/Lemma 6.1 in place of the ultrapower soundness slalom.

**Proposition.** Assume the hypotheses of Lemma 3, with \(\theta=2^\kappa\), including the absence of a strictly eventually increasing chain of length \(\theta\) in \({}^\kappa\kappa\). There is a single family of \(2^\lambda\) **distinct** members of the normal fine filter on \(P_\kappa(\lambda)\) such that any \(\theta\) members have intersection disjoint from a singleton fine cone. In particular this one family witnesses the failure for all normal fine measures simultaneously. The construction requires no choice of a measure.

Proof. Use the strictly eventually increasing sequence \(\langle f_\alpha:\alpha<\lambda^+\rangle\) from Lemma 3, with each \(f_\alpha:\kappa\to\lambda\). Put
\[
D_\alpha=\{x\in P_\kappa(\lambda):\forall i\in x\cap\kappa,\ f_\alpha(i)\in x\}.
\]
These sets belong to the normal fine filter because each is a diagonal intersection of the singleton cones at \(f_\alpha(i)\), indexed by \(i<\kappa\), with the full domain used at the remaining indices below \(\lambda\).

Fix any \(J\subseteq\lambda^+\) of size \(\theta\). If \(\bigcap_{\alpha\in J}D_\alpha\) meets every singleton cone \(C_{\{i\}}\), \(i<\kappa\), choose \(x_i\) in that intersection containing \(i\). Then \(\{f_\alpha(i):\alpha\in J\}\subseteq x_i\) has size below \(\kappa\). Replacing the values at each coordinate by their increasing ordinal ranks below \(\kappa\) preserves strict eventual comparisons. The increasing enumeration of \(\theta\) many indices from \(J\) therefore yields a strictly eventually increasing chain of length \(\theta\) in \({}^\kappa\kappa\), contradiction. Thus one cone is disjoint from the intersection.

For distinctness, each individual \(D_\alpha\) meets every singleton cone: close the singleton under the map \(i\mapsto f_\alpha(i)\) for \(i<\kappa\) in countably many steps, leaving arguments outside \(\kappa\) unaltered. The result still has size \(<\kappa\). If one \(D_\alpha\) occurred at \(\theta\) indices, the preceding contradiction would apply to that set. Every fiber of \(\alpha\mapsto D_\alpha\) thus has size \(<\theta<\lambda\); since \(\lambda^+\) is regular, the range has exactly \(\lambda^+\) members. Keep one representative per member. This proves the proposition. \(\square\)

In the model of §5 this works for **every** singular strong limit \(\lambda>2^\kappa\) with \(\operatorname{cf}(\lambda)=\kappa\), simultaneously, without separate good-scale forcing at each \(\lambda\). The result is an alternative uniform negative construction and a strengthening of the original repository argument (one witness family in the normal fine filter, rather than an ultrafilter-dependent family). It makes no claim to supersede the prior fixed-measure independence theorem and remains unrefereed.

中文：已发现 2026-12-25 的 Hexagon 先案宣称完整相对独立性，且负向仅需一个超紧基数。原题首问不再计为本站新解；保留本稿的单次 Cohen 强迫同时覆盖全部高强极限 λ 的不同构造，补一个对所有正规细测度共同的 fine-cone 见证族。该补充不另计一个已解决开问题、不沿用旧成果分。
