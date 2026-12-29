# A cardinal-arithmetic sufficient condition for Question 4.18 of Benhamou–Thei–Weltsch

**Status:** complete proof of a substantial sufficient condition answering the question on a specified class of cardinals, not a complete classification. It is a supplement to the separate negative answer to Question 4.21, and is not counted as another fully solved original question. Paper proof, independent mathematical review passed; not Lean-verified or peer-reviewed.

## Source and statement

Tom Benhamou, Sebastiano Thei, and Ben-Zion Weltsch, *On the Intermediate Models of Strongly Compact Prikry Forcing*, [arXiv:2605.09161v2, §4, Question 4.18, p. 24](https://arxiv.org/pdf/2605.09161v2#page=24), ask for which uncountable cardinals \(\kappa\) the \((\omega,\kappa)\)-predistributive forcings form a subclass of the \((\kappa,2)\)-distributive forcings. Definition 2.1 uses the convention that \((\kappa,2)\)-distributivity means adding no binary-valued functions with domain a ground ordinal below \(\kappa\) (equivalently, no bounded subsets of \(\kappa\)). Their Corollary 4.17 establishes this inclusion under strong compactness, and their discussion says the class is less understood below a measurable cardinal; their Proposition 4.19, attributed to Andreas Lietz, gives counterexamples under Martin's Axiom at appropriate smaller cardinals. No large-cardinal hypothesis is needed for the following positive cases.

**Theorem.** In ZFC, let \(\kappa>\omega\) be a cardinal and \(P\) an \((\omega,\kappa)\)-predistributive forcing.

1. For every ordinal \(\alpha\) with \(2^{|\alpha|}<\kappa\) in the ground model, \(P\) adds no subsets of \(\alpha\).
2. If \(V[G]\) is a \(P\)-generic extension that adds a bounded subset of \(\kappa\), and \(\mu<\kappa\) is the least ground cardinal to which it adds a subset, then
   \[
   \operatorname{cf}^V(\mu)=\omega\quad\text{and}\quad (2^\mu)^V\geq\kappa.
   \]
3. Consequently, if \(2^\mu<\kappa\) for every infinite cardinal \(\mu<\kappa\) such that \(\operatorname{cf}(\mu)=\omega\), then every \((\omega,\kappa)\)-predistributive forcing is \((\kappa,2)\)-distributive. In particular the conclusion holds at **every uncountable strong limit cardinal**, regular or singular, including nonmeasurable inaccessible cardinals.

## Proof

We recall Definition 4.1: given any initial condition \(p\) and family of dense open sets of cardinality less than \(\kappa\), predistributivity gives \(q\leq p\) and countably many dense open sets \(\langle E_n:n<\omega\rangle\) below \(q\), so that each member of the original family contains at least one entire \(E_n\). We use the order convention that stronger conditions are smaller.

This property passes to a subcone below a condition \(p\). Indeed, let \(D\) be dense open in that subcone. The set \(D^*=D\cup\{r\in P:r\perp p\}\) is dense open in \(P\): one can either use an existing incompatible condition or take a common refinement with \(p\) and strengthen into \(D\). Apply the original property to these globally dense sets with an initial condition already below \(p\). Every resulting \(E_n\) consists of refinements of a condition below \(p\), so if \(E_n\subseteq D^*\), then \(E_n\subseteq D\). Thus the same countable witnessing family works in the cone. This also verifies explicitly the subcone observation following the source Definition 4.1.

### 1. Small ground power sets cannot gain new subsets

Suppose toward contradiction that \(p\) forces a name \(\dot b\) to be a binary-valued function on \(\check\alpha\) that is not in the ground set \(X=(^{\alpha}2)^V\), where \(|X|<\kappa\). For each coordinate \(\xi<\alpha\) set
\[
D_\xi=\{r\leq p:r\text{ decides }\dot b(\check\xi)\}.
\]
For each \(x\in X\) set
\[
F_x=\{r\leq p:\exists\xi<\alpha\ \ r\Vdash\dot b(\check\xi)\ne\check{x(\xi)}\}.
\]
Both kinds of sets are dense open below \(p\). For the second kind this uses the hypothesis that \(p\) forces \(\dot b\ne\check x\), and strengthening to decide an ordinal witness to the existential disagreement. The family of all \(D_\xi\) and \(F_x\) has cardinality at most \(|\alpha|+2^{|\alpha|}<\kappa\) (the finite case is trivial). By predistributivity in the subcone choose \(q\leq p\) and countably many dense open sets \(E_n\) below \(q\) refining this family in the prescribed way.

Now work entirely in the ground model. Recursively choose a decreasing sequence \(r_n\in E_n\), starting below \(q\); this is possible by density. Each coordinate \(\xi<\alpha\) is decided by at least one condition in the sequence, because some \(E_n\) is contained in \(D_\xi\). As the sequence is decreasing, any two values it decides at the same coordinate agree. It therefore defines a unique binary function \(x^*\in X\) consisting of all these coordinate decisions. The definition of \(F_{x^*}\) and the choice of the \(E_n\) require that some \(r_m\in F_{x^*}\), so \(r_m\) forces disagreement with \(x^*\) at some specific coordinate. But another condition \(r_k\) in the very same decreasing sequence decides that coordinate to be \(x^*\)'s value. The later of these two conditions is stronger than both, a contradiction. This proves (1). In particular no countable-tree absoluteness, compactness axiom, or large-cardinal hypothesis is used in this argument.

### 2. The first new subset can occur only at a ground cardinal of countable cofinality

Fix a \(P\)-generic extension introducing a new subset of some ordinal less than \(\kappa\), and take the least infinite ground cardinal \(\mu<\kappa\) with a new subset there (use a ground bijection of the original ordinal with its ground cardinality). Let \(b\in({}^{\mu}2)^{V[G]}\setminus V\). Minimality implies \(b\restriction\alpha\in V\) for every \(\alpha<\mu\). Put \(X=(^{\mu}2)^V\) and \(Y=\bigcup_{\alpha<\mu}({}^{\alpha}2)^V\). These are ground sets, so the truth lemma yields a single \(p\in G\) forcing that \(\dot b\) is a binary function on \(\check\mu\), does not belong to \(\check X\), and has all its proper initial segments in \(\check Y\). No assumption about other generics of the whole forcing is needed here.

For each \(\alpha<\mu\), let \(D_\alpha\) consist of refinements of \(p\) deciding the entire ground-valued object \(\dot b\restriction\check\alpha\). These are dense open below \(p\), by the proper-initial-segment assertion forced by \(p\). There are only \(\mu<\kappa\) of them. Apply predistributivity to get \(q\leq p\) and dense open sets \(E_n\) below \(q\), and put \(A_n=\{\alpha<\mu:E_n\subseteq D_\alpha\}\). The \(A_n\)'s are ground sets and cover \(\mu\).

If \(\operatorname{cf}^V(\mu)>\omega\), at least one \(A_n\) is unbounded in \(\mu\) in the ground model. Choose any \(r\in E_n\). It decides \(\dot b\restriction\alpha\) for every \(\alpha\in A_n\), with each decision a ground initial segment. The decisions are mutually coherent since they are all forced by \(r\), and their union is a ground binary function of length \(\mu\), to which \(r\) forces \(\dot b\) to be equal. This contradicts \(r\leq p\). Hence \(\operatorname{cf}^V(\mu)=\omega\). By (1), necessarily \((2^\mu)^V\geq\kappa\). This proves (2), and taking its contrapositive gives the stated sufficient condition (3). \(\square\)

Neither proof assumes that \(\kappa\) is regular or that it carries a measure. It also does not confuse binary distributivity with the preservation of ordinal-valued functions of length less than \(\kappa\). The sharper necessary condition in part (2) may be used even at some successors. Under GCH, if a counterexample occurs at some \(\kappa\), then necessarily \(\kappa=\mu^+\) for a countable-cofinality ground cardinal \(\mu\): indeed \(2^\mu=\mu^+\), and \(\mu<\kappa\leq2^\mu\) forces equality with \(\mu^+\). This is only a necessary condition for a counterexample, not a construction of one in that case.

In particular the answer at the fixed cardinal \(\kappa=\omega_2\) is **independent of ZFC**, relative to its consistency. Under CH the only infinite countable-cofinality cardinal below \(\omega_2\) is \(\omega\), and \(2^\omega=\omega_1<\omega_2\), so part (3) gives the inclusion. In a model of \(MA_{\omega_1}\) (for example the standard model of Martin's Axiom with continuum \(\omega_2\)), source Proposition 4.19, with \(\kappa=\omega_2\), says that Cohen forcing \(\operatorname{Add}(\omega,1)\) is \((\omega,\omega_2)\)-predistributive, although its new real witnesses failure of \((\omega_2,2)\)-distributivity. Both CH and this instance of Martin's Axiom have the standard relative consistency over ZFC (see also source citation [Kun80]). This uses the source's negative consistency direction and the new positive CH direction. The classification for all other \(\kappa\) remains open here.

## Attribution and bounded prior audit

The subcone observation and countably many uniform dense refinements are precisely from the source's Definition 4.1; the source's Proposition 4.4 is related to our second argument but concerns uncountable regular families. Our first proof uses a family containing, in addition to the coordinate decisions, explicit disagreement-witness sets for *every old binary function*; its size is controlled by the power-set hypothesis. An earlier private approach used the source's Proposition 4.30 and countable-branch absoluteness; the direct descending-sequence proof here is the simplification suggested in independent internal review. It is not claimed that the individual forcing tools are new.

As of 29 December 2026 v2 is the latest arXiv version. Searches combining `predistributive`, `strong limit`, `Question 4.18`, `Goldberg`, and no-bounded-subset formulations returned the source and works on strongly compact or ordinary Prikry-type forcings, but no statement of the above cardinal-arithmetic theorem. Direct Hexagon queries for `2605.09161` and `predistributive` returned HTTP 200 with zero results. The search is bounded and does not certify mathematical priority. This note explicitly does not claim to solve every case asked in Question 4.18.

Independent review checked the exact source Definition 4.1, Q4.18 and Proposition 4.19, cone inheritance, truth-lemma application and all cardinal arithmetic. This is a sufficient condition for the broad question, plus independence at ω₂; the general classification remains open.
