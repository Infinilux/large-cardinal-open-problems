# A CH counterexample to countable generation of the invariant σ-algebra implying periodicity

**Source:** MathOverflow [question 421790](https://mathoverflow.net/questions/421790/for-measure-preserving-systems-is-countable-generatability-of-the-invariant-s), posted May 2022. The question considers a second countable Hausdorff space $X$, a Borel map $T:X\to X$, a $T$-invariant Borel probability measure, and the **exact** invariant σ-algebra
\[
\mathcal I=\{A\in\mathcal B(X):T^{-1}A=A\}.
\]
It asks whether the existence of a full-measure set $\widetilde X$ on which the trace $\mathcal I[\widetilde X]$ is countably generated implies that almost every point is periodic (the reverse direction and the standard Borel case are known in the question).

**Result:** In ZFC + CH, the implication is false even when $X$ is a subspace of a compact metrizable space and $T$ is a homeomorphism of $X$. The invariant Borel σ-algebra on **all** of $X$ is countably generated, and no point is periodic. Thus the implication in the indicated generality is not provable in ZFC, assuming ZFC is consistent. This is a conditional counterexample, not an unconditional construction in ZFC or a proof of independence.

## 1. A selection lemma under CH

Write $Y=2^{\mathbb N}$ and $Z=2^{\mathbb Z}$, with their usual independent fair-coin product measures $\nu$ and $\lambda$. Let $S$ be the bilateral shift on $Z$. This is a measure-preserving homeomorphism, ergodic for $\lambda$, with a countable set of periodic points of measure zero. (Ergodicity follows from mixing: two cylinder sets depend on disjoint coordinate sets after a sufficiently large translate; approximation in measure by the cylinder algebra gives mixing for all Borel sets.)

For a Borel set $N\subseteq Y\times Z$, denote its vertical section at $y$ by $N_y$. Say that $N$ is *sectionwise null* if $\lambda(N_y)=0$ for every $y\in Y$. By CH, list the points of $Y$ as $(y_\alpha)_{\alpha<\omega_1}$, without repetitions, and list all sectionwise null Borel subsets of $Y\times Z$ as $(N_\alpha)_{\alpha<\omega_1}$ (repetitions permitted). The latter family has cardinal at most $2^{\aleph_0}$ because the ambient space is second countable metrizable, so its Borel sets admit countable codes.

For each $\alpha<\omega_1$ choose $z_\alpha\in Z$ outside both the periodic points and
\[
\bigcup_{\beta\leq\alpha}\bigcup_{n\in\mathbb Z} S^{-n}\big((N_\beta)_{y_\alpha}\big).
\]
This is possible: each $\alpha$ is countable, each indicated section is null, and $S$ preserves $\lambda$, so the union plus periodic points is null.

Let
\[
X=\{(y_\alpha,S^n z_\alpha):\alpha<\omega_1,\ n\in\mathbb Z\}\subseteq Y\times Z.
\]
In particular, each section $X_y$ is one nonempty, nonperiodic bilateral orbit. If $N=N_\beta$ is sectionwise null Borel, then for every $\alpha\geq\beta$, the entire orbit $X_{y_\alpha}$ misses $N_{y_\alpha}$. Consequently:

**(P)** For every sectionwise null Borel set $N$, the set $\{y:X_y\cap N_y\neq\varnothing\}$ is countable.

We next prove a useful dual assertion.

**(H)** For every Borel $C\subseteq Y\times Z$, there are at most countably many $y$ such that $\lambda(C_y)>0$ but $X_y\cap C_y=\varnothing$.

Indeed, $D=\{y:\lambda(C_y)>0\}$ is Borel by the standard section-integration theorem (the class for which the section measure is Borel is a monotone class containing the Borel rectangles). Define
\[
N=(D\times Z)\setminus\bigcup_{n\in\mathbb Z}(\mathrm{id}_Y\times S)^{-n}C.
\]
This is Borel and sectionwise null. Outside $D$ its sections are empty. For $y\in D$, the union $\bigcup_n S^{-n}(C_y)$ is invariant under $S$ and has positive measure, so it is conull by ergodicity. Now if $y\in D$ but $X_y$ misses $C_y$, its entire orbit misses every translate $S^{-n}(C_y)$, and thus $X_y\subseteq N_y$. Property (P) proves (H).

## 2. The probability measure on the nonstandard Borel subspace

Give $X$ the subspace topology inherited from $Y\times Z$. It is second countable and Hausdorff, and its Borel sets are precisely the traces $C\cap X$ for ambient Borel sets $C$; this follows by taking trace on the whole Borel σ-algebra and noting that trace commutes with complements and countable unions.

Every ambient Borel set $C$ of positive product measure $(\nu\times\lambda)(C)$ meets $X$: by Fubini, $\{y:\lambda(C_y)>0\}$ has positive $\nu$-measure, hence is uncountable, and (H) says all but countably many such fibers are hit by $X$. Equivalently, every ambient Borel set disjoint from $X$ has product measure zero.

Therefore define
\[
\mu(C\cap X)=(\nu\times\lambda)(C),\qquad C\in\mathcal B(Y\times Z).
\]
This is well-defined because two Borel representatives of the same trace differ only on a Borel set disjoint from $X$. To see countable additivity on pairwise disjoint traces $C_i\cap X$, replace each $C_i$ by the ambient Borel set $C_i\setminus\bigcup_{j<i}C_j$. This has the same trace, hence the same product measure, and the new representatives are pairwise disjoint; countable additivity follows from that of product measure. Thus $\mu$ is a Borel probability measure on $X$.

The ambient homeomorphism $U(y,z)=(y,Sz)$ preserves $\nu\times\lambda$, and $X$ is invariant in both directions under $U$. Its restriction $T=U|_X$ is a homeomorphism of $X$. For every Borel trace,
\[
\mu(T^{-1}(C\cap X))
 =\mu(U^{-1}(C)\cap X)
 =(\nu\times\lambda)(U^{-1}(C))
 =\mu(C\cap X).
\]
Thus $T$ preserves $\mu$. Every point of $X$ is nonperiodic by construction.

## 3. The exact invariant σ-algebra is generated by the base

Let $\pi:X\to Y$ be the first-coordinate projection, which is continuous and onto. We prove
\[
\mathcal I=\{\pi^{-1}(B):B\in\mathcal B(Y)\}.
\]
The right side is contained in $\mathcal I$ because $\pi\circ T=\pi$.

Conversely, if $A\in\mathcal I$, take ambient Borel $C\subseteq Y\times Z$ with $A=C\cap X$. Then
\[
(C\triangle U^{-1}C)\cap X=\varnothing,
\]
by exact invariance. Applying (H) to the Borel set $C\triangle U^{-1}C$ shows that
\[
E=\{y:\lambda(C_y\triangle S^{-1}C_y)>0\}
\]
is countable. The function giving this section measure is Borel, so $E$ is also Borel. For $y\notin E$, the Borel set $C_y$ is invariant modulo $\lambda$-null sets under $S$, and its measure is either zero or one by ergodicity. For completeness, a set $F$ satisfying $\lambda(F\triangle S^{-1}F)=0$ agrees modulo null with the invariant Borel set $\bigcup_{n\in\mathbb Z}S^n F$, proving the asserted zero-one conclusion.

Set
\[
B_0=\{y:\lambda(C_y)=1\}.
\]
This is Borel. The Borel set
\[
N=\big(C\triangle(B_0\times Z)\big)\cap((Y\setminus E)\times Z)
\]
is sectionwise null: this is immediate for $y\in E$ (empty section), and follows from the zero-one conclusion for $y\notin E$. Property (P) supplies a countable set $E'=\{y:X_y\cap N_y\neq\varnothing\}$. Accordingly for $y\notin E\cup E'$,
\[
A\cap(\{y\}\times Z)=\begin{cases}
\{y\}\times X_y,&y\in B_0,\\
\varnothing,&y\notin B_0.
\end{cases}
\]
For every $y$, even those in the exceptional set, $A$ either contains the entire section $\{y\}\times X_y$ or misses it, since that section consists of a single $T$-orbit and $A$ is exactly invariant.

Let $B=\{y:\{y\}\times X_y\subseteq A\}$. It differs from $B_0$ only on the countable set $E\cup E'$, so $B$ is Borel (any subset of a countable subset of the metrizable space $Y$ is Borel). The preceding observation gives the literal equality $A=\pi^{-1}(B)$, not merely equality almost everywhere. This proves the identity of σ-algebras.

The Borel σ-algebra of $Y=2^{\mathbb N}$ is countably generated by its cylinder sets. Hence $\mathcal I$ is countably generated by their pullbacks under $\pi$. Taking $\widetilde X=X$ verifies the premise of the implication in the question; nevertheless the set of periodic points is empty. $\square$

## Scope and source audit

- The construction uses CH in the countable-initial-segment choice, and does not assert that the counterexample exists without CH or that the assertion is independent.
- The subspace $X$ is not asserted Borel in $Y\times Z$. Indeed if it were Borel, its countable sections would imply product measure zero by Fubini, whereas it has full outer product measure. No measure or Borel regularity of the map $y\mapsto z_\alpha$ was assumed.
- The exact invariant σ-algebra is used; replacing it by equality modulo null sets would change the question.
- As of 27 December 2026 the source remains unanswered; [Left to Solve mo-421790](https://lefttosolve.com/p/mo-421790) lists it as open. Searches for the question ID, distinctive wording, and the proposed sectionwise-null CH construction in the repository, the WRS paper/answer catalogs, the public Hexagon/aixiv/ProbXiv/IsItSolved indices, and general literature did not locate an answer. This limited search is not a guarantee of priority.

The Hexagon catalogue was separately searched on 2026-12-27 for `421790`, `countable generatability`, `invariant sigma algebra`, `Julian Newman`, and `measure preserving periodicity`; all returned no works. This is a complete conditional candidate counterexample reviewed against the original question, not a formalized or peer-reviewed result.
