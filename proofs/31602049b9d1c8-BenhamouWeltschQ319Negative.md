# A negative instance of the remaining Galvin threshold for supercompact measures

*Paper proof for independent review; this answers one direction of Benhamou–Weltsch Question 3.19.*

## Statement and scope

For a filter $U$, write $\operatorname{Gal}(U,\theta,\nu)$ if every $\nu$-indexed family in $U$ has a $\theta$-indexed subfamily whose intersection is in $U$. Set $P_\kappa(\lambda)=\{x\subseteq\lambda:|x|<\kappa\}$. Starting with a supercompact cardinal, there is a set-forcing extension with a supercompact $\kappa$ and a singular strong limit $\lambda>\kappa$ such that
\[
\operatorname{cf}(\lambda)=\kappa,\qquad 2^{<\lambda}=\lambda,\qquad
2^\kappa=\kappa^+,\qquad 2^\lambda=\lambda^+,
\]
and, for every normal fine ultrafilter $U$ on $P_\kappa(\lambda)$ closed under intersections of fewer than $\kappa$ members,
\[
\operatorname{Gal}(U,\kappa,\lambda^+) \quad\text{and}\quad
\neg\operatorname{Gal}(U,\kappa^+,\lambda^+).
\]
In fact the negative statement holds for every ultrafilter satisfying the literal single-coordinate fineness and diagonal normality clauses, as explained in §2. The first assertion, restricted to the usual supercompactness measures, is Theorem 3.16 of Tom Benhamou and Ben-Zion Weltsch's [*Supercompact Measures and the Galvin Property*](https://doi.org/10.1017/jsl.2026.10216). The second is the new assertion, at the previously undecided threshold $2^\kappa=\kappa^+$. It answers “must it hold?” negatively in published Question 3.19 (Question 2.19 in [arXiv:2510.07669](https://arxiv.org/abs/2510.07669)). This does not produce a positive instance at $2^\kappa$, and does not prove independence.

## 1. Bounded traces of a long almost disjoint family

Work in ZFC, with $\lambda>\kappa$ singular of cofinality $\kappa$ and $2^{<\lambda}=\lambda$. Suppose $\mathrm{ADS}_\lambda$ holds: there are cofinal $X_\alpha\subseteq\lambda$ ($\alpha<\lambda^+$) such that, for each $\delta<\lambda^+$, there are bounds $d_\alpha<\lambda$ ($\alpha<\delta$) for which the tails $X_\alpha\setminus d_\alpha$ are pairwise disjoint. This is the disjoint-tail consequence of weak square from Cummings–Foreman–Magidor, [*Squares, scales and stationary reflection*](https://doi.org/10.1142/S021906130100003X), Theorem 4.1. See the explicit use for arbitrary singular $\lambda$ in Karagila, [*The Bristol model*, Theorem 3.27, singular case and footnote 5](https://ueaeprints.uea.ac.uk/id/eprint/70584/1/Accepted_Manuscript.pdf#page=14). One may use pairwise disjoint bounded intervals of $\lambda$ of corresponding sizes to code values from the separate coordinates of the scale into cofinal subsets of $\lambda$.

Fix $I\in[\lambda^+]^{\kappa^+}$. By regularity of $\lambda^+$, $I$ is contained in some $\delta<\lambda^+$. Apply disjointification on that initial segment. Along a fixed cofinal $\kappa$-sequence below $\lambda$, assign to each $\alpha\in I$ the first bound strictly above $d_\alpha$. By regularity of $\kappa^+$, some bound $d<\lambda$ works on $I_0\subseteq I$ of size $\kappa^+$. The tails $X_\alpha\setminus d$ for $\alpha\in I_0$ are pairwise disjoint. For each such $\alpha$ let $t_\alpha$ be the least element of that tail. Repeating the same regularity argument gives $b<\lambda$ and $I_1\subseteq I_0$ of size $\kappa^+$ with all $t_\alpha<b$ for $\alpha\in I_1$. If $\alpha,\alpha'\in I_1$ are distinct, $t_\alpha$ cannot lie in $X_{\alpha'}$, since it is at least $d$ and would lie in both disjoint tails. Therefore the traces $X_\alpha\cap b$ for $\alpha\in I_1$ are pairwise distinct.

## 2. A seed matrix for the measure

We adapt the trace-matrix construction used in Benhamou–Weltsch, Theorem 3.18, where the argument is attributed to Gabriel Goldberg. The improvement at the lower threshold uses the initial-segment disjointification in §1.

Assume in this section also that $\kappa$ is uncountable and strongly inaccessible (as it is in the forcing model below). Let $U$ be any normal fine ultrafilter on $P_\kappa(\lambda)$. Even with just the literal fineness and diagonal intersection clauses, $U$ is countably complete: the diagonal intersection of the fineness sets for $n+1$ at the indices $n<\omega$, intersected with the fineness set for $0$, concentrates on the $x$ containing $\omega$. For a countable sequence of members of $U$, put those members at the indices $n<\omega$ in another diagonal intersection; on this measure-one set the diagonal is the full intersection. Fill unused indices with the whole space in both diagonals. Thus the ultrapower $j:V\to M$ is well founded and is taken transitive. Write $a=[\operatorname{id}]_U=j[\lambda]$ and $\eta=\sup(a)$. The seed equality follows from fineness and normality. It also yields $M^\lambda\subseteq M$: for a sequence of representatives $(g_\xi)_{\xi<\lambda}$ of elements of $M$, the function sending $x$ to $(g_\xi(x))_{\xi\in x}$ (with domain $x$) represents in $M$ the desired sequence indexed by $a$; compose with the increasing enumeration of $a$. These facts need not assume the critical point is exactly $\kappa$. We also have $\lambda<j(\kappa)$. The latter also follows because $a\in (P_{j(\kappa)}(j(\lambda)))^M$ has order type $\lambda$.

The following family belongs to $M$:
\[
\mathcal A=\{j(Y)\cap\eta:Y\subseteq\lambda\}.
\]
Indeed, $\mathcal P(\lambda)^V=\mathcal P(\lambda)^M$ by $\lambda$-sequence closure. Let $D=\bigcup_{\xi<\lambda}\mathcal P(\xi)$ be the ground set of bounded subsets of $\lambda$. Its size is $\lambda$ by $2^{<\lambda}=\lambda$. All pairs $(Z,j(Z))$ for $Z\in D$ are in $M$, so closure puts the graph $j\upharpoonright D$ in $M$. For each $Y\subseteq\lambda$,
\[
j(Y)\cap\eta=\bigcup_{\xi<\lambda}j(Y\cap\xi).
\]
Each term is contained in the left side since $j(Y\cap\xi)=j(Y)\cap j(\xi)$ and $j(\xi)<\eta$; each ordinal below $\eta$ is below some $j(\xi)$. This equation builds $\mathcal A$ inside $M$ from parameters there. In $M$ its size is at most the power of $\lambda$ computed in $M$, and is consequently less than $j(\kappa)$ by strong inaccessibility. In particular this step does not require the family of all subsets of size less than $\lambda$ to have size $\lambda$.

Take a function $F$ representing $\mathcal A$, so $j(F)(a)=\mathcal A$. By Łoś we may change $F$ on a $U$-null set so that
\[
F(x)\subseteq\mathcal P(\sup x),\qquad |F(x)|<\kappa
\quad(x\in P_\kappa(\lambda)).
\]
Put $B_\alpha=\{x\in P_\kappa(\lambda):X_\alpha\cap\sup x\in F(x)\}$ for $\alpha<\lambda^+$. Every $B_\alpha$ is in $U$ because $j(X_\alpha)\cap\sup(a)\in\mathcal A$. For $I\in[\lambda^+]^{\kappa^+}$, choose $b,I_1$ as in §1. If $\sup x\ge b$ and $x$ belonged to all $B_\alpha$ for $\alpha\in I$, then $F(x)$ would contain pairwise distinct members $X_\alpha\cap\sup x$ for all $\alpha\in I_1$, since their restrictions to $b$ differ. This contradicts $|F(x)|<\kappa$. Thus
\[
\bigcap_{\alpha\in I}B_\alpha\ \subseteq\
\{x\in P_\kappa(\lambda):\sup x<b\}\notin U,
\]
the last assertion by fineness at $b$. This proves $\neg\operatorname{Gal}(U,\kappa^+,\lambda^+)$. If distinct members of $U$ are required, each value repeats at most $\kappa$ times, since otherwise its repetitions contradict what was just proved. The family thus has $\lambda^+$ distinct members and can be thinned accordingly.

## 3. A forcing model and exact threshold

Start with a supercompact $\kappa$ and Laver-prepare it. If $2^\kappa>\kappa^+$, use the collapse of the old ordinal $2^\kappa$ to $\kappa^+$ whose conditions are partial functions from $\kappa^+$ to the old ordinal of size less than $\kappa^+$. Ordered by extension it is $<\kappa^+$-closed and $\kappa$-directed closed: a directed family's functions agree on overlaps, and the union of fewer than $\kappa^+$ such conditions has size less than $\kappa^+$. The generic function is a surjection by density, and there are no new subsets of $\kappa$ and no collapse of $\kappa^+$. Thus $2^\kappa=\kappa^+$ holds. Laver indestructibility applies to the composite with the next $\kappa$-directed closed forcing.

Choose a singular strong limit $\lambda>\kappa$ of cofinality $\kappa$, for instance the supremum of a strictly increasing beth progression of length $\kappa$ starting above $\kappa^+$. Then $2^{<\lambda}=\lambda$, and Solovay's singular cardinal theorem above a strongly compact cardinal yields $2^\lambda=\lambda^+$. Force with the standard end-extension forcing $P_\lambda$ for $\square_{\lambda,\operatorname{cf}(\lambda)}$. The properties used are listed by Cummings–Magidor, [*Martin's Maximum and Weak Square*, §3, properties (1)–(3) of $P_\lambda$](https://www.math.cmu.edu/users/jcumming/papers/mm_square_final.pdf#page=8), [published DOI](https://doi.org/10.1090/S0002-9939-2011-10730-5): it is $\operatorname{cf}(\lambda)$-directed closed, is strategically closed through the games of lengths $\mu+1$ for cardinals $\mu<\lambda$, and adds the stated square. Thus supercompactness is preserved and this last forcing adds no ordinal sequences of length less than $\lambda$.

It also adds no ordinal sequences of length $\lambda$. Fix a ground decomposition of $\lambda$ into $\kappa$ consecutive intervals of lengths less than $\lambda$. A proposed ordinal-valued function of length $\lambda$ has range bounded by some ordinal $\gamma$, and its restriction to each interval is old. Well-order in the ground the set of possible restrictions with range in $\gamma$, including their domains. The $\kappa$-sequence of these ground indices is old, and it reconstructs the entire function. In particular $\lambda^+$ is preserved, there are no new subsets of $\lambda$, and all arithmetic required above is unchanged. The added $\square_{\lambda,\kappa}$ implies $\square^*_\lambda$, giving $\mathrm{ADS}_\lambda$. Apply §§1–2 and $2^\kappa=\kappa^+$, $2^\lambda=\lambda^+$. The positive assertion at $\kappa$ follows from Benhamou–Weltsch Theorem 3.16, making the threshold exact in this model for the usual supercompactness measures.

Alternatively, from a GCH ground with a supercompact $\kappa$, the intermediate model $V_2$ of Cummings–Magidor, §3, gives these properties simultaneously for every singular $\lambda>\kappa$ of cofinality $\kappa$. It retains supercompactness and GCH at and above $\kappa$, and (4a) gives $\square_{\lambda,\operatorname{cf}(\lambda)}$. This uses the intermediate model, not the final forcing for Martin's Maximum.
