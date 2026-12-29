# Choiceless linking-number criterion for the coded random algebras

**Literature-based supplement, not a new ZFC result or a high-score new research claim.** Ikegami–Schlicht, [arXiv:2212.14240, Question 5.4, p. 27](https://arxiv.org/pdf/2212.14240#page=27), ask whether their \(\mathbb R_{\omega_1}\) is \(\sigma\)-linked. The ZFC question already has an affirmative answer in Dow–Steprāns, [The σ-linkedness of the measure algebra, Canadian Mathematical Bulletin 37 (1994), 42–45, Theorem 2.1](https://doi.org/10.4153/CMB-1994-007-7); see also Fremlin, Measure Theory, [§524L](https://www1.essex.ac.uk/maths/people/fremlin/chap52.pdf#page=50) for arbitrary infinite linking numbers. We adapt the finite-separation argument to the precise coded forcing of Definition 3.19 of the former paper in ZF.

## Exact criterion

For any infinite initial ordinals \(\kappa,\nu\) and any integer \(k\ge2\), in ZF
\[
\mathbb R_\kappa\text{ admits a cover by }\nu\text{ many }k\text{-linked classes}
\quad\Longleftrightarrow\quad
\kappa\hookrightarrow 2^\nu.
\]
Only non-null conditions are used, and \(k\)-linked means every nonempty subfamily of size at most \(k\) has a common stronger condition. Thus in particular \(\mathbb R_{\omega_1}\) is \(\sigma\)-linked precisely when there is an injection \(\omega_1\to\mathbb R\). It is so in ZFC, and not in the Gitik model by Ikegami–Schlicht Lemma 4.31 at \(\kappa=\omega\). This gives the exact ZF criterion; the ZFC direction and its generalization are explicitly credited to the above literature.

## Necessary condition

Suppose \((L_i:i<\nu)\) covers the forcing by linked sets. For each \(\alpha<\kappa\) let \(S_\alpha\subseteq\nu\) comprise the indices \(i\) such that some member of \(L_i\) lies below the cylinder fixing the \(\alpha\)-bit to 1. If \(\alpha\ne\beta\), the positive cylinder fixing \(\alpha\) to 1 and \(\beta\) to 0 belongs to some \(L_i\). Then \(i\in S_\alpha\setminus S_\beta\), by linkedness. Therefore \(\alpha\mapsto S_\alpha\) is an injection requiring no choice. This proof works for codes or equivalence classes.

## Sufficient condition

Fix an injection \(e:\kappa\to 2^\nu\). There is a family of at most \(\nu\) many partitions \((Z_0,Z_1,Z_2)\) of \(\kappa\) with the following finite separation property: for any pairwise disjoint finite sets \(F_0,F_1,F_2\subseteq\kappa\), some listed partition has \(F_i\subseteq Z_i\). Simply use all finite \(J\subseteq\nu\) and all functions \(u:2^J\to3\), assigning \(\alpha\) to the part indexed by \(u(e(\alpha)\restriction J)\). Choose finitely many separating coordinates for the finitely many pairs in \(F_0\cup F_1\cup F_2\), for example the least separating coordinate of each pair. These parameters have cardinality at most \(\nu\) in ZF, by wellorderable cardinal arithmetic.

For a fixed partition and \(m<\omega\), put \(\epsilon=2^{-km}/(4k)\). Define \(L\) to consist of positive codes \(A\) which admit a finite bit assignment \(s\) on \(\kappa\), of domain size \(m\), and a finite-coordinate clopen set \(C\subseteq[s]\) such that:

* \(s^{-1}(i)\subseteq Z_i\) for \(i=0,1\);
* \(C\) uses no coordinates outside \(\operatorname{dom}(s)\cup Z_2\);
* \(\mu(A\cap[s])>(1-1/(2k))\mu([s])\);
* \(\mu((A\cap[s])\triangle C)<\epsilon\).

Every positive code belongs to such a class. For the measure approximations, take the single constructible model \(L[A]\) where the support of \(A\) is countable by Definition 3.19. The usual density lemma and finite-cylinder approximation there give \(s,C\) with the last two properties, taking the approximation inside \([s]\). These finite witnesses and their measures are absolute: the support is countable in \(L[A]\), the coded measure is calculated there by the same countable recursion, and rational comparisons of that measure for those Borel codes are absolute. Choose one of the already listed partitions assigning the two finite sets of \(s\)-coordinates and the remaining finite support of \(C\) to the required three parts. The definition of the classes uses existence of witnesses, not a simultaneous selection for all codes.

Consider \(1\le j\le k\) members \(A_1,\ldots,A_j\) of one class. Choose their finitely many witnesses \(s_i,C_i\) (finite choice is a theorem of ZF). Their union \(g=\bigcup_i s_i\) is a partial function because the partitions require consistent values. We have \(|g|\le km\) and hence \(\mu([g])\ge2^{-km}\). All coordinates of \(g\setminus s_i\) lie outside the support of \(C_i\), since those coordinates occur in \(Z_0\cup Z_1\), whereas \(C_i\)'s extra coordinates occur in \(Z_2\). The product computation for finite cylinders now gives
\[
\frac{\mu(C_i\cap[g])}{\mu([g])}=\frac{\mu(C_i)}{\mu([s_i])}.
\]
Using the approximation twice,
\[
\begin{aligned}
\frac{\mu(A_i\cap[g])}{\mu([g])}
&\ge \frac{\mu(C_i)}{\mu([s_i])}-\frac{\epsilon}{\mu([g])}\\
&>1-\frac1{2k}-\frac{\epsilon}{\mu([s_i])}-\frac{\epsilon}{\mu([g])}\\
&\ge1-\frac1k.
\end{aligned}
\]
The union bound relative to \([g]\) implies that all \(j\) members have positive common intersection. The canonical finite intersection of the codes is a positive Borel code; if it fails the specific \(L[\mathrm{code}]\)-countable support condition, use the equivalent representative furnished by source Lemma 3.20 to lie in \(\mathbb R_\kappa\). Thus it is a genuine common stronger condition in the precise source forcing. (For finitely many codes and finite cylinders all measures can also be calculated together in \(L[A_1,\ldots,A_j,e]\), a choice model containing the needed enumerations and preserving the measurements.)

There are at most \(\nu\) classes indexed by the listed partitions and \(m\). This proves sufficiency without assuming the ambient axiom of choice. The compression of the finite argument to these parameters is the standard Dow–Steprāns density proof with the ZF injection rather than a comparison of possibly non-wellorderable cardinals.

## Provenance and scope

This is a source-attributed solution of the precise choiceless variant; the Dow–Steprāns/Fremlin ZFC theorem predates the new question. We do not represent that classical theorem as a novel result. No use of arbitrary Borel sets without codes, no global choice, and no stronger assertion about countable centered covers are needed. Direct exhaustive priority searches of newer external proof archives are not claimed.
