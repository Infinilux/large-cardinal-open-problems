# All three normal measures on δ¹₃ survive, with exact counting and club preservation

**Status.** Supplement to the AD-only answer to Garti's Questions 10(a),(b) in [PaperProof.md](PaperProof.md), not a second solved problem. The following gives an exact normal-measure and stationary-ideal calculation for the same forcing. It uses the strong polarized coding and ordinal-ultrapower representation facts established in §§1–4 of that proof. In particular it does not assume ambient DC or preservation of AD by forcing.

Let \(V\models\mathrm{ZF}+\mathrm{AD}\), set \(\rho=\omega_1^V,\ \kappa=\omega_2^V,\ \lambda=\omega_{\omega+1}^V=\delta^1_3\), and let \(W=V[G]\) for Henle's \(\mathbb M^{\rho}_{\kappa}\), exactly as in the main proof. For \(\zeta\in\{\omega,\rho,\kappa\}\) put
\[
 S_\zeta=\{\alpha<\lambda:\operatorname{cf}^V(\alpha)=\zeta\}.
\]
Use the **ground** cofinalities here, even after forcing. Define in \(W\)
\[
 U_\zeta^*=\{A\subseteq\lambda:\ \exists C\in V\ (C\text{ club in }\lambda
                    \ \land\ C\cap S_\zeta\subseteq A)\}.
\]

**Theorem.** Every \(U_\zeta^*\) is a nonprincipal, normal, \(\lambda\)-complete ultrafilter, and is the unique ultrafilter extending the corresponding ground normal measure. They are all the nonprincipal normal \(\lambda\)-complete ultrafilters on \(\lambda\) in \(W\). In particular:
- exactly three such measures survive, two of them now measuring the same **new** cofinality \(\rho\);
- every club on \(\lambda\) in \(W\) contains a club from \(V\);
- \(\operatorname{NS}_\lambda^W=\bigcap_{\zeta\in\{\omega,\rho,\kappa\}}\{A\subseteq\lambda:A\notin U_\zeta^*\}\). The quotient by this ideal has precisely three atoms, represented by the old \(S_\zeta\).

The last statement describes the entire ordinary stationary ideal, not just the \(\omega\)-club component.

## 1. Mixed-exponent extension of the earlier ground lemma

We need the following precise modification of §3 of the main proof. For **any fixed** \(\beta<\lambda\), not just countable \(\beta\), and a family of binary colorings
\[
 d_\alpha:[\kappa]^\alpha\times[\lambda]^\beta\longrightarrow 2
 \qquad(\alpha<\rho),
\]
there are \(B\in[\kappa]^\kappa\), \(D\in[\lambda]^\lambda\) such that each \(d_\alpha\) is constant on \([B]^\alpha\times[D]^\beta\). Here brackets mean order type. All data at this step are ground data.

To verify the generalized exponent, use the same \(S(p)\subseteq\kappa\) from §3, formed by the ordinal classes of increasing \(\rho\)-sequences in \(p\subseteq\rho\) modulo the ground club measure on \(\rho\). The needed earlier break/shuffle facts are: \(S(p)\) has order type \(\kappa\); each countable ordered subset \(z\) of \(S(p)\) can be made the initial segment of some \(S(p')\), \(p'\in[p]^\rho\); and deleting a bounded initial segment of \(p\) does not change \(S(p)\). These facts involve only the lower coordinate and remain unchanged.

For completeness, the simultaneous-homogeneity argument on the original strong polarized pair \((\rho,\lambda)\) works with
\[
 e_\alpha(p,q)=d_\alpha(S(p)\!\upharpoonright\!\alpha,q\!\upharpoonright\!\beta),
 \quad p\in[\rho]^\rho,\ q\in[\lambda]^\lambda.
\]
Let \(H(p,q)\) be the least \(\alpha<\rho\) for which \(e_\alpha\) is nonconstant on \([p]^\rho\times[q]^\lambda\), or \(\rho\) if none exists. Both \(e_\alpha\) and \(H\) are invariant under removing an initial bounded part of \(p\): in computing the latter, any full-sized subsequence of the old \(p\) can be trimmed into the new \(p\) without changing its \(e_\alpha\) values. Apply the binary strong pair property to \(H(p,q)<\min p\). On a full-sized homogeneous rectangle \(X,Y\), the false case forces \(H(p,q)=\rho\) throughout, since otherwise one could increase \(\min p\) by trimming past \(H(p,q)\). In the true case, prepend \(\min X\) to each \(p\); by the same invariance \(H(p,q)<\min X\) throughout. The latter is a countable bound. If it is zero, the true case is impossible; otherwise the countably-colored strong pair property of §2 gives a smaller rectangle on which \(H\) has a constant value \(a<\rho\). Homogenizing \(e_a\) on a further rectangle contradicts that value of \(H\) on the further pair itself.

We are therefore in the first case, and all \(e_\alpha\) are constant on a single rectangle. Take \(B=S(X)\), \(D=Y\). Given \(z\in[B]^\alpha\) realize \(z\) as the initial \(\alpha\) terms of \(S(p)\), and given \(t\in[D]^\beta\) extend \(t\) to a member of \([D]^\lambda\) beginning with \(t\). The last operation uses only \(\beta<\operatorname{cf}^V(\lambda)=\lambda\), not countability of \(\beta\). No new representative selection at the upper coordinate has been introduced. The common value of \(e_\alpha\) gives the required constant for \(d_\alpha\). As in the main proof, this lemma applies with \(\kappa\) replaced in the domain by any full-sized \(A\subseteq\kappa\), by its increasing enumeration.

## 2. Ground-cofinality homogeneous sets in the extension

Fix one of the three ground regular cardinals \(\zeta\in\{\omega,\rho,\kappa\}\), a finite positive integer \(n\), and any binary coloring \(c:[\lambda]^n\to2\) in \(W\). We show that there is a ground club \(E\) such that \(E\cap S_\zeta\) is homogeneous for \(c\).

Start with a forcing name for \(c\) and a condition \(p=(s,A)\) forcing its indicated type. Put \(\beta=\zeta\cdot n<\lambda\). For an increasing \(\beta\)-sequence \(u\) in \(V\), write
\[
 L_\zeta(u)=\left\langle\sup_{\xi<\zeta}u(\zeta\cdot i+\xi):i<n\right\rangle.
\]
These are increasing ordinals below \(\lambda\), since \(\lambda\) is regular in \(V\). For \(t\in[A]^{<\rho}\) let \(d(t,u)\) be the unique bit forced for \(c(L_\zeta(u))\) by a strengthening of \(p\) whose stem is the original \(s\) appended by the successive \(\omega\)-block suprema of \(t\). This is a legitimate stem extension by Henle's precise order definition (see the main proof §4). Give it a tail above the stem and apply the same-stem Prikry decision property. Compatibility of conditions with the same stem gives uniqueness. This defines an actual coloring in \(V\) by the forcing relation, without choosing one deciding tail per input.

Apply §1 to obtain \(B\subseteq A\) full-sized and \(D\subseteq\lambda\) full-sized such that \(d\) is homogeneous on each rectangle \([B]^\alpha\times[D]^\beta\). Strengthen to \(p'=(s,B)\). Let \(E=\operatorname{Lim}(D)\), the ground club of limit points, and \(T=E\cap S_\zeta\). Every \(n\)-tuple from \(T\) is \(L_\zeta(u)\) for some \(u\in[D]^\beta\) in \(V\). Indeed, for each of the finitely many entries \(\tau\) choose in \(V\) an increasing cofinal sequence of length \(\zeta\) in \(\tau\); recursively take least elements of \(D\cap\tau\) exceeding its successive values, all earlier selected elements, and the preceding entry of the tuple. Such elements exist by \(\operatorname{cf}^V(\tau)=\zeta\) and \(\tau\in\operatorname{Lim}(D)\). Concatenate these \(n\) blocks.

Now if \(p'\) failed to force homogeneity on \(T\), some strengthening \(r\) would force opposite colors at two fixed \(n\)-tuples from \(T\). Such tuples consist of finitely many ordinals and are ground objects. Realize them by two \(u,v\) as just described. The stem of \(r\) is \(s\) appended by \(\omega\)-block suprema of some \(t\in[B]^{<\rho}\). Hence \(d(t,u)\ne d(t,v)\), contrary to the rectangle conclusion for \(\alpha=\operatorname{otp}(t)\). This proves the claim by density.

Importantly, we have not assumed that \([\lambda]^{\zeta}\) is the same in the extension. Even when \(\zeta=\kappa\) has become singular, all block witnesses are individually made in \(V\), and the extension coloring is evaluated only on their finite tuples of suprema. We have also avoided selecting a sequence of club witnesses in \(W\).

## 3. Normality, completeness, exact count

Each \(S_\zeta\) is stationary in \(V\): for a ground club construct a strictly increasing sequence of its elements of length \(\zeta\) by ordinal recursion, and take its supremum. Regularity of \(\zeta,\lambda\) in \(V\) gives a limit point of exactly cofinality \(\zeta\) still below \(\lambda\). This works above any specified ordinal. Thus the old club basis defining \(U_\zeta^*\) makes a proper uniform filter in \(W\), by finite intersection of ground clubs. Apply §2 with \(n=1\) to the characteristic function of any \(A\subseteq\lambda\) in \(W\): one side contains a basis member. Hence it is an ultrafilter.

In fact for every \(f:\lambda\to\eta\) in \(W\), \(\eta<\lambda\), some fiber belongs to \(U_\zeta^*\). Apply §2 with \(n=2\) to equality of \(f\)-values. On a resulting basis member \(T\), if all pairs are unequal then \(f\!\upharpoonright T\) is injective into \(\eta\), impossible since \(T\) has size \(\lambda\) and \(\lambda\) is a cardinal in \(W\) by the main proof. Thus \(f\) is constant on \(T\). This proves \(\lambda\)-completeness: for a sequence \(\langle A_i:i<\gamma\rangle\) of members with \(\gamma<\lambda\), the ordinal-valued function assigning the first failed membership, or \(\gamma\) if all succeed, has a constant fiber in the ultrafilter. That fiber cannot be a failed membership, so the intersection is measured.

For a regressive \(f\) on a measured set, first modify it to be zero off that set and on zero. Color increasing pairs \(x<y\) by \(f(y)<x\). On a basis member \(T\), the constantly false case is impossible: choose a nonzero \(\tau\in T\cap\operatorname{Lim}(T)\) using ground stationarity and unboundedness of \(T\). Then \(f(\tau)\ge\sup(T\cap\tau)=\tau\), a contradiction. In the true case let \(x=\min T\); the remaining \(y\in T\) have \(f(y)<x<\lambda\). By the small-range fiber argument, applied to the bounded function there and zero elsewhere, some constant fiber is measured. Intersect with the original measured domain and the chosen tail. This proves normality (and thus diagonal-intersection closure) with no choice assumption in \(W\).

The projective-ordinal computation for \(\delta^1_3\) recalled in AHJ §2 gives that the only infinite regular cardinals below \(\lambda\) in \(L(\mathbb R)\) are \(\omega,\rho,\kappa\). By the Moschovakis bounded-ordinal sharing fact in the main proof §1, all ordinal bijections and cofinality witnesses below \(\lambda\) agree with those in \(V\); the three \(S_\zeta\) exhaust the nonzero limit ordinals also in \(V\). In particular the ground normal measures on \(\lambda\) are exactly the club measures restricted to these three cofinalities. We can verify exactness directly as follows, which also works in \(W\). Every nonprincipal normal \(\lambda\)-complete ultrafilter on the regular cardinal \(\lambda\) contains each club: otherwise the map sending a point outside a club to the supremum of its predecessors in that club is regressive above the club's minimum, and every fiber is bounded; normality contradicts uniformity. It contains the club of nonzero limit ordinals and must therefore measure exactly one of the three disjoint \(S_\zeta\). It must contain the entire respective old club basis, and so equals \(U_\zeta^*\), already proved an ultrafilter. This also gives uniqueness of the extension of each old measure, even among arbitrary ultrafilters extending it. The three are distinct by their supports.

Henle's cofinality change makes \(\operatorname{cf}^W(\kappa)=\rho\) and preserves \(\rho\) and cardinals. A ground increasing cofinal map from a regular ordinal \(\zeta\) into a limit ordinal remains cofinal, and its domain's cofinality in \(W\) equals the cofinality of that limit ordinal in \(W\). Thus \(S_\rho\) and \(S_\kappa\) now lie in the same cofinality class of \(W\) while remaining the supports of distinct normal measures.

## 4. Exact stationary ideal and old-club preservation

Let \(C\subseteq\lambda\) be any club in \(W\), and let \(h(x)=\min(C\setminus(x+1))\). For each of the three \(\zeta\), apply §2 to the pair coloring \(h(x)<y\) for \(x<y\). On the resulting ground basis member \(T_\zeta\), the color must be true, as there are always later \(y\in T_\zeta\) beyond any fixed \(h(x)\). Consequently \(T_\zeta\cap\operatorname{Lim}(T_\zeta)\subseteq C\): the values \(h(x)\) for earlier \(x\in T_\zeta\) are cofinal in each such limit point and all belong to \(C\). The ground limit-point set of the unbounded \(T_\zeta\) is itself a ground club. We have therefore obtained, for each of the three \(\zeta\), a ground club \(E_\zeta\) with \(E_\zeta\cap S_\zeta\subseteq C\). Choose these three witnesses; finite choice is available in ZF. Their intersection, further intersected with the club of nonzero limit ordinals, is a ground club contained in \(C\), by the exhaustion established above.

Now any \(A\in U_\zeta^*\) meets every new club: it contains a ground club restricted to the ground-stationary \(S_\zeta\), and every new club contains a ground club. Conversely, if \(A\) belongs to none of the three ultrafilters, then its complement contains a ground club restricted to each of the three ground cofinalities. Finite intersection as above supplies a ground club disjoint from \(A\). This proves the displayed stationary-ideal identity. Membership in the three ultrafilters gives a Boolean map \(\mathcal P^W(\lambda)\to\mathcal P(\{\omega,\rho,\kappa\})\) with kernel exactly the nonstationary ideal, and every value is attained by unions of the \(S_\zeta\). The quotient has eight elements, with those three stationary components as its atoms. In particular no four stationary sets can be pairwise disjoint modulo the nonstationary ideal.

For comparison, at \(\zeta=\omega\) the old basis sets are \(\omega\)-closed in \(W\) by the no-new-countable-ordinal-sequence proof in the main manuscript. Thus this measure is precisely the normal \(\omega\)-club measure obtained there. The two others cannot be distinguished solely by the present cofinality of their supports.

## References and novelty boundary

- A. Apter, J. Henle, S. Jackson, [*The calculus of partition sequences, changing cofinalities, and a question of Woodin*](https://doi.org/10.1090/S0002-9947-99-02554-4), Trans. AMS 352 (2000), 969–1003; see §2 (projective ordinal computation and original three measures), §§3, 5, 6 and 9 (Henle forcing, polarized partitions, ordinal-ultrapower break/shuffle representation). This is the substantial prior machinery. Its Proposition 6.4 concerns upper countable exponents; the mixed calculation here uses fixed longer upper block lengths, without claiming preservation of all new uncountable test sequences.
- S. Garti, [*Magidor-like forcing and the cofinality of the Galvin number*](https://doi.org/10.5802/crmath.760), C. R. Math. 363 (2025), 1003–1011, printed Questions 10(a),(b). The original question only asks measurability and the \(\omega\)-club normal ultrafilter after forcing; the exact three-measure calculation and old-club containment are additional results in the same setup.
- The main proof's AD-only localization, cardinal-preservation and lower-coordinate representation inputs are used explicitly. Indexed searches for Henle/Magidor normal-measure preservation at \(\delta^1_3\) and stationary-ideal counting did not surface this exact additional statement. This is not an exhaustive novelty audit or a new numbered open-question claim.
