# Persistence of the separation in Question 4.19

**Written strengthening of the [original argument](PaperProof.md), for review.** The question is Fuchs and Sakai, [*Fragments of SRP, the nonstationary ideal, and diagonal reflection*, arXiv:2610.17547v1, Question 4.19](https://arxiv.org/html/2610.17547v1#S4.SS3). We use their \(\mathsf{SRP}^{\mathsf{FA}}\), requiring the forcing axiom for the poset of countable successor-length continuous increasing membership chains through each projective stationary \(X\subseteq[H_\theta]^\omega\), for regular \(\theta>\omega_1\).

**Theorem.** Start with \(V\models\mathsf{MM}\) and put \(\lambda=\omega_2\). There is a cofinality-preserving forcing extension \(W\) with a sequence \(\vec S\) such that in **every** extension of \(W\) by a \(\lambda\)-directed closed set forcing, including the trivial forcing,

1. \(\mathsf{SRP}^{\mathsf{FA}}\) holds,
2. \(\mathrm{NS}_{\omega_1}\) is saturated and its quotient has density \(\omega_2\), and
3. the same \(\vec S\) witnesses failure of ordinary \(\mathsf{uDSR}(1,S^\lambda_\omega)\), hence also failure of its exact version.

Directed closure means lower bounds for directed sets of size less than \(\lambda\). The cofinality-preservation assertion is for \(V\subseteq W\). We impose no restriction on the size of the subsequent forcing or its effect on higher cardinals. In particular (1) applies to **new** projective stationary sets in the subsequent extension.

## 1. Forcings and stationary sets

Use the forcing \(P\) from [Fuchs and Lambie-Hanson, *Separating diagonal stationary reflection principles*, proof of Theorem 3.10, Claims 3.11–3.13](https://arxiv.org/pdf/2002.12862#page=11). By MM, \(\lambda^{<\lambda}=\lambda\) and the nonstationary ideal on \(\omega_1\) is saturated and is not \(\omega_1\)-dense. See Fuchs–Sakai §2 and the text immediately before Definition 4.12, citing Larson's Theorem 6.4 for the last implication. Only the construction and the three claims are needed from Theorem 3.10. They do not use the reflection hypothesis for its additional conclusion.

* \(P\) has size \(\lambda\) and is strategically closed for the game of length \(\lambda\) in Definition 3.9 there. Thus \(W=V[G]\) preserves cofinalities and has no new ordinal sequences of length less than \(\lambda\).
* In \(W\), \(\vec S=\langle S_\eta:\eta<\lambda\rangle\) consists of disjoint stationary subsets of \(S^\lambda_\omega\) with \(S_\eta\cap(\eta+1)=\varnothing\). For every \(\rho<\lambda\) of uncountable cofinality, the indices below \(\rho\) whose rows reflect at \(\rho\) are bounded in \(\rho\).
* Let \(D_\alpha=\bigcup_{\alpha\le\eta<\lambda}S_\eta\), and let \(T_\alpha\) consist of closed bounded subsets of \(\lambda\) disjoint from \(D_\alpha\), ordered by end-extension. In \(V\), \(P*\dot T_\alpha\) has a dense \(\lambda\)-directed closed suborder \(U_\alpha\). Thus \(T_\alpha\) adds no ordinal sequences of length less than \(\lambda\) over \(W\).

In \(W\) take any \(\lambda\)-directed closed \(R\), let \(H\) be generic for it and put \(N=W[H]\). This adds no ordinal sequences of length less than \(\lambda\). In particular each \(T_\alpha\) is the very same ordered set in \(W\) and \(N\). It is still \(<\lambda\)-distributive in \(N\). Indeed in a \(T_\alpha\)-extension of \(W\), \(R\) stays \(\lambda\)-directed closed, since every short sequence of its elements was in \(W\), by coding them by ordinals. Hence the product adds no such sequences over \(W\), and factoring in the opposite order proves the assertion.

Each \(S_\eta\) remains stationary. Given a condition in \(R\) forcing a club \(\dot C\) in \(\lambda\), choose in \(W\) a countable elementary submodel \(M\) of a sufficiently large structure containing the data and with \(\delta=\sup(M\cap\lambda)\in S_\eta\). For existence take a point of \(S_\eta\) closed under the ordinal-valued Skolem terms on ordinal tuples with the data as parameters, and take the hull of a countable cofinal subset of that point. Choose successively stronger conditions in \(M\) deciding points of \(\dot C\) cofinal in \(\delta\), using an external countable sequence cofinal in \(M\cap\lambda\). A lower bound forces \(\delta\in\dot C\). Old clubs witnessing nonreflection below \(\lambda\) persist, and cofinalities there are unchanged. This proves (3).

All subsets of \(\omega_1\) and all \(\omega_1\)-sequences of them are unchanged throughout, giving the density assertion since \(2^{\omega_1}=\lambda\) in \(V\). For saturation one must also exclude a new antichain of length \(\lambda\). Through \(P\) use Player II's strategy at the even stages, starting with the top condition. At the odd stages, starting below a purported forcing condition for such an antichain, decide its successive representatives as ground sets. This is possible since no new subsets of \(\omega_1\) are added. Each later move forces the incompatibilities with all earlier decisions, which are absolute since clubs of \(\omega_1\) are unchanged. This would give a ground antichain of length \(\lambda\). Through \(R\) the same proof uses lower bounds at each limit below \(\lambda\). Neither proof uses a final lower bound. This proves (2).

## 2. Choosing the tail in the final model

In \(N\), let \(\theta\ge\lambda\) be regular, and let \(X\subseteq[H_\theta]^\omega\) be projective stationary. Put
\[
 Y_\alpha=\{M\in X:\sup(M\cap\lambda)\notin D_\alpha\}.
\]
For every stationary \(A\subseteq\omega_1\), some \(Y_\alpha\) has stationary slice over \(A\). Otherwise diagonally intersect clubs avoiding the respective slices, and take \(M\in X\) in that intersection with \(M\cap\omega_1\in A\), closed under ordinal successor below \(\lambda\). Then \(\sup(M\cap\lambda)\) lies in \(D_\xi\) for every \(\xi\in M\cap\lambda\). Its unique row index would have to be at least that supremum, which is impossible. This is the argument of Fuchs–Lambie-Hanson, Claim 4.5.

One can choose a single stage using just the local form of the support theorem. By [Feng, Jech and Zapletal, *On the structure of stationary sets*, Lemma 6.2](https://personal.science.psu.edu/txj1/preprints/fjz-publ.pdf#page=11) and saturation in \(N\), the stationary slice just found is projective stationary above some stationary \(B\). Necessarily \(B\setminus A\) is nonstationary, so shrink \(B\) to \(B\cap A\). The lemma for \([\kappa]^\omega\) applies by a bijection coding \(H_\theta\) and fixing \(\omega_1\) pointwise. Thus the stationary \(B\)'s above which *some* \(Y_\alpha\) is projective stationary are dense modulo the ideal. Take a maximal antichain among these \(B\)'s. It is predense in the full quotient and has size at most \(\omega_1\). Choose a common upper bound \(\alpha<\lambda\), with \(\alpha\ge1\), of their witnessing stages. The \(Y_\alpha\)'s increase, so every stationary slice of this \(Y_\alpha\) is stationary, by intersecting its index set with a compatible antichain member.

Write \(Q=P_X\) for the chain forcing in \(N\). The set \(D_\alpha\) is stationary, its complement contains \(S_0\), and \(T_\alpha\) is countably distributive. Hence [Fuchs–Sakai, Lemma 4.5](https://arxiv.org/html/2610.17547v1#S4.SS1) gives that \(Q\times T_\alpha\) is stationary-set preserving (SSP) in \(N\).

## 3. The transfer with an intervening forcing

We verify the transfer directly in the style of Fuchs–Sakai Theorem 4.1. In particular \(R\) may depend on \(G\). Suppose some \(Q\) as above has a family \(\langle\Delta_\xi:\xi<\omega_1\rangle\) of dense open sets with no meeting filter in \(N\). Return to \(V\), take names, and work below a condition \((p_0,\dot r_0)\in G*H\) forcing the failure for these names and the product-SSP assertion for the chosen ordinal \(\alpha\). Shrink \(p_0\) in \(G\) as necessary to force directed closure of \(\dot R\). Write \(B=P*\dot R\) restricted to this cone.

Both initial steps preserve stationary subsets of \(\omega_1\), so \(B*(\dot Q\times\dot T_\alpha)\) is SSP. Use the dense suborder consisting of conditions
\[
 (p,\dot r,\dot q,\dot t)\quad\text{with}\quad (p,\dot t)\in U_\alpha
\]
where \(\dot r,\dot t\) are \(P\)-names and \(\dot q\) is a \(B\)-name. To see density first strengthen the \(B\)-part so the last coordinate is decided to be a specific bounded closed set \(t\in V\), possible by the absence of new bounded subsets of \(\lambda\). Membership in \(T_\alpha\) is forced already by the resulting \(P\)-coordinate, since it is absolute through \(R\) and the \(R\)-coordinate is forced to be a condition there. Now refine \((p,\check t)\) into \(U_\alpha\), keeping the names for the \(R,Q\) coordinates. For the same absoluteness reason the projection to \((p,\dot t)\) is order preserving on this suborder.

Apply MM to **this suborder**, which is SSP by density, with the \(\omega_1\) dense requirements that \((p,\dot r)\) force \(\dot q\in\dot\Delta_\xi\), one requirement per \(\xi\). Density follows by first refining the \(Q\)-coordinate in the full iteration and then using openness and the preceding density argument. From the resulting filter pick one condition per requirement and close under chosen common stronger conditions in the filter for pairs, iterating countably often. This gives a directed family of size at most \(\omega_1\) all of whose projections belong to \(U_\alpha\).

Take a lower bound \((p^*,\dot t^*)\) of these projections in \(U_\alpha\). Now \(p^*\) forces that the selected \(\dot r\)'s form a directed family, since for each pair the \(P\)-coordinate of a selected common refinement forces both inequalities and is extended by \(p^*\). Thus some \(\dot r^*\) is forced by \(p^*\) to bound them below. The single condition \((p^*,\dot r^*)\) extends every selected \(B\)-part, and therefore forces that the selected \(\dot q\)'s are directed and meet every \(\dot\Delta_\xi\). Their upward closure is the forbidden filter.

Consequently \(N\models\mathsf{SRP}^{\mathsf{FA}}\). In particular the dense sets imposing all countable lengths give \(\mathsf{SRP}\) by Fuchs–Sakai Fact 2.7. Together with (2) and (3) this proves the theorem. The forcing, the local support lemma and the club-shooting criterion are the cited results. The strengthening here is the persistence in arbitrary subsequent directed closed extensions, with the tail chosen after the subsequent generic is known.
