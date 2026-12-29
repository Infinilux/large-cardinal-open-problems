# Stationary names in the separation of Fuchs–Sakai Question 4.19

**Written proof for review.** This strengthens the [separation](PaperProof.md) and its [persistence under further forcing](IndestructibleSeparation.md). We use the same matrix forcing. We address the effect of asking the filter to interpret stationary-set names, with the convention of [Fuchs and Sakai, §§2, 3.2, 4.3](https://arxiv.org/pdf/2610.17547v1#page=10).

For a forcing \(Q\), a filter \(F\subseteq Q\) and a name \(\dot U\) for a subset of \(\omega_1\), write
\[
 U[F]=\{\zeta<\omega_1:\exists q\in F\ (q\Vdash_Q\check\zeta\in\dot U)\}.
\]
By \(\mathsf{FA}^{+\mu}_{\omega_1}(\Gamma)\) we mean meeting up to \(\omega_1\) dense sets in any member of \(\Gamma\), with \(U[F]\) stationary for every member of a prescribed family of at most \(\mu\) names forced stationary. Write \(\mathsf{SSP}^-\) for the stationary-set-preserving chain forcings \(P_X\) of Fuchs–Sakai Definitions 2.6 and 3.10. Here \(X\subseteq[H_\theta]^\omega\) is stationary and \(\theta>\omega_1\) is regular. These are precisely the \(P_X\) with \(X\) projective stationary. Thus the zero-name case is their \(\mathsf{SRP}^{\mathsf{FA}}\), and the \(\omega_1\)-name case is their \(\mathsf{SRP}^{++}\).

**Theorem.** Start with \(V\models\mathsf{MM}^{++}\). There is a cofinality-preserving extension \(W\) in which, even after any further \(\omega_2\)-directed closed set forcing, all the following hold together.

* \(\mathsf{FA}^{+\omega}_{\omega_1}(\mathsf{SSP}^-)\).
* \(\mathrm{NS}_{\omega_1}\) is saturated with quotient density \(\omega_2\).
* The same sequence of stationary sets witnesses failure of \(\mathsf{uDSR}(1,S^{\omega_2}_\omega)\).

The first item includes new chain forcings, dense sets and names in the final model. Replacing \(\omega\) by \(\omega_1\) there precludes the third item, even using just chain forcings through clubs (§4). Thus this gives a countable versus uncountable distinction within the chain-forcing version of the axiom. It does not assert preservation of Martin's Maximum. The stronger ground hypothesis suffices from a supercompact by the usual forcing of [Foreman–Magidor–Shelah](https://annals.math.princeton.edu/1988/127-1/p01), with the \(\mathsf{MM}^{++}\) conclusion explicitly recalled in [Asperó–Schindler, introduction](https://arxiv.org/pdf/1906.10213#page=5).

## 1. Tail forcings and the issue for names

Use \(\lambda=\omega_2\), \(P\), \(W=V[G]\), \(R\in W\) and \(N=W[H]\) as in [the persistence proof, §§1–2](IndestructibleSeparation.md#1-forcings-and-stationary-sets). In particular \(P\) is the forcing of [Fuchs–Lambie-Hanson, Claims 3.11–3.13](https://arxiv.org/pdf/2002.12862#page=11), and \(R\) is any \(\lambda\)-directed closed forcing, possibly trivial. We recall exactly the inputs used below.

* \(P\) preserves cofinalities, and neither \(P\) nor \(R\) adds ordinal sequences of length \(<\lambda\). In \(N\) the disjoint stationary sets \(S_\eta\subseteq S^\lambda_\omega\setminus(\eta+1)\) still witness failure of ordinary unbounded diagonal reflection. Put \(D_\alpha=\bigcup_{\eta\ge\alpha}S_\eta\), and let \(T_\alpha\) shoot a club disjoint from \(D_\alpha\) by closed bounded end-extensions. The poset is unchanged from \(W\) to \(N\), and \(P*\dot T_\alpha\) has a dense \(\lambda\)-directed closed suborder in \(V\).
* Saturation holds in \(N\). For each \(Q=P_X\in\mathsf{SSP}^-\) in \(N\), there is a \(\beta\ge1\) such that \(Q\times T_\alpha\) is SSP for **every** \(\alpha\ge\beta\). Indeed for one \(\beta\) the part of \(X\) with \(\sup(M\cap\lambda)\notin D_\beta\) is projective stationary by the saturation argument there. This property persists as the tail shrinks, and the \(T_\alpha\)'s remain countably distributive, so [Fuchs–Sakai Lemma 4.5](https://arxiv.org/pdf/2610.17547v1#page=16) applies. Also \(Q\) is countably distributive by their Fact 2.7.

For the density assertion one can avoid any separate non-density theorem under the stronger ground hypothesis. Given a family \(\langle A_i:i<\omega_1\rangle\) of stationary subsets of \(\omega_1\) in \(V\), use countable partial functions from \(\omega_1\) to \(2\), ordered by extension. The generic set \(Z\) of ones is stationary, and every \(A_i\setminus Z\) is stationary. Indeed for either prescribed bit and any ground stationary set take a countable elementary model with trace \(\delta\) in that set, containing the condition and a club name. A descending sequence in the model forces points of the club cofinal in \(\delta\). The union still omits the coordinate \(\delta\), so set its bit and use closure of the club. The forcing is countably closed. Apply \(\mathsf{MM}^{++}\) to the names \(Z,A_i\setminus Z\). The resulting stationary \(Z[F]\) misses a stationary subset of every \(A_i\) by directedness. Thus no such family is dense modulo the ideal. The bound \(2^{\omega_1}=\lambda\) and invariance of the subsets of \(\omega_1\) and their \(\omega_1\)-sequences give density exactly \(\lambda\) in \(N\), as in the persistence proof.

The product being SSP only addresses **ground** stationary subsets of \(\omega_1\) in \(N\). For names coming from \(Q\) we need an additional argument.

## 2. A common tail for countably many names

Work entirely in \(N\). In this section \(Q\) can be any countably distributive SSP poset. Suppose \(\Vdash_Q\) “\(\dot U\) is stationary in \(\omega_1\).” We prove that densely many \(q\in Q\) admit \(\gamma<\lambda\) such that
\[
 (Q\mathbin{\downarrow}q)\times T_\alpha
 \Vdash\text{“the interpretation of }\dot U\text{ by the }Q\text{-coordinate is stationary”}
 \qquad(\gamma\le\alpha<\lambda).                              \tag{1}
\]

Take \(\chi\) regular and sufficiently large to contain the data and all subsets of the relevant products and their products with \(\omega_1\) in \(H_\chi\). For \(r\in Q\) let \(Z(r)\) consist of countable \(M\prec H_\chi\) containing \(r\) and the fixed data, with \(\delta=M\cap\omega_1\), for which there are \(F\subseteq Q\cap M\) and \(s\in Q\) such that

* \(r\in F\) and \(F\) meets every dense subset of \(Q\) belonging to \(M\),
* \(s\Vdash_Q\check F\subseteq\dot G_Q\) and \(s\Vdash_Q\check\delta\in\dot U\).

Here \(s\) need not be in \(M\). If \(r'\in F\), the very same witnesses show that \(M\in Z(r')\).

**Stationarity.** For every \(r\), \(Z(r)\) is stationary. Fix a club of countable subsets of \(H_\chi\) and pass to a \(Q\)-generic extension with \(r\in G_Q\). The old club remains club on the old \(H_\chi\) because there are no new countable sequences from that set. Intersect with the club of elementary submodels of the old structure containing the parameters and closed under a choice of one member of \(G_Q\cap D\) for each ground dense \(D\subseteq Q\). This choice function is used externally on the old structure. By stationarity of \(\dot U^{G_Q}\) take such an \(M\) with \(\delta\in\dot U^{G_Q}\). Both \(M\) and \(F=G_Q\cap M\) belong to \(N\) by countable distributivity. The truth lemma supplies \(s\in G_Q\) forcing the two assertions. This gives the desired ground witness in the prescribed club.

**Uniformity below a condition.** For \(\xi<\lambda\) call \(r\) bad at \(\xi\) if
\[
 \{M\in Z(r):\sup(M\cap\lambda)\notin D_\xi\}
\]
is nonstationary. Below any \(q_0\) there is a \(q\le q_0\) and a \(\gamma\) for which no \(r\le q\) is bad at \(\gamma\). Otherwise for each \(\xi\) the bad conditions are dense below \(q_0\). Extend this family to a dense set of \(Q\) by including the conditions incompatible with \(q_0\). For each bad pair fix a witnessing club \(C_{r,\xi}\).

Choose \(M\in Z(q_0)\) closed under the map from \(\xi\) to the corresponding dense set, with \(M\) in \(C_{r,\xi}\) for every bad pair in \(M\). Such extra requirements are club conditions by diagonal intersection. We may require closure under ordinal successor below \(\lambda\). For every \(\xi\in M\cap\lambda\), the witness \(F\) contains some \(r\) from the indicated dense set. Since a single condition forces \(F\) into a filter and \(q_0\in F\), this \(r\) is compatible with \(q_0\), hence bad at \(\xi\). But \(M\in Z(r)\cap C_{r,\xi}\), so \(\sigma=\sup(M\cap\lambda)\in D_\xi\). Disjointness would now put \(\sigma\) in a single row \(S_\eta\) with \(\eta\ge\xi\) for every such \(\xi\), contradicting \(\eta<\sigma\). This proves uniformity. The good slices stay stationary for all larger \(\alpha\).

**Preserving the name.** Fix \(\alpha\ge\gamma\), a pair \((r,t)\) with \(r\le q\), and a product name forced by this pair to be a club \(C\subseteq\omega_1\). Use a nice name and include the forcing data in an \(M\in Z(r)\) with \(\sigma\notin D_\alpha\). We may include any fixed tables of dense sets and decisions used below, since the slice is stationary. Choose \(F,s\) as above, strengthening \(s\) below \(r\) if necessary, possible since \(s\Vdash r\in\dot G_Q\).

Starting from \(t\), build a descending sequence in \(T_\alpha\cap M\) with maxima cofinal in \(\sigma\), meeting the product dense sets in \(M\) together with \(F\). More explicitly, given the current \(t'\) and a dense set \(D\in M\) in the full product, the set
\[
 \{a\in Q:\exists u\le t'\ ((a,u)\in D)\}
\]
is a dense subset of \(Q\) belonging to \(M\). Pick \(a\) in its intersection with \(F\), and by elementarity pick \(u\in M\) witnessing this. Extend \(u\) in \(M\) to make the maximum as high in \(M\cap\lambda\) as required, using unboundedness of \(\lambda\setminus D_\alpha\). Enumerate the requirements externally in countably many steps. The union with \(\sigma\) appended is a condition \(t^*\), since \(\sigma\notin D_\alpha\). Now \((s,t^*)\) forces each chosen \((a,u)\) into the product generic.

In particular for each \(\nu\in M\cap\omega_1\) use the dense set of pairs incompatible with \((r,t)\) or extending it and deciding some point of \(C\) above \(\nu\). The first alternative is impossible. By elementarity a decided point can be taken in \(M\) (use the decision table). Hence \((s,t^*)\) forces \(\delta\) into \(C\) by closure, and also into \(\dot U\). This proves (1).

The set of \(q\)'s satisfying (1) for some \(\gamma\) is dense open. For **countably many** names intersect the corresponding dense open sets by countable distributivity of \(Q\), and bound their witnessing ordinals by one \(\alpha<\lambda\). When \(Q=P_X\) also require \(\alpha\ge\beta\) from §1. Then the restricted product is SSP and preserves all the indicated names.

## 3. Returning a filter and its stationary interpretations

Suppose in \(N\) we had a counterexample consisting of \(Q=P_X\), dense open sets \(\langle\Delta_\xi:\xi<\omega_1\rangle\) and stationary names \(\langle\dot U_n:n<\omega\rangle\). Use §2 to choose \(q,\alpha\). In \(V\), take names for these data and restrict \(P*\dot R\) to a condition in the generic forcing the counterexample, directed closure as above, the product-SSP statement and the stationarity conclusion of (1) for the chosen data. Denote this initial forcing by \(B\). Then
\[
 B*\big((\dot Q\mathbin{\downarrow}\dot q)\times\dot T_\alpha\big)
\]
is SSP and forces each of the final names stationary.

Use the dense suborder of [the persistence proof, §3](IndestructibleSeparation.md#3-the-transfer-with-an-intervening-forcing). Its conditions are \((p,\dot r,\dot a,\dot t)\) with \((p,\dot t)\) in the fixed directed closed dense suborder of \(P*\dot T_\alpha\). Here \(\dot t\) can be taken to be a \(P\)-name since bounded closed sets are unchanged, and refining the \(P,T_\alpha\) pair preserves the other inequalities. The projection to this pair is order preserving. Apply \(\mathsf{MM}^{++}\) in \(V\) on this dense suborder, transporting the names along the dense equivalence. Impose the \(\omega_1\) dense requirements that the \(B\)-part force \(\dot a\in\dot\Delta_\xi\), and the countably many stationary names.

In the resulting filter choose one member per dense requirement. Also, for each \(n\) and each ordinal of the stationary interpretation \(A_n\subseteq\omega_1\) in \(V\), choose one member forcing its membership. Close this family under chosen common stronger members of the filter for pairs, iterating countably many times. It is directed of size at most \(\omega_1\). Its projections have a lower bound \((p^*,\dot t^*)\). Thus \(p^*\) forces the chosen \(\dot r\)'s directed, since a chosen common refinement witnesses each pair of inequalities. Directed closure gives a single \(\dot r^*\) below them all. So \(b^*=(p^*,\dot r^*)\) extends every selected initial part.

This \(b^*\) forces the selected \(\dot a\)'s directed and meeting every dense requirement. It also forces that for every \(\zeta\in A_n\) the corresponding selected \(\dot a\) forces \(\zeta\in\dot U_n\) in \(Q\). Indeed the product pair forces membership, and the name is evaluated from the \(Q\)-coordinate alone. Any contrary strengthening in \(Q\) could be paired with the unchanged other coordinate. Each \(A_n\) stays stationary since \(B\) is SSP. The upward closure in \(Q\) is therefore the forbidden filter. This proves the first item of the theorem.

## 4. Why \(\omega_1\) names rule out this failure

Here is the familiar reflection argument specialized to the present class. Compare [Fuchs–Sakai, note before the proof of Lemma 3.13 and its claim (1)](https://arxiv.org/pdf/2610.17547v1#page=11). We need only ordinary unbounded reflection.

Let \(\lambda=\omega_2\) and take any sequence \(\langle S_\eta:\eta<\lambda\rangle\) of stationary subsets of \(S^\lambda_\omega\). Take a regular \(\theta>\lambda\) and let \(X\) be the club of countable elementary submodels of \(H_\theta\) containing \(\lambda\). The chain forcing \(Q=P_X\) is countably closed. At a limit of increasing lengths append the union of the chain, which is elementary and contains each earlier member since the chain increases in membership. Thus \(Q\in\mathsf{SSP}^-\). For its generic chain let \(g(i)=\sup(M_i\cap\lambda)\). This is strictly increasing and continuous since a countable element of an elementary model is a subset of it, and \(g(i)\in M_j\) for \(i<j\).

For each fixed \(\eta<\lambda\), \(Q\) forces \(\{j:g(j)\in S_\eta\}\) stationary. Indeed, for any condition and club name take a countable elementary model \(M\) at a large regular cardinal containing the data with \(\sup(M\cap\lambda)\in S_\eta\). Such models are stationary by the usual Skolem hull argument, taking a countable cofinal sequence in a point of \(S_\eta\) closed under the ordinal-valued Skolem terms. Starting at the condition, meet the dense sets in \(M\) by an externally constructed descending sequence of conditions belonging to \(M\). The union has length \(\delta=M\cap\omega_1\) by the length dense sets, and the union of its entries is \(M\cap H_\theta\) by the element dense sets of Fact 2.7. Append \(M\cap H_\theta\) at index \(\delta\). This forces \(\delta\) into the club and \(g(\delta)\) into \(S_\eta\).

In particular the \(\omega_1\) names
\[
 \dot U_i=\{j<\omega_1:g(j)\in S_{g(i)}\}\qquad(i<\omega_1)
\]
are forced stationary, by deciding \(g(i)\) first. Apply the \(\omega_1\)-name axiom to them and all length requirements. The filter determines a continuous strictly increasing \(g_F\) of length \(\omega_1\). Each \(U_i[F]\) is contained in \(\{j:g_F(j)\in S_{g_F(i)}\}\), by directedness and the length requirements. Thus \(\rho=\sup\operatorname{ran}(g_F)<\lambda\) has cofinality \(\omega_1\), and every \(S_{g_F(i)}\) reflects at \(\rho\), since the preimage of a club of \(\rho\) is club. These indices are unbounded in \(\rho\). In particular the original separation cannot persist with \(\mathsf{SRP}^{++}\).

The matrix forcing, ground reflection results, and the reflection argument at the upper endpoint are prior ingredients. The additional preservation argument is the uniform choice below a condition in §2 and its use with stationary interpretations in §3.
