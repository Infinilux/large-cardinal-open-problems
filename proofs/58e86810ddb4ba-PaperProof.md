# A weakly normal Tukey-top ultrafilter on ω₁ from a huge cardinal

**Question source.** Tom Benhamou, Justin Tatch Moore, and Luke Serafin, *Ultrafilters over successor cardinals and the Tukey order*, [arXiv:2507.22307v1](https://arxiv.org/abs/2507.22307), §7, Questions 7.4 and 7.5 ([PDF, p. 30](https://arxiv.org/pdf/2507.22307v1#page=30)). Published under the title *Ultrafilters over uncountable cardinals and the Tukey order*, Fundamenta Mathematicae 272 (2026), 271–305, [DOI:10.4064/fm250916-29-1](https://doi.org/10.4064/fm250916-29-1). The current [author-hosted version](https://sites.math.rutgers.edu/~tb822/Justin_Luke_Tom.pdf) also retains Questions 7.4 and 7.5 with this wording.

**Result.** Question 7.5 has an affirmative relative-consistency answer from a huge cardinal. In fact, in the specific huge-cardinal model of a layered ideal constructed by Foreman–Magidor–Shelah (FMS), every ultrafilter extending the dual of the constructed ideal is Tukey-top. Applying FMS's distributive construction of a weakly normal ultrafilter therefore gives the desired example. This also gives a negative answer to Question 7.4 for the ultrafilter obtained from the explicit huge-cardinal layered-ideal construction of FMS Theorem 3 followed by their Theorem 2. It makes no assertion about arbitrarily chosen layered ideals as inputs to Theorem 2, or about the existence of a smaller consistency strength. The definite original consistency question 7.5 is the main answer.

## 1. The precise assertions

An ultrafilter \(U\) on \(\omega_1\) is weakly normal if it is uniform and for every regressive function \(f:A\to\omega_1\) on a member \(A\in U\), there is a \(\gamma<\omega_1\) for which \(\{\alpha\in A:f(\alpha)<\gamma\}\in U\).

It is Tukey-top if \((U,\supseteq)\) is Tukey equivalent to \(([2^{\aleph_1}]^{<\omega},\subseteq)\). We use the sufficient condition recalled in Benhamou–Moore–Serafin §4 (Proposition 4.7): a sequence of \(2^{\aleph_1}\) many subsets of \(\omega_1\) such that every infinite flipped subintersection is outside a fixed filter's extensions ensures that all the relevant uniform ultrafilters are Tukey-top. In particular, if \(U\) contains a sequence \(\langle Y_\xi:\xi<2^{\aleph_1}\rangle\) such that no countably infinite subsequence has a common lower bound under inclusion in \(U\), it is Tukey-top. Indeed the map from finite subsets of the index set to finite intersections of the corresponding \(Y_\xi\)'s sends unbounded sets to unbounded sets, giving the maximal Tukey type; the reverse bound holds for any directed set of size at most \(2^{\aleph_1}\).

Question 7.5 asks for consistency, relative to large cardinals, of simultaneous weak normality and Tukey-topness on \(\omega_1\). Question 7.4 asks the closely related question about the specific weakly normal ultrafilter constructed by FMS.

## 2. The particular FMS ideal: notation and facts used

We use the actual construction of Matthew Foreman, Menachem Magidor, and Saharon Shelah, *Martin's Maximum, saturated ideals and non-regular ultrafilters. Part II*, Annals of Mathematics 127 (1988), 521–545, [author-hosted scan](https://shelah.logic.at/files/95154/252.pdf), notably Theorems 2 and 3 and Claim 7 in the proof of Theorem 3. To avoid confusion, use their ordinal \(\kappa\) for the critical point in the initial large-cardinal model \(V\); it becomes \(\omega_1\) in the model of interest. Take a huge embedding \(j:V\to M\) with critical point \(\kappa\) and write \(\Lambda=j(\kappa)\). The huge-cardinal assumption is sufficient for their almost-huge-plus-Mahlo hypothesis. Set their regular parameter \(\mu=\omega\).

Here are the precise parts of the published FMS construction on which we rely; we will add a new combinatorial argument to them, not modify their construction.

1. **Coherent embeddings (FMS Lemma 5, pp. 527–528).** There is a stationary set \(S\subseteq\Lambda\) of regular closure points (discard initial points so all are above \(\kappa\)), with almost huge embeddings \(j_\rho:V\to M_\rho\) for \(\rho\in S\), each having critical point \(\kappa\) and \(j_\rho(\kappa)=\rho\), and factor maps \(k_{\rho\sigma}:M_\rho\to M_\sigma\) for \(\rho<\sigma\) in \(S\), with \(j_\sigma=k_{\rho\sigma}\circ j_\rho\) and \(\operatorname{crit}(k_{\rho\sigma})=\rho\). The targets \(M_\rho\) are closed under sequences of length less than \(\rho\). In the initial model these \(\rho\)'s are inaccessible: they are measurable in \(M_\rho\) and the latter closure gives the same rank segments below \(\rho\) as \(V\). In particular, \(V_\rho\subseteq M_\rho\).

2. **The actual forcing iteration (FMS pp. 528–529).** Let \(Q\) be the iteration of length \(\kappa\) with supports of size less than \(\mu=\omega\), hence **finite supports**. In FMS's notation, the initial Silver collapse is \(S(\mu,\kappa)\). At stage \(a<\kappa\), denoting the preceding iteration by \(Q_a\), their test for a nontrivial next forcing is that the identity inclusion \(Q_a\cap V_a\hookrightarrow Q_a\) is a neat (regular) embedding. If so, they use the Silver collapse
   \[
   S^{Q_a\cap V_a}(a,\kappa),
   \]
   evaluated in the extension by the indicated smaller regular suborder, and otherwise use the trivial forcing. Here for the two parameters \(d<e\), the Silver collapse \(S(d,e)\) uses partial functions on \(e\times d\), subject to \(p(\xi,\eta)<\xi\), of size less than \(d\) and with the second coordinate bounded below \(d\). In particular, its singleton functions giving the value 0 or 1 at \((d,0)\) are conditions for \(d>1\) and are incompatible. The FMS iteration is \(\kappa\)-cc, with all its conditions in \(V_\kappa\). Write
   \[
   \mathbb Q_\rho=j_\rho(Q) \qquad(\rho\in S).
   \]
   It is the corresponding finite-support iteration of length \(\rho\); it is \(\rho\)-cc in the ambient initial universe by the almost-huge closure, as established in FMS p. 529. Its conditions belong to \(V_\rho\) (also explicitly recalled on p. 535). For each such \(\rho\) the natural embedding of \(Q*S^Q(\kappa,\rho)\) into \(\mathbb Q_\rho\) is neat, and lies within the initial portion through stage \(\kappa\). It is this embedding that fixes the first generic object below.

3. **The base extension and coherent layers (FMS pp. 530–535).** In
   \[
   W=V[G*H],\qquad G*H\text{ generic for }Q*S^Q(\kappa,\Lambda),
   \]
   FMS obtain \(\kappa=\mu^+=\omega_1\), \(\Lambda=\kappa^+=\omega_2\), \(\diamondsuit_\kappa\), and a normal layered ideal \(\mathcal J\) on \(\kappa\). Put \(H_\rho=H\restriction\rho\) (the restriction on the first collapse-coordinate) and \(W_\rho=V[G*H_\rho]\). The models \(W_\rho\) are increasing and every subset of \(\kappa\) in \(W\) appears in one of them. There are ideals \(\mathcal J_\rho\) in these intermediate models with
   \[
   \mathcal J\cap\mathcal P(\kappa)^{W_\rho}=\mathcal J_\rho,
   \]
   and \(\mathcal P(\kappa)^{W_\rho}/\mathcal J_\rho\) is a layer of \(\mathcal P(\kappa)^W/\mathcal J\). The set \(S\) has order type \(\Lambda\), which remains the cardinal \(\kappa^+\) here.

4. **The generic-ultrafilter and representation mechanism (FMS pp. 530–534).** In \(W_\rho\), force with the quotient
   \[
   \mathbb R_\rho=\mathbb Q_\rho/(G*H_\rho).
   \]
   The name \(\dot{\mathcal F}_\rho\) for the corresponding (strong-tower) generic ultrafilter on \(\mathcal P(\kappa)^{W_\rho}\) is defined in FMS. By the definition of \(\mathcal J_\rho\), a subset \(A\subseteq\kappa\) in \(W_\rho\) is outside \(\mathcal J_\rho\) precisely when some quotient condition forces \(A\in\dot{\mathcal F}_\rho\). Moreover, their Claim 7 (pp. 531–532) says that for every condition \(q\) of \(\mathbb Q_\rho\) compatible with the fixed basic generic there is a subset \(A_q\subseteq\kappa\) in \(W_\rho\) such that, for the corresponding generic \(G_\rho\subseteq\mathbb Q_\rho\),
   \[
   A_q\in\mathcal F_\rho\quad\Longleftrightarrow\quad q\in G_\rho.
   \tag{2.1}
   \]
   FMS make the strong towers coherent under the maps \(k_{\rho\sigma}\). Thus for compatible generics under these regular inclusions, \(\mathcal F_\sigma\) restricts to \(\mathcal F_\rho\) on \(\mathcal P(\kappa)^{W_\rho}\). This is exactly the restriction used in their proof that the ideals restrict correctly and the inclusions of layers are regular (pp. 534–535). In particular, for a condition \(q\in\mathbb Q_\rho\) fixed by the factor map, (2.1) holds in any higher layer with that same condition and with the same representative \(A_q\). The generic in the lower quotient is obtained by restricting the higher one along the regular inclusion. These are the compatibility and representation facts we use.

All of these facts are from FMS's concrete construction, and are not asserted for an arbitrary layered ideal. The following step identifies explicit independent coordinates of the quotient system for that construction.

## 3. Nontrivial split coordinates along the coherent layers

We check carefully that for any \(\alpha<\rho\) in \(S\), stage \(\alpha\) of the iteration \(\mathbb Q_\rho\) is one of the *nontrivial* Silver-collapse stages.

First, every condition of \(\mathbb Q_\alpha\) belongs to \(V_\alpha\), and is therefore fixed by \(k_{\alpha\rho}\). Since \(k_{\alpha\rho}(\mathbb Q_\alpha)=\mathbb Q_\rho\), it follows that \(\mathbb Q_\alpha\subseteq\mathbb Q_\rho\) with the same order, and that
\[
\mathbb Q_\alpha=(\mathbb Q_\rho\restriction\alpha)\cap V_\alpha.
\tag{3.1}
\]
For the reverse inclusion in (3.1), a condition in the displayed right hand side lies in \(M_\alpha\) by its rank, is fixed by the factor map, and elementarity gives membership in \(\mathbb Q_\alpha\). All members of \(\mathbb Q_\alpha\) have support below \(\alpha\). The rank segments \(V_\alpha\) agree in the initial universe and in the two targets.

The inclusion in (3.1) is neat. To see this, let \(A\) be any maximal antichain of \(\mathbb Q_\alpha\) in the initial ambient model, or in the larger target. Since \(\mathbb Q_\alpha\) is \(\alpha\)-cc in the ambient model, \(|A|<\alpha\). The closure of \(M_\alpha\) puts \(A\) into \(M_\alpha\), where it is also maximal by absoluteness for this set forcing. The factor map fixes \(A=k_{\alpha\rho}(A)\) pointwise and as a set, using its size less than its critical point. By elementarity \(A\) is maximal in \(\mathbb Q_\rho\). It is hence maximal already in \(\mathbb Q_\rho\restriction\alpha\): a common extension in the full iteration can be restricted to the initial segment. This also proves the neatness predicate internally to \(M_\rho\), as required by the recursive definition there. This is the initial-segment form of the regular inclusions analyzed by FMS in their final proof on p. 535.

Consequently the iteration rule in item 2 of Section 2 uses the nontrivial forcing \(S^{\mathbb Q_\alpha}(\alpha,\rho)\) at stage \(\alpha\) of \(\mathbb Q_\rho\). Its two contradictory singleton conditions at Silver coordinate \((\alpha,0)\) are legitimate in the smaller extension by \(\mathbb Q_\alpha\). In the full iteration, let \(q_\alpha^0\) and \(q_\alpha^1\) be the conditions with support just \(\{\alpha\}\), prescribing by the constant name the singleton value 0 or 1 at that coordinate. Each is a condition; they are incompatible. Their definition does not depend on the larger \(\rho\) except that \(\rho>\alpha\), and factor maps between any two such larger targets fix both of them (they are codes of rank below the earlier target ordinal, or equivalently their canonical constant names have that rank).

Two elementary properties of the finite-support iteration are important here.

- If \(p\in\mathbb Q_\rho\) and \(\alpha\notin\operatorname{supp}(p)\), adding either singleton prescription at the absent stage gives an extension of \(p\). Its earlier segment is stronger than before and all the old later names remain valid conditions. Thus the finite support of \(p\) cannot decide against either of these freshly supplied choices.
- If \(p\) belongs to \(\mathbb R_\rho\), an extension obtained this way belongs to the quotient too. The added stage \(\alpha\) is above \(\kappa\); the entire initial segment through stage \(\kappa\) is unchanged. The base forcing \(Q*S^Q(\kappa,\rho)\) is neatly embedded into that segment, and quotient compatibility with its fixed generic depends only on this segment. Equivalently, any basic-generic condition compatible with the old initial segment is still compatible with the new condition, by taking a common strengthened initial segment and retaining the later coordinates. In particular each \(q_\alpha^0,q_\alpha^1\) belongs to this quotient.

These statements only use finite-support iteration order and the forced existence of the two singleton conditions in the smaller extension. We do not assert that the Silver collapse is a Cohen forcing, or assume a product decomposition of the quotient.

## 4. The family in the actual FMS ideal

For every \(\alpha\in S\), choose one later \(\rho(\alpha)\in S\). In \(W_{\rho(\alpha)}\) apply FMS Claim 7 to \(q_\alpha^0\), obtaining a set \(X_\alpha\subseteq\kappa\) representing that condition as in (2.1). Choose all these representatives in \(W\) using choice. For every \(\rho\in S\) larger than \(\rho(\alpha)\), the coherence in item 4 of Section 2 gives the uniform implication in the quotient at that layer:
\[
\mathcal F_\rho\text{ contains }X_\alpha
\quad\Longleftrightarrow\quad q_\alpha^0\in G_\rho.
\tag{4.1}
\]
To spell out the coherence use here, the restriction of \(G_\rho\) is a lower generic extending the correct \(G*H_{\rho(\alpha)}\); the lower and higher strong-tower ultrafilters agree on the lower subsets of \(\kappa\). The condition \(q_\alpha^0\) is fixed by the factor map, so belongs to that lower generic exactly when it belongs to the higher. Apply Claim 7 in the lower layer. Thus (4.1) follows in the same generic representation as FMS's own layer-inclusion argument.

In particular, \(q_\alpha^0\) forces \(X_\alpha\) to be in the corresponding ultrafilter, while \(q_\alpha^1\), incompatible with \(q_\alpha^0\), forces its complement to be in the ultrafilter. Each of these sides is positive modulo the constructed ideal.

Write \(X_\alpha^0=X_\alpha\) and \(X_\alpha^1=\kappa\setminus X_\alpha\). We claim that in \(W\), for every countably infinite set \(I\subseteq S\) and every flip \(b:I\to 2\),
\[
\boxed{\displaystyle\bigcap_{\alpha\in I}X_\alpha^{b(\alpha)}\in\mathcal J.}
\tag{4.2}
\]
This concerns all countable index sets in \(W\), not just ones from the original huge-cardinal model.

**Proof.** Suppose that \(A=\bigcap_{\alpha\in I}X_\alpha^{b(\alpha)}\notin\mathcal J\). The ordinal \(\Lambda=\kappa^+\) is regular in \(W\) and \(S\) is unbounded in it. Since \(I\) is countable, the ordinals \(\rho(\alpha)\), \(\alpha\in I\), are bounded in \(\Lambda\). By item 3 of Section 2, there is a \(\rho\in S\) larger than all these ordinals with \(A\in W_\rho\). The individual \(X_\alpha\) for \(\alpha\in I\) are also in \(W_\rho\). No claim that the whole countable index set or the whole flip must belong to this particular intermediate model is needed. The inclusions \(A\subseteq X_\alpha^{b(\alpha)}\) are absolute statements about the individual subsets of \(\kappa\) in that model.

By the restriction of the ideal, \(A\notin\mathcal J_\rho\). By the definition of \(\mathcal J_\rho\), choose a quotient condition \(p\in\mathbb R_\rho\) which forces \(A\in\dot{\mathcal F}_\rho\). Its support in \(\mathbb Q_\rho\) is finite. Choose \(\alpha\in I\) outside that support. If \(b(\alpha)=0\), strengthen \(p\) by assigning the value 1 at the absent stage \(\alpha\); if \(b(\alpha)=1\), assign the value 0. By Section 3 this is in the quotient and is an extension of \(p\). By (4.1) it forces \(X_\alpha^{b(\alpha)}\notin\dot{\mathcal F}_\rho\), contradicting \(A\subseteq X_\alpha^{b(\alpha)}\) and \(p\Vdash A\in\dot{\mathcal F}_\rho\). This proves (4.2). \(\square\)

The sequence has length \(|S|=\Lambda=\kappa^+\). We record why this is \(2^\kappa\) in \(W\). In the initial model \(\Lambda=j(\kappa)\) is inaccessible (by the huge hypothesis), and the two-step forcing \(Q*S^Q(\kappa,\Lambda)\) has a dense subset of size \(\Lambda\) and is \(\Lambda\)-cc: \(Q\) is a size-at-most-\(\kappa\) \(\kappa\)-cc iteration, and after it the Silver collapse has the \(\Lambda\)-cc, as used explicitly by FMS; \(\Lambda\) is still inaccessible at that intermediate stage. In the initial model \(\Lambda^{<\Lambda}=\Lambda\), so counting nice names (\(\kappa<\Lambda\) many antichains, each of size less than \(\Lambda\)) bounds the number of names for subsets of \(\kappa\) by \(\Lambda\). Equivalently, use the FMS fact that every such subset is in some \(W_\rho\), where the analogous count bounds its number by the initial cardinal \(\rho\), collapsed to size \(\kappa\) in \(W\). Since \(\Lambda=\kappa^+\) is preserved as that cardinal in \(W\), Cantor's theorem yields \(2^\kappa=\Lambda\).

Thus (4.2) is a sequence of exactly the length required for the flipping criterion, with the stronger conclusion of ideal-nullness rather than just boundedness.

## 5. The weakly normal ultrafilter and Tukey-topness after the last forcing

In \(W\), apply FMS Theorem 2 to the layered ideal \(\mathcal J\) and \(\diamondsuit_\kappa\) from their Theorem 3. Its forcing is \((\kappa^+,\infty)\)-distributive and adds a uniform weakly normal ultrafilter \(U\) on \(\kappa\) extending \(\mathcal J^*\), the dual filter. Let \(W'\) be that extension. The distributivity ensures no new sequences of ordinals of length less than \(\kappa^+\); in particular, there are no new subsets of \(\kappa\), countable subsets of the index set \(S\), or countable flips on such index sets. It also preserves \(\kappa=\omega_1\), \(\Lambda=\kappa^+=\omega_2\), and consequently \(2^\kappa=\Lambda\). Equation (4.2) therefore still holds for every countably infinite flipped subintersection in the final model \(W'\). The ideal is the same set of subsets of \(\kappa\), so the null sets in that equation are still disjoint from \(U\).

For each \(\alpha\in S\), choose the unique side \(Y_\alpha=X_\alpha^{b(\alpha)}\in U\). For any countably infinite \(I\subseteq S\), the restriction of this flip to \(I\) satisfies (4.2), whence
\[
\bigcap_{\alpha\in I}Y_\alpha\in\mathcal J\qquad\text{and so}\qquad
\bigcap_{\alpha\in I}Y_\alpha\notin U.
\]
If some \(B\in U\) were a common lower bound for this family (that is, \(B\subseteq Y_\alpha\) for all \(\alpha\in I\)), upward closure would put the intersection into \(U\), impossible. Thus the family witnesses Tukey-topness by the criterion in Section 1. This reasoning applies to every ultrafilter extending \(\mathcal J^*\) in \(W\), and also in any extension preserving the countable sets of indices and relative cardinalities, in particular \(W'\).

By FMS Theorem 2, the ultrafilter \(U\) in \(W'\) is weakly normal. It is therefore an example required by Question 7.5. Since this is exactly the huge-cardinal layered-ideal instance of the FMS construction, it shows that its weakly normal ultrafilter need not be non-Tukey-top (it is in fact Tukey-top in this instance), addressing the specific construction asked about in Question 7.4. \(\square\)

## 6. Attribution and scope

The forcing and ideal construction, existence and coherence of the strong towers, and the distributive construction of a weakly normal ultrafilter are all due to FMS, *Martin's Maximum, saturated ideals and non-regular ultrafilters. Part II*, Ann. Math. 127 (1988), 521–545. In particular our argument uses their Lemma 5, the iteration on pp. 528–529, Claim 7 on pp. 531–532, the layer compatibility on pp. 534–535, and Theorems 2–3. The new observation in this application is that the individual Silver-collapse stages indexed by their stationary set of coherent factor critical points supply a length-\(2^{\aleph_1}\) sequence whose every infinite flipped subintersection is null modulo the constructed ideal. The proof crucially uses the finite supports obtained when their parameter is \(\mu=\omega\), not a genericity assertion about an arbitrary infinite-support iteration.

The Tukey criterion itself is standard and appears in Benhamou–Moore–Serafin, §4 Proposition 4.7, in the form of the flipping bounded-intersection property. We use the stronger property that the intersections belong to the ideal, making the statement applicable to the FMS weakly normal ultrafilter, not only to uniform ultrafilters generally.

No new ideal construction from large cardinals is claimed, and the sufficient huge-cardinal hypothesis is not claimed necessary. The proof establishes the original existential Question 7.5; the additional consequence for Question 7.4 is about the explicit huge-cardinal layered-ideal instance, not a characterization of all possible layered-ideal inputs to FMS Theorem 2. It does not assert that all weakly normal ultrafilters are Tukey-top—in fact the non-Tukey-top examples in the source remain intact.

**Bounded source and prior-result check (29 December 2026).** The journal's bibliographical record confirms the revised title, Fundamenta Mathematicae 272 (2026), 271–305 and DOI 10.4064/fm250916-29-1. The indexed journal-text excerpts and the downloaded current author-hosted text retain the weak-normal and FMS questions (the latter text labels them 7.4 and 7.5). Searches combining the authors, the exact phrase `weakly normal Tukey-top`, `FMS`, `layered ideal`, and `Silver collapse` located this source, its mirrors, the original FMS construction, and the known κ>ω₁ Cohen-forcing result, but no matching affirmative answer on ω₁ via the FMS quotient. The queries `2507.22307`, `Benhamou Moore Serafin weakly normal`, `weakly normal Tukey top`, `FMS Tukey top`, `layered ideal Tukey`, and `weak normal Silver collapse Tukey` each returned zero indexed matches in Hexagon Math. These checks are bounded; they do not establish exhaustive priority, and the classical forcing and ideal techniques are expressly credited above.

**Independent audit.** Separate readers checked FMS's exact Claim 7 uniform condition representation, cross-layer strong-tower coherence, stage activation and finite-support quotient extension, all countable index sets and flips, and the final distributive weak-normal-ultrafilter forcing. The published question and its author version were independently located, with bounded prior searches as above. No external peer review or Lean verification has been completed. Importance 4.5/5. The explicit canonical-construction consequence for Q7.4 is not counted as another independent original question.
