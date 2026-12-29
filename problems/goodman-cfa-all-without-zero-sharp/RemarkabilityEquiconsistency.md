# Addendum: complete remarkability gives the entire all-forcing CFA hierarchy, and conversely in consistency strength

This is a strengthening of the candidate answer to Goodman Question 3 in the accompanying proof, not a separate solved-question count. It removes the unused proper class of inaccessible correct heights hypothesis and gives a converse lower bound. All models and generic extensions use ZFC.

## Theorem

1. If \(W\) has an \(n\)-remarkable cardinal \(\kappa\), then
\[
W[\operatorname{Coll}(\omega,<\kappa)]
\models \Sigma_n\text{-}\mathrm{CFA}_{<\omega_1}(\mathrm{all}).
\]
2. If \(n\ge2\) and \(U\models\Sigma_n\text{-}\mathrm{CFA}_{<\omega_1}(\mathrm{all})\), then the ordinal \(\kappa=\omega_1^U\) is \((n-1)\)-remarkable in \(L^U\).
3. Therefore the theories \(\mathrm{ZFC}+V=L+\) “there is a completely remarkable cardinal” and \(\mathrm{ZFC}+\{\Sigma_n\text{-}\mathrm{CFA}_{<\omega_1}(\mathrm{all}):1\le n<\omega\}\) are equiconsistent, with the complete-remarkability and simultaneous-CFA assertions understood as the respective standard finite-level schemes. The latter theory remains equiconsistent when \(\neg(0^\sharp\text{ exists})\) is added.

Our claim in (3) is about the entire scheme, not equality of the single-level strengths in (1) and (2). For a fixed level, these results leave a one-level gap.

## 1. Upper bound with arbitrary \(C^{(n)}\) ranks

Retain the notation of the accompanying proof: \(U=W[G]\), \(G\) the actual Lévy collapse generic, \(P,\dot a,b,\lambda,X,\varphi\) an arbitrary official CFA instance in \(U\), \(e\) a finite or countable enumeration of \(X\), and \(t\) a collapse-name for their data tuple (except for \(\varphi\), which is a fixed formula). Remarkability implies inaccessibility, and \(\kappa\) becomes \(\omega_1\) under the collapse. The only modification to the earlier proof is how we transfer the forcing assertion and obtain the lift; we no longer assume the existence of an inaccessible \(C^{(n)}\) target rank.

Let \(S_\kappa=\operatorname{Coll}(\omega,<\kappa)^W\). Choose \(p\in G\) forcing that \(t\) names a tuple of the prescribed types and that the \(P\)-component forces \(\varphi(\dot a,\check b)\). More precisely, we only need the fixed \(\Sigma_n\) forcing assertion
\[
p\Vdash_{S_\kappa} \psi(t),\qquad
\psi(P,\dot a,b,\lambda,e)=
\bigl(1_P\Vdash_P\varphi(\dot a,\check b)\bigr).
\tag{1}
\]
The usual forcing relation for a \(\Sigma_n\) formula is \(\Sigma_n\), including the iterated forcing relation in (1). Any needed elementary syntactic/type statements about extraction of the components and their canonical names are provable using \(\Delta_1\) computation; one can also work with individual names for the components instead of a single tuple. A collapse condition forcing (1) exists by the truth lemma. We may if desired strengthen \(p\) to force all the separate ordinary type claims; those are used only for the actual tuple in the lifting step.

Choose a regular cardinal \(\nu\) of \(W\), above \(\kappa\), the ordinal \(\lambda\), and the hereditary sizes of all the collapse-names in question, with \(2^\kappa<\nu\). Such a \(\nu\) remains regular in \(U\) after the \(\kappa\)-sized forcing. Choose \(\eta\in C^{(n),W}\) above \(\nu+\omega\), and sufficiently high to contain \(t,p,\nu,H_\nu^W\) and all requisite names and data. There is no requirement that \(\eta\) be inaccessible. Apply BGS Proposition 3.2 to the finite ground tuple naming \(p,t,\nu\) to obtain
\[
 i:V_{\bar\eta}^W\to V_\eta^W,\qquad
 \bar\eta\in C^{(n),W}\cap\kappa,\quad
 \delta=\operatorname{crit}(i),\quad i(\delta)=\kappa .
\]
Both rank structures compute the relevant collapse and hereditary sets correctly. For example, \(\nu<\eta\) and \(V_\eta\) is closed under finite rank increases; all set-theoretic comparisons needed to compute \(H_\nu\) and regularity of \(\nu\) have rank at most \(\nu+\omega<\eta\). The corresponding preimage \(\bar\nu<\bar\eta\) is a regular cardinal of \(W\) and \(\bar\nu>\delta\). These facts can also be seen directly by \(\Sigma_1\) downward reflection into the true ranks, since failure of cardinality or regularity is a \(\Sigma_1\) condition on an ordinal. The inequalities \(2^\delta<\bar\nu\) and \(2^\kappa<\nu\) ensure the small collapses and their relevant subsets lie in the respective hereditary structures.

By \(\Sigma_n\)-correctness of \(V_\eta^W\), the ground assertion (1) holds there. Its preimage under \(i\) is the assertion that \(i^{-1}(p)\) forces the preimage forcing assertion. Elementarity puts \(i^{-1}(p)\) in \(S_\delta\), the collapse below \(\delta\). Every element of \(S_\delta\) is fixed (finite ordinal coordinates below \(\delta\)), hence \(i^{-1}(p)=p\in G_\delta\). By \(\Sigma_n\)-correctness of \(V_{\bar\eta}^W\), the reflected assertion holds in the full \(W\). Evaluating it in \(W_0=W[G_\delta]\) gives
\[
 1_{\bar P}\Vdash_{\bar P}^{W_0}
 \varphi(\bar{\dot a},\check{\bar b}),
\tag{2}
\]
where the bars are the interpretations of the preimage names by \(G_\delta\). In particular, (2) was obtained without claiming that the entire \(V_{\bar\eta}\) satisfies ZFC or a forcing theorem for arbitrarily complex formulas.

To obtain the required elementary embedding, restrict \(i\) to the genuine hereditary structures:
\[
 i_H:H_{\bar\nu}^W\longrightarrow H_\nu^W .
\]
The restriction is elementary by relativization of formulas to those hereditary sets inside the rank structures. These regular-cardinal hereditary structures are transitive models of \(\mathrm{ZFC}^{-}\) with Collection. They admit the ordinary small-forcing lifting lemma (Goodman Lemma B.0.4), and their forcing extensions compute the actual hereditary sets (Goodman Lemma B.0.5). Since \(S_\delta\) and \(S_\kappa\) belong to these respective hereditary models and \(i_H[G_\delta]\subseteq G\), the lift is
\[
 i_H^+:H_{\bar\nu}^{W_0}\longrightarrow H_\nu^U .
\]
The ground names were selected in \(H_\nu^W\), and their preimages accordingly lie in \(H_{\bar\nu}^W\); thus their evaluated tuples correspond under this lift. Let \(N=H_{\bar\lambda}^{W_0}\) as computed in its source, and restrict \(i_H^+\) to \(N\). Both hereditary rank parameters are below the respective larger ones. The domains are definable in those larger hereditary structures by the formula for hereditary cardinality, and that formula computes correctly for the smaller parameters because all relevant witnesses have hereditary size below the larger regular bound. Relativize individual formulas to that definable domain; there is no need to assume the entire smaller H-set is an element of the larger H-set. Alternatively choose the larger regular bound initially above the hereditary sizes of those H-sets and their names. The resulting \(\sigma:N\to H_\lambda^U\) is elementary, includes \(X,P,\dot a,b\) in its range, and its range intersected with \(\kappa\) is \(\delta\). The set \(H_{\bar\nu}^{W_0}\) is countable in \(U\), since in \(W\) the hereditary set \(H_{\bar\nu}\subset V_{\bar\eta}\) has size at most \(\bar\eta<\kappa\) (and its extension is obtained by interpreting those names). Consequently \(|N|^U<\kappa\).

The remainder is literally the absorption argument of the accompanying proof. The reflected forcing \(\bar P\in H_{\bar\nu}^{W_0}\) has \(W_0\)-size less than \(\bar\nu<\kappa\); choose a collapse coordinate strictly above its size and \(\delta\). Interpret that actual generic coordinate as a first factor \(F\) generic for \(\bar P\) over \(W_0\), plus a residual collapse generic, using the explicit collapse absorption lemma. Equation (2) and provable persistence give the desired truth in \(U\), which is a further set-forcing extension of \(W_0[F]\). This gives the required \(N\)-generic \(F\) with the collapsed-name truth. It proves (1) of the theorem for every \(n\), without any additional high inaccessible height hypothesis.

## 2. Lower bound in the constructible universe

Assume \(n\ge2\), set \(m=n-1\), and suppose \(U\) satisfies the unbounded axiom at \(\kappa=\omega_1^U\). Let \(L=L^U\). Fix arbitrary \(\theta>\kappa\) in \(C^{(m),L}\) and \(a\in V_\theta^L\), as in BGS Proposition 3.2. Let \(A=V_\theta^L\), and encode the parameter \(b=(\theta,A,a)\).

Use the following statement \(\varphi(b)\):
\[
 A=V_\theta^L,\quad \theta\in C^{(m),L},\quad a\in A.
\tag{3}
\]
It has a \(\Sigma_n\) formulation. Here \(C^{(m)}\) is \(\Pi_m\)-definable (Goodman Corollary 2.1.3, BGS §2). Relativizing formulas of positive Levy complexity to \(L\) preserves that complexity: membership in \(L\) is \(\Sigma_1\), using a hierarchy certificate. In a prenex formula an existential block's guard \(x\in L\) is existential, and a universal block's guard \(x\notin L\) is universal; the guards on bounded quantifiers can be inserted the same way by viewing the corresponding bounded quantifiers as restricted quantification over constructible parameters (elements of a constructible set are constructible). Thus the \(C^{(m),L}\) assertion is \(\Pi_m\). Equality \(A=V_\theta^L\) can be expressed as the conjunction of \(\forall x\in A\,[x\in L\land\operatorname{rank}(x)<\theta]\), a \(\Sigma_1\) property, and \(\forall x\,[(x\in L\land\operatorname{rank}(x)<\theta)\to x\in A]\), a \(\Pi_1\) property; rank bounds are \(\Delta_1\). Adding the bounded membership and tuple checks gives the stated \(\Sigma_{m+1}=\Sigma_n\) complexity. This exact assertion is provably persistent for every set forcing, since \(L\), the ranks of its sets, and its first-order truths of any fixed complexity are unchanged by forcing.

Apply the official CFA to the trivial forcing, \(\varphi(b)\), a sufficiently large regular \(\lambda\) and \(X=\{\kappa\}\). It supplies a countable transitive \(N\) and an elementary \(\sigma:N\to H_\lambda^U\) such that \(b,\kappa\) are in its range and \(\operatorname{ran}\sigma\cap\kappa\) is transitive; moreover the collapsed parameter satisfies (3) in \(U\). Let \(\delta=\sigma^{-1}(\kappa)\). Since the range below \(\kappa\) is an ordinal, induction gives \(\sigma\upharpoonright\delta=\mathrm{id}\) and \(\sigma(\delta)=\kappa>\delta\). Write
\[
 \sigma^{-1}(b)=(\bar\theta,\bar A,\bar a).
\]
The reflected actual truth of (3) says \(\bar A=V_{\bar\theta}^L\) and \(\bar\theta\in C^{(m),L}\). As \(N\) is countable in \(U\), \(\bar\theta<\kappa\), and \(\delta<\bar\theta\) follows from elementarity and \(\kappa<\theta\). Thus the restriction
\[
 j=\sigma\upharpoonright \bar A:V_{\bar\theta}^L\longrightarrow V_\theta^L
\]
is genuinely elementary (relativize each formula to the two set structures), has \(\operatorname{crit}(j)=\delta\), \(j(\delta)=\kappa\), and \(j(\bar a)=a\). This set embedding exists in \(U\); its source and target themselves belong to \(L\).

Now force over \(U\) with the constructible collapse \(\operatorname{Coll}(\omega,<\kappa)^L\) (the finite ordinal conditions are the usual absolute collapse conditions). Let \(G\) be the generic. In \(L[G]\) the ground source \(V_{\bar\theta}^L\) is countable, since \(\bar\theta\in C^{(m),L}\subseteq C^{(1),L}\) and its \(L\)-cardinality is \(\bar\theta<\kappa\). The embedding above still exists in \(U[G]\). The countable-domain embedding absoluteness lemma (BGS Lemma 2.6, including agreement on finitely many values and the critical point) shows that such an embedding exists in \(L[G]\), with the same \(\delta\) and the required images. Explicitly, in \(L[G]\) enumerate the countable source, form the tree of finite partial elementary maps whose constraints include each previous ordinal being fixed as it appears and the two marked images. The tree has a branch in \(U[G]\); if it were well-founded in \(L[G]\), a rank function there would preclude that branch. Hence it has a branch already in \(L[G]\).

This works for arbitrary \(L\)-collapse generics by forcing over \(U\) below any condition; if the corresponding existence assertion were not forced in \(L\), a condition forcing failure could be included in such a generic, contradicting the argument. All chosen parameters \(\bar\theta,\delta,\bar a,\bar A\) are ordinals or members of \(L\); only the embedding itself must be recovered by absoluteness. Therefore \(\kappa\) is \(m\)-remarkable in \(L\). In particular it is inaccessible in \(L\), as also follows from \(1\)-remarkability for \(m\ge1\). No prior existence of \(0^\sharp\), covering, or genericity of \(U\) over \(L\) is needed.

## 3. Equiconsistency of the full schemes

The lower bound applied to \(n=m+1\) for each finite \(m\ge1\) yields n-remarkability at the same constructible ordinal \(\omega_1^U\), hence the complete-remarkability scheme in \(L^U\). In the other direction, start with \(V=L\) and a single completely remarkable cardinal \(\kappa\); the upper bound gives all \(\Sigma_n\)-CFA levels in the same Lévy collapse extension. That extension cannot add \(0^\sharp\), by the classical preservation fact cited in the accompanying proof. This gives exactly (3) of the theorem. For Question 3 itself, BGS Theorem 3.5 shows the starting theory with \(V=L\) and a completely remarkable cardinal is consistent relative to \(0^\sharp\), so the already stated negative answer follows.

## Source details and status

The source of the open question is Goodman's arXiv:2405.09674v1 Question 3, with Definition 3.1.2 and Appendix B, Lemmas B.0.4 (lifting elementary embeddings between transitive ZFC-minus structures) and B.0.5 (small forcing preserves the indicated hereditary structure by name interpretations). BGS, *Generic Vopěnka's Principle, remarkable cardinals, and the weak Proper Forcing Axiom* (2017), authors' PDF https://victoriagitman.github.io/files/GenericVopenkaPrinciples.pdf, supplies the n-remarkable definition, Proposition 3.2, and countable-domain embedding absoluteness Lemma 2.6. The exact lower-bound use of the persistent formula (3) and upper-bound collapse absorption/ground forcing transfer are the proposed new applications. These additions are candidate paper proofs pending independent review; the equiconsistency is for the simultaneous full schemes, not a newly solved second numbered problem.

**Second audit (2026-12-29).** Primary sources rechecked: BGS Proposition 3.2, Lemma 2.6, Theorem 3.5; Goodman Definition 3.1.2, Lemma 2.1.9 and Appendix B.0.4–5. The ground forcing-statement transfer, actual tail absorption, definable hereditary-set restrictions, persistence/complexity of the constructible-rank certificate and descent of the actual countable-image embedding were checked. The converse has a one-level gap at individual finite levels; the exact claim is for the full schemes. This strengthens the same Question 3 candidate and does not increase the count. Not Lean-verified, peer-reviewed, or a certified priority claim.
