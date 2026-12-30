# All-forcing correct forcing axioms at \(\omega_1\) do not imply \(0^\sharp\)

**Source problem.** Ben Goodman, *\(\Sigma_n\)-correct Forcing Axioms* (2024), arXiv:2405.09674v1, §3.4, Question 3, printed p. 76 (PDF p. 83): does \(\Sigma_n\text{-}\mathrm{CFA}_{<\omega_1}(\mathrm{all})\) imply existence of \(0^\sharp\)? Here \(\mathrm{all}\) is the class of every set forcing and \(n\) is a positive integer. This is the full, unbounded axiom of Definition 3.1.2, not merely the bounded or virtual version.

**Result (candidate complete relative-consistency negative answer).** If \(0^\sharp\) exists in an ambient universe, then there is a set-forcing extension \(L[G]\) of the constructible universe such that, simultaneously for every positive integer \(n\),
\[
L[G]\models \mathrm{ZFC}+\neg(0^\sharp\text{ exists})+
\Sigma_n\text{-}\mathrm{CFA}_{<\omega_1}(\mathrm{all}).
\]
Thus consistency of \(\mathrm{ZFC}+0^\sharp\text{ exists}\) suffices to refute the implication in Question 3 at every level, even jointly for the entire finite hierarchy. This is a relative consistency result, not an unconditional proof that the theory is consistent.

## 1. The precise collapse lemma

For a transitive universe \(W\models\mathrm{ZFC}\), write \(C^{(n),W}\) for the ordinals \(\eta\) for which \(V_\eta^W\prec_{\Sigma_n}W\), with \(n\geq1\). Suppose that:

* \(\kappa\) is an inaccessible \(n\)-remarkable cardinal of \(W\) in the sense of Bagaria–Gitman–Schindler (BGS, Definition 3.1);
* there are arbitrarily large inaccessible \(\eta\in C^{(n),W}\).

Let \(G\subseteq\operatorname{Coll}(\omega,<\kappa)^W\) be generic over \(W\). Then \(W[G]\models \Sigma_n\text{-}\mathrm{CFA}_{<\omega_1}(\mathrm{all})\).

We use the standard finite-support product presentation of the Lévy collapse, with coordinate \(\operatorname{Coll}(\omega,\xi)\) at each infinite ordinal \(\xi<\kappa\), as finite partial functions from \(\omega\) into \(\xi\). Its generic below any inaccessible \(\delta<\kappa\) is \(G_\delta=G\upharpoonright\delta\); the complementary tail is generic over \(W[G_\delta]\). It forces \(\kappa=\omega_1\).

The form of \(n\)-remarkability with parameters is precisely BGS Proposition 3.2: if \(\eta>\kappa\) belongs to \(C^{(n),W}\) and \(t\in V_\eta^W\), then in this same collapse extension \(W[G]\) there are \(\bar\eta<\kappa\) in \(C^{(n),W}\) and an elementary embedding
\[
i:V_{\bar\eta}^W\longrightarrow V_\eta^W,\qquad
i(\operatorname{crit}i)=\kappa,\quad t\in\operatorname{ran}i.
\tag{1}
\]
This is an internal theorem of \(W\) about its collapse extensions: no embedding from an outer universe is assumed to belong to \(W[G]\).

### 1.1. Reflect arbitrary forcing data, not just small parameters

Work in \(U=W[G]\). Fix any instance of Goodman's Definition 3.1.2 with bound \(\omega_1^U=\kappa\). Thus \(P\in U\) is a set poset, \(\dot a\) is a \(P\)-name, \(b\) is a parameter, \(\lambda>\kappa\) is regular in \(U\) with \(P,\dot a,b\in H_\lambda^U\), \(X\subseteq H_\lambda^U\) is countable, and \(\varphi\) is a provably all-forcing-persistent \(\Sigma_n\) formula such that
\[
 U\models 1_P\Vdash_P\varphi(\dot a,\check b).
\tag{2}
\]
Persistence means ZFC proves that whenever \(\varphi(z,w)\) holds, it continues to hold with those same two set parameters in any set-forcing extension. If \(X\) is finite or empty use an enumeration with finite domain (otherwise use an \(\omega\)-sequence); call it \(e\), with range \(X\). Choose a ground collapse-name \(t\in W\) whose value is \((P,\dot a,b,\lambda,e)\). In particular, \(t\) names the whole given forcing instance and enumeration, not just parameters in \(H_\kappa\).

Choose an inaccessible \(\eta>\kappa\) in \(C^{(n),W}\) so large that \(t\in V_\eta^W\), and large enough to contain the collapse and ranks needed to evaluate this data. Apply (1). Put \(\delta=\operatorname{crit}(i)\), so \(i(\delta)=\kappa\) and \(\delta<\bar\eta<\kappa\). Since \(\kappa\) is inaccessible in the target and \(\eta>\kappa\), the source regards \(\delta\) as inaccessible. This is also true in \(W\): all ordinals, power sets, cofinality witnesses and cardinal comparison functions relevant to \(\delta\) lie in \(V_{\bar\eta}^W\), since \(\bar\eta\in C^{(1),W}\) (in particular, \(\bar\eta\) is a beth fixed point and a limit cardinal). The standard collapse below \(\delta\) belongs to \(V_{\bar\eta}^W\); by its uniform definition \(i(\operatorname{Coll}(\omega,<\delta)^W)=\operatorname{Coll}(\omega,<\kappa)^W\).

Each individual collapse condition below \(\delta\) is fixed by \(i\): it is a finite set of finite tuples of ordinals below \(\delta\) and natural numbers. Hence \(i[G_\delta]\subseteq G\). Both generics are genuinely generic over the corresponding rank models, being restrictions of the actual \(W\)-generic \(G\). The lifting lemma therefore gives, in \(U\),
\[
 i^+:S=V_{\bar\eta}^{W}[G_\delta]\longrightarrow
 T=V_\eta^{W}[G].
\tag{3}
\]
There is no need to choose any new generic externally. The ground target \(V_\eta^W\) satisfies ZFC since \(\eta\) is inaccessible; the ground source does so by elementary equivalence, so the ordinary forcing/lifting theorem for transitive set models applies. The lift evaluates names by \(i^+(\tau^{G_\delta})=i(\tau)^G\). As \(t\) belongs to \(\operatorname{ran}i\), its value belongs to \(\operatorname{ran}i^+\), with a preimage tuple
\[
(\bar P,\bar{\dot a},\bar b,\bar\lambda,\bar e)\in S.
\tag{4}
\]
The assertion that the ground preimage of \(t\) is a collapse-name also reflects by elementarity.

Goodman's Lemma 2.1.9 states that the \(C^{(n)}\) property of a rank is preserved by forcing lying in that rank, and its names give the corresponding extension rank. Applying it respectively to the two collapses yields
\[
T=V_\eta^U\prec_{\Sigma_n}U,\qquad
S=V_{\bar\eta}^{W[G_\delta]}\prec_{\Sigma_n}W[G_\delta].
\tag{5}
\]
In particular (3) is an elementary embedding between actual rank segments of the two indicated universes, not an embedding that merely sees incorrect versions of their hereditary-size structures.

### 1.2. The countable elementary model required in the axiom

In \(S\) take \(N=H_{\bar\lambda}^{S}\). The lifted map sends \(N\) as a set to \(H_\lambda^{T}=H_\lambda^U\). For the latter equality, \(\lambda<\eta\), \(\eta\) is still inaccessible in \(U\) after forcing of size \(\kappa<\eta\), and \(H_\lambda\) together with the witnesses to all its hereditary-cardinality comparisons is computed correctly in \(V_\eta^U\). Since \(N\) and \(H_\lambda^U\) are internally definable set structures, elementarity of \(i^+\) gives an elementary restriction
\[
\sigma=i^+\upharpoonright N:N\longrightarrow H_\lambda^U.
\]
Both \(P,\dot a,b\) and their preimages in (4) belong to the corresponding hereditary-size structures. The preimage \(\bar e\) has the same finite or countable ordinal domain as \(e\), because \(i^+\) fixes the natural numbers and \(\omega\). For every index in that domain, \(\bar e(k)\in N\) by elementarity, and \(i^+(\bar e(k))=e(k)\). Consequently \(X\subseteq\operatorname{ran}\sigma\), as required even when \(X\) is countably infinite.

The ground rank \(V_{\bar\eta}^W\) has size \(\bar\eta<\kappa\) in \(W\), since \(\bar\eta\in C^{(1),W}\) is a beth fixed point. It is therefore countable in \(U\). Every member of \(S\) is an interpretation by \(G_\delta\) of one of those ground names, so \(S\), and hence \(N\), are countable in \(U\). The map (3) fixes every ordinal below \(\delta\) and sends \(\delta\) to \(\kappa\). Since \(\bar\lambda>\delta\) (reflected from \(\lambda>\kappa\)), all ordinals below \(\delta\) belong to \(N\). No ordinal at least \(\delta\) maps below \(\kappa\). Thus \(\operatorname{ran}\sigma\cap\kappa=\delta\) is transitive. This verifies the full elementary-submodel side of Definition 3.1.2.

### 1.3. Transfer the forcing assertion all the way to a smaller global universe

The forcing relation for a fixed \(\Sigma_n\) formula, including \(n=1\), has a \(\Sigma_n\) definition (Goodman, Lemma 2.1.9 and the forcing-relation complexity discussion preceding it). The operations of forming canonical names and evaluating names are absolute for the transitive ranks in question. Using (5) on (2), then (3), then (5) again, we obtain
\[
\begin{aligned}
T&\models 1_P\Vdash_P\varphi(\dot a,\check b),\\
S&\models 1_{\bar P}\Vdash_{\bar P}\varphi(\bar{\dot a},\check{\bar b}),\\
W[G_\delta]&\models 1_{\bar P}\Vdash_{\bar P}
                    \varphi(\bar{\dot a},\check{\bar b}).
\end{aligned}
\tag{6}
\]
The final line is essential: mere genericity over the small set model \(S\) would not permit a persistence argument in \(U\).

The original forcing \(P\) need not have size below \(\kappa\). In contrast the reflected forcing \(\bar P\in S\) does have size less than \(\kappa\) in the full intermediate universe \(W[G_\delta]\). Indeed, \(\bar\eta<\kappa\), the first collapse has size \(\delta<\bar\eta\), and \(\bar\eta\) remains a beth fixed point by (5). In particular a set in \(V_{\bar\eta}^{W[G_\delta]}\) has cardinality less than \(\bar\eta\). Alternatively the set of ground names for elements of \(S\) has size below \(\kappa\) already in \(W\). The inaccessible cardinal \(\kappa\) is preserved by forcing of size \(\delta<\kappa\).

### 1.4. Absorb the reflected forcing into the actual tail

**Collapse absorption lemma.** In any ZFC universe \(W_0\), if \(\nu\) is an infinite cardinal and a nonempty forcing \(R\) has dense subset of size at most \(\nu\), then
\[
 R*\operatorname{Coll}(\omega,\check\nu)
 \quad\text{is forcing-equivalent to}\quad
 \operatorname{Coll}(\omega,\nu).
\tag{7}
\]
For clarity, here is the usual density-tree proof. The two-step forcing has a dense suborder of size at most \(\nu\), consisting of a condition in the small dense subset of \(R\) together with a decided finite collapse condition. Its Boolean completion \(B\) has the property that below every nonzero element there is an antichain of size \(\nu\) (first pass to a two-step condition and split an unused collapse coordinate into its \(\nu\) possible values); no antichain is larger than \(\nu\). It forces a chosen ground dense subset \(\{d_\xi:\xi<\nu\}\subseteq B^+\) to have a countable enumeration. Let \(\dot f:\omega\to\nu\) be a name for a surjection.

Build a tree of nonzero Boolean elements rooted at \(1\), with nodes indexed by \({}^{<\omega}\nu\). At the next level below a node on level \(m\), first refine to a maximal antichain deciding \(\dot f(m)\) and, for its decided value \(\xi\), deciding whether its elements lie below \(d_\xi\) or its complement. Then refine each nonzero piece to a maximal antichain of size \(\nu\); the resulting level below the node has exactly \(\nu\) pieces and these can be indexed by \(\nu\). Every finite level is maximal. The tree is dense: given \(d_\xi\), there is a nonzero condition below it forcing \(\dot f(m)=\xi\) for some \(m\). It must be compatible with a level \(m+1\) node, which decides that value and is therefore below \(d_\xi\) by construction. The tree, ordered by extension, is \({}^{<\omega}\nu\) and densely embeds in \(B^+\), proving (7).

Apply (7) in \(W_0=W[G_\delta]\) to \(R=\bar P\). Choose an infinite cardinal \(\nu\) of \(W_0\) strictly between \(\max(\delta,|\bar P|^{W_0})\) and \(\kappa\); it exists by inaccessibility. The coordinate \(\operatorname{Coll}(\omega,\nu)\) occurs in the product tail above \(\delta\) and its restriction of \(G\), denoted \(K_\nu\), is \(W_0\)-generic. The other coordinates of the tail remain generic over \(W_0[K_\nu]\). Use a forcing equivalence (7) belonging to \(W_0\) to interpret this actual coordinate generic as a two-step generic for \(\bar P*\operatorname{Coll}(\omega,\check\nu)\). Its first factor \(F\) is \(\bar P\)-generic over the entire \(W_0\), and
\[
 W_0[K_\nu]=W_0[F][H]
\]
for the associated second factor \(H\). It follows that \(F\in U\) and \(U\) is a further set-forcing extension of \(W_0[F]\).

By (6), \(W_0[F]\models\varphi(\bar{\dot a}^{F},\bar b)\). Provable persistence for all set forcings now gives
\[
 U\models\varphi(\bar{\dot a}^{F},\bar b).
\tag{8}
\]
Further, every dense subset of \(\bar P\) belonging to \(N\) is an actual dense subset in \(W_0\), since \(N\) is a transitive structure containing \(\bar P\) (density is bounded in the poset and its subset). Therefore \(F\) is \(N\)-generic. Equations (4) and (8) give precisely \(\varphi(\sigma^{-1}(\dot a)^F,\sigma^{-1}(b))\). All conditions of Goodman's official Definition 3.1.2 at \(\omega_1\) have now been verified. This proves the collapse lemma. It does not use equivalence of alternative axiom formulations, some of which are stated in the source only for \(\kappa>\omega_1\).

## 2. Apply the collapse lemma in \(L\)

In an ambient universe with \(0^\sharp\), choose any Silver indiscernible \(\kappa\). It is inaccessible in \(L\), and BGS Theorem 3.5 proves that it is completely remarkable in \(L\): it enjoys \(n\)-remarkability for every positive integer \(n\). Their Proposition 3.2 supplies exactly (1), in the collapse extension of \(L\). These are published results about the constructible universe, not assumptions of elementary embeddings that might only live in the ambient universe.

For each fixed positive integer \(n\), there are arbitrarily large inaccessible \(\eta\in C^{(n),L}\). The Silver indiscernibles form an externally definable closed unbounded class, all its members being inaccessible in \(L\). The class \(C^{(n),L}\) is also externally definable (for this fixed \(n\)) and closed unbounded by reflection in \(L\). Their intersection is unbounded: above any starting ordinal, recursively choose a larger member of each class alternately, and take the supremum of the resulting increasing \(\omega\)-sequence in the ambient universe. Closure of the two classes puts the supremum into both. Thus the second hypothesis of the collapse lemma holds for every \(n\).

Now force over the ambient universe with the set poset \(\operatorname{Coll}(\omega,<\kappa)^L\), and take its generic \(G\). It is also \(L\)-generic. Work with the inner universe \(U=L[G]\). The collapse lemma, applied with \(W=L\), holds for each positive integer \(n\) with the same \(G\) and \(\kappa=\omega_1^U\).

Finally \(U\) does not contain \(0^\sharp\). Indeed the Lévy collapse is weakly homogeneous in \(L\), so it adds no ordinal-definable real: for a uniquely ordinal-definable real, weak homogeneity decides every membership assertion from the top condition, and Separation in \(L\) produces the real there. If \(0^\sharp\) existed in \(U\), it would be a uniquely parameterfree definable real, hence a member of \(L\), impossible by the classical absoluteness of the predicate defining \(0^\sharp\) and its nonconstructibility. Equivalently, invoke the classical fact that set forcing cannot create \(0^\sharp\). This establishes the desired negative answer.

The preceding assertion is the conjunction of all standard finite axiom levels (a schema); it does not require a single global truth predicate for unbounded formula complexity. For the external provable-persistence scheme of Goodman's §3.5, the argument just given suffices. In transitive models the internal interpretation yields the same persistence proofs, since proof codes and arithmetic are absolute.

## Sources and priority

* B. Goodman, *\(\Sigma_n\)-correct Forcing Axioms*, arXiv:2405.09674v1 (2024), [PDF](https://arxiv.org/pdf/2405.09674), Definition 3.1.2 (printed pp. 58–59), Lemma 2.1.9 (pp. 33–34), Question 3 (p. 76). The question concerns precisely the regular uncountable bound \(\omega_1\) in the all-set-forcing version. The official definition, not a weaker bounded/virtual axiom, was used throughout.
* J. Bagaria, V. Gitman, R. Schindler, *Generic Vopěnka's Principle, remarkable cardinals, and the weak Proper Forcing Axiom*, Archive for Mathematical Logic 56 (2017), 1–20, DOI [10.1007/s00153-016-0511-x](https://doi.org/10.1007/s00153-016-0511-x); [authors' PDF](https://victoriagitman.github.io/files/GenericVopenkaPrinciples.pdf), Definition 3.1, Proposition 3.2 and Theorem 3.5. We explicitly credit both the correct small-embedding theorem and the complete remarkability of Silver indiscernibles in \(L\); the new application is their collapse-to-the-actual-unbounded-CFA argument, especially passing (6) to the smaller global universe and absorbing its small forcing into the original collapse generic.
* T. Jech, *Set Theory*, Springer, 2003, Chapter 18 (Silver's theorem; Corollary 18.3 gives inaccessibility of Silver indiscernibles in \(L\)). The existence of the closed unbounded class of Silver indiscernibles and their inaccessibility are classical.
* Standard preservation of correctness under small forcing is used exactly as proved in Goodman's Lemma 2.1.9; the collapse absorption step was proved above.

Search performed against the current repository commit index for Goodman, CFA, remarkable and correct forcing; no matching existing mathematical contribution was found. Public web/arXiv searches combining the exact source problem with remarkable cardinals and \(0^\sharp\), and public search-index checks for Hexagon, found Goodman's original open question and relevant known virtual forcing axioms, but no located answer to this exact unbounded all-forcing question. The direct live Hexagon database could not be exhaustively searched, so novelty remains provisional. The standard \(n\)-remarkable theorems and all known source lemmas above are credited. Status: detailed AI-assisted paper-proof candidate, independent audit requested; not peer reviewed or Lean-verified.

**Second mathematical audit (2026-12-29).** Checked the primary definitions and exact statements of Goodman 3.1.2, 2.1.9, Question 3 and BGS 3.2/3.5. Verified the actual collapse lift, the entire countable X in the image via an enumerating name, correct forcing relation in both global universes, and the tail absorption/density-tree proof. The regular H-level comparison is made in a target inaccessible rank; no ω₁ case of the alternative-formulation equivalence is assumed. Searches of the v1 source and accessible public indexes and repository found no exact previous answer; the full live priority databases were not independently checked. This is an AI-assisted candidate proof, not human peer review or machine verification.
