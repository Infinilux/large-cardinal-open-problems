# Narrow subsystems of infinite fans and walk trees

**Status (2026-12-29):** completed candidate ZFC proof, not independently human-refereed. This answers both concrete consistency questions at the end of §4 of William Adkisson, [*A Note on Narrow Systems*](https://arxiv.org/html/2610.00934v1) (arXiv:2610.00934v1, 1 October 2026), in the negative. In fact the argument for the walk tree gives a wider stationary-set obstruction, and already works for the coarser tree of walk-length functions. This is not a solution of Adkisson's Questions 1.1, 1.2, or the full characterization requested in Question 1.3.

## 1. Setting and a counting observation

Adkisson's Definitions 2.2 and 2.4 refer to an unbounded index set \(I\subseteq\lambda\), where \(\lambda\) is a regular uncountable cardinal. The levels of a subsystem of a tree \(T\) are nonempty subsets \(S_\alpha\subseteq T_\alpha\), \(\alpha\in I\). The system relation is the restriction of the tree order, and its required pairwise coherence is
\[
\forall\alpha<\beta\text{ in }I\quad
\exists x\in S_\alpha\ \exists y\in S_\beta\ (x\le_T y).
\tag{1}
\]
Its width \(\theta=\sup_{\alpha\in I}|S_\alpha|\) is narrow when \(\theta^+<\lambda\). We use merely (1), not the stronger requirement that every upper node has a selected predecessor at every lower level.

We shall repeatedly use this elementary observation. Given \(\theta^+<\lambda\) and an unbounded set \(J\subseteq I\), take an increasing sequence \(\langle\alpha_\xi:\xi<\sigma\rangle\) in \(J\), with \(\sigma=\max\{\omega,\theta^+\}<\lambda\). Choose \(\beta\in J\) above all these levels. Because \(\lambda\) is regular, such a \(\beta\) exists. For each \(\xi\), use (1) to choose \(x_\xi\in S_{\alpha_\xi}\) and \(y_\xi\in S_\beta\) with \(x_\xi\le_Ty_\xi\). The set \(S_\beta\) has at most \(\theta\) elements, and \(\sigma\) is infinite and strictly larger than \(\theta\). Hence some single \(y\in S_\beta\) equals \(y_\xi\) for infinitely many \(\xi\): otherwise \(\sigma\) would be the union of at most \(\theta\) finite sets, which is impossible, including when \(\theta\) is finite. On any increasing infinite sequence of those indices, the \(x_\xi\)'s form a strictly increasing chain below \(y\), by the tree property of predecessor sets. The same observation applies to a subsystem on a new index set after projecting selected levels.

## 2. The infinite fan has no narrow subsystem

Let \(\lambda\) be regular uncountable. The infinite fan in Adkisson's Example 4.1 is the increasing union of the finite-stage trees \(F_n\), obtained by attaching a new one-fan at the terminal point of every branch of the preceding finite-stage fan. One can include the endpoint of each branch in this description; if the original branch convention uses its terminal limit cut instead, the only property needed below is a bounded old segment.

The initial fan has a root and separate branches of all bounded heights \(<\lambda\). Each new fan is rooted at the corresponding terminal point and introduces only new points above that point. Thus each nonroot point \(x\) of \(F=\bigcup_{n<\omega}F_n\) has a least finite introduction stage \(r(x)\ge1\). In the stage \(F_{r(x)}\) every descendant of \(x\) is still on its one new segment: extensions into further fans have not yet been attached to that segment. This segment has a bound on its heights \(<\lambda\), because its starting height and length are each \(<\lambda\), and a finite ordinal sum of ordinals below the infinite initial ordinal \(\lambda\) remains below \(\lambda\). In particular choose \(h(x)<\lambda\), strictly above the heights of all descendants of \(x\) in \(F_{r(x)}\). This remains a valid description when the terminal point belongs to both consecutive subtrees: introduction stage is the least one. For any descendant \(z\) in the full infinite fan,
\[
x\le_F z,\quad \operatorname{ht}(z)\ge h(x)\quad\Longrightarrow\quad r(z)>r(x).
\tag{2}
\]
The stage function is nondecreasing on chains, because the attachments only add successors to the old tree.

**Theorem 1.** In ZFC, for every regular uncountable \(\lambda\), the infinite fan \(F\) above admits no narrow subsystem.

**Proof.** Suppose \(S\) is a narrow subsystem of width \(\theta\), with index set \(I\) unbounded in \(\lambda\). Let \(\sigma=\max\{\omega,\theta^+\}<\lambda\). Choose by recursion a strictly increasing sequence \(\alpha_\xi\in I\), \(\xi<\sigma\), with \(\alpha_0>0\) and
\[
\alpha_{\xi+1}>\sup_{x\in S_{\alpha_\xi}} h(x).
\]
At limit stages choose a level above the supremum of all earlier chosen levels. All the suprema are below \(\lambda\) by regularity, because \(|S_{\alpha_\xi}|\le\theta<\lambda\) and the recursion has length \(<\lambda\).

Choose \(\beta\in I\) above these \(\sigma\) levels. Apply the counting observation of §1 to obtain a node \(y\in S_\beta\) and infinitely many increasing indices \(\xi_0<\xi_1<\dots\) with \(x_i\in S_{\alpha_{\xi_i}}\), all \(x_i\le_Fy\). As they lie in the predecessor chain of \(y\), \(x_i<_F x_{i+1}\). The construction of levels and (2) give \(r(x_i)<r(x_{i+1})\) for every \(i\). On the other hand, each \(r(x_i)\le r(y)<\omega\), a contradiction. \(\square\)

This proves the negative answer for the exact infinite-fan construction, regardless of whether the ordinary narrow system property holds at \(\lambda\). The same proof applies to any tree presented as an increasing union of countably many initial subtrees such that each nonroot node's cone in its least introduction stage has bounded height.

## 3. Walk-length trees and the stationary-set obstruction

Let \(\lambda\) be regular uncountable and let \(\vec C=\langle C_\gamma:\gamma<\lambda\rangle\) be a \(C\)-sequence, with \(C_\gamma\) closed unbounded in every nonzero limit \(\gamma\), \(C_{\gamma+1}=\{\gamma\}\), and \(C_0=\varnothing\). For \(\xi<\gamma\) define the minimal walk from \(\gamma\) down to \(\xi\) by
\[
\gamma_0=\gamma,\qquad
\gamma_{i+1}=\min(C_{\gamma_i}\setminus \xi)
\]
until \(\gamma_m=\xi\), where \(C_{\gamma_i}\setminus\xi\) means the ordinals in that set at least \(\xi\). Each step is defined since \(C_{\gamma_i}\) is cofinal, and the walk terminates after finitely many steps because ordinals are well-founded. Put
\[
\ell_\gamma(\xi)=m,\qquad \ell_\gamma\colon\gamma\to\omega .
\]
The associated length tree \(L(\vec C)\) has level \(\alpha\) consisting of all functions \(\ell_\gamma\upharpoonright\alpha\), \(\alpha\le\gamma<\lambda\), with ordering by extension. It is a tree of height \(\lambda\) since restrictions belong to the corresponding levels, and each function has exactly one restriction at every smaller level.

Suppose \(\nu<\lambda\) is an infinite regular cardinal and \(A\subseteq E^\lambda_\nu=\{\alpha<\lambda:\operatorname{cf}(\alpha)=\nu\}\) is stationary. Assume
\[
\text{for every }\alpha\in A,\quad
\sup(C_\gamma\cap\alpha)<\alpha\quad\text{whenever }\alpha<\gamma<\lambda .
\tag{3}
\]
Equivalently no \(\alpha\in A\) is an accumulation point of any \(C_\gamma\) with \(\gamma>\alpha\).

**Lemma 2 (local addition law).** If \(\alpha\in A\) and \(\gamma\ge\alpha\), there exist \(\eta(\gamma,\alpha)<\alpha\) and a natural number \(k(\gamma,\alpha)\) such that, for every \(\eta(\gamma,\alpha)<\xi<\alpha\),
\[
\ell_\gamma(\xi)=k(\gamma,\alpha)+\ell_\alpha(\xi).
\tag{4}
\]
For \(\gamma>\alpha\), \(k(\gamma,\alpha)=\ell_\gamma(\alpha)>0\); for \(\gamma=\alpha\), take \(k=0\), \(\eta=0\).

**Proof.** In the nontrivial case write \(\gamma=\gamma_0>\gamma_1>\dots>\gamma_m=\alpha\) for the walk to \(\alpha\). By (3), each \(\sup(C_{\gamma_i}\cap\alpha)<\alpha\) for \(i<m\). Their finite maximum is some bound \(\eta<\alpha\). If \(\eta<\xi<\alpha\), there are no members of \(C_{\gamma_i}\) in \([\xi,\alpha)\), so the least member at least \(\xi\) is the least one at least \(\alpha\), namely \(\gamma_{i+1}\). The walk from \(\gamma\) to \(\xi\) therefore follows its walk to \(\alpha\) and then the walk from \(\alpha\) to \(\xi\). Counting steps proves (4). \(\square\)

For a node \(f\in L_\alpha(\vec C)\) with \(\alpha\in A\), (4) gives a tail identity \(f(\xi)=k_f+\ell_\alpha(\xi)\) beyond a cutoff \(\eta_f<\alpha\). The integer \(k_f\) is independent of the representing \(\gamma\): any two such identities hold simultaneously at some \(\xi<\alpha\), since \(\alpha\) is limit, and natural-number cancellation gives equality. Fix a cutoff \(\eta_f\) for each node.

**Theorem 3.** Under (3), \(L(\vec C)\) has no subsystem of width \(<\nu\). More generally, this holds for every tree admitting a level-preserving map into \(L(\vec C)\) which preserves the tree order.

**Proof.** First consider a purported subsystem \(S\) of \(L\) of width \(\theta<\nu\), indexed by arbitrary unbounded \(I\subseteq\lambda\). For each \(\alpha\in A\), let \(i(\alpha)=\min(I\setminus\alpha)\), allowing \(i(\alpha)=\alpha\) when \(\alpha\in I\). Define
\[
U_\alpha=\{f\upharpoonright\alpha:f\in S_{i(\alpha)}\}.
\]
These are actual nodes in level \(\alpha\), nonempty and of size at most \(\theta\). If \(\alpha<\beta\) in \(A\), then \(i(\alpha)\le i(\beta)\). In case of equality restrict the same selected node at that level. In case of strict inequality apply (1) at \(i(\alpha)<i(\beta)\), and then restrict the comparable pair. Thus \(U\) satisfies (1) on \(A\) and retains width at most \(\theta\). This projection is necessary because the original index set need not be stationary.

For each \(\alpha\in A\) the set of cutoffs \(\{\eta_f:f\in U_\alpha\}\) has cardinal at most \(\theta<\operatorname{cf}(\alpha)=\nu\). Its supremum \(\eta_\alpha\) is therefore \(<\alpha\). Fodor's pressing-down lemma gives a stationary \(J\subseteq A\) on which \(\eta_\alpha=\eta_*\) is constant. For \(\alpha<\beta\) in \(J\) and comparable \(f\in U_\alpha\), \(g\in U_\beta\), we claim
\[
k_f=k_g+\ell_\beta(\alpha)>k_g.
\tag{5}
\]
To see this, apply Lemma 2 separately to the walk from \(\beta\) to \(\alpha\). Choose \(\xi<\alpha\) above both \(\eta_*\) and its cutoff \(\eta(\beta,\alpha)\); such a \(\xi\) exists because \(\alpha\) is limit. The tail identities for \(f\) and \(g\) apply at this same \(\xi\). Because \(f=g\upharpoonright\alpha\),
\[
k_f+\ell_\alpha(\xi)=f(\xi)=g(\xi)
=k_g+\ell_\beta(\xi)
=k_g+\ell_\beta(\alpha)+\ell_\alpha(\xi).
\]
Cancellation in \(\omega\) proves (5), including strictness since \(\beta>\alpha\).

Now \(\theta<\nu<\lambda\) implies \(\theta^+\le\nu<\lambda\). Use the counting observation of §1 with the system \(U\) restricted to \(J\). It produces an increasing infinite chain \(f_0<f_1<\cdots\) with levels in \(J\) below a single top node. By (5), \(k_{f_0}>k_{f_1}>\cdots\) is an infinite decreasing sequence of natural numbers, impossible.

Finally, if \(T\) maps into \(L(\vec C)\) preserving levels and order, any subsystem in \(T\) as in (1) has images of selected nodes defining a subsystem in \(L\) of at most the same width, since the image levels are nonempty and comparable witnesses remain comparable. Distinct nodes at the same level may coalesce, which only decreases the width. At distinct levels the images are still distinct. The first part therefore gives the assertion for \(T\). \(\square\)

Notice that full well-prunedness of the ambient tree or a strong tree property at \(\lambda\) is nowhere assumed. The proof uses a bounded integer tail invariant on stationarily many levels and the pairwise coherence alone.

## 4. Application to the full Specker–Todorčević tree

Fix any infinite regular cardinal \(\mu\), \(\lambda=\mu^+\), and any \(C\)-sequence as above with \(\operatorname{ot}(C_\gamma)\le\mu\) for every limit \(\gamma<\lambda\). Such sequences exist in ZFC: every limit \(\gamma<\mu^+\) has cofinality at most \(\mu\), so one may choose a closed increasing cofinal sequence of that order type. No assumption \(\mu^{<\mu}=\mu\) is needed for this construction.

The set \(A=E^{\mu^+}_\mu\) is stationary. For every \(\alpha\in A\) and \(\gamma>\alpha\), \(C_\gamma\cap\alpha\) is a proper initial segment of \(C_\gamma\) because \(C_\gamma\) has a member at least \(\alpha\). Consequently
\[
|C_\gamma\cap\alpha|<\mu=\operatorname{cf}(\alpha);
\]
this follows from the **ordinal** order-type bound \(\operatorname{ot}(C_\gamma)\le\mu\), not merely a cardinality bound. Thus \(\sup(C_\gamma\cap\alpha)<\alpha\), giving (3).

The tree in Adkisson's Example 4.2 is the standard walk tree in [Kanamori, *The Higher Infinite*, 2nd ed., Theorem 7.10, pp. 78–79](https://www.nzdr.ru/data/media/biblio/kolxoz/M/MA/MAa/Kanamori%20A.%20The%20higher%20infinite..%20Large%20cardinals%20in%20set%20theory%20from%20their%20beginnings%20%282ed.%2C%20Springer%2C%202009%29%28ISBN%203540888667%29%28553s%29_MAa_.pdf#page=98). Specifically, when \(\gamma=\gamma_0>\dots>\gamma_m=\xi\) is the minimal walk, the full walk code is
\[
\rho_\gamma(\xi)=\langle C_{\gamma_i}\cap\xi:i<m\rangle,
\]
and the tree consists of the functions \(\rho_\gamma\upharpoonright\alpha\) for \(\alpha\le\gamma<\mu^+\), ordered by restriction. Taking at each coordinate the length of this finite sequence defines a level-preserving order-preserving map into \(L(\vec C)\). The same map works for the finite-sequence-of-order-types version of the Specker tree from Kanamori's Exercise 7.11, if considered at its natural successor levels: the argument applies to its downward-closed full-level restriction tree also, and any subsystem of its successor-level presentation projects into that restriction tree. In particular the exact full-code tree of Theorem 7.10 is covered.

**Corollary 4.** For every regular infinite \(\mu\), and every such \(C\)-sequence, neither the full Specker–Todorčević walk tree of height \(\mu^+\) nor its walk-length projection has a narrow subsystem.

Indeed, if \(S\) is narrow at \(\mu^+\), its width \(\theta\) satisfies \(\theta^+<\mu^+\), hence \(\theta<\mu\), so Theorem 3 applies with \(\nu=\mu\).

This remains true whether the full-code tree is thin or wide. In particular it applies in every model with the ordinary tree property at \(\mu^+\): one need not invoke the narrow system property. The conclusion is a ZFC impossibility of narrow subsystems for these models and for all other models of the indicated regular-cardinal hypotheses.

## 5. A general nonreflection consequence

Let \(\lambda\) be regular uncountable and \(A\subseteq E^\lambda_\nu\) be stationary and nonreflecting, in the explicit sense that \(A\cap\gamma\) is nonstationary in every limit \(\gamma<\lambda\). For each such \(\gamma\), choose a club \(C_\gamma\subseteq\gamma\) disjoint from \(A\), and use singleton successor clubs. Then condition (3) holds: if a limit \(\alpha\in A\) were an accumulation point of \(C_\gamma\) below \(\gamma\), closedness would give \(\alpha\in C_\gamma\), a contradiction. Theorem 3 yields:

**Corollary 5.** Every such nonreflecting stationary set has a associated \(C\)-sequence walk tree with no subsystem of width less than \(\nu\), even after passing to the coarse walk-length tree.

More generally avoidance of accumulation points, rather than avoidance of the stationary set itself, is the precise sufficient hypothesis of the theorem. The same argument therefore works for arbitrary stationary sets and \(C\)-sequences satisfying (3), not only in the usual successor-of-regular setting. This gives a structural obstruction additional to the absence of well-pruned subtrees considered by Adkisson.

These conclusions do not characterize which arbitrary trees admit narrow subsystems, nor prove anything directly about the implication from the strong tree property to SCH. They settle the two concrete open consistency cases at the end of §4 and establish the stationary-set generalization.

## Sources and priority check

- Adkisson, [*A Note on Narrow Systems*, arXiv:2610.00934v1](https://arxiv.org/html/2610.00934v1), Definitions 2.2, 2.4, Examples 4.1, 4.2 and the final sentence of §4. The proofs here address precisely the two trees singled out in that sentence.
- Kanamori, [*The Higher Infinite*, second edition, Theorem 7.10, Exercise 7.11](https://www.nzdr.ru/data/media/biblio/kolxoz/M/MA/MAa/Kanamori%20A.%20The%20higher%20infinite..%20Large%20cardinals%20in%20set%20theory%20from%20their%20beginnings%20%282ed.%2C%20Springer%2C%202009%29%28ISBN%203540888667%29%28553s%29_MAa_.pdf#page=98), for the exact minimal-walk construction. The local walk concatenation identity is a standard elementary minimal-walk identity; the narrow-subsystem argument and combination with projections, pressing down, and the top-level counting obstruction are the contribution here. The fan proof likewise uses the counting mechanism already visible in Adkisson's Theorem 3.13 with a different, increasing finite stage invariant, rather than assuming a fan degree exists.
- [Lambie-Hanson, *Narrow systems revisited*, arXiv:2304.02132](https://arxiv.org/abs/2304.02132) and [Lambie-Hanson, *Squares and narrow systems*, arXiv:1510.04067](https://arxiv.org/abs/1510.04067) provide the broader context; neither is being used as an unproved substitute for the two assertions above.

Priority checked 2026-12-29: direct arXiv and public web searches of the exact identifier, title, author, Specker tree and infinite-fan narrow-subsystem phrases found the original paper and open-problem trackers, but no later answer to these two cases. GitHub repository search for \`2610.00934\` yielded no matches; \`Adkisson\` referred only to unrelated papers. Live [WRS library](https://worldresearchstate.com/research/) search found 0 matching works for \`2610.00934\` and \`Adkisson\`; two \`Specker\` matches were unrelated. Live [Hexagon search](https://hexagonmath.org/search?q=narrow+system) found 0 works for \`narrow system\`; its five \`Specker\` matches concerned Kochen–Specker quantum contextuality, not set theory. Public AFTD and aiXiv searches revealed no matching result. These are positive search records, not a guarantee of absolute priority or independently human-verified correctness.
