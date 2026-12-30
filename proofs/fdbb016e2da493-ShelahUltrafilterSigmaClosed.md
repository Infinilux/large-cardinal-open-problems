# Countable directed completeness of the iterated-Fin filter forcing

**Source.** E. Balderas, D. Chodounský and O. Guzmán, *Shelah ultrafilters*, [arXiv:2512.08081v1](https://arxiv.org/abs/2512.08081), Question 73, p. 19. The question asks whether the forcing \(\mathbb Q\) of filters on \(\omega\) whose dual ideal is isomorphic to some \(\mathrm{fin}^\alpha\), \(\alpha<\omega_1\), is \(\sigma\)-closed. Extension of a filter is the strengthening direction relevant to the question, as with the tree forcing in the paper's Section 3. (In the opposite order the countable lower-bound question is trivial since the cofinite filter is a least element.)

**Answer:** Yes, in ZFC. We prove the stronger-direction statement explicitly: every increasing sequence of such filters has a common extension still in \(\mathbb Q\).

## 1. Notation and the rank change fact

Use exactly the Fubini powers \(\mathrm{Fin}^\alpha\) on \(X_\alpha\) in Definition 11 of the source, not the alternative inductive limits sometimes denoted by subscripts. Thus \(X_0=\{0\}\) and \(\mathrm{Fin}^0=\{\varnothing\}\), \(\mathrm{Fin}^1=\mathrm{Fin}\) on \(\omega\), and
\[
 X_{\alpha+1}=\omega\times X_\alpha,
 \qquad
 \mathrm{Fin}^{\alpha+1}=\mathrm{Fin}\times\mathrm{Fin}^\alpha.
\]
For a nonzero limit \(\lambda<\omega_1\),
\[
 X_\lambda=\bigsqcup_{\beta<\lambda}X_\beta
   =\bigcup_{\beta<\lambda}(\{\beta\}\times X_\beta).
\]
A subset of this last union belongs to \(\mathrm{Fin}^\lambda\) just when its section belongs to \(\mathrm{Fin}^\beta\) for all sufficiently large \(\beta<\lambda\). For successor powers the analogous test is that all but finitely many sections are small. Nonzero powers have countably infinite base sets and contain all finite sets.

We will use the following fact for \(1\le\eta\le\theta<\omega_1\): there is a **bijection**
\[
 h:X_\theta\longrightarrow X_\eta
 \quad\text{such that}\quad
 h^{-1}[C]\in\mathrm{Fin}^\theta
 \ \ (C\in\mathrm{Fin}^\eta).
 \tag{1}
\]
For completeness, the existence of a Katětov map (without bijectivity) follows by induction on \(\theta\). If \(\eta=\theta\) take the identity. If \(\theta=\zeta+1>\eta\), compose projection to \(X_\zeta\) with the preceding map to \(X_\eta\). If \(\theta>\eta\) is a limit, for each \(\eta\le\zeta<\theta\) apply the preceding map to the \(X_\zeta\) section, and map the bounded initial part arbitrarily to \(X_\eta\). In each case pullbacks of small sets are small by the defining Fubini test.

To upgrade to a bijection, apply the source's Theorem 12: if \(\mathrm{Fin}^\eta\le_K\mathcal I\), it has a bijective Katětov witness. This is Barbarski–Filipów–Mrożek–Szuca, [*When does the Katětov order imply that one ideal extends the other?*](https://www.impan.pl/en/publishing-house/journals-and-series/colloquium-mathematicum/all/130/1/86917/when-does-the-katetov-order-imply-that-one-ideal-extends-the-other), Colloq. Math. 130 (2013), 91–102, Example 4.1. Their Section 2.2 explicitly uses the same successor and bounded-limit powers; their property Kat is the assertion that a Katětov reduction can be replaced by a bijective one.

## 2. A positive-set embedding lemma

**Lemma.** Let \(1\le\alpha<\omega_1\), and let \(A\subseteq X_\alpha\) be \(\mathrm{Fin}^\alpha\)-positive. There are a nonzero countable ordinal \(\gamma\) and an injection \(f:X_\gamma\to A\) such that
\[
 f^{-1}[C]\in\mathrm{Fin}^\gamma
   \qquad(C\in\mathrm{Fin}^\alpha).
 \tag{2}
\]

**Proof.** Induct on \(\alpha\). For \(\alpha=1\), the set \(A\) is infinite, and any bijection from \(\omega\) onto \(A\) works with \(\gamma=1\).

If \(\alpha=\beta+1\) with \(\beta\ge1\), choose distinct column indices \(i_n\) for \(n<\omega\) such that each section \(A_{i_n}\subseteq X_\beta\) is positive for \(\mathrm{Fin}^\beta\). There are infinitely many by positivity of \(A\). Put \(\beta_n=\beta\) for all \(n\).

If \(\alpha\) is a nonzero limit, positivity instead gives an unbounded set of \(i<\alpha\) such that \(A_i\) is positive for \(\mathrm{Fin}^i\). Choose a strictly increasing cofinal sequence \(i_n\) of such ordinals, all at least 1, and put \(\beta_n=i_n\).

In either case apply the inductive hypothesis to every \(A_{i_n}\). This gives injections \(f_n:X_{\gamma_n}\to A_{i_n}\) satisfying (2) for \(\beta_n\) in place of \(\alpha\), with \(1\le\gamma_n<\omega_1\). Let \(\theta=\sup_n\gamma_n\), a nonzero countable ordinal. By (1) choose bijections \(h_n:X_\theta\to X_{\gamma_n}\) that pull small sets back to small sets. Define
\[
 f:X_{\theta+1}=\omega\times X_\theta\longrightarrow A,
 \qquad
 f(n,x)=(i_n,f_n(h_n(x))).
\]
This is injective: distinct rows have different column labels and each row map is injective. For \(C\in\mathrm{Fin}^\alpha\), the sections \(C_{i_n}\) belong to \(\mathrm{Fin}^{\beta_n}\) for all but finitely many \(n\). In the successor case this is because the \(i_n\) are distinct; in the limit case because they are strictly increasing and cofinal. For every such \(n\),
\[
 (f^{-1}[C])_n=h_n^{-1}[f_n^{-1}[C_{i_n}]]
   \in\mathrm{Fin}^\theta.
\]
The successor Fubini test gives \(f^{-1}[C]\in\mathrm{Fin}^{\theta+1}\), proving the lemma with \(\gamma=\theta+1\). \(\square\)

Notice that by transport under an isomorphism the lemma applies equally to positive subsets of an ideal on \(\omega\) isomorphic to a nonzero power.

## 3. Amalgamating a countable increasing chain

**Theorem.** Suppose \(\mathcal I_0\subseteq\mathcal I_1\subseteq\cdots\) are ideals on \(\omega\), each isomorphic to some \(\mathrm{Fin}^{\alpha_n}\) for \(1\le\alpha_n<\omega_1\). Then there exists an ideal \(\mathcal J\) on \(\omega\), itself isomorphic to some nonzero countable successor power \(\mathrm{Fin}^{\gamma+1}\), which contains every \(\mathcal I_n\).

**Proof.** If the chain is eventually constant, its final member already supplies the required common extension for Question 73. To obtain a successor power even in that case, apply (1) to its base rank \(\alpha\) and \(\alpha+1\), and transport the larger power to \(\omega\).

Otherwise pass to a cofinal strictly increasing subsequence, denoted by the same symbols. Choose
\[
 C_n\in\mathcal I_{n+1}\setminus\mathcal I_n,
 \qquad A_n=C_n\setminus\bigcup_{i<n}C_i.
\]
For \(i<n\), \(C_i\in\mathcal I_{i+1}\subseteq\mathcal I_n\). Their finite union belongs to \(\mathcal I_n\). Hence \(A_n\notin\mathcal I_n\), since otherwise \(C_n\) would also be small in \(\mathcal I_n\). Moreover the \(A_n\) are pairwise disjoint.

Using the lemma and the isomorphism of \(\mathcal I_n\) with its specified power, choose injections \(f_n:X_{\gamma_n}\to A_n\) that pull every member of \(\mathcal I_n\) back into \(\mathrm{Fin}^{\gamma_n}\). Let \(\gamma=\sup_n\gamma_n\). By (1), after precomposing each \(f_n\) with an appropriate bijective Katětov map, we have injections
\[
 g_n:X_\gamma\to A_n,
 \qquad
 g_n^{-1}[C]\in\mathrm{Fin}^\gamma
 \quad(C\in\mathcal I_n).
\]
Their ranges \(B_n=g_n[X_\gamma]\) are pairwise disjoint and infinite. Set
\[
 B_*=\omega\setminus\bigcup_{n\ge1} B_n.
\]
Since \(B_*\supseteq B_0\), this is countably infinite. Define a bijection
\[
 H:X_{\gamma+1}=\omega\times X_\gamma\longrightarrow\omega
\]
by \(H(n,x)=g_n(x)\) for \(n\ge1\), and any bijection from row 0 onto \(B_*\). In particular, this is a bijection onto the entire original base set, not just an injection into a positive subset.

For \(C\in\mathcal I_m\), every row \(n\ge\max\{1,m\}\) satisfies \(C\in\mathcal I_n\). Consequently
\[
 (H^{-1}[C])_n=g_n^{-1}[C]\in\mathrm{Fin}^\gamma
 \qquad(n\ge\max\{1,m\}).
\]
The finitely many exceptional rows are immaterial. The successor definition implies \(H^{-1}[C]\in\mathrm{Fin}^{\gamma+1}\). Thus
\[
 \mathcal J=\{C\subseteq\omega:
       H^{-1}[C]\in\mathrm{Fin}^{\gamma+1}\}
\]
is the desired actual isomorphic copy of a power containing all the \(\mathcal I_m\). \(\square\)

Finally let \(\mathcal F_n\in\mathbb Q\) be increasing filters, and put \(\mathcal I_n=\mathcal F_n^*\). They satisfy the theorem, and no \(\alpha_n=0\) is possible on the infinite base \(\omega\). Its output ideal \(\mathcal J\) is proper and its dual filter \(\mathcal J^*\) extends each \(\mathcal F_n\). The dual is a condition of \(\mathbb Q\), because \(\mathcal J\) is **isomorphic**, not merely Katětov equivalent, to a countable power. This is precisely the required lower bound in the strengthening order. Therefore \(\mathbb Q\) is \(\sigma\)-closed.

## 4. Scope and precedence

The argument is in ZFC and addresses the full Q73, not the paper's different questions on the Tukey type or rainbow Ramsey property of Shelah ultrafilters, nor forcing equivalence between \(\mathbb P\) and \(\mathbb Q\).

A limited precedence search (2026-12-27) checked the original paper, the cited 2013 bijective Katětov theorem, indexed searches for its Question 73 and the relevant sigma-closure claim, and the paper *Tree-derived ideals: Fubini iterations, limit amalgamations, and Katetov obstructions* ([arXiv:2607.16572](https://arxiv.org/abs/2607.16572)), whose sigma-closed quotient is a different forcing. Publicly indexed Hexagon/aiXiv and downloaded WRS answer/paper indices did not show a matching solution. This is a paper proof for independent review, not a claim of exhaustive priority.

Direct Hexagon catalog checks on 2026-12-27: `Shelah ultrafilters`, `Balderas`, and `2512.08081` each returned zero works; `iterated Fin` returned one unrelated number-theory paper. The proof is an AI-assisted candidate pending independent human review.
