# Stabilization parity rules out simply definable maximal independent families at every limit of measurables

**Status.** Candidate paper proof in ZFC; not a Lean formalization or a peer-reviewed verification. The answer to Farmer Schlutzenberg's [*Low level definability above large cardinals*, arXiv:2401.01979v4, §11, Question 2](https://arxiv.org/pdf/2401.01979v4) is **no**, at every cofinality. We use the finite-Boolean-combination definition in his Definition 8.1. There is no claim about his Question 3 concerning positive constructions in mice. His Theorem 8.2 gives consistent positive examples at the different complexity \(\Pi_1\); it does not settle this question.

**Theorem.** Let \(\kappa\) be a cardinal which is a limit of measurable cardinals. Every \(\Sigma_1(H_\kappa\cup{\rm Ord})\)-definable independent family \(\mathcal F\subseteq\mathcal P(\kappa)\) is nonmaximal. In fact the same conclusion holds with \(V_\kappa\cup{\rm Ord}\) in place of \(H_\kappa\cup{\rm Ord}\).

Here \(h\) ranges over finite partial functions from \(\mathcal F\) to \(\{0,1\}\), and its cell \(C_h\) consists of the \(\alpha<\kappa\) satisfying \({\bf1}_A(\alpha)=h(A)\) for all \(A\in{\rm dom}(h)\). Independence means \(|C_h|=\kappa\) for every \(h\). Write \(\subseteq^*\) for containment modulo sets of **cardinality** \(<\kappa\), not modulo bounded sets. Maximality implies that for every \(Y\subseteq\kappa\) a cell satisfies \(C_h\subseteq^*Y\) or \(C_h\subseteq^*(\kappa\setminus Y)\). Indeed, otherwise \(Y\) splits every cell into two pieces of size \(\kappa\), so \(Y\notin\mathcal F\) and it can be adjoined.

### 1. An iteration block moving infinitely many members

Suppose toward contradiction that \(\mathcal F\) is maximal. Then \(|\mathcal F|>\kappa\): if there are at most \(\kappa\) cells, list each one \(\kappa\) times in a \(\kappa\)-sequence, taking two previously unused points at each step from the indicated cell; coloring the first points 0 and the second points 1 splits every cell. At a stage \(\xi<\kappa\) fewer than \(\kappa\) points have been used, even when \(\kappa\) is singular.

Fix a \(\Sigma_1\) definition \(\varphi(x,\vec p)\) of \(\mathcal F\) on \(\mathcal P(\kappa)\), with finitely many permitted parameters. Pick a measurable \(\mu<\kappa\) above the ranks of all \(V_\kappa\) parameters and above the finitely many thresholds from Schlutzenberg's [Lemma 2.12 and Definition 2.11(i)](https://arxiv.org/pdf/2401.01979v4) for the ordinal parameters **and for \(\kappa\)**. Fix a normal measure \(U\) on \(\mu\). Write \((M_\xi,i_{\xi,\zeta})\) for its well-founded linear iteration on \(V\), with \(M_0=V\). Every initial segment to an endpoint \(\xi<\kappa\) is based on some fixed \(V_\tau\), \(\mu+3\le\tau<\kappa\), and is above the chosen thresholds. Thus
\[
 i_{0,\xi}(\kappa)=\kappa,\qquad i_{0,\xi}(\vec p)=\vec p,\qquad
 i_{0,\xi}[\mathcal F]\subseteq\mathcal F\quad(\xi<\kappa).
\]
The last inclusion uses elementarity and upward absoluteness of \(\Sigma_1\) from the transitive iterate. Nothing asserts \(i_{0,\xi}(\mathcal F)=\mathcal F\).

Put \(\mu_\xi=i_{0,\xi}(\mu)\). For \(\xi<\kappa\), \(\mu_\xi<\kappa\), and these critical points are cofinal in \(\kappa\) because the sequence is strictly increasing of length \(\kappa\). If \(A,B\subseteq\kappa\) are fixed by every \(i_{0,\xi}\) for \(\xi<\kappa\) and \(A\cap\mu=B\cap\mu\), then
\[
 A\cap\mu_\xi=i_{0,\xi}(A\cap\mu)=i_{0,\xi}(B\cap\mu)=B\cap\mu_\xi
\]
for all \(\xi<\kappa\). Hence \(A=B\). As \(\kappa\) is strong limit, fewer than \(\kappa\) subsets are so fixed. If each of the \(\kappa\) possible blocks \(i_{0,\lambda}\), \(\lambda<\kappa\), moved only finitely many members of \(\mathcal F\), the union of all exceptions would have size at most \(\kappa\), contradicting \(|\mathcal F|>\kappa\). Choose \(0<\lambda<\kappa\) such that \(j=i_{0,\lambda}\) moves infinitely many members.

### 2. The stabilization-parity coloring

Set \(t_0=0\), \(j_n=i_{0,t_n}\), and \(t_{n+1}=t_n+j_n(\lambda)\). By induction \(t_n<\kappa\) for every finite \(n\): \(j_n(\lambda)<j_n(\kappa)=\kappa\) and a sum of two ordinals below an infinite initial ordinal is still below it. The sequence is strictly increasing. Put \(\delta=\sup_n t_n\). We do **not** need the map to \(\delta\) to fix the defining parameters or \(\kappa\).

For every \(\alpha<\kappa\), let \(\ell(\alpha)\) be the least \(k<\omega\) such that \(i_{t_k,t_m}(\alpha)=\alpha\) for all \(m\ge k\). It exists by the usual eventual ordinal stability of well-founded iterates, [Schlutzenberg, Fact 2.5](https://arxiv.org/pdf/2401.01979v4), applied with limit endpoint \(\delta\). More directly, if there were arbitrarily late block transitions moving \(\alpha\), then the ordinals \(i_{t_k,\delta}(\alpha)\) would form a nonincreasing sequence with infinitely many strict drops. The property defining \(k\) persists from \(k\) onward by commutativity of iteration maps.

Let \(Y=\{\alpha<\kappa:\ell(\alpha)\text{ is even}\}\). This is a set: the iterates, maps on ordinals and images of each specified set are uniformly first-order definable from the set measure and stage ordinals (or by the usual set-sized rank-segment computations). The auxiliary \(U,\lambda\) are used to construct a splitter; they are **not** additional parameters for the definition of \(\mathcal F\).

For every \(n\) and actual \(\alpha<\kappa\),
\[
 \alpha\in j_n(Y)\quad\Longleftrightarrow\quad
 \max(\ell(\alpha)-n,0)\ \text{is even}. \tag{1}
\]
Here is the copy calculation, which matters even when \(\lambda\) is infinite. Inside \(M_{t_n}\) the parameters are \(j_n(U),j_n(\lambda)\); its ordinary iteration by \(j_n(U)\) is precisely the tail of the original measure iteration. Its recursively defined \(m\)-th block endpoint, translated back into the original indexing, is \(t_{n+m}\). Indeed this is true at \(m=0\); the next added length is \(i_{t_n,t_{n+m}}(j_n(\lambda))=j_{n+m}(\lambda)\). Internal iterates have the same transitive collapses as the external tail, since this is the tail of the well-founded normal measure iteration and at successor and limit stages one takes the internal ultrapower and direct limit, respectively. In particular the test over all natural-number block indices in the transitive model uses the actual natural numbers and these actual ordinal images. Persistence of the stability test now gives (1). The same calculation for any set \(a\) gives the copy identity
\[
 j_n(j(a))=j_{n+1}(a). \tag{2}
\]
In (2), the inner image \(j(a)\) is defined from \((U,\lambda,a)\) *before* applying \(j_n\); in the target it is computed by the block of length \(j_n(\lambda)\) starting at \(t_n\).

### 3. A cell cannot remain on one side

Suppose \(C_h\subseteq^*Y^\varepsilon\) for a sign \(Y^\varepsilon\) (either \(Y\) or \(\kappa\setminus Y\)). Such an \(h\) exists by maximality. For every sufficiently large odd \(n\), \(h\) and \(j_n(h)\) are compatible. To see this, order subsets of \(\kappa\) lexicographically by membership at their least point of disagreement. This comparison between two sets is absolute between the iterates and \(V\). For each \(A\in{\rm dom}(h)\), compare \(A\) and \(j(A)\). Applying \(j_m\) to this comparison and using (2) shows that the sequence \((j_m(A))_{m<\omega}\) is either constant with value \(A\) or strictly monotone in this fixed lexicographic order. In the latter case it meets the finite set \({\rm dom}(h)\) at only finitely many \(m\). In the former case no sign changes. This proves compatibility without requiring \(h\) or its domain to be fixed by \(j\).

Fix such odd \(n\) and let \(p=h\cup j_n(h)\). Its domain lies in \(\mathcal F\) by the first inclusion. The cell \(C_p\) is almost contained in \(Y^\varepsilon\cap j_n(Y^\varepsilon)\): a ground-model injection of the original error into an ordinal \(<\kappa\) moves to an injection into an ordinal still \(<\kappa\); the finite intersection uses only a finite union of small errors. This argument needs no regularity. By (1) both signs cannot agree when \(\ell(\alpha)>n\), because \(n\) is odd. Therefore
\[
 C_p\subseteq^* S_n:=\{\alpha<\kappa:\ell(\alpha)\le n\}
 \ \subseteq\ \{\alpha<\kappa:i_{t_n,t_{n+1}}(\alpha)=\alpha\}.
\]
Only the indicated inclusion in the one-step fixed point set is used, not its converse.

Infinitely many \(A\in\mathcal F\) have \(A\ne j(A)\). Since \(p\) is finite and \(j_n,j_{n+1}\) are injective, take one such \(A\) for which \(B=j_n(A)\) and \(B'=j_{n+1}(A)\) are both outside \({\rm dom}(p)\). By (2), \(B\ne B'\), and both are in \(\mathcal F\). On \(S_n\) they agree: for \(\alpha\in S_n\), apply \(i_{t_n,t_{n+1}}\) to \(\alpha\in B\), using transitivity and the fact that it fixes \(\alpha\). Extend \(p\) by assigning 0 to \(B\) and 1 to \(B'\). Its cell is disjoint from \(S_n\) and contained in \(C_p\); hence it has cardinality \(<\kappa\), contrary to independence. This proves the theorem. In fact, for this choice of \(U,\lambda\), the particular \(Y\) splits every finite cell. \(\square\)

**Attribution and scope.** The normal measure iteration and the high-critical-point fixation and eventual-stability facts are from [Schlutzenberg, §§2.1–2.2](https://arxiv.org/pdf/2401.01979v4); the positive comparison is his Theorem 8.2. The new argument here concerns the stability-parity splitter and finite-cell orbit compatibility, not new iterability results. It works for singular and regular limits without a cofinality restriction and allows the paper's ordinal parameters. It does not assert that ordinary (nondefinable) maximal independent families do not exist.

**Priority check (29 December 2026).** The source v4 still states the question explicitly in §11. Targeted public searches for the author, paper, exact question and the combination of limits of measurable cardinals with maximal independent families located the source and its earlier positive Π₁ comparison, but no matching Σ₁ prohibition. Direct Hexagon queries for the author, arXiv identifier and exact phrase returned no matching record. These checks are not exhaustive and do not establish priority or expert acceptance.
