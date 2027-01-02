# A single generic embedding with local normal seeds characterizes near supercompactness

**Status (2027-01-02):** candidate complete affirmative answer to Benhamou–Gitman Question 9.1 in the sense of generic embeddings allowed in their §3 (the target need not be well-founded). Paper proof, self-checked, not independently reviewed or Lean-formalized.

**Source.** T. Benhamou and V. Gitman, *Cardinals of the \(P_\kappa(\lambda)\)-filter games*, [arXiv:2504.00119v2, Question 9.1](https://arxiv.org/html/2504.00119v2#S9), also Question 3.5. The paper asks for a characterization of nearly \(\lambda\)-supercompact cardinals by the existence of some form of generic elementary embedding of \(V\). Proposition 3.2 characterizes near strong compactness by generic weak amenability; Proposition 3.4 rules out using the straightforward global generic normality analogue. We use a single generic weakly amenable embedding but permit its **seed to vary with the prescribed family of at most \(\lambda\) tests**. The same embedding witnesses every family, and in fact can realize every old small centered filter.

Throughout, \(\kappa\leq\lambda\) are regular infinite cardinals and \(\lambda^{<\kappa}=\lambda\), as in the source. Put \(I=P_\kappa(\lambda)^V\).

## 1. Statement entirely in terms of a generic embedding

For a set-forcing extension \(V[G]\), an elementary embedding \(j:(V,\in)\to(N,E)\) may have an ill-founded target, as stipulated in the source's notion of *almost generic* compactness. All operations in the target below are taken internally, with the well-founded initial ordinals identified where appropriate. We require the critical point to be \(\kappa\), in particular the ordinals below \(\kappa\) are fixed in the usual sense of a weak ground-ultrafilter ultrapower.

Call \((j,s)\) a covering, weakly amenable, seed-generated generic embedding at \((\kappa,\lambda)\) if:

1. \(s\in^N j(I)\) and \(j(\alpha)\in^N s\) for all \(\alpha<\lambda\). Thus \(N\) computes \(s\subseteq j(\lambda)\), \(|s|<j(\kappa)\).
2. Every element of \(N\) is \(j(g)(s)\) for some ground function \(g:I\to V\) (a set-valued range). This is the usual hull condition for an ultrapower by one seed.
3. For every sequence \(\langle A_\xi:\xi<\lambda\rangle\in V\) of subsets of \(I\),
\[
\{\xi<\lambda:s\in^N j(A_\xi)\}\in V.
\]
This is expressed directly as a property of the embedding and seed.

Say such an embedding has **\(\lambda\)-local normal seeds** if for every ground family \(\mathcal F\subseteq {}^I\lambda\) of cardinality at most \(\lambda\) there exists \(t=t_\mathcal F\in^N j(I)\) such that:
\[
\begin{split}
&j(\alpha)\in^N t \quad(\alpha<\lambda),\\
& f\in\mathcal F\ \wedge\ j(f)(t)\in^N t
\ \Longrightarrow\ 
\exists\alpha<\lambda\ \bigl(j(f)(t)=j(\alpha)\bigr).
\end{split}                                                    \tag{L}
\]
The quantifier over \(\mathcal F\) ranges over ground families. The target element \(t\) may vary, but the *same \(j\), target \(N\), and original seed \(s\)* work simultaneously for all such families in one set-forcing extension. In particular the definition does not posit local ground models or their ultrafilters.

**Theorem.** The following are equivalent.

* \(\kappa\) is nearly \(\lambda\)-supercompact in \(V\).
* There is a set-forcing extension with a covering, weakly amenable, seed-generated generic embedding at \((\kappa,\lambda)\) having \(\lambda\)-local normal seeds.

Moreover, in the forward implication one may use *any* embedding satisfying (1)–(3) in any set-forcing extension. In that extension, one fixed embedding can realize every ground fine family of size at most \(\lambda\) with the strong \(\kappa\)-intersection property; in particular every ground \(M\)-ultrafilter on a basic \((\kappa,\lambda)\)-model is induced by some seed of this same embedding.

The last assertion is independent of whether the ground cardinal is nearly supercompact: the local-normal seed property is exactly the additional feature used to distinguish near supercompactness from near strong compactness.

## 2. A universal seed lemma

Suppose \(j,s\) satisfy (1). Let \(B\in V\) be a nonempty family of subsets of \(I\), \(|B|\leq\lambda\), such that every subfamily of cardinality \(<\kappa\) in \(V\) has nonempty intersection. Fix a ground surjection \(e:\lambda\to B\). In the target let
\[
C=j(e)[s].
\]
This is a target set, contained in \(j(B)\), of internal size \(<j(\kappa)\), because \(s\) has that size. For \(A\in B\), choose \(\alpha<\lambda\) with \(e(\alpha)=A\); then \(j(\alpha)\in^N s\) and \(j(e)(j(\alpha))=j(A)\), so \(j(A)\in^N C\). Thus \(C\) internally covers the possibly noninternal family \(j[B]\).

By elementarity, \(N\) satisfies that every subfamily of \(j(B)\) of size \(<j(\kappa)\) has nonempty intersection. Apply this to the **actual internal set \(C\)** to choose \(t\in^N\bigcap C\). As \(C\ne\varnothing\) and every member is internally a subset of \(j(I)\), we have \(t\in^N j(I)\). Moreover
\[
t\in^N j(A)\qquad(A\in B).
\]
If \(B\) contains all ground fine sets \(X_\alpha=\{x\in I:\alpha\in x\}\), then \(j(\alpha)\in^N t\) follows. No target closure under arbitrary external sequences has been used. This is the global-embedding form of the covering argument in Benhamou–Gitman Proposition 2.12.

Assume also (2) and (3). For any such \(t\in^N j(I)\), write \(t=j(g)(s)\). Replacing \(g\) by a ground function \(g':I\to I\) assigning a fixed element of \(I\) whenever \(g(x)\notin I\) leaves its value at \(s\) unchanged, since \(N\) satisfies \(j(g)(s)\in j(I)\). For every \(A\subseteq I\) in \(V\),
\[
t\in^N j(A) \iff s\in^N j((g')^{-1}[A]).
\]
Thus for any ground \(\lambda\)-sequence of subsets of \(I\), its decisions by \(t\) form a ground subset of \(\lambda\), by applying (3) to the sequence of preimages. In particular **weak amenability is automatic at every other seed in \(j(I)\)**. If \(t\) covers \(j[\lambda]\), its induced weak ground ultrafilter is fine. Its ground \(<\kappa\)-completeness follows from the critical point and elementarity, exactly as for the original seed. This proves the universal seed lemma.

## 3. Near supercompactness implies the generic characterization

Suppose \(\kappa\) is nearly \(\lambda\)-supercompact. In particular \(\kappa\) is nearly \(\lambda\)-strongly compact. By the source Proposition 3.2, some set-forcing extension carries a weakly amenable weak \(V\)-ultrafilter on \(I\). Its ultrapower gives one embedding satisfying (1)–(3) with \(s=[\mathrm{id}]_U\); weak amenability is (3). The generic target is allowed to be ill-founded just as in Proposition 3.2. Fix this one embedding. In fact the rest of the argument works for any embedding as in (1)–(3).

Given a ground collection \(\mathcal F\) of size \(\leq\lambda\) of functions \(I\to\lambda\), choose an elementary basic \((\kappa,\lambda)\)-model \(M\) in \(V\) containing its elements and closed under \(<\kappa\)-sequences. This exists by \(\lambda^{<\kappa}=\lambda\). By Proposition 2.10 and near supercompactness there is a normal \(M\)-ultrafilter \(W\) in \(V\). Its underlying set of decisions is a family of size at most \(\lambda\). It includes each \(X_\alpha\), because \(\lambda+1\subseteq M\) and \(I\) is the actual \(P_\kappa(\lambda)^V\). Every ground subfamily of \(W\) of size \(<\kappa\) has nonempty intersection: the sequence of its members belongs to \(M\) by closure, and \(W\) is \(M\)-complete. Hence the seed lemma gives \(t\in^N j(I)\) covering \(j[\lambda]\) and inducing \(W\) on the algebra of \(M\). For the latter assertion, membership of every \(A\in W\) is guaranteed by the lemma and \(W\) is already an ultrafilter on that algebra, so its negative decisions are forced by the complements.

Let \(f\in\mathcal F\) satisfy \(j(f)(t)\in^N t\). Then \(B_f=\{x\in I:f(x)\in x\}\) is in \(M\) and \(t\in^N j(B_f)\), so \(B_f\in W\). Normality of \(W\) implies that \(f\) is constant modulo \(W\) with some value \(\alpha<\lambda\). More explicitly, if no fiber belongs to \(W\), their complements form an \(M\)-sequence of \(\lambda\) many members; its normal diagonal intersection is disjoint from \(B_f\), impossible. The fiber \(A=\{x:f(x)=\alpha\}\) is thus in \(W\). By the choice of \(t\), \(t\in^N j(A)\), giving \(j(f)(t)=j(\alpha)\). This verifies (L).

The construction takes place in the already fixed extension with the already fixed \(j\); we do not force again as \(\mathcal F\) varies. The universal observation for arbitrary centered fine families has already been proved in §2.

## 4. Generic characterization implies near supercompactness

Suppose that an embedding as in the theorem exists. Fix a basic \((\kappa,\lambda)\)-model \(M\) in the ground universe, closed under \(<\kappa\)-sequences. Let \(\mathcal F_M=M\cap {}^I\lambda\), a ground set of size \(\leq\lambda\). Its associated seed \(t\) from (L) gives a family
\[
W=\{A\in M\cap\mathcal P(I):t\in^N j(A)\}.
\]
Although \(t\) is found in a forcing extension, \(W\in V\): enumerate the ground algebra \(M\cap\mathcal P(I)\) by a ground \(\lambda\)-sequence and use the other-seed weak amenability clause proved in §2.

Elementarity gives that \(W\) is an ultrafilter on this algebra. Fineness follows from \(j(\alpha)\in^N t\) for each \(\alpha<\lambda\). For an \(M\)-sequence \(\langle A_\xi:\xi<\eta\rangle\) of members, \(\eta<\kappa\), the critical point implies \(j(\eta)=\eta\) and \(j(\vec A)(\xi)=j(A_\xi)\). Thus \(t\) is internally in every term and hence in the image of the intersection. This proves \(M\)-\(\kappa\)-completeness.

For any regressive function \(f:I\to\lambda\) in \(M\) on a \(W\)-large domain, \(j(f)(t)\in^N t\); (L) gives \(j(f)(t)=j(\alpha)\) for some \(\alpha<\lambda\). By elementarity the \(\alpha\)-fiber belongs to \(W\). This implies \(M\)-normality: if an \(M\)-sequence of length \(\lambda\) of members has a diagonal intersection not in \(W\), the first failing index in each counterexample defines an \(M\)-regressive function on the \(W\)-large complement of that intersection, with every fiber \(W\)-null, contradiction. When needed, define the regressive function arbitrarily off that domain to obtain a total member of \({}^I\lambda\).

In particular, for each ground \(A\subseteq\lambda\), take such an elementary model \(M\) containing \(A\), \(I\), and a bijection from \(\lambda\) to \(I\). The resulting \(W\) is a ground normal \(M\)-ultrafilter, directly witnessing Definition 2.8(2). For uncountable \(\kappa\), the closure also ensures goodness; we need not use goodness for the reverse implication or quantify over arbitrary non-elementary basic models. This proves the equivalence.

## 5. Consequences and scope

* We obtain a single global generic embedding, not merely elementary maps of different small structures, and a simultaneous family-by-family selection of local normal seeds. This is why the characterization is not just a restatement of Proposition 2.10.
* The unrestricted choice of different seeds is necessary to the formulation. Requiring one covering seed normal for **all** ground regressive functions would give the almost generically \(\lambda\)-supercompact with weak amenability notion, which is strictly stronger by Proposition 3.4. We do not assert a well-founded target or collapse all the local seeds into one.
* The universal-seed lemma gives more generally one generic weakly amenable ultrapower realizing every small ground centered family by changing seeds. This explains why the weak form of the generic embedding suffices for the local-normality requirement. The cover argument itself is closely related to Proposition 2.12 of the authors; the full single-embedding local-normal-seed equivalence is the contribution here, not a new proof of the underlying near strong compactness characterization.
* Checked the latest source [arXiv v2, 2026-02-18](https://arxiv.org/abs/2504.00119), §§2–3 and 9, the exact problem and local-normal-seed/generic-embedding search terms, and the repository's problem directory. No matching answer was located in these bounded checks; no exhaustive Hexagon/WRS or independent priority verification. The authors' question is flexible about the type of generic embedding; the theorem supplies one exact characterization under their stated assumptions, not a solution to the stronger well-founded generic-supercompactness questions 9.2 or 9.5.

中文摘要：Q9.1 的候选完整肯定解：一个固定的弱可浸润泛型整体嵌入足以同时为每张大小≤λ 的旧函数测试表提供一个局部正规种子。用原种子覆盖小滤子族的全部像，在靶模型内部取交；所有换种子的决定仍由原种子短迹编码回 ground，再将局部正规性限制到真实小模型。反向由这些模型上的实际正规超滤子恢复近 λ-超紧性。靶允许非良基，同一个种子无需全局正规。原文 Proposition 2.12、3.2 的机制明确归功，不宣称全局泛型超紧。

### Audit (2027-01-02)

Rechecked against source Definitions 2.1–2.3, 2.7–2.8, Propositions 2.10 and 3.2. The seed proof uses an internal cover of the whole test family, not external target closure. The reverse direction now explicitly uses elementary models containing each prescribed ground subset of the parameter cardinal and Definition 2.8(2), avoiding any unnecessary requirement of a well-founded local ultrapower. The global target can be ill-founded above the fixed initial ordinals. No independent expert review is asserted.
