# The ambient first uncountable cardinal is measurable in the countable-second-order inner model

**Question answered:** M. Magidor and J. Väänänen, *New inner models from second order logics*, arXiv:2508.17672v2 (30 August 2025), §4, Question 1, printed p.14. [Exact source](https://arxiv.org/pdf/2508.17672v2#page=14). The question asks whether the ambient first uncountable cardinal is measurable in $C^2(\omega)$ under large-cardinal hypotheses. This is that inner model (with its truth predicate folded into the hierarchy), not the different model $C^2(\omega,aa)$.

**Answer:** yes. ZFC + a proper class of Woodin cardinals that are limits of Woodin cardinals suffices. More generally, determinacy in the usual Chang model suffices. The proof uses the classical Martin cone argument but shows that the resulting ultrafilter belongs to the specific countable-second-order constructible model, not merely to an ambient model containing it.

**Theorem.** Let $V\models\mathrm{ZFC}$. Let $K=C(L_{\omega_1\omega})$ be the Chang model, and suppose $K\models\mathrm{AD}$. Let $C=C^2(\omega)$ be the truth-augmented inner model of Magidor–Väänänen. Then the ordinal $\omega_1^V$ is a measurable cardinal in $C$.

In particular Woodin's determinacy theorem for the Chang model under a proper class of Woodin limits of Woodin cardinals gives the affirmative answer to the source question.

## 1. The exact source hierarchy and a consequence of its definition

Write $\kappa=\omega_1^V$. Section 1 (printed p.2) of the source states that the bound second-order variables of $L^2_\omega$ take as values **all externally countable subsets and relations on the domain**, not only those that belong to the domain. Section 2 (printed p.3) defines $C$ via the transitive levels $J'_\alpha$ and the truth class

$$
\mathrm{Tr}=\{(\alpha,\ulcorner\varphi(\bar a)\urcorner): (J'_\alpha,\in,\mathrm{Tr}\restriction\alpha)\models\varphi(\bar a),\ \varphi\in L^2_\omega,\ \bar a\in J'_\alpha\},
$$

with $J'_{\alpha+\omega}=\mathrm{rud}_{\mathrm{Tr}}(J'_\alpha\cup\{J'_\alpha\})$. In particular, the hierarchy contains every ordinal and $C\models\mathrm{ZFC}$. The operation $z\mapsto z\cap\mathrm{Tr}$ is included in the rudimentary closure.

We will use the following immediate definability property of this *actual* hierarchy. If $D=J'_\alpha$, $b,\bar p\in D$, and $\varphi(t,\bar p)$ is one fixed $L^2_\omega$-formula, then
$$
\{t\in b:(D,\in,\mathrm{Tr}\restriction\alpha)\models\varphi(t,\bar p)\}\in C.
$$
Indeed, the set of codes $(\alpha,\ulcorner\varphi(t,\bar p)\urcorner)$ for $t\in b$ belongs to $C$ by ZFC in $C$: the syntax is fixed and the parameters and ordinal $\alpha$ belong to $C$. Take a sufficiently later level containing that set of codes, $b$, and the relevant parameters; at its next rudimentary closure stage intersect the code set with $\mathrm{Tr}$. Recover the corresponding $t$'s by ordinary separation in $C$ or by rudimentary projection. The code and recover operations use only a fixed finite formula and the usual finite tuple coding. This does not use a stronger full-power-set definability operator, or require that the index $\alpha$ already belong to its own level.

Also $C\subseteq K$. This is the weaker inclusion of source Lemma 2.5 (printed p.6), which in fact gives $C\subseteq\mathrm{HOD}^{K}$: $K$ is closed under external countable sequences, contains every ordinal, and therefore has exactly the same countable relations on each of its set domains as $V$. The $C^2(\omega)$ recursion carried out inside $K$ agrees stage by stage with the external recursion, including its truth predicate. Its levels thus belong to $K$.

## 2. The countable-ordinal map and the cone ultrafilter

For a real $x\subseteq\omega$, put
$$
h(x)=\omega_1^{CK,x}=\sup\{\mathrm{ot}(R):R\text{ is an }x\text{-computable well-ordering of a subset of }\omega\}.
$$
Each value is below $\kappa$, because there are countably many oracle programs and countably many ordinals represented by their well-orders. The value is invariant under Turing equivalence, since Turing-equivalent oracles compute the same relations.

For $A\in B=\mathcal P(\kappa)^C$, define (in $V$)
$$
A^*=\{x\subseteq\omega:h(x)\in A\}.
$$
Here $A\in K$, and $K$ contains all external reals and all external countable sequences of ordinals. Thus it agrees with $V$ on arithmetic oracle computations, on the well-foundedness and order type of relations on $\omega$, and on the supremum defining $h(x)$. For instance every isomorphism witnessing a countable order type belongs to $K$ by closure under countable sequences. Separation in $K$ shows $A^*\in K$.

Every $A^*$ is Turing invariant. Since $K\models\mathrm{AD}$, each $A^*$ or its complement contains a Turing cone. For completeness, this is Martin's cone argument: the two players play alternate entries of a real $z$, the winning set being $A^*$. Given a real $w$ computing a winning strategy, have the opponent play the entries of $w$; the resulting $z$ computes $w$, while $w$ computes $z$ via the strategy. Thus $z\equiv_T w$. Every real above the winning strategy consequently belongs to the winning side. This applies to all external reals, because $K$ has all of them and strategies on natural-number games are real coded. (Equivalently use binary games, as AD implies their determinacy.) Two disjoint sets cannot both contain a cone, since the join of two reals is above both. Exactly one side therefore contains a cone.

Define
$$
U=\{A\in B:\exists x\subseteq\omega\ \forall y\subseteq\omega\ (x\le_Ty\ \Longrightarrow\ h(y)\in A)\}.
\tag{1}
$$
This is the Martin cone filter pushed forward by $h$, restricted to the Boolean algebra of $C$-subsets of $\kappa$. The preceding dichotomy makes it an ultrafilter on that algebra. Finite intersections follow from joins; more generally for any externally countable family $A_i\in U$, choose one real witness per member using choice in $V$ only. Their countable Turing join witnesses that the intersection's preimage contains a cone. When the intersection is in $B$, it is therefore in $U$.

For every $\beta<\kappa$, choose an external real coding a well-order of a subset of $\omega$ of type $\beta+1$. Every oracle above that real computes such a well-order, so $h(y)\ge\beta+1>\beta$ on its cone. Thus $U$ contains each final segment of $\kappa$ and no bounded subset, in particular no singleton.

## 3. Crucial internalization: $U\in C^2(\omega)$

The set $B=\mathcal P(\kappa)^C$ belongs to $C$ by Power Set in $C\models\mathrm{ZFC}$; it is the whole relevant Boolean algebra, not an arbitrary stage approximation. Choose a sufficiently large limit level $D=J'_\alpha$ with $B,\kappa,\omega\in D$. We can also put in $D$ the elementary arithmetical coding objects needed for Turing computations, e.g. coding finite natural-number tuples and the fixed recursive syntax/transition relations (these constructible sets belong to $C$). Transitivity ensures that all $A\in B$ and every ordinal $\xi<\kappa$ are present in $D$.

Here is a single $L^2_\omega$-formula over $D$ defining (1), with only set parameters $B,\kappa,\omega$ and the fixed arithmetic codings.

* An external real $Y\subseteq\omega$ is a unary second-order predicate on $D$, restricted to $\omega$. Every actual real is allowed, even if not in $C$; every such predicate represents an actual real. The relation $X\le_TY$ is the usual first-order arithmetic formula for existence of an oracle program computing $X$ from $Y$, using these two predicates.
* For a natural number $e$ and $\xi<\kappa$, let $W(e,Y,\xi)$ assert that the oracle program $e$ computes a binary relation, on some subset of $\omega$, that is order-isomorphic to $(\xi,\in)$. One can enumerate pairs of oracle programs for the domain and relation, requiring their total decision computations on naturals. This is arithmetic relative to $Y$. To assert the order-isomorphism, existentially quantify a **countable binary second-order relation** $F\subseteq D^2$ and use first-order clauses saying it is a function from the computed domain onto $\xi$, injective, and preserves and reflects the order. All its possible graphs are externally countable because their domains are subsets of $\omega$. Conversely any true order-isomorphism graph is an allowed second-order relation. Thus $W$ has exactly its external meaning for every $Y,e,\xi$. If desired $D$ can contain the ordinary coding of $\omega\times\kappa$, although the binary-relation formulation does not require pair objects for this graph.
* The assertion $H(Y,\eta)$ for $\eta<\kappa$ that $h(Y)=\eta$ is expressed by
  $$
  \begin{split}
  &\forall e\in\omega\ \forall\xi<\kappa\ (W(e,Y,\xi)\Rightarrow\xi\le\eta),\\
  &\quad\wedge\ \forall\zeta<\eta\ \exists e\in\omega\ \exists\xi<\kappa\ (W(e,Y,\xi)\wedge\zeta<\xi).
  \end{split}
  $$
  Bounded first-order ordinal quantifiers have their true meaning in $D$. All order types of $Y$-computable well-orders are below $\kappa$, so these clauses say precisely that $\eta$ is their supremum. This definition works even without relying on any characterization by admissibility.

Consequently the fixed formula
$$
A\in B\ \wedge\ \exists X\subseteq\omega\ \forall Y\subseteq\omega\bigl(X\le_TY\ \Rightarrow\ \exists\eta<\kappa\,(H(Y,\eta)\wedge\eta\in A)\bigr)
\tag{2}
$$
(in which (X,Y,F) are countable second-order variables) defines $U$ on $D$ exactly, not just on the reals of $C$. No satisfaction quantifier for full second-order logic or stationary-logic quantifier is used. By the hierarchy observation of §1, $U\in C$.

## 4. Measurability in the inner model

The ordinal $\kappa$, a cardinal in $V$, is an uncountable cardinal in $C$. We have now constructed in $C$ a nonprincipal ultrafilter $U$ on $\mathcal P(\kappa)^C$. To verify its internal $\kappa$-completeness, take any $\delta<\kappa$ and any $C$-sequence $\langle A_i:i<\delta\rangle$ of members of $U$. Since $\delta<\omega_1^V$ this is externally countable (whether or not $C$ itself sees (\delta) as countable). The intersection is in $C$ by ZFC in $C$; the countable-join argument in §2 puts it in $U$. Therefore $C\models$ “$U$ is a nonprincipal $\kappa$-complete ultrafilter on $\kappa$,” proving the theorem. If a normal measure is desired, ordinary normalization in the ZFC inner model applies. No unproved normality of the particular pushforward is needed.

## 5. Large-cardinal input, scope, provenance

Woodin's theorem that the Chang model satisfies $\mathrm{AD}^+$ under a proper class of Woodin cardinals that are limits of Woodin cardinals is explicitly recorded in the Introduction (p.1) of T. Gappo and G. Sargsyan, *Determinacy in the Chang model*, [arXiv:2302.06487v1](https://arxiv.org/pdf/2302.06487v1#page=1). Their Theorem 1.2 also proves Chang-model $\mathrm{AD}^+$ from the indicated universally Baire excellent least-branch hod pair with a Woodin limit of Woodin cardinals. J. R. Steel, [*Notes on work of Gappo and Sargsyan*](https://math.berkeley.edu/~steel/papers/gsnotes1.pdf#page=1), 3 March 2023, p.1, also explicitly attributes this implication to Woodin. The former Woodin theorem supplies the stated plain large-cardinal hypothesis; the latter is an alternative under the exact additional hod-pair hypotheses, not asserted from an arbitrary single Woodin limit. The cone argument itself is classical (Martin). The new application here is the explicit *membership* of the restricted cone ultrafilter in the source's $C^2(\omega)$, using the external countable-relation semantics on an adequate level.

This answers §4 Q1 (not the different introductory Q1 about GCH) under a sufficient large-cardinal hypothesis. It gives no optimal lower bound and does not assert measurability of all larger ambient regular cardinals. In particular it does not solve §4 Q2 in general.

As of 29 December 2026 the source arXiv has v2 as its latest version. Exact public searches using the source title, both authors, “measurable”, “Turing cone”, “Church–Kleene”, “Chang model”, and “Question 1” found no matching already-published application to this source question. Four direct Hexagon Math index searches, including the source title with the measurability question and the authors with Turing cones or the Martin measure, returned “No works match those fields.” A fresh recursive path search of the project main branch also found no earlier entry for this source. The known determinacy theorem and Martin measure argument are credited as above; the absence of matching search results is not an assertion of global priority.


See [the literature/source consequences for §4 Q2 and Q6](paper/SourceConsequences.md). These are explicitly prior-derived and not new original-solution counts.
