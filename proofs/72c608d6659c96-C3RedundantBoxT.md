# The C3 covering logic has a smaller Hilbert basis: Box-T is redundant

**Source.** Md. Aquil Khan, *Modal Logics for Covering Systems in Rough Set Theory*, [arXiv:2612.32970v1](https://arxiv.org/abs/2612.32970v1), 20 December 2026, Definition 15, Theorem 16, and [§8, open problem (c)](https://arxiv.org/html/2612.32970v1#S8). Problem (c) asks whether the schemes of the system \(\mathsf H_{C_3}\) are independent and whether the logic \(\operatorname{Log}(C_3)\) admits a smaller basis. Both questions have an immediate definite answer, negative and positive respectively: the scheme `(Box-T)` can be deleted outright, with exactly the remaining schemes and original inference rules.

The source is the latest arXiv version checked. Searches of available problem/answer indexes for the arXiv identifier and title, and of the exact named schemes, found no earlier answer. This short derivation is provided for independent review, not as a claim of priority over unpublished work.

## 1. Exact calculus and claim

Use the author's unimodal language \(\mathcal L_\Box\), with its classical Boolean connectives and primitive operator \(\Box\), and write \(\top,\bot\) as in the source. Let \(\mathsf H^-\) consist of all instances of classical propositional tautologies, together with the five retained axiom schemes from Definition 15:

\[
\begin{array}{rl}
(N_\Box)&\Box\top,\\
(D_\Box^0)&\neg\Box\bot,\\
(4_\Box^+)&\Box a\to\Box(a\land\Box a),\\
(\mathrm{Neg\!\!-Pull})&(\Box a\land\neg\Box b)\to\Box(a\land\neg\Box b),\\
(\mathrm{Box\!\!-K})&\Box g\to\Box\bigl(g\land(\Box(p\to q)\to(\Box p\to\Box q))\bigr).
\end{array}
\]

Its inference rules are exactly the author's modus ponens and replacement by monotonicity:
\[
(RM_\Box)\qquad \frac{a\to b}{\Box a\to\Box b}.
\]
All applications of this rule below are to unconditional theorems (in particular, classical propositional consequences of already derived theorems), rather than to formulas derived under local assumptions. The omitted scheme is
\[
(\mathrm{Box\!\!-T})\qquad \Box g\to\Box\bigl(g\land(\Box p\to p)\bigr).
\]

**Theorem.** Every instance of `(Box-T)` is derivable in \(\mathsf H^-\), using only \(4_\Box^+\), `Neg-Pull`, `Box-K`, propositional logic, modus ponens, and \(RM_\Box\). Consequently \(\mathsf H^-\) has exactly the same theorems and derivability relation from premises as \(\mathsf H_{C_3}\).

## 2. Direct derivation

Fix arbitrary formulas \(g,p\), and abbreviate
\[
 d=g\land p,\qquad
 a=g\land\Box g,\qquad
 k=\Box(g\to d)\to(\Box g\to\Box d),\qquad
 b=a\land k,
\qquad
 h=g\land(\Box p\to p).
\]

First, the propositional tautology \(d\to h\) and \(RM_\Box\) yield
\[
 \vdash_{\mathsf H^-} \Box d\to\Box h.\tag{1}
\]
This handles one side of the split on \(\Box d\).

For the other side, instantiate \(4_\Box^+\) at \(g\), and `Box-K` at \((g,p,q)=(a,g,d)\), i.e. with outer formula \(a\) and the two formulas inside K equal to \(g,d\). They give
\[
 \vdash_{\mathsf H^-}\Box g\to\Box a,
 \qquad
 \vdash_{\mathsf H^-}\Box a\to\Box b.
\]
By propositional composition,
\[
 \vdash_{\mathsf H^-}\Box g\to\Box b.\tag{2}
\]
Apply `Neg-Pull` to \(b,d\):
\[
 \vdash_{\mathsf H^-}(\Box b\land\neg\Box d)\to\Box(b\land\neg\Box d).\tag{3}
\]

The formula \(p\to(g\to d)\) is a propositional tautology. By \(RM_\Box\), its boxed version
\[
 \vdash_{\mathsf H^-}\Box p\to\Box(g\to d)\tag{4}
\]
is a theorem. Recall that \(b=(g\land\Box g)\land k\). In the presence of \(b\land\neg\Box d\), (4) implies \(\neg\Box p\): if \(\Box p\) held, (4), \(k\), and \(\Box g\) would force \(\Box d\), a contradiction. This is purely propositional inference using the unconditional theorem (4); hence
\[
 \vdash_{\mathsf H^-}(b\land\neg\Box d)\to h.\tag{5}
\]
The formula in (5) is an unconditional theorem, so one more application of \(RM_\Box\) is legitimate:
\[
 \vdash_{\mathsf H^-}\Box(b\land\neg\Box d)\to\Box h.\tag{6}
\]
Combine (2), (3), and (6) propositionally to get
\[
 \vdash_{\mathsf H^-}(\Box g\land\neg\Box d)\to\Box h.\tag{7}
\]
Finally (1) and (7), with classical excluded middle on \(\Box d\), yield the unconditional theorem
\[
 \vdash_{\mathsf H^-}\Box g\to\Box h
 =\Box\bigl(g\land(\Box p\to p)\bigr).
\]
This is exactly the omitted `(Box-T)` scheme. The formulas \(g,p\) were arbitrary, so every instance is derivable. No substitution for modalities, additional inference rule, semantic completeness, or application of \(RM_\Box\) to a mere hypothesis was used.

## 3. Consequences for both questions

The omitted scheme is a theorem of the original calculus with that entire scheme removed, so the axiom schemes of \(\mathsf H_{C_3}\) are **not independent**. Every use of `(Box-T)` in any original derivation may be replaced by the unconditional finite derivation above. In particular this also holds for derivations from arbitrary premise sets under the original convention for inference rules. Conversely, \(\mathsf H^-\) is a subsystem of \(\mathsf H_{C_3}\). Thus they have the same derivability relation. By Khan's Theorem 16, the five retained modal schemes, with the unchanged propositional axioms and two inference rules, give a sound and strongly complete strictly smaller finite basis for \(\operatorname{Log}(C_3)\). This answers both clauses of §8(c). We do not assert that the new basis is minimal, or that the remaining five schemes are pairwise independent, nor do we purport to answer §8(a), (b), or (d).
