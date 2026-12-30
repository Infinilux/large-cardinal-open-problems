# Exact axioms for the pure triangle fragment

**Status:** Complete paper proof of the exact derivable fragment, pending independent external review.

[Onoprienko–Vereshchagin, arXiv:2611.18300v1, Remark 18 and §8(10)](https://arxiv.org/html/2611.18300v1#S8)
ask for the exact derivability logic of the pure \(\triangle\)-fragment of
\(\mathrm{HC}\mathrm I\), where \(\triangle\varphi={!}{?}\varphi\).
They propose \(\mathrm{iGL}\) plus all \(\triangle\)-boxed classical
propositional tautology schemes. The conjectured logic is strictly
too small. The following adds exactly what is missing.

**Theorem.** The pure \(\triangle\)-fragment of \(\mathrm{HC}\mathrm I\)
is axiomatized by \(\mathrm{iGL}\), the schemes \(\triangle\chi\) for
all classical propositional tautologies \(\chi\) (allowing all modal
substitutions for variables), and the schemes
\[
       \neg\neg \sigma\to\sigma
       \quad
       (\sigma\text{ built from }\bot,\ \triangle F
              \text{ using only }\land,\lor).
\tag{S}
\]
Use Modus Ponens and modal necessitation; all problem-language
connectives are intuitionistic.

Call this one-sorted logic \(L\). By the authors' Proposition 44,
\(\mathrm{iGL}\) is included in the pure \(\triangle\)-fragment.
For each \(\chi\) a classical propositional tautology scheme,
\( ?\chi\) is a theorem: (A4) makes it equivalent to the classical
tautology on the \(?\)-images of the substituted formulas. Apply
AtoP to get \(\triangle\chi\). Scheme (S) is (A7) on the stated
pure formulas. Modal necessitation in \(\mathrm{HC}\mathrm I\)
is the composite PtoA followed by AtoP. Thus every \(L\)-theorem
belongs to the fragment.

For the converse, assign each primitive proposition variable a
fresh one-sorted variable disjoint from all original problem variables.
Translate both sorts to the intuitionistic modal language:
retain problem variables, send both falsity constants to \(\bot\),
and send both sorts' connectives to the corresponding intuitionistic
connectives. Write \(t\) for the translation, with
\[
      t({?}\varphi)=t(\varphi),\qquad
      t({!}A)=\triangle t(A).
\]
In particular \(t(\square A)=\triangle t(A)\).
Induct on any internal derivation, proving for a **problem** line
\(\varphi\) that \(L\vdash t(\varphi)\), and for a **proposition**
line \(A\) that \(L\vdash \triangle t(A)\). We do not claim a
propositional line translates to an unboxed theorem.

* (A1) translates, with its required enclosing box, to a boxed
  classical tautology scheme. (A2) translates to IPC, (A3) to K.
  The translations of (A4a)–(A4d) are intuitionistic tautologies
  because \(?\) erases; apply necessitation for their boxed versions.
* The (A5) translation is \(s\to\triangle s\) for positive \(s\)
  built from \(\bot\) and modal atoms \(\triangle F\). For a modal
  atom this is modal 4, a theorem of \(\mathrm{iGL}\) (equivalently,
  use the transitive frame completeness cited by the authors
  in §7.2). For conjunction, normality sends the two boxed
  hypotheses to the boxed conjunction; for disjunction each
  of the two boxed disjuncts sends to the boxed disjunction by
  necessitating the corresponding IPC implication and using K.
  The bottom case is immediate. The remaining translations
  (A6) and (A7) are respectively the \(\mathrm{iGL}\) Löb axiom
  and scheme (S).
* Problem-side MP translates to MP; proposition-side MP is
  obtained from the two boxed translations by K and MP.
  PtoA translates to necessitation, while AtoP preserves the
  formula already obtained by the induction.

On a pure \(\triangle\)-formula \(t\) is the identity. This proves
the exact equality.

The use of classical tautologies in this statement is as schemas
for ordinary propositional tautologies, with modal substitutions
allowed; no modality is erased. Replacing this axiom family by
all \(\triangle F\) whose Boolean modal reading \(F\) is derivable
in classical \(\mathrm{GL}\) would give the same logic. Indeed the
already present boxed classical tautologies and the necessitated
K and Löb axioms start a lifted \(\mathrm{GL}\) proof; each MP step
lifts by K and each necessitation step by necessitation. The five-point
counterframe below also validates every such boxed \(\mathrm{GL}\)
formula: its modal successors are maximal, and their generated
modal subframes consist of terminal points, so there evaluation
is exactly the classical modal evaluation. The independence
of (S) is therefore not an artifact of limiting the axiom family
to propositional tautologies.

## Why (S) is genuinely needed

Use the authors' brilliant Kripke frames for \(\mathrm{iGL}\):
the intuitionistic preorder is a partial order, the modal
relation is transitive and conversely well-founded, and it satisfies
\(x\le y\mathrel{R}z\Rightarrow xRz\) and
\(xRy\le z\Rightarrow xRz\). Take a three-point intuitionistic
fork \(a<p,q\), plus two isolated intuitionistic points \(r,s\).
The modal arrows are
\[
      pRr,\qquad qRs,\qquad aRr,\qquad aRs.
\]
The relation is transitive (no paths of two modal arrows), and
the two compatibility conditions hold: raising a source from
\(a\) removes arrows, and each target is already maximal.
Thus this frame validates \(\mathrm{iGL}\). Since every modal
target is intuitionistically maximal, it also validates every
boxed classical tautology scheme, even with modal substitutions.
Let \(\alpha\) be true at \(r\) only and \(\beta\) at \(s\) only.
The disjunction \(\triangle\alpha\lor\triangle\beta\) is true at
both maxima above \(a\), but is false at \(a\). Therefore
\(\neg\neg(\triangle\alpha\lor\triangle\beta)\to
(\triangle\alpha\lor\triangle\beta)\) fails at \(a\).
This is an instance of (S), and a theorem of
\(\mathrm{HC}\mathrm I\). The same five-point model already
validates the single-modal-atom and conjunction-only instances
of (S) for every valuation: the set of modal targets of \(a\)
is the union of those of \(p,q\), so \(\triangle F\) holds at
\(a\) iff it holds at both maxima. Thus retaining only that
subpart of the new schema still would not suffice.

Source: Anastasia Onoprienko and Nikolay Vereshchagin,
*Arithmetical and set-theoretic semantics of the logic of problems and
propositions*, [arXiv:2611.18300v1](https://arxiv.org/abs/2611.18300),
Definition 8, Proposition 44, Remark 18, §8(10). This is an exact
classification of the stated **derivable** fragment, not the semantic
validity sets of the arithmetical or black-box interpretations.
