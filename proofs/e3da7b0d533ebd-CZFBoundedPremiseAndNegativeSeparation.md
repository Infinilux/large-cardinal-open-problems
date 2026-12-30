# Independence of premise below full Separation

**Status:** Complete paper proof for the stated fragments, pending independent review.

**Theorem.** Write Bounded IP for the metarule
\[
  {\sf CZF}\vdash \neg\psi\to\exists y\,\varphi(y)
  \quad\Longrightarrow\quad
  {\sf CZF}\vdash \exists y\,(\neg\psi\to\varphi(y)),
\]
where \(y\) is not free in \(\psi\), and \(\psi\) is bounded
(\(\Delta_0\), with arbitrary set parameters). Then:

1. Bounded IP holds in bare CZF. The witness \(y\) and formula \(\varphi\)
   are unrestricted. More generally, the rule holds whenever CZF proves
   that the proposition \(\neg\neg\psi\) has a set truth value. This
   includes all ordinary first-order arithmetic premises with their
   usual set-theoretic interpretation.
2. The unrestricted version of the rule holds in
   \({\sf CZF}+\text{Negative Separation}\), where Negative Separation
   is the Separation schema for formulas \(\neg\theta(x)\), with
   arbitrary \(\theta\). No full Separation or Power Set is used.

This resolves the bounded-premise part of the pure-CZF side of
[Frittaion–Nemoto–Rathjen, Problem 1.5](https://eprints.whiterose.ac.uk/id/eprint/203712/1/choice%20and%20premise%20rules%20R1.pdf#page=4),
and weakens the Separation assumption in
[Uftring, Theorem 3.10](https://arxiv.org/html/2610.11753v1#Thmtheorem9).
It does not settle Problem 1.4 (which requires an unconditional
finite-type witness) or arbitrary premises in bare CZF.

## 1. The local truth table

We use Uftring's hereditary translation. With \(P\) a fixed proposition,
\(u=_{P}v\) means that a set of pairs containing \((u,v)\) satisfies the
following back-and-forth condition at every \((s,t)\) in the set: each
\(a\in s\) has a matching \(b\in t\) in the relation, or \(P\) holds,
and each \(b\in t\) has a matching \(a\in s\), or \(P\) holds. The
translated membership \(u\in_P v\) means
\(P\lor\exists b\in v\ (u=_P b)\). Replacing \(=\), \(\in\), and
\(\bot\) by \(=_P,\in_P,P\), leaving the connectives and quantifiers,
gives \(\theta_P\). Free parameters in \(P\) are named by new constants;
rename bound variables and eigenvariables away from those names before
translating. We use the following bare-CZF facts from Uftring,
Lemmas 3.2–3.5 and Corollary 3.8: \(=_P\) is an equivalence and supports
substitution in every \(\theta_P\); \(P\to\theta_P\); and
\(\neg P\to(\theta_P\leftrightarrow\theta)\).

Assume first that \(P\) is bounded and \(D\) is transitive. We construct
\(R\subseteq D^2\) such that for \(u,v\in D\)
\[
\begin{split}
  (u,v)\in R \quad\longleftrightarrow\quad&
  \bigl[\forall a\in u\, (P\lor\exists b\in v\ (a,b)\in R)\bigr]\\
 &{}\land
  \bigl[\forall b\in v\, (P\lor\exists a\in u\ (a,b)\in R)\bigr].
\end{split}
\tag{1}
\]
Only earlier first coordinates occur on the right. Pair coding and
the relation-membership test are bounded, so this is a bounded row
calculation from a given set of earlier pairs. For clarity, here is a
construction avoiding any comprehension of the class of possible rows.

Call \(R_S\subseteq S\times D\) a trace on a transitive \(S\subseteq D\)
if it satisfies (1) for all \(u\in S,v\in D\). Two traces agree on
the common first coordinates of their domains: apply Set Induction
to \(u\). If \(u\) is in both domains, then each member \(a\in u\)
is in both, and the earlier comparisons agree by the induction
hypothesis, so the two instances of (1) coincide. It follows that the
union of any set of traces satisfies (1) on the union of their domains.
In fact each \(u\) belongs to a particular domain \(S\); for every
\(a\in u\) the merged relation agrees at \(a\) with that trace,
because all others containing \(a\) agree there. The merged relation also
agrees at \(u\).

Apply Set Induction to get a trace on the transitive closure
\(T_u=\operatorname{TC}(\{u\})\) for every \(u\in D\).
The transitive closure is the union of the finite iterated unions of
\(\{u\}\), which exist by elementary recursion on \(\omega\) and
Strong Collection. Assuming the result for all \(a\in u\), Strong
Collection gives a set of pairs \((a,R_{T_a})\) of genuine traces
covering all such \(a\). Project and take the union of the traces
to form \(R^-\); it works on \(\bigcup_{a\in u}T_a\). Projecting a
set of pairs to its coordinates uses Strong Collection on the unique
coordinate relation, not a power set or an unrestricted Separation
instance. With \(R^-\) as parameter the right side of (1) defines a
bounded subset \(B_u\) of \(D\). Adjoin \(\{u\}\times B_u\) to \(R^-\).
This keeps every old row unchanged: if \(u\) is already in its domain,
the newly computed row agrees by (1). Since the old domain is transitive, no newly adjoined first coordinate can appear in an old row's defining comparison unless it was already in the old domain. All earlier rows at \(a\in u\)
remain unchanged, so the new row satisfies (1). Its domain
\((\bigcup_{a\in u}T_a)\cup\{u\}\) is \(T_u\). This completes the induction.
One more Strong Collection over \(D\) and union give the desired trace
on \(D\).

Now \(R\) witnesses \(u=_P v\) whenever \((u,v)\in R\), directly by its
back-and-forth property. Conversely, if \(A\) witnesses \(u=_P v\) and
\(u,v\in D\), intersect \(A\) with \(D^2\) by bounded Separation.
It remains a back-and-forth relation, because \(D\) is transitive.
Induction on the first coordinate \(s\) shows that every pair
\((s,t)\) of this relation is in \(R\): each matching pair in its
back-and-forth test has strictly earlier first coordinate and therefore
lies in \(R\), so (1) applies. Hence \(R\) tabulates the actual
\(=_P\), not a larger approximation.

If CZF proves that \(P\) has a set truth value, say
\(\exists p\subseteq\{\varnothing\}\,
(\varnothing\in p\leftrightarrow P)\), the same argument uses the
bounded proposition \(\varnothing\in p\) in the row calculation.
Under this equivalence the back-and-forth definitions are identical
in extension, so existential elimination of \(p\) gives the same
tabulation result. This also works over extensions of CZF.

## 2. Repair of bounded Separation under the translation

Let \(\theta(v,\vec a)\) be bounded, let \(X\) be the Separation carrier,
and take \(D\) to be a transitive set containing \(X,\vec a\) and the parameters
for \(P\). Use the trace just constructed. For assignments of free
variables in \(D\), the predicate \(\theta_P\) is equivalent to a bounded
formula with \(R\) and the parameters of the bounded proposition as
extra parameters. Atoms \(u=_P v\) use \(R\), and \(u\in_P v\) becomes
\(P\lor\exists b\in v\, (u,b)\in R\), with \(P\) replaced by its bounded
equivalent if a truth value was used. The logical connectives remain as
they are. The bounded quantifier steps follow from
\[
\begin{aligned}
  \exists z\,(z\in_P a\land\eta_P(z))
       &\quad\leftrightarrow\quad P\lor\exists z\in a\ \eta_P(z),\\
  \forall z\,(z\in_P a\to\eta_P(z))
       &\quad\leftrightarrow\quad \forall z\in a\ \eta_P(z).
\end{aligned}
\tag{2}
\]
In the first equivalence analyze the two disjuncts in membership:
a genuine representative can substitute for the witness, and under
\(P\) one can take \(z=\varnothing\) since all translated formulas hold.
In the second equivalence, the left side specializes to actual members
using \(z\in a\to z\in_P a\). The reverse either uses \(P\to\eta_P(z)\)
or substitutes an actual member. Recursion now uses actual bounded
quantifiers, whose assignments stay in \(D\) by transitivity.

Consequently \(Y=\{v\in X:\theta_P(v,\vec a)\}\) is a set by ordinary
bounded Separation: apply that axiom to the bounded equivalent just
shown. It witnesses the translated Separation axiom
\[
 \forall w\,[w\in_P Y\leftrightarrow
                (w\in_P X\land\theta_P(w,\vec a))].
\tag{3}
\]
Under \(P\) both sides hold. Otherwise, the relevant membership
disjunction yields an actual representative \(v\in Y\) or \(v\in X\)
with \(w=_P v\); transfer \(\theta_P\) along the equivalence and use the
definition of \(Y\). In each direction this is disjunction elimination,
not a use of excluded middle for \(P\). Also (3) is valid for \(w\) outside
\(D\); the table was only needed to form the set of actual representatives.

By Uftring, proof of Theorem 3.9 and the start of §4, the translation of
the remaining CZF axioms and the logical rules is verified in CZF for
any \(P\). Thus we have proved the missing bounded-Separation case whenever
\(P\) has a provable set truth value, and hence CZF is closed under this
hereditary translation for each such \(P\). The specific \(P\) being
bounded is sufficient, by constructing its truth value by bounded
Separation. Uftring's obstacle in §4 concerns the raw syntax of
translated membership; the local trace avoids the unbounded
quantification in that syntax. The naive choice of an untranslated
intersection is not needed or claimed to work.

## 3. The rule, and the extension with Negative Separation

From a proof of \(\neg\psi\to\exists y\,\varphi(y)\) translate with
\(P=\neg\neg\psi\). For bounded \(\psi\), the preceding result applies.
The result is a proof of
\[
      (\psi_P\to P)\to\exists y\ \varphi_P(y).
\]
Unconditionally \(\psi_P\to P\): assume \(\psi_P\) and \(\neg\psi\), so
\(\neg P\) holds and \(\psi_P\) yields \(\psi\), a contradiction. Thus
\(\exists y\ \varphi_P(y)\) holds. Inside the scope of the selected \(y\),
assume \(\neg\psi\); again \(\neg P\) allows removal of the translation,
giving \(\varphi(y)\). This proves the stated metarule. Constant names for
parameters can then be replaced by original free variables without capture.
A first-order arithmetic formula is bounded when the actual \(\omega\)
and the graphs of the arithmetic operations are supplied as parameters:
these definable sets exist in CZF. In particular its double negation
has a provable set truth value by bounded Separation and existential
elimination of those parameters. No restriction was imposed on the
consequent, on the witness, or on the complexity of the original proof.

For part 2 let \(T={\sf CZF}+\text{Negative Separation}\) and let
\(P=\neg\neg\psi\) for arbitrary \(\psi\). Then \(P\) has a set truth
value in \(T\), using Negative Separation on \(\{\varnothing\}\).
The local trace handles the bounded-Separation axioms of \(T\), and
the other CZF axiom translations still hold. It remains to translate
the added Negative Separation schema. For a Separation test
\(\neg\eta(v,\vec a)\), its translated test is \(\eta_P(v,\vec a)\to P\).
The following equivalence holds intuitionistically because \(P\) is stable:
\[
   (\eta_P(v,\vec a)\to P)
            \quad\leftrightarrow\quad \neg(\eta_P(v,\vec a)\land\neg P).
\]
Thus the ordinary Negative Separation axiom of \(T\) forms the set of actual
\(v\in X\) satisfying this translated test. The representative argument
for (3) proves it is a witness for the translated axiom. Consequently
\(T\) is closed under the translation for this \(P\), and the same
rule proof gives the conclusion for arbitrary \(\psi,\varphi\).

Equivalently, the extra Separation schema may be stated as existence
of a set truth value for every negated formula, with parameters.
Negative Separation implies this via singletons. Conversely, for a
fixed carrier and each of its elements the truth-value set is unique;
Strong Collection gathers the corresponding graph, and bounded
Separation cuts out those elements assigned a truth value containing
\(\varnothing\). No strict lower bound on proof-theoretic strength of
this extension over or under other systems is asserted.

## Bibliography and exact scope

- E. Frittaion, T. Nemoto and M. Rathjen, *Choice and independence of
  premise rules in intuitionistic set theory*, Annals of Pure and Applied
  Logic **174** (2023), 103314,
  [DOI 10.1016/j.apal.2023.103314](https://doi.org/10.1016/j.apal.2023.103314),
  Problems 1.4–1.5 on p. 3 of the accepted manuscript (PDF page 4).
  The finite-type consequence there does not cover our unrestricted
  consequent and witness.
- P. Uftring, *Independence of premise for intuitionistic Zermelo-Fraenkel
  set theory*, [arXiv:2610.11753v1](https://arxiv.org/abs/2610.11753),
  Theorems 3.9–3.10 and §4. The primary listing was checked on
  29 December 2026 UTC and §4 remains in v1. His theorem already covers
  unrestricted premises in IZF and CZF with full Separation; neither
  is presented as new.
- For related constructive set-recursion on realizing relations and
  separation using set-valued atomic tables, see M. Rathjen,
  *The disjunction and related properties for constructive
  Zermelo–Fraenkel set theory*, JSL **70** (2005), 1233–1254,
  Lemma 5.15. The new use here is the particular hereditary
  \(=_P\) relation and the consequent metarules above.

The repository main snapshot a7c4b816 and targeted primary-literature
queries showed no duplicate. This is not a general priority guarantee.
