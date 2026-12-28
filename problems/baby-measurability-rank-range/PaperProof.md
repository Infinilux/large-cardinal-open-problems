# Non-surjectivity and the exact countable nonstandard range of the baby-measurability interpretation

**Status.** Paper proof. The negative answer itself follows from older results about Paris models, which are explicitly credited. The strengthening classifies exactly the countable \(\omega\)-nonstandard models in the range.

## 1. Question

V. Gitman and P. Schlicht, *Between Ramsey and measurable cardinals*, Journal of the Mathematical Society of Japan (2026), [DOI:10.2969/jmsj/92529252](https://doi.org/10.2969/jmsj/92529252), [journal manuscript, Problem 10.1, p.33](https://www.mathsoc.jp/publication/JMSJ/pdf/JMSJ9252.pdf#page=33), ask whether the rank-restriction interpretation from models of \(\mathsf T\) to models of \(\mathsf S\) is surjective. These denote:

* \(\mathsf T=\mathrm{ZFC}^{-}_U\): ZFC without Power Set, with Collection and a unary predicate \(U\) which is a uniform normal ultrafilter on the largest cardinal \(\kappa\), which is inaccessible. The separation and collection schemes allow \(U\). See Section 9, pp.30–31.
* \(\mathsf S\): the first-order theory in Theorem 9.1(2), consisting of ZFC and, for each standard \(n\), the assertion that there is an \(n\)-baby measurable cardinal \(\kappa\) with \(V_\kappa\prec_{\Sigma_n}V\).

The journal manuscript explicitly identifies \(\mathsf S\) with clause (2), correcting the reference to clause (3) in the earlier version of [arXiv:2311.12156](https://arxiv.org/abs/2311.12156). The interpretation sends a model \(\mathcal N\models\mathsf T\) to the pure membership structure \((V_\kappa,\in)^\mathcal N\) computed inside \(\mathcal N\). The problem concerns arbitrary models, not just well-founded or transitive ones. In the proof of Theorem 9.1 the authors explicitly allow nonstandard membership and natural numbers.

**Theorem.** Suppose \(\mathsf S\) is consistent.

1. For every complete consistent extension \(\mathsf S^*\) of \(\mathsf S\), there is a countable model of \(\mathsf S^*\) outside the range of this interpretation, even up to isomorphism. In particular, the answer to Problem 10.1 is negative.
2. Every countable recursively saturated model of \(\mathsf S\) belongs to the range, up to isomorphism.
3. If a model in the range has nonstandard natural numbers, it is recursively saturated, whether countable or not. Thus among countable \(\omega\)-nonstandard models of \(\mathsf S\) the range consists precisely of the recursively saturated ones.

The consistency hypothesis is the natural nonvacuity assumption on the source theory, not a new large-cardinal requirement.

## 2. Paris-model obstruction

A Paris model is a model of set theory in which every ordinal is uniquely definable by a parameter-free standard first-order formula. The classical existence theorem of J. Paris (1973) states that every consistent extension of ZF has such a model. Moreover, the obstruction to rank-extending Paris models with a first new ordinal is known: see A. Enayat, *Condensable models of set theory*, Archive for Mathematical Logic (2021/2022), [DOI:10.1007/s00153-021-00786-3, footnote 1](https://link.springer.com/article/10.1007/s00153-021-00786-3), citing earlier work. Thus the negative answer here is, in particular, a consequence of these established model-theoretic results. We give a short specialized proof.

Let \(\mathsf S^*\supseteq\mathsf S\) be complete and consistent. In the pure language of set theory let
\[
p(x)=\{\operatorname{Ord}(x)\}
\cup \{\neg(\varphi(x)\land \forall z(\varphi(z)\to z=x)):
                 \varphi \text{ is a parameter-free one-variable formula}\}.
\]
This type is finitely satisfiable in any model of \(\mathsf S^*\): finitely many formulas can uniquely define at most finitely many ordinals, and there are infinitely many ordinals. The type is nonprincipal. Otherwise some \(\psi(x)\) consistent with \(\mathsf S^*\) would imply every formula in \(p(x)\) over \(\mathsf S^*\). By completeness, the theory proves \(\exists x\,\psi(x)\); it also proves every \(\psi\)-witness is an ordinal. Since the theory contains ZFC, the least ordinal satisfying \(\psi\) exists and is uniquely defined by the ordinary formula asserting that it is an ordinal satisfying \(\psi\) with no smaller such ordinal. This contradicts the claim that every \(\psi\)-witness satisfies the corresponding nondefinability conjunct from \(p\). The countable omitting types theorem gives a countable model \(\mathcal M\models\mathsf S^*\) omitting \(p\), so \(\mathcal M\) is Paris.

Now take any \(\mathcal N\models\mathsf T\), with its internally inaccessible largest cardinal \(\kappa\). Write \(W=(V_\kappa^\mathcal N,\in^\mathcal N)\), viewed as an external structure. As explained at the start of Section 9 of the source (p.30), \(\mathcal N\) has \(V_\kappa\) as a set. It follows that \(\mathcal N\) has a set satisfaction relation for this pure membership structure using its own internal syntax and assignments.

For clarity, no Power Set axiom is needed for that assertion. Given the internally existing set \(V_\kappa\), the sets of its internally finite tuples are obtained from finite Cartesian products, Collection/Replacement over \(\omega\), and Union. The domain of all internal formula codes and finite assignments is therefore a set. By recursion on internal finite formula complexity, the relation at the next complexity is obtained by Separation on that set from the previous relation, using the Tarskian clauses, including quantification over the set \(V_\kappa\). The \(\omega^\mathcal N\)-sequence of these relations exists by the usual set recursion theorem from Collection and Replacement, and its union gives internal satisfaction. In a nonstandard model this construction includes nonstandard formula codes, but its correctness for each externally standard formula follows by an external induction on that formula.

Using this satisfaction relation, \(\mathcal N\) forms the function \(h:\omega\to\kappa\) taking the code of a parameter-free one-variable formula to its unique ordinal solution in \(V_\kappa\), if it has exactly one such solution, and to \(0\) otherwise. Internally \(\kappa\) is uncountable, so \(h\) is not surjective. If \(\alpha<\kappa\) lies outside its range, then no standard parameter-free formula can define \(\alpha\) uniquely in \(W\); otherwise the internal code of that formula would be sent to \(\alpha\) by the standard-formula correctness just proved. This is an external statement about the structure \(W\), not a claim that definability in \(\mathcal N\) is absolute for all nonstandard formulas. Thus \(W\) is not Paris and is not isomorphic to \(\mathcal M\).

This proves part 1. It uses no convention restricting models to transitive ones.

## 3. Necessity of recursive saturation for nonstandard images

A structure is recursively saturated if it realizes every recursive type over finitely many parameters which is finitely satisfiable in the structure. Suppose \(W=(V_\kappa^\mathcal N,\in^\mathcal N)\) as above, and that \(W\) is \(\omega\)-nonstandard. Its natural numbers agree with those of \(\mathcal N\), since \(\kappa\) is inaccessible internally.

Let \(\{\varphi_i(x,\bar a):i\in\omega\}\) be an externally recursive type over a finite tuple \(\bar a\in W\) that is finitely satisfiable in \(W\). We may assume the type is infinite, since a finite type presents no problem. Fix an ordinary computable enumeration of the formula codes. Interpret this same algorithm internally in \(\mathcal N\); we do **not** assume that \(\mathcal N\) thinks the algorithm is total on its nonstandard inputs.

Work internally in \(\mathcal N\) with the set satisfaction relation from Section 2. Form the definable predicate \(R(m)\), for \(m\in\omega^\mathcal N\), asserting:
\[
\exists b\in V_\kappa\ \forall i<m\
\bigl[
  \text{the enumeration algorithm on }i\text{ halts with a valid formula code }e
  \text{ and } \operatorname{Sat}_{V_\kappa}(e,b,\bar a)
\bigr].
\]
Here the code \(e\) is existentially quantified within the brackets. This is a first-order predicate in \(\mathcal N\) using its internal syntax and computation predicate.

For each standard \(m\), there is an external witness \(b\in W\) to the first \(m\) formulas, by finite satisfiability. Their enumeration computations are finite standard computations, hence correctly coded in \(\mathcal N\), and their standard satisfaction values are correct by induction. Consequently \(R(m)\) holds in \(\mathcal N\) for every standard \(m\).

By overspill there is a nonstandard \(m\in\omega^\mathcal N\) with \(R(m)\). Indeed the definable set of \(m\)'s satisfying \(R\) contains every standard natural; if it contained no nonstandard natural then its complement in \(\omega^\mathcal N\) would have a least member, a nonstandard natural whose predecessor would be a smaller nonstandard member, contradicting minimality. This uses only Separation and the least-number principle of \(\mathcal N\).

Choose the witness \(b\in V_\kappa\) supplied by \(R(m)\). Every ordinary index \(i\) is internally less than \(m\); the enumeration algorithm's output at a standard index agrees with its actual standard computation (internal determinism ensures uniqueness). Thus \(\mathcal N\)'s satisfaction relation declares each standard \(\varphi_i(b,\bar a)\) true in \(V_\kappa\). By external induction on each standard formula, \(W\models\varphi_i(b,\bar a)\). Hence \(b\) realizes the original type.

This proves part 3, including the case when \(\mathcal N\) or \(W\) is externally uncountable. The argument uses an internal set satisfaction predicate, not an assumed external truth predicate that could fail Collection.

## 4. Resplendence gives sufficiency for countable models

Let \(\mathcal M=(A,E)\models\mathsf S\) be countable and recursively saturated. A countable recursively saturated structure in a recursive language is resplendent: in particular, any recursive theory in a finite expansion of its language, consistent with the complete theory of the structure, has a realization by an expansion of that structure itself. This is the classical Barwise–Schlipf resplendence theorem, *An introduction to recursively saturated and resplendent models*, J. Symbolic Logic 41 (1976); see [the original article](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/an-introduction-to-recursively-saturated-and-resplendent-models1/31FCF81C096E15B2BA691602CCE005E6), and also K. Doets, *Basic Model Theory*, [Theorem 4.59, p.93](https://web.stanford.edu/group/cslipublications/cslipublications/Online/doets-basic-model-theory.pdf#page=93). This is the substantive standard model-theoretic input of the positive direction.

Expand the original membership language, writing \(E\) for the original relation, by a second binary relation \(E'\), a unary predicate \(U'\), a constant \(k'\), and a unary function symbol \(f\). Define the theory \(\mathsf R\) of this finite expanded language as follows:

* The reduct \((A,E',U')\) satisfies \(\mathsf T\), with \(k'\) the largest inaccessible cardinal according to \(E'\).
* \(f\) is a bijection from the entire domain onto the \(E'\)-set \(V_{k'}\), and for all \(a,b\) in the domain,
\[
a\,E\,b\quad\Longleftrightarrow\quad f(a)\,E'\,f(b).
\tag{1}
\]
These are first-order requirements: \(V_{k'}\) is internally defined in the new membership language. The theory \(\mathsf T\) is recursively axiomatized in its finite language; its axiom schemes are the ordinary syntactic separation and collection schemes. Renaming its symbols and adding the displayed finite clauses yields a recursive theory \(\mathsf R\), to which resplendence applies.

We verify the required consistency with \(\operatorname{Th}(\mathcal M)\). The journal version of the source's Theorem 9.1 states that clause (2) captures the complete first-order consequences of the \(V_\kappa\)-restrictions of models of clause (1). More explicitly, its proof of the “moreover” part on p.32 takes any model of (2), and checks consistency of \(\mathrm{ZFC}^-_U\) together with assertions \(V_\kappa\models\varphi\) for every \(\varphi\in\operatorname{Th}(\mathcal M)\), by considering finite fragments and using the corresponding \(n\)-baby measurable cardinal with \(\Sigma_n\)-reflection. Thus there is a model
\[
\mathcal N=(B,E',U')\models\mathsf T
\quad\text{with}\quad
(V_\kappa^\mathcal N,E')\equiv\mathcal M.
\tag{2}
\]
This assertion also follows by compactness directly from the stated “moreover” part. The satisfaction assertions for each standard sentence are first-order relativizations to the internally existing \(V_\kappa\).

We can take \(\mathcal N\) countable by downward Löwenheim–Skolem, preserving the relativized sentences and the internally identified largest \(\kappa\). Its rank-restriction domain \(C=V_\kappa^\mathcal N\), meaning the external set of elements which \(\mathcal N\) puts in \(V_\kappa\), is countably infinite. Choose an external bijection \(j:B\to C\). On the full domain \(B\), interpret \(E\) by
\[
a\,E\,b\quad\Longleftrightarrow\quad j(a)\,E'\,j(b),
\]
and interpret \(f=j\), regarded as a function \(B\to B\) with image \(C\). The resulting expanded structure satisfies \(\mathsf R\) and its \(E\)-reduct satisfies \(\operatorname{Th}(\mathcal M)\) by (2). This proves the claimed consistency. In the formulation of resplendence using the elementary diagram rather than the complete theory, compatibility also follows by compactness: the new theory contains no constants naming particular elements of \(\mathcal M\), so each finite diagram fragment is witnessed by an existential sentence already true in the \(E\)-reduct.

By resplendence, \(\mathcal M\) itself admits an expansion satisfying \(\mathsf R\). In that expansion, let \(\mathcal N_{\mathcal M}\) be the new \(E',U'\)-structure. It satisfies \(\mathsf T\), and (1) makes the original \(\mathcal M\) isomorphic to precisely its \(V_{k'}\)-restriction, not merely to an elementary equivalent restriction or a submodel thereof. This proves part 2.

Together with Section 3, it gives the exact stated range classification for countable \(\omega\)-nonstandard models. We do not claim that every countable \(\omega\)-standard model lies in the range, nor do we claim a classification of all uncountable models.

## 5. Scope and prior-work audit

The original negative answer follows from the older Paris-model and rank-extension obstruction. We record the direct proof to make clear why the use of \(\mathrm{ZFC}^-\) rather than full ZFC makes no difference for this specific interpretation. The additional result is the exact range characterization in the countable \(\omega\)-nonstandard case. It uses the published Gitman–Schlicht completeness statement, classical resplendence and the explicit set-satisfaction overspill argument; none of the underlying classical principles is claimed as new.

The final journal manuscript, rather than the outdated clause reference in the earlier preprint, was used. Public searches of the source title, DOI and Problem 10.1, the authors' publication lists, Hexagon/aiXiv/Transoperability public indexes, and both local WRS indexes did not uncover the exact strengthened statement for this interpretation. These are limited priority checks, not a guarantee of originality. Problem 10.2 and Problem 10.3 are not addressed.
