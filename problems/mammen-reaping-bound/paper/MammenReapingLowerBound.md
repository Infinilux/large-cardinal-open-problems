# A reaping-number lower bound for complete Mammen spaces

**Source question.** Asger Törnquist and Jens Mammen, *Set theory and a model of the mind in psychology*, Review of Symbolic Logic **16**(4) (2023), 1233–1259, [DOI](https://doi.org/10.1017/S1755020322000107), [arXiv:2109.06739](https://arxiv.org/abs/2109.06739), [published article](https://www.cambridge.org/core/journals/review-of-symbolic-logic/article/set-theory-and-a-model-of-the-mind-in-psychology/1B7B6E9CE829B01354DE0BBD7153A439), Question 7 in Section 8.4. It asks whether ZFC proves
\[
\operatorname{add}(\mathcal N)\leq\mathfrak u_M,
\]
where \(\mathcal N\) is the Lebesgue-null ideal (denoted \(\mathrm{LM}\) in the paper), and \(\mathfrak u_M\) is the least size of a base of the topology of a complete Mammen space on \(\mathbb N\).

We prove a stronger lower bound using the classical reaping number. The proof is an elementary consequence of the completeness obstruction in the source's Lemma 3.2.

This is a paper proof, not a Lean-checked formalization.

## Theorem

In ZFC,
\[
\boxed{\quad
\max\{\operatorname{cov}(\mathcal N),\operatorname{cov}(\mathcal M)\}
 \leq\mathfrak r\leq\mathfrak u_M\leq\mathfrak u_T.
\quad}
\]
Here \(\mathcal M\) is the meager ideal (the paper writes \(\mathrm{BP}\)), \(\mathfrak r\) is the reaping number, and \(\mathfrak u_T\) is the least size of a base of a maximal perfect Hausdorff topology on \(\mathbb N\). In particular \(\operatorname{add}(\mathcal N)\leq\mathfrak u_M\), affirmatively answering Question 7.

## Proof

We work on the countable universe \(\mathbb N\), identified with \(\omega\). A set \(X\subseteq\omega\) **splits** an infinite subset \(B\subseteq\omega\) if both \(B\cap X\) and \(B\setminus X\) are infinite. A family of infinite subsets of \(\omega\) is reaping if no single \(X\) splits every member. The least cardinality of such a family is \(\mathfrak r\).

Let \((\omega,\mathcal S,\mathcal C)\) be any complete Mammen space, and \(\mathcal B\) a base of the topology \(\mathcal S\). Delete the empty set from the base if necessary. Since \(\mathcal S\) is perfect in the source's sense, all members of \(\mathcal B\) are infinite.

We claim that \(\mathcal B\) is a reaping family. Suppose otherwise and let \(X\subseteq\omega\) split every \(B\in\mathcal B\). Every nonempty open set \(V\in\mathcal S\) contains some nonempty base member \(B\), so both \(V\cap X\) and \(V\setminus X\) are infinite. In particular neither \(X\) nor \(\omega\setminus X\) contains a nonempty open set.

By completeness, write
\[
X=S\cup C,\qquad \omega\setminus X=S'\cup C'
\]
with \(S,S'\in\mathcal S\) and \(C,C'\in\mathcal C\). Since \(S\subseteq X\) and \(S'\subseteq\omega\setminus X\), the observation gives \(S=S'=\varnothing\). Therefore \(X,\omega\setminus X\in\mathcal C\). The Mammen axioms state that \(\mathcal C\) is closed under finite unions and that \(\mathcal S\cap\mathcal C=\{\varnothing\}\). We obtain \(\omega=X\cup(\omega\setminus X)\in\mathcal S\cap\mathcal C\), an impossibility. This is also exactly the obstruction in the source's Lemma 3.2.

The claim proves \(|\mathcal B|\geq\mathfrak r\). Taking the infimum over all bases of all complete Mammen spaces on \(\omega\) gives
\[
\mathfrak r\leq\mathfrak u_M.
\]

For completeness, the classical inequalities involving the two covering numbers can be proved here directly. Identify \(X\subseteq\omega\) with its characteristic function in Cantor space \(2^\omega\), equipped with the standard topology and independent fair coin measure. For an infinite \(B\subseteq\omega\) put
\[
E_B=\{X\subseteq\omega:X\text{ does not split }B\}.
\]
For \(n<\omega\) and \(\epsilon\in\{0,1\}\), the set of characteristic functions constant with value \(\epsilon\) on \(B\setminus n\) is closed and nowhere dense: the infinitely many coordinates of \(B\setminus n\) cannot be prescribed by a finite cylinder. It also has measure zero, as prescribing any \(k\) distinct coordinates has measure \(2^{-k}\) for every finite \(k\). Since
\[
E_B=
\bigcup_{n<\omega}
\bigcup_{\epsilon\in\{0,1\}}
\{X:X\text{ has constant characteristic value }\epsilon\text{ on }B\setminus n\},
\]
\(E_B\) is both null and meager.

If a family \(\mathcal R\) is reaping, then \(\bigcup_{B\in\mathcal R}E_B=2^\omega\), by definition. Hence its cardinality is at least the covering number of each ideal. Taking a minimum-size reaping family gives
\[
\max\{\operatorname{cov}(\mathcal N),\operatorname{cov}(\mathcal M)\}
\leq\mathfrak r.
\]
The null ideal for fair coin measure on \(2^\omega\) has the same covering and additivity numbers as the usual Lebesgue-null ideal. For example binary expansion transports the probability measures and is one-to-one off a countable exceptional family, which is null and can be covered by one additional null set. The standard meager-ideal covering number is likewise the one on Cantor space used here.

The source's \(\mathfrak u_M\leq\mathfrak u_T\) follows from Corollary 3.8, as every maximal perfect Hausdorff topology provides a complete Mammen space with that same topology. Finally \(\operatorname{add}(\mathcal N)\leq\operatorname{cov}(\mathcal N)\) because a covering of \(2^\omega\) by null sets is in particular a family with non-null union. Thus all the inequalities and the affirmative answer to Question 7 follow. \(\square\)

## Scope and priority

The published version defines the invariants using sizes of **bases**, rather than sizes of the complete collections of open sets; the argument above uses exactly bases and therefore does not rely on the erroneous definition in the earliest preprint. It is a direct strengthening of the elementary lower-bound method in the source, not a new forcing consistency theorem. Question 8 (how \(\mathfrak u_M\) and \(\mathfrak u_T\) compare with the ultrafilter number \(\mathfrak u\)) is not settled here. The inequalities \(\mathfrak r\leq\mathfrak u\) and \(\mathfrak r\leq\mathfrak u_M\) alone do not compare the latter two invariants.

Searches for the source ID, DOI, title, question number, Mammen spaces with reaping number, and null covering/additivity located the original paper but no matching subsequent answer. The current repository index and both WRS indexes had no match; public indexed Hexagon and aiXiv searches also found no matching solution. These are bounded priority checks.

**Independent review (28 December 2026).** Independently checked the splitting obstruction from the source axioms and the null/meager nonsplitter calculation. The published base-cardinality wording is used. Direct Hexagon searches for `2109.06739`, `Mammen reaping number` and `Mammen complete topology` returned no matching works. A literature-derived strengthening, not a forcing theorem or proof of exhaustive novelty. AI-reviewed paper proof, not Lean-checked or human peer-reviewed.
