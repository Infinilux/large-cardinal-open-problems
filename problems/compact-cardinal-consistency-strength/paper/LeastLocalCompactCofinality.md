# The least local infinitary compact cardinal has cofinality greater than the continuum

**Candidate negative answer to Feller–Holy, Question 29(1).**

Source: *Large cardinal characterizations via compactness for list colourings*, [arXiv:2608.20883v1, Definition 1 and Theorem 2 (p. 1), Observation 22 (p. 15), Question 29, first bullet (p. 18)](https://arxiv.org/pdf/2608.20883v1#page=18), [arXiv abstract](https://arxiv.org/abs/2608.20883). Their first bullet asks whether the particular cardinal \(\kappa=\aleph_{\omega_1}\) can be \((\omega_1,\kappa)\)-compact. The answer is **no in ZFC**.

We prove a general obstruction at the least local compactness threshold. This also answers a least-cardinal variant of their third bullet, but we do not count that variant as a new original question. The original third bullet, literally about arbitrary such cardinals, has the monotonicity counterexamples described in [InaccessibleInL.md](InaccessibleInL.md).

## Definition and theorem

For regular uncountable \(\delta\) and \(\delta\leq\kappa\), the source's Definition 1 says that \(\kappa\) is \((\delta,\kappa)\)-compact if every \(<\kappa\)-satisfiable \(L_{\delta,\omega}\)-theory **in a language of size at most** \(\kappa\) is satisfiable. A theory is \(<\kappa\)-satisfiable if every subtheory of cardinality less than \(\kappa\) has a model. Formulas may have conjunctions or disjunctions of size less than \(\delta\), and have only finitely many free variables. We use the actual bound on the vocabulary, not a different compactness property with a bound on the cardinality of infinitary syntax.

**Theorem.** If \(\delta\) is regular uncountable and there exists a \((\delta,\kappa)\)-compact cardinal, let \(\kappa_0\) be the least such cardinal. Then

\[
\operatorname{cf}(\kappa_0)>2^\mu\quad\text{for every infinite cardinal }\mu<\delta.
\tag{1}
\]

In particular, the least \((\omega_1,\kappa)\)-compact cardinal has cofinality strictly greater than \(2^\omega\).

Equivalently, a singular local compact cardinal of cofinality at most \(2^\mu\), for some infinite \(\mu<\delta\), cannot be the first local compact cardinal at logic level \(\delta\).

## Proof

Write \(\kappa=\kappa_0\). The source's Observation 22 gives \(2^\mu<\kappa\) for each infinite \(\mu<\delta\). Its short proof is worth recalling in a form useful below. Use a constant \(c\), and unary predicate symbols \(P_\eta\) for \(\eta<\mu\). For each \(r\in{}^\mu2\), form the single infinitary sentence

\[
\chi_r=
\bigwedge_{\eta<\mu}
 \begin{cases}
 P_\eta(c),&r(\eta)=1,\\
 \neg P_\eta(c),&r(\eta)=0.
 \end{cases}
\]

The conjunction has size \(\mu<\delta\), with no free variables, and is therefore a permitted \(L_{\delta,\omega}\)-sentence. Every structure in this small language satisfies exactly one \(\chi_r\), namely its actual bit pattern on the distinguished constant. Conversely every such bit pattern is realizable even on a one-element domain. Thus \(\{\neg\chi_r:r\in{}^\mu2\}\) has no model, but any fragment of size less than \(\kappa\) has a model if \(2^\mu\geq\kappa\), by choosing an unexcluded bit pattern. The vocabulary has size at most \(\mu+\omega<\kappa\). This would contradict compactness, proving \(2^\mu<\kappa\).

Now suppose, for a contradiction, that for some infinite \(\mu<\delta\),

\[
\theta=\operatorname{cf}(\kappa)\leq 2^\mu.
\]

By the preceding observation, \(\theta<\kappa\), so \(\kappa\) is singular and in particular a limit cardinal. Choose a cofinal increasing sequence of cardinals \(\langle\kappa_i:i<\theta\rangle\) with \(\delta\leq\kappa_i<\kappa\). Because \(\kappa\) is the least \((\delta,\kappa)\)-compact cardinal, every \(\kappa_i\) fails to be \((\delta,\kappa_i)\)-compact. By Definition 1, for each \(i<\theta\), choose a vocabulary \(\mathcal L_i\) and a theory \(T_i\) of \(L_{\delta,\omega}(\mathcal L_i)\) such that

\[
|\mathcal L_i|\leq\kappa_i,
\qquad
T_i\text{ is }<\kappa_i\text{-satisfiable},
\qquad
T_i\text{ has no model}.
\]

The theories are sets of sentences, as in the usual compactness definition. Rename all their nonlogical symbols so that their vocabularies are pairwise disjoint and disjoint from the new predicate symbols \(P_\eta\) and constant \(c\). Logical equality, if present, remains logical equality, not a renamable user symbol.

Since \(\theta\leq 2^\mu\), choose a surjection

\[
b:{}^\mu2\twoheadrightarrow\theta.
\]

In the union vocabulary

\[
\mathcal L=\{c\}\cup\{P_\eta:\eta<\mu\}\cup\bigcup_{i<\theta}\mathcal L_i,
\]

whose cardinality is at most \(\theta\cdot\kappa+\mu=\kappa\), form the theory

\[
T=\{\chi_r\to\sigma:r\in{}^\mu2,\ \sigma\in T_{b(r)}\}.
\tag{2}
\]

All these sentences are in \(L_{\delta,\omega}\): both \(\chi_r\) and \(\sigma\) are permitted sentences, and the implication is an ordinary Boolean combination of two sentences. In particular the use of all reals (for \(\mu=\omega\)) is an external indexing set for the theory; no formula with continuum-length disjunction, nor any formula with infinitely many free variables, is used.

**Unsatisfiability.** A model \(C\) of \(T\) has an actual bit pattern \(r_C\in{}^\mu2\) defined by its truth values of the atomic sentences \(P_\eta(c)\). Hence \(C\models\chi_{r_C}\). All implications in (2) with this antecedent force the \(\mathcal L_{b(r_C)}\)-reduct of \(C\) to be a model of the entire theory \(T_{b(r_C)}\), which is impossible.

**Local satisfiability.** Let \(\Delta\subseteq T\) be a subtheory of size \(<\kappa\). Pick \(i<\theta\) with \(|\Delta|<\kappa_i\), and choose \(r\in{}^\mu2\) satisfying \(b(r)=i\). The set of consequents in \(\Delta\) whose antecedent is precisely \(\chi_r\) is a subtheory of \(T_i\) of size less than \(\kappa_i\). By its defining local satisfiability, it admits a model \(C_i\) in vocabulary \(\mathcal L_i\).

Choose any element of its nonempty domain as the interpretation of \(c\), and interpret the new unary predicates at that element to realize exactly \(r\). Interpret the symbols in all other \(\mathcal L_j\)'s arbitrarily on that **same** domain: constants and function values may all be the chosen element and relations may be empty. The disjoint renaming ensures this does not alter the interpretation of \(\mathcal L_i\). The resulting structure satisfies the implications in \(\Delta\) with antecedent \(\chi_r\) because their consequents belong to the selected fragment of \(T_i\). Every implication with any other bit-pattern antecedent is true because that antecedent is false. Thus the structure is a model of \(\Delta\).

This proves that \(T\) is \(<\kappa\)-satisfiable but has no model, in vocabulary of size at most \(\kappa\). It contradicts \((\delta,\kappa)\)-compactness, and establishes (1). \(\square\)

## Corollary: the original Question 29(1)

The source's Theorem 2 proves that any \((\delta,\kappa)\)-compact cardinal must be at least \(\aleph_\delta\). For \(\delta=\omega_1\), if \(\kappa=\aleph_{\omega_1}\) were \((\omega_1,\kappa)\)-compact, it would therefore be the **least** such cardinal. But

\[
\operatorname{cf}(\aleph_{\omega_1})=\omega_1\leq2^\omega
\]

in ZFC, in contradiction with the theorem. The equality of cofinalities follows from the continuous increasing aleph sequence: it has a cofinal subsequence of order type \(\omega_1\), and any fewer than \(\omega_1\) ordinals below its supremum are bounded at a stage of this sequence. Cantor's theorem gives the inequality on the right. Hence

\[
\boxed{\aleph_{\omega_1}\text{ is not }(\omega_1,\aleph_{\omega_1})\text{-compact in ZFC}.}
\]

This needs neither CH nor GCH, and no additional large-cardinal assumption.

The same theorem independently excludes a countably cofinal **least** local compact cardinal, more generally giving the bound \(\operatorname{cf}(\kappa_0)>\mathfrak c\) at logic level \(\omega_1\). It does not assert that a least such cardinal must be regular or a limit cardinal, and it does not claim every larger local compact cardinal has the same cofinality restriction.

## Source and scope

- The exact definition and the lower bound \(\aleph_{\omega_1}\) are already due to the source. Its Observation 22 is the bit-pattern obstruction for the continuum/power set size; our step is to use the same permitted small conjunctions as a selector for a cofinal family of failures of local compactness. This is why no extra restriction on the cardinal arithmetic at \(\aleph_{\omega_1}\) enters.
- The source's first question is explicitly catalogued independently as the open problem [(ω1, ℵω1)-compactness of ℵω1](https://www.emergentmind.com/open-problems/omega1-compactness-of-aleph-omega1), quoting that paper's numbered question. Bounded searches using the exact question, its authors, the infinitary compactness property and the least-cofinality/continuum wording located the source and this open problem index, but no matching negative answer. This supports the candidate status without a claim of priority.
- The theorem concerns precisely the original local, language-size-bounded infinitary compactness. It is not the global \(\omega_1\)-strong compactness property and does not presuppose results about cofinalities of first globally strongly compact cardinals. No Lean verification or independent referee review is claimed in this initial paper proof.
