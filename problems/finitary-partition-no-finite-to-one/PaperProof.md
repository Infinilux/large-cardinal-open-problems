# No finite-to-one map from the finitary partitions of an infinite set to the set

**Answer:** Negative in ZF, with no choice principle and no uniform bound on the finite fibres.

**Original question:** Guozhen Shen, *Cantor's theorem may fail for finitary partitions*, [arXiv:2309.00235, Question 5.1(1), p. 18](https://arxiv.org/pdf/2309.00235#page=18), *Journal of Symbolic Logic* 91 (2026), 599–616. The question asks whether some infinite set can receive a finite-to-one map from the collection of its finitary partitions. The same question is explicitly repeated as Question 5.1 on p. 8 of Xiao Hu and Guozhen Shen, [*Boundedly finite-to-one functions*, arXiv:2407.10183v4](https://arxiv.org/pdf/2407.10183v4#page=8), *Logic Journal of the IGPL* 33(3) (2025), [doi:10.1093/jigpal/jzae130](https://doi.org/10.1093/jigpal/jzae130). These are one mathematical question, not two separate results.

Hu–Shen's Theorem 3.4 gives the obstruction for uniformly bounded finite fibres, even with target the finite-subset set; Corollary 3.7 applies in particular to the original target. Their final question keeps the arbitrary finite-fibre case open. The proof below removes that uniformity for the original target.

## 1. Notation and previously proved input

Work in ZF. Write \(\mathscr B(A)\) for the set of all partitions of \(A\) whose blocks are finite (singletons are allowed); \(\mathrm{ns}(P)\) is the set of nonsingleton blocks of \(P\), and \(\mathrm{fin}(A)\) the set of all finite subsets of \(A\).

A set is Dedekind finite if there is no injection from \(\omega\) into it. It is power Dedekind finite if its power set is Dedekind finite. We use the following established results of Shen's cited paper, with their numbering as in the linked preprint:

* Theorem 2.4: power Dedekind infinitude is equivalent to admitting a surjection onto \(\omega\).
* Fact 2.5: if \(X\) is power Dedekind infinite and \(X\to Y\) is finite-to-one, then \(Y\) is power Dedekind infinite.
* Fact 2.18: for infinite \(A\), there is an injection of \(\mathrm{fin}(A)\) into \(\mathscr B(A)\).
* Corollary 2.19: for infinite \(A\), \(\mathscr B(A)\) is power Dedekind infinite.
* Theorem 4.13: if some \(P\in\mathscr B(A)\) has power Dedekind infinite \(\mathrm{ns}(P)\), then \(\mathscr B(A)\) is Dedekind infinite (indeed it contains an injective image of \(\mathcal P(\omega)\)).
* Corollary 4.14: if \(\mathscr B(A)\) is Dedekind infinite, there is no Dedekind-finite-to-one function from \(\mathscr B(A)\) into the collection of all finite sequences from \(A\).

The last result applies a fortiori to a finite-to-one function, and to target \(A\), via the injection taking \(a\) to the sequence of length one with entry \(a\).

## 2. A finite closure lemma

**Lemma.** Suppose \(A\) is an infinite set satisfying:

1. \(\mathrm{fin}(A)\) is Dedekind finite;
2. \(A\) admits a surjection \(p:A\to\omega\);
3. for every \(P\in\mathscr B(A)\), the union of its nonsingleton blocks is power Dedekind finite.

Then there is no finite-to-one function \(h:[A]^2\to A\), where \([A]^2\) consists of the two-element subsets of \(A\).

**Proof.** Assume such an \(h\) exists. For a finite set \(S\subseteq A\), define

\[
\Phi(S)=S\ \cup\ h[[S]^2]\ \cup\ \bigcup h^{-1}[S].
\]

Here \(h^{-1}[S]\) is a set of two-element subsets of \(A\). Since \(h\) is finite-to-one and \(S\) is finite, its inverse image is finite. Therefore \(\Phi(S)\) is finite, and \(\Phi\) is monotone and extensive.

Set \(S_0=S\) and \(S_{n+1}=\Phi(S_n)\). All entries are finite. If this sequence never stabilized, it would be strictly increasing and itself an injection into \(\mathrm{fin}(A)\), contrary to hypothesis 1. Let \(C(S)\) be its first stable value. This is the least finite \(\Phi\)-closed superset of \(S\). In particular:

* \(S\subseteq C(S)\), and \(C\) is monotone.
* If \(U\) is finite and \(\Phi(U)=U\), then \(C(U)=U\).
* For distinct \(a,b\in U\), \(h(\{a,b\})\in U\) whenever \(U\) is closed.
* If \(h(\{a,b\})\in U\) for a closed set \(U\), then both \(a,b\) belong to \(U\).

Fix \(s\in A\). The equivalence relation
\[
a\sim_s b\quad\Longleftrightarrow\quad C(\{s,a\})=C(\{s,b\})
\]
has finite classes: every element \(b\) in the class of \(a\) belongs to \(C(\{s,b\})=C(\{s,a\})\). Its classes therefore form a finitary partition \(P_s\) of \(A\). Let \(D_s\) be the union of the nonsingleton classes. By hypothesis 3, \(D_s\) is power Dedekind finite.

Consequently \(p[D_s]\subseteq\omega\) is finite. Indeed, if it were infinite, its increasing enumeration would give a bijection with \(\omega\), and composing with \(p\) restricted to \(D_s\) would give a surjection \(D_s\to\omega\), contradicting Theorem 2.4. Put
\[
m_s=1+\max\bigl(\{p(s)\}\cup p[D_s]\bigr).
\]
If \(p(a)\ge m_s\), then \(a\ne s\) and the class of \(a\) under \(\sim_s\) is a singleton. Define \(b=h(\{s,a\})\). Since \(C(\{s,a\})\) is closed under \(h\), it includes \(b\), hence includes \(C(\{s,b\})\). Conversely the closed set \(C(\{s,b\})\) contains \(b=h(\{s,a\})\), so inverse closure gives \(a\) as well as \(s\). This proves the reverse inclusion. Thus \(a\sim_s b\), and the singleton property forces \(b=a\).

We have proved that \(h(\{s,a\})=a\) for every \(a\) with \(p(a)\ge m_s\). Inverse closure of \(C(\{a\})\) then gives \(s\in C(\{a\})\).

For each \(n\in\omega\), set
\[
E_n=\{s\in A: \forall a\in A\ (p(a)\ge n\Rightarrow s\in C(\{a\}))\}.
\]
The surjectivity of \(p\) ensures that there is an \(a\) with \(p(a)\ge n\); for this \(a\), \(E_n\subseteq C(\{a\})\). Hence \(E_n\) is finite. The sequence \((E_n)\) is increasing, and the preceding argument implies \(s\in E_{m_s}\) for every \(s\in A\). Its union is \(A\).

An increasing sequence of finite sets with infinite union has infinitely many distinct entries. Recursively take the least index of each subsequent strict increase; these entries give an injection \(\omega\to\mathrm{fin}(A)\), the final contradiction. \(\square\)

All recursions in this lemma have uniquely specified outputs. Only finite unions of finite sets have been used. In particular no countable choice of enumerations of the fibres of \(h\) is involved.

## 3. Solution of the original question

**Theorem (ZF).** For every infinite set \(A\), there is no finite-to-one map
\[
f:\mathscr B(A)\to A.
\]

**Proof.** Suppose otherwise. Corollary 4.14 implies that \(\mathscr B(A)\) must be Dedekind finite. Fact 2.18 therefore implies that \(\mathrm{fin}(A)\) is Dedekind finite as well.

On the other hand, by Corollary 2.19, \(\mathscr B(A)\) is power Dedekind infinite. Fact 2.5 applied to \(f\) implies that \(A\) is power Dedekind infinite. By Theorem 2.4, fix a surjection \(p:A\to\omega\).

For each \(P\in\mathscr B(A)\), Theorem 4.13 implies that \(\mathrm{ns}(P)\) must be power Dedekind finite. The map from \(D=\bigcup\mathrm{ns}(P)\) into \(\mathrm{ns}(P)\) that takes an element to its block is finite-to-one. Thus \(D\) is power Dedekind finite by the contrapositive of Fact 2.5.

All three hypotheses of the lemma are now satisfied. But for \(u\in[A]^2\) let \(P_u\) be the partition with \(u\) as its only nonsingleton block. The map \(u\mapsto P_u\) is injective, so
\[
h(u)=f(P_u)
\]
is finite-to-one. This contradicts the lemma. \(\square\)

The argument works with arbitrary individual finite fibres, with no single natural number bounding their sizes. No partition of \(A\) free of singleton blocks is assumed.

## Source and scope

The nontrivial input results in Section 1 are all proved in Shen's original paper. The additional finite closure argument above gives the negative answer to the unrestricted Question 5.1(1) and hence to its identical 2025 restatement. Public literature searches by source title, author, question number, and arbitrary finite-to-one maps did not locate a later answer; that search is not an assertion of exhaustive priority. The already published bounded-fibre case is expressly not claimed anew. The other questions in either paper are not resolved by this theorem.
