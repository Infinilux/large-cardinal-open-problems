# Fast sparse sets cannot be inductively self-defining in additive arithmetic

## Source and precise result

In [MathOverflow question 506040](https://mathoverflow.net/questions/506040/sets-which-inductively-define-themselves-with-just), Noah Schweber asks for a characterization of *inductively self-defining* subsets of the natural numbers in the language of addition. In particular, he asks whether every computable set has this property and proposes the set of double powers of two as a possible counterexample.

Here we answer that subsidiary question negatively and confirm the proposed example. In fact:

**Theorem.** Let \(R=\{r_0<r_1<\cdots\}\) be a strictly increasing sequence of positive natural numbers such that
\[
\lim_{i\to\infty}\frac{r_{i+1}}{r_i}=\infty.
\tag{1}
\]
Then no finite set of first-order sentences in \(\{0,1,+,U\}\) which is true in \((\mathbb N;0,1,+,R)\) uniquely defines \(R\) as a subset of the standard natural numbers. One may replace exactly one sufficiently late member of \(R\) by a larger integer while preserving all the sentences in any specified finite such set. In particular, \(R\) is not inductively self-defining.

Taking \(r_i=2^{2^i}\) gives the author's explicit computable counterexample. Factorials (starting with \(2!\)) give another. Our argument uses Quentin Lambotte's existing sparse-predicate quantifier-elimination theorem, with a finite-axiom and finite-perturbation application that we detail below.

The source's full characterization problem is not solved here. The [Left to Solve entry of December 10, 2026](https://lefttosolve.com/p/mo-506040) reports a Lean proof of a formulation containing a diagonal non-self-defining predicate and several positive examples; its [actual statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/mo-506040.lean) does not establish that its diagonal predicate is computable and does not assert our sparse-set negative result. We neither claim its results nor repeat them. Public exact-topic and repository searches found no matching negative sparse-set proof; this is not a claim of absolute originality.

## 1. The source definition and a necessary condition

With \(U,V\) distinct unary predicate symbols, call \(A\subseteq\mathbb N\) inductively self-defining if there is a finite theory \(S\) in the additive language with \(U\) satisfying the three conditions of the source:

* \(S\) proves the appropriate positive or negative literal for membership of every standard numeral in \(A\).
* \((\mathbb N;+,A)\) satisfies \(S\).
* \(S\), its copy obtained by replacing \(U\) by \(V\), and the full first-order induction scheme for the joint language together prove that \(U=V\).

Adding the usual constants \(0,1\) only makes the language stronger, so it suffices to prove impossibility in the language with these constants.

If two distinct subsets \(A,B\subseteq\mathbb N\) both satisfy \(S\) on the standard additive natural numbers, the first condition fails, by soundness applied to a numeral at which they differ. Also the standard two-predicate structure with predicates \(A,B\) satisfies both copies of \(S\) and satisfies *every* induction instance: induction in \(\mathbb N\) holds for the truth set of any formula with any fixed parameter tuple. It falsifies \(U=V\), contrary to the third condition.

Thus showing non-uniqueness of the standard expansion for every finite true \(S\) is sufficient to settle the subsidiary question. We will prove this stronger assertion.

## 2. The exact quantifier-elimination input

We use Q. Lambotte, *Tame pairs of integers*, doctoral dissertation, Université de Mons, 2020–2021, [full text](https://agif.umons.ac.be/Lambotte/Thesis_Lambotte.pdf), specifically:

* §5.1 for sparseness;
* §5.2, printed pp. 78–79 (PDF pp. 90–91 counting the cover as page 1), for the expanded language and the axiom schemes of \(T_{R,<}\);
* Theorem 5.5.3, printed p. 92, PDF p. 104, for quantifier elimination.

For clarity, recall the details of this input that matter for a finite perturbation. The underlying structure is the ordered integer group with \(0,1,+,-,<\), unary divisibility predicates \(D_m(x)\) for \(m>1\), and a unary predicate for \(R\subseteq\mathbb N\). For \(r_i\in R\), interpret the functions \(s,s^{-1}\) by
\[
s(r_i)=r_{i+1},\qquad s^{-1}(r_{i+1})=r_i,\qquad s^{-1}(r_0)=r_0,
\]
and interpret both as the identity away from \(R\). Let a constant \(c\) denote \(r_0\).

For a polynomial \(Q(X)=\sum_{\nu=0}^d a_\nu X^\nu\) with integer coefficients put
\[
F_Q(x)=\sum_{\nu=0}^d a_\nu s^\nu(x).
\]
The sparsity requirements are that each \(F_Q\) on \(R\) is identically zero, eventually strictly positive, or eventually strictly negative, and in the positive case that for some \(h\in\mathbb N\),
\[
F_Q(s^h(x))>x\qquad(x\in R).
\tag{2}
\]

For (1) these requirements follow immediately from domination by the highest nonzero term of \(Q\) at large indices. More explicitly, if \(d=\deg Q\) and \(a_d\ne0\), then
\[
\frac{F_Q(r_i)}{r_{i+d}}\longrightarrow a_d,
\]
since each \(r_{i+\nu}/r_{i+d}\to0\) for \(\nu<d\). In particular the only identically zero operator is \(Q=0\). If \(a_d>0\), then \(F_Q(r_i)>0\) eventually. Choose \(t\) so that \(F_Q(r_i)\ge (a_d/2)r_{i+d}\) for \(i\ge t\). Because the successive ratios tend to infinity, for all sufficiently large \(i\) even \((a_d/2)r_{i+1}>r_i\). Increasing \(h\ge1\) to pass \(t\) and to handle the finitely many initial \(i\) gives (2): the finitely many values \(F_Q(r_{i+h})\) tend to infinity as \(h\to\infty\), and the lower bound just given handles all sufficiently large \(i\) simultaneously. Hence \(R\) is sparse in Lambotte's exact sense.

The expanded language also has image-relation predicates \(\operatorname{Im}_{\mathsf Q,\theta}\). Here \(\mathsf Q=(Q_{ij})\) is a finite matrix of integer polynomials, and \(\theta\) is a first-order formula in the induced language on \(R\) consisting of
\[
s,\ s^{-1},\ c,\ <,\quad D_{m,j}(z)\ \ (0\le j<m),
\]
where \(D_{m,j}(z)\) tests divisibility of \(z+j\) by \(m\). The natural interpretation of the image-relation predicate on an integer tuple \(\bar y\) is
\[
\operatorname{Im}_{\mathsf Q,\theta}(\bar y)
\quad\Longleftrightarrow\quad
\exists\bar x\in R\
\left(\theta^R(\bar x)\ \land\
         \bigwedge_i \sum_j F_{Q_{ij}}(x_j)>y_i\right).
\tag{3}
\]
In \(\theta^R\) all quantifiers of \(\theta\) range over \(R\); its congruence atomic formulas use the indicated residue predicates. Equation (3) is understood with conformable finite numbers of rows, columns and variables. No new integer-valued function symbols beyond those already listed are introduced by these predicates.

Theorem 5.5.3 states that the theory \(T_{R,<}\) in this expanded language has quantifier elimination. We will use quantifier elimination in this **theory**, not merely in one fixed model, together with compactness. The axiom schemes in §5.2 have the following roles (numbering as in the source):

* (Ax.1) the underlying ordered additive theory of the integers with congruences;
* (Ax.2–6) the successor/predecessor structure on \(R\), the specified first member \(c=r_0\), the identity behavior of \(s\) off \(R\), increasing successors, and the existence of a successive pair of \(R\)-members bracketing any integer at least \(c\);
* (Ax.7) the defining equivalences (3);
* (Ax.8) for each specified polynomial \(Q\), either its operator is identically zero or the operator has a constant strict sign beyond the specified member \(s^{n(Q)}(c)\);
* (Ax.9) for each eventually positive operator \(F_Q\), the inequality (2) with a specified witness \(h=k(Q)\).

The parameters \(n(Q)\) and \(k(Q)\) are fixed for the original \(R\), and are not allowed to vary when we check that any particular instance of these axioms remains true in the perturbed structure. We will verify this explicitly.

For the present purpose the only invoked result is the quantifier elimination theorem. Neither a statement that a given sparse predicate is decidable nor a claim that two different predicates on the standard integers yield elementarily equivalent expansions would suffice.

Write \(\mathcal Z_R\) for the standard integer structure with all these expanded symbols given their indicated natural meanings.

## 3. Single-point perturbations

For all sufficiently large \(k\), set
\[
q_k=\max\{m!:m\in\mathbb N,\ m!\le r_k\},\qquad
r^{(k)}_i=
\begin{cases}
r_k+q_k,&i=k,\\
r_i,&i\ne k,
\end{cases}
\qquad
R_k=\{r_i^{(k)}:i\in\mathbb N\}.
\tag{4}
\]
The maximum exists because \(r_k\) is a positive integer and the factorials tend to infinity. In particular \(0<q_k\le r_k\), and for every fixed positive integer \(m\), \(m\mid q_k\) for all sufficiently large \(k\): once \(r_k\ge m!\), the chosen factorial has index at least \(m\) (apart from the irrelevant equality \(0!=1!\)).

By (1), for sufficiently large \(k>0\),
\[
 r_{k-1}< r_k<r_k^{(k)}\le 2r_k<r_{k+1},
\]
so the enumeration remains strictly increasing, \(R_k\ne R\), and its first member is unchanged. Every fixed integer has the same membership in \(R_k\) and in \(R\) for all sufficiently large \(k\).

All modified entries satisfy \(r_i\le r_i^{(k)}\le2r_i\), and therefore for all \(i\ge1\)
\[
\frac{r_i^{(k)}}{r_{i-1}^{(k)}}\ \ge\ \frac12\frac{r_i}{r_{i-1}}.
\tag{5}
\]
This gives the same arbitrarily large lower bound on consecutive ratios in the far tail, uniformly in \(k\). Also the increasing-index bijection \(r_i\mapsto r_i^{(k)}\) preserves successor, predecessor, the first element, order, and every fixed finite list of congruence predicates once \(k\) is sufficiently large.

Interpret the very same expanded language in \(\mathcal Z_{R_k}\), using \(R_k\) and its successor/predecessor in the above definitions. In particular (3) gives the interpretation of every image-relation symbol. We next check axiom instances and then closed quantifier-free sentences.

## 4. Each fixed axiom survives all sufficiently late perturbations

**Lemma 1.** For every finite subset \(\Gamma\subseteq T_{R,<}\) there is \(K\) such that \(\mathcal Z_{R_k}\models\Gamma\) for every \(k\ge K\).

**Proof.** For (Ax.1) the ordered integer arithmetic and congruences did not change. The structural axioms (Ax.2–6) hold by the natural definitions: the predecessor of the first member fixes it, successor and predecessor are inverse except at the first member, the new first member is the same integer, and each element of the cofinal strictly increasing sequence has a greater successor. Every integer \(x\ge r_0\) lies between some member of the sequence \(R_k\) and its next member, strictly below that next member, because the sequence tends to infinity. For \(x<r_0\) the bracketing implication is vacuous. All the defining axioms (Ax.7) hold by construction, including when the quantified integer tuple \(\bar y\) is arbitrary.

Now fix \(Q=\sum_{\nu=0}^d a_\nu X^\nu\) with \(a_d\ne0\). For brevity write \(F_Q^{(k)}\) for the operator using the new successor. If \(d\ge1\), then
\[
\left|\sum_{\nu<d}a_\nu r_{i+\nu}^{(k)}\right|
\le C_Q r_{i+d-1}^{(k)},\qquad C_Q=\sum_{\nu<d}|a_\nu|.
\]
By (5) and \(|a_d|\ge1\), for all sufficiently large \(i\) the sign of \(F_Q^{(k)}(r_i^{(k)})\) is exactly the sign of \(a_d\), uniformly in \(k\). If \(d=0\), the same sign assertion holds at every \(i\) since the entries are positive.

Consequently for the particular original cutoff \(n(Q)\) in (Ax.8), all indices \(i>n(Q)\) sufficiently far out have the same correct sign, and at the finitely many remaining indices the evaluation is unchanged for large \(k\), because each operator uses only the fixed finite window \(r_i,\ldots,r_{i+d}\). Moreover \(x>s^{n(Q)}(c)\) among sequence elements means precisely that its index exceeds \(n(Q)\), in either enumeration. This proves the original (Ax.8) instance. When \(Q=0\) the zero-operator axiom is unchanged.

For (Ax.9), fix a positive operator \(Q\) and the original witness \(h=k(Q)\). Thus \(a_d>0\). If \(h+d=0\), the required inequality is just \(a_0r_i^{(k)}>r_i^{(k)}\); the fact that it held originally implies \(a_0>1\), so it still holds everywhere. If \(h+d\ge1\), its perturbed expression is
\[
\begin{split}
F_Q^{(k)}\bigl(s_k^h(r_i^{(k)})\bigr)-r_i^{(k)}
&=a_d r_{i+h+d}^{(k)}
  +\sum_{\nu<d}a_\nu r_{i+h+\nu}^{(k)}
  -r_i^{(k)}\\
&\ge a_d r_{i+h+d}^{(k)}-
       (C_Q+1)r_{i+h+d-1}^{(k)}.
\end{split}
\]
The last expression is positive for all sufficiently large \(i\), uniformly in \(k\), by (5). For the finitely many earlier \(i\), choose \(k\) beyond all the operator windows involved; then both sides of the original strict inequality are unchanged. Hence the original witness \(h\) continues to work at every \(i\).

This proves eventual truth of each specified axiom instance, with its original parameters. Taking a common threshold for the finitely many instances in \(\Gamma\) proves the lemma. \(\square\)

## 5. Closed quantifier-free formulas also stabilize

**Lemma 2.** For every closed quantifier-free sentence \(\psi\) in the expanded language,
\[
\mathcal Z_{R_k}\models\psi
\quad\Longleftrightarrow\quad
\mathcal Z_R\models\psi
\]
for all sufficiently large \(k\).

**Proof.** Each fixed closed term has eventually the same integer value in both structures. This follows by induction on the term: ordinary arithmetic symbols and the first-member constant do not change. If a subterm has stabilized at an integer \(v\), then \(s_k(v)\) and \(s_k^{-1}(v)\) stabilize to \(s(v)\) and \(s^{-1}(v)\). Indeed, for \(v\in R\) its index and those of its immediate neighbors are fixed and are eventually different from \(k\); for \(v\notin R\), it is eventually outside \(R_k\) as well, and both functions fix it. This settles atomic equality, order, divisibility and membership in \(R\) applied to closed terms.

The image-relation atoms evaluated at a fixed tuple \(\bar y\) of integers need more care. Fix a single such symbol \(\operatorname{Im}_{\mathsf Q,\theta}\). For large \(k\), the map \(r_i\mapsto r_i^{(k)}\) is an isomorphism of the induced successor/predecessor/order structure in every congruence symbol actually occurring in the finite formula \(\theta\), by the divisibility of \(q_k\) noted after (4). In particular for *every* tuple \(\bar x\in R\), \(\theta^R(\bar x)\) agrees with \(\theta^{R_k}\) on its corresponding tuple. This includes any quantifiers within \(\theta\), since the map is onto \(R_k\).

For an arbitrary tuple \(x_j=r_{i_j}\), consider any one row of the inequalities in (3). Expand its left side as
\[
 \sum_{j,\nu}a_{ij\nu}r_{i_j+\nu}.
\]
Group terms with the same index and write it as \(\sum_\ell b_\ell r_\ell\), with finitely many nonzero integer coefficients. The corresponding expansion in \(R_k\) has *identical* indices and \(b_\ell\), because successor moves forward one index in both enumerations. Thus cancellation of repeated or coincident indices is preserved exactly. A bound \(C\) on \(\sum_\ell |b_\ell|\) independent of the variable tuple is the sum of the absolute values of all the coefficients in this fixed row of the matrix polynomials.

If all \(b_\ell\) vanish, both left sides are zero. Otherwise let \(L\) be the largest index with \(b_L\ne0\). If \(L<k\), all contributing entries are unchanged. If \(L\ge k\), consider the left side minus its fixed right-hand integer \(y_i\). The error below the leading term in the perturbed sum has absolute value at most
\[
\left|\sum_{\ell<L}b_\ell r_\ell^{(k)}-y_i\right|
       \le C r_{L-1}^{(k)}+|y_i|
       \le (C+|y_i|)r_{L-1}^{(k)}
\]
for \(k\ge1\). Choose \(k\) so large that every consecutive ratio starting at index at least \(k\) in the original sequence exceeds \(2(C+|y_i|+1)\). By (5), the perturbed consecutive ratio at \(L\) exceeds \(C+|y_i|\) as well. The leading term \(b_Lr_L^{(k)}\) strictly dominates this error, since \(|b_L|\ge1\). So the sign of the whole comparison with \(y_i\) is exactly the sign of \(b_L\), which is also the sign in the original comparison by the same estimate. This proves that the strict inequality has the same truth value.

The coefficient and threshold bounds depend only on the fixed row and \(\bar y\), not on the potentially arbitrarily large variable indices \(i_j\). There are only finitely many rows. Thus for all sufficiently large \(k\), **every** tuple in \(R\) satisfies the matrix inequalities exactly when its index-corresponding tuple in \(R_k\) does. Together with the preservation of \(\theta\), bijectivity of the index correspondence preserves the existential test (3) in both directions.

Now for an image atom whose arguments are closed terms, first take \(k\) large enough for their values to stabilize, as in the first paragraph, and apply the preceding fixed-tuple argument. All atomic formulas of \(\psi\) therefore stabilize. Boolean combinations preserve this conclusion. \(\square\)

## 6. All finite theories and the counterexample

**Proposition 3.** For each sentence \(\phi\) in \(\{0,1,+,U\}\),
\[
(\mathbb N;0,1,+,R_k)\models\phi
\quad\Longleftrightarrow\quad
(\mathbb N;0,1,+,R)\models\phi
\tag{6}
\]
for every sufficiently large \(k\) (depending on \(\phi\)).

**Proof.** Translate \(\phi\) to a sentence \(\widehat\phi\) of the integer expansion by replacing \(U\) by the sequence predicate and restricting all quantifiers of the natural-number sentence to \(z\ge0\). The standard ordered integer group defines that domain with its usual additive structure and constants.

By the quoted quantifier-elimination theorem there is a closed quantifier-free sentence \(\psi\) in the expanded language such that
\[
T_{R,<}\models(\widehat\phi\leftrightarrow\psi).
\]
By compactness, there is a finite subset \(\Gamma\subseteq T_{R,<}\) already implying this same equivalence. The canonical standard expansion \(\mathcal Z_R\) models \(T_{R,<}\). By Lemma 1, \(\mathcal Z_{R_k}\models\Gamma\) for all sufficiently large \(k\). By Lemma 2, those expansions agree with \(\mathcal Z_R\) on \(\psi\) for all sufficiently large \(k\). They consequently agree on \(\widehat\phi\), which says exactly (6).

Importantly, this does **not** claim that any one \(R_k\ne R\) models the entire theory \(T_{R,<}\), or that different named predicates in standard arithmetic have the same complete theory. We use a finite portion of the quantifier-elimination axioms appropriate to the fixed sentence. \(\square\)

Apply (6) to the finitely many sentences in any \(S\) true of \((\mathbb N;0,1,+,R)\). A common sufficiently large \(k\) ensures that every sentence remains true after replacing \(r_k\) by \(r_k+q_k\). This different standard expansion disproves unique determination, and §1 establishes the theorem.

**Corollary 4.** Not every computable subset of \(\mathbb N\) is inductively self-defining. In fact
\[
A=\{2^{2^n}:n\in\mathbb N\}
\]
is not inductively self-defining.

**Proof.** This set is computable: enumerate its strictly increasing computable members until reaching or passing the input integer. The consecutive ratio is \(2^{2^n}\to\infty\), so the theorem applies. \(\square\)

We also obtain a useful stronger failure of finite specification: no finite theory can single out any set with growth (1) even among predicates that differ from it by deleting only one member and adding one member. This is in contrast to the known positive example of the powers of two, whose successive ratio is the constant 2. The argument does not classify slower-growth computable sets.

### References

1. N. Schweber, [Sets which inductively define themselves (with just "+")](https://mathoverflow.net/questions/506040/), MathOverflow 506040.
2. Q. Lambotte, [*Tame pairs of integers*](https://agif.umons.ac.be/Lambotte/Thesis_Lambotte.pdf), doctoral dissertation, Université de Mons, 2020–2021, §5.1, §5.2, Theorem 5.5.3.
3. A. L. Semenov, *On certain extensions of the arithmetic of addition of natural numbers*, Math. USSR-Izvestiya **15** (1980), 401–418, DOI [10.1070/IM1980v015n02ABEH001252](https://doi.org/10.1070/IM1980v015n02ABEH001252), source of the sparse-predicate method. Our specific quantifier-elimination citation is to Lambotte's expanded language.
4. Left to Solve, [MO 506040](https://lefttosolve.com/p/mo-506040), [formal statement](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/mo-506040.lean), prior alternative partial results; no computable negative witness is asserted there.
