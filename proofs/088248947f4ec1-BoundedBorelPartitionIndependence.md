# Bounded-complexity partitions of Borel and coanalytic sets: independence

**Source.** Will Brian, [MathOverflow 440926](https://mathoverflow.net/questions/440926/can-every-borel-set-be-partitioned-into-leq-aleph-1-f-sigma-delta-set), February 15, 2023. The source has three numbered questions. Q2 asks if every uncountable Borel set can be partitioned into \(\aleph_1\) \(F_{\sigma\delta}\) sets. Q3 asks whether every analytic or coanalytic set can be partitioned into \(\aleph_1\) Borel sets all of one bounded Borel complexity, and QIII asks if the negation is consistent. As usual for the latter question, interpret the number of pieces as *at most* \(\aleph_1\) to include countable sets. Our negative results rule out even covers by at most \(\aleph_1\) sets; our positive results under CH also give exactly \(\aleph_1\) pieces for all uncountable sets.

**Result.** Both Q2 and Q3 are independent of ZFC (relative to consistency of ZFC), and QIII has an affirmative consistency answer. In fact, if \(\operatorname{cov}(\mathcal M)>\aleph_1\), then for each prescribed countable Borel level there is an uncountable Borel subset of the real line which is not even a union of at most \(\aleph_1\) sets at that level. In the same model, a single coanalytic set, the set of codes of countable well-orders, cannot be so covered at *any* countable bounded Borel level. The proof uses an explicit back-and-forth analysis of ordinal blocks together with a category version of the infinitary definability construction. It does not assert an answer to Q1 (which has the additional hypothesis \(\operatorname{cov}(\mathcal M)=\aleph_1\)).

## 1. Coding spaces and category

Write \(\mathrm{LO}\subseteq 2^{\omega\times\omega}\) for the space of strict linear orders with universe \(\omega\). The axioms for a strict linear order specify a closed subspace: every violation is witnessed by finitely many comparisons. Thus \(\mathrm{LO}\) is homeomorphic to a closed subset of the usual middle-thirds Cantor set in \(\mathbb R\), using a fixed enumeration of \(\omega\times\omega\) and ternary digits 0 and 2. Pulling back real Borel sets under this homeomorphism preserves their Borel levels.

Let \(\mathrm{WO}\) be the subspace of orders that are well-orders (necessarily of countably infinite type). Its complement in \(\mathrm{LO}\) is analytic: a non-well-order admits a strictly descending \(\omega\)-sequence, and the existence of such a sequence is the projection of a closed condition in \(\mathrm{LO}\times\omega^\omega\). Hence the real-coded set \(\mathrm{WO}\) is coanalytic.

For each countably infinite ordinal \(\beta\), write \(\mathrm{WO}_\beta\) for the orders of type \(\beta\). This is an uncountable Borel set. Here is a direct proof of Borelness, without using a bound on its Borel complexity. In the infinitary language with one relation \(<\), recursively define formulas

\[
\theta_\xi(x) =
\bigl(\forall y\,(y<x\to\bigvee_{\eta<\xi}\theta_\eta(y))\bigr)
\land\bigwedge_{\eta<\xi}\exists y\,(y<x\land\theta_\eta(y)).
\]

The empty disjunction is false and the empty conjunction true. By induction on \(\xi\), \(\theta_\xi(x)\) holds exactly when the predecessor interval of \(x\) has type \(\xi\). Indeed, if the formula holds, every predecessor has a well-ordered predecessor interval by the induction hypothesis, so an infinite descending sequence in the predecessor interval of \(x\) is impossible (start it at its first element and use that element's well-ordered predecessor interval). The order type of this interval is therefore an ordinal whose set of element-predecessor types is exactly \(\{\eta:\eta<\xi\}\). Conversely, the formula is immediate in an interval of type \(\xi\). The sentence

\[
\forall x\bigvee_{\eta<\beta}\theta_\eta(x)
\quad\land\quad\bigwedge_{\eta<\beta}\exists x\,\theta_\eta(x)
\]

therefore defines \(\mathrm{WO}_\beta\). Satisfaction of a countable infinitary formula on universe \(\omega\), with specified free-variable values, is Borel by structural induction: atomic comparisons are clopen, Boolean operations and quantification over \(\omega\) take countable Boolean operations. Each well-order has trivial order automorphism group, and its arbitrary relabelings by permutations produce continuum-many different codes. This establishes the claim about \(\mathrm{WO}_\beta\).

Let \(G=S_\infty\) be the permutation group of \(\omega\) with its usual pointwise convergence topology. For an order \(A\) and \(g\in G\), relabel by

\[
i<^{g\cdot A}j \quad\Longleftrightarrow\quad g^{-1}(i)<^A g^{-1}(j).
\]

This is a continuous action. For a tuple \(\bar a=(a_0,\ldots,a_{k-1})\) of distinct elements, set

\[
U_{\bar a}=\{g\in G:\forall i<k,\ g^{-1}(i)=a_i\}.
\]

It is a nonempty clopen set, and these sets form a basis. Refining it corresponds to extending the tuple. The empty tuple gives all of \(G\).

This is a Polish Baire space, and under \(\operatorname{cov}(\mathcal M)>\aleph_1\) it cannot be covered by \(\aleph_1\) meager sets. To see the latter directly, view it as the dense \(G_\delta\) subset of the space of all infinite injections \(\omega\to\omega\) consisting of the surjections. Density follows because every finite injection extends to a permutation. The latter injection space is homeomorphic to \(\omega^\omega\) by recording at each step the index of the next value in the increasing list of unused natural numbers. A nowhere dense subset of a dense subspace is nowhere dense in the surrounding space: otherwise its closure contains an ambient nonempty open set, whose intersection with the subspace then lies in the relative closure. Thus any meager subset of \(G\) is meager in that injection space. Adding the meager complement of \(G\) to a hypothetical cover would cover \(\omega^\omega\) by at most \(\aleph_1\) meager sets. This is impossible since the covering number of the meager ideal on Baire space equals the one on the real line (use the comeager space of irrationals).

## 2. An explicit category-to-formula bound

For each Borel set \(B\subseteq\mathrm{LO}\) and each integer \(k\geq0\), we construct a countable infinitary formula \(\varphi_{B,k}(a_0,\ldots,a_{k-1})\) which, for distinct \(\bar a\), expresses

\[
A\models\varphi_{B,k}(\bar a)
\quad\Longleftrightarrow\quad
\{g\in U_{\bar a}:g\cdot A\in B\}
\text{ is nonmeager in }U_{\bar a}.
\tag{1}
\]

In particular the empty-tuple formula is the nonmeager (Delta) Vaught transform, and is invariant under isomorphism.

The quantifier rank used here is 0 for atomic formulas, unchanged by negation, the supremum of ranks for countable Boolean combinations, and \(\mathrm{qr}(\exists x\,\psi)=\mathrm{qr}(\psi)+1\) (and likewise for \(\forall\)). With the standard Borel hierarchy starting at \(\mathbf\Sigma^0_1\) (open), the construction gives the uniform bounds, for every \(k\),

\[
\begin{split}
B\in\mathbf\Sigma^0_\alpha&\implies
  \mathrm{qr}(\varphi_{B,k})\leq\omega\cdot\alpha,\\
B\in\mathbf\Pi^0_\alpha&\implies
  \mathrm{qr}(\varphi_{B,k})\leq\omega\cdot(\alpha+1).
\end{split}
\tag{2}
\]

We provide the construction and proof.

* If \(B\) is open in \(\mathrm{LO}\), it is a countable union of basic clopen cylinders \(C_j\) specifying finitely many comparisons on natural-number labels. For each \(j\), choose \(m_j\geq k\) large enough to include all labels in \(C_j\). Let \(\operatorname{Diag}_j\) be the corresponding finite comparison formula on \(a_0,\ldots,a_{m_j-1}\). Let \(\operatorname{Distinct}\) assert pairwise distinctness of all displayed variables. Take

  \[
  \bigvee_j\exists a_k\cdots\exists a_{m_j-1}
     (\operatorname{Distinct}(\bar a)\land\operatorname{Diag}_j(\bar a)).
  \]

  Empty strings of quantifiers are allowed. Its truth says some permutation extending the given inverse prefix lands in \(B\). Since this preimage is relatively open, nonemptiness is equivalent to nonmeagerness in the Baire space \(U_{\bar a}\). Each disjunct has finite quantifier rank, so the entire formula has rank at most \(\omega\).

* For countable unions, take \(\varphi_{\bigcup_i B_i,k}=\bigvee_i\varphi_{B_i,k}\). An at most countable union is nonmeager precisely if at least one member is nonmeager. The rank is at most the supremum of the ranks for the individual sets.

* For complements, define

  \[
  \varphi_{\mathrm{LO}\setminus B,k}
  =\bigvee_{m\geq k}\exists a_k\cdots\exists a_{m-1}
       (\operatorname{Distinct}(a_0,\ldots,a_{m-1})
           \land\neg\varphi_{B,m}(a_0,\ldots,a_{m-1})).
  \tag{3}
  \]

  To justify this, the preimage of \(B\) under the continuous orbit map is Borel and has the Baire property. Its complement is nonmeager in \(U_{\bar a}\) if and only if it is comeager in some nonempty basic open refinement. This is precisely the existence of an extending tuple for which the original preimage is meager, as required by (3). Conversely meagerness there gives a comeager, hence nonmeager, complement in that open refinement. Given an upper bound \(\lambda\) for all \(\varphi_{B,m}\), (3) has rank at most \(\lambda+\omega\).

These rules prove (1) and (2) by the usual simultaneous induction on \(\alpha\). The open case was proved. For \(\alpha>1\), every \(\mathbf\Sigma^0_\alpha\) set is a countable union of \(\mathbf\Pi^0_{\xi}\)-sets for \(1\leq\xi<\alpha\); the calculated supremum of \(\omega\cdot(\xi+1)\) is at most \(\omega\cdot\alpha\). The complement rule then proves the asserted bound for \(\mathbf\Pi^0_\alpha\). This also handles limit levels. For clarity, the usual preservation of Borel complexity by the nonmeager transform also follows directly from these rules. For any fixed nonempty basic open permutation set \(U\), let \(D_U(B)=\{A:\{g\in U:g\cdot A\in B\}\text{ is nonmeager in }U\}\). For open \(B\), \(D_U(B)\) is open, because nonmeagerness is equivalent to nonemptiness and the union over \(g\in U\) of the inverse images of \(B\) under the homeomorphism \(A\mapsto g\cdot A\) is open. The category arguments above show
\[
D_U(\bigcup_i B_i)=\bigcup_i D_U(B_i),\qquad
D_U(\mathrm{LO}\setminus B)=\bigcup_{V\subseteq U}(\mathrm{LO}\setminus D_V(B)),
\]
where the second union ranges over the nonempty basic refinements. Hence by simultaneous induction, \(D_U\) takes \(\mathbf\Sigma^0_\alpha\) sets to \(\mathbf\Sigma^0_\alpha\) sets and \(\mathbf\Pi^0_\alpha\) sets to \(\mathbf\Sigma^0_{\alpha+1}\) sets. For the former conclusion at \(\alpha>1\), use a countable union of lower-level multiplicative classes; their transforms have additive levels \(\xi+1\leq\alpha\). The latter conclusion uses the complement rule. We do not need to assume the full López-Escobar theorem: the concrete formula gives the necessary uniform quantifier-rank bound.

## 3. Indistinguishability of a well-order and an ill-founded order

We next prove that for every positive countable ordinal \(\gamma\), the countably infinite linear orders

\[
L_\gamma=\omega^\gamma,\qquad
L'_\gamma=\sum_{j\in 1+\mathbb Q}\omega^\gamma
\tag{4}
\]

satisfy the same sentences of quantifier rank at most \(\gamma\). The latter is not well-ordered: choose a strictly decreasing sequence of rational blocks and one point in each block. The leading singleton in \(1+\mathbb Q\) is intentional.

Here is an explicit induction sufficient for (4). For each countable \(\delta\geq0\), define a symmetric relation \(R_\delta\) between intervals (linear orders, possibly empty):

* either both intervals are of the same ordinal type \(r<\omega^\delta\), or
* both are of the form

  \[
  \left(\sum_{j\in J}\omega^\delta\right)+r,
  \quad
  \left(\sum_{j\in J'}\omega^\delta\right)+r,
  \tag{5}
  \]

  with the very same ordinal \(r<\omega^\delta\), and \(J,J'\) nonempty countable linear orders each having a first element. No assumption of well-foundedness of their block-index orders is made.

**Monotonicity.** If \(\epsilon\leq\delta\), then \(R_\delta\implies R_\epsilon\). Indeed write \(\delta=\epsilon+\eta\), and \(\omega^\delta=\omega^\epsilon\cdot\omega^\eta\). Subdivide the blocks in (5) into \(\omega^\eta\) blocks of size \(\omega^\epsilon\) and right-divide the terminal ordinal \(r=\omega^\epsilon\cdot q+s\), \(s<\omega^\epsilon\). The new quotient index orders are the sums of the \(\omega^\eta\)-blocks over the old index orders, followed by \(q\). They are nonempty and have first elements. The terminal remainder \(s\) is the same. In the first case of the definition, the two identical ordinals are likewise divided to obtain either identical small remainders or a common nonzero ordinal quotient and remainder. In particular every pair of identical ordinal intervals satisfies \(R_\epsilon\) for every \(\epsilon\).

**One-point splitting.** If \(I\ R_{\delta+1}\ I'\), and one chooses any point of \(I\), one can choose a corresponding point in \(I'\) such that the two intervals strictly to the left satisfy \(R_\delta\), and the two intervals strictly to the right satisfy \(R_\delta\). The same is true in the reverse direction.

To prove this it is enough to consider (5) with \(W=\omega^{\delta+1}=\omega^\delta\cdot\omega\), because in the identical short ordinal case one can take the identical position. If the chosen point is in the terminal remainder \(r\), choose its identical position in the other terminal remainder. Both left intervals then have the common ordinal terminal remainder given by that position, so are \(R_{\delta+1}\)-related, hence \(R_\delta\)-related. Both right intervals are identical ordinals.

Otherwise the chosen point is in a block of size \(W\), at position \(s=\omega^\delta\cdot n+t\), with \(n<\omega, t<\omega^\delta\). The left interval is short at level \(\delta\) exactly when the block is the first one and \(n=0\); in that case take position \(t\) in the first block on the other side. In every other case, the left interval has nonempty \(\omega^\delta\)-block quotient with first element, and remainder \(t\). Indeed, either there are earlier large blocks (their index order has a first element), or the chosen block contains at least one preceding small block. Choose the position \(\omega^\delta+t<W\) in the first block of the other interval, giving the desired nonempty quotient and same remainder on that side. Whichever choice was made, the tail strictly following the chosen point within its original large block has type \(W\), since \(W\) is an infinite additively indecomposable ordinal and the chosen point has position less than \(W\). The entire right interval is thus a nonempty sum of \(W\)-blocks with first block given by this tail, followed by the common ordinal remainder \(r\). It satisfies \(R_{\delta+1}\) with the right interval of the responding point, hence \(R_\delta\). This proves the splitting property. The same proof with the roles exchanged gives the reverse choice.

Now match finite tuples in two linear orders having the same equality and order diagrams. Say the tuples are \(\delta\)-compatible if all corresponding open intervals they determine (including both exterior intervals) are \(R_\delta\)-related; for empty tuples, this is just \(R_\delta\) between the entire orders. By the two properties just proved, \(\gamma\)-compatible tuples agree on every infinitary formula of quantifier rank at most \(\gamma\). This is the usual back-and-forth induction, but can be verified directly by structural induction on the formula:

* The atomic case concerns just the common order and equality diagrams, and Boolean operations preserve agreement.
* For an existential formula of rank at most \(\gamma\) whose matrix has rank \(\delta\), we have \(\delta+1\leq\gamma\). By monotonicity all corresponding intervals satisfy \(R_{\delta+1}\). If the witness coincides with a tuple element use the corresponding tuple element; otherwise it lies in one of the intervals, and the one-point splitting gives a responding point in the matching interval. The unchanged intervals remain related at level \(\delta\), the two new ones are related at level \(\delta\), and the enlarged tuples have the same equality and order diagrams. Apply the induction hypothesis to the matrix. Reversing the roles proves the opposite implication. Universal quantification follows by negation.

For the empty tuples of (4) the whole orders have relation \(R_\gamma\) by (5), with quotient index orders \(1\) and \(1+\mathbb Q\), and terminal remainder 0. This proves the claimed indistinguishability.

## 4. The covering obstruction

Fix any \(1\leq\alpha<\omega_1\), put \(\gamma=\omega\cdot(\alpha+1)\), and put \(\beta=\omega^\gamma\). Let \(A_0\) be a code for \(L_\gamma\) on universe \(\omega\). Suppose that

\[
B\subseteq\mathrm{WO},\qquad
B\in\mathbf\Sigma^0_\alpha\cup\mathbf\Pi^0_\alpha.
\]

Then the Borel set of permutations

\[
E_B=\{g\in G:g\cdot A_0\in B\}
\]

is meager. If not, \(A_0\models\varphi_{B,0}\) by (1). This sentence has quantifier rank at most \(\gamma\) by (2). Hence any code \(A_1\) of \(L'_\gamma\) satisfies it as well, by Section 3. By (1), some permutation of \(A_1\) belongs to \(B\) (indeed nonmeagerly many do). But such an order is ill-founded, in contradiction to \(B\subseteq\mathrm{WO}\). This proves the assertion for every set of the prescribed Borel levels simultaneously, with the same \(\beta\).

If \(\mathrm{WO}_\beta\) were a union of at most \(\aleph_1\) such Borel sets, each member of the cover would be contained in \(\mathrm{WO}_\beta\subseteq\mathrm{WO}\). Since every permutation of \(A_0\) belongs to this orbit, the corresponding meager \(E_B\)'s would cover \(G\). This contradicts \(\operatorname{cov}(\mathcal M)>\aleph_1\) by Section 1.

The same argument rules out a cover of all \(\mathrm{WO}\) by at most \(\aleph_1\) Borel sets of one bounded complexity: if the bound is \(\alpha\), apply the argument to the fixed orbit \(\mathrm{WO}_\beta\) just constructed, taking the preimages of the original covering sets, all contained in \(\mathrm{WO}\). It is important that we do not need to intersect the individual sets with the orbit, since such intersections might increase their complexity.

## 5. Answers to the original questions

* **Q2:** Take \(\alpha=3\). Every \(F_{\sigma\delta}\) set is \(\mathbf\Pi^0_3\). The specific Borel counterexample under \(\operatorname{cov}(\mathcal M)>\aleph_1\) is the real-coded \(\mathrm{WO}_{\omega^{\omega\cdot4}}\). Indeed any proposed cover pulls back to sets of the same Borel level under the homeomorphism of Section 1. A partition is a fortiori a cover.
* **Q3 and QIII:** The real-coded coanalytic set \(\mathrm{WO}\) is a counterexample under the same hypothesis. Every proposed countable bound on its partition complexity supplies an \(\alpha\), and Section 4 excludes the cover. Therefore the universal assertion of Q3 can consistently fail, answering QIII affirmatively.
* **Positive side:** Under CH every set of reals has cardinality at most \(\aleph_1\) and partitions into singletons, which are closed. For uncountable sets the number of pieces is exactly \(\aleph_1\). This gives the other consistency direction for Q2 and Q3.

The model with \(\operatorname{cov}(\mathcal M)>\aleph_1\) requires no large-cardinal hypothesis. For completeness, the usual forcing adding \(\aleph_2\) Cohen reals suffices. Any name of an \(\omega_1\)-sequence of real codes for purported meager Borel covering sets can use nice names for the individual coordinates; each has countable support since this forcing is ccc. Their supports together use at most \(\aleph_1\) Cohen coordinates. In the subextension on these coordinates all coded meager covers are present; in particular one can use meager \(F_\sigma\) supersets of the original meager sets. The meagerness of these codes is absolute, and a Cohen coordinate outside the chosen support avoids their interpretations, so they do not cover all reals. This standard argument gives \(\operatorname{cov}(\mathcal M)\geq\aleph_2\) in that extension. CH is relatively consistent by passing to the constructible universe. Thus the independence claimed here is relative to ZFC alone.

One can also note a known broader positive side. Under \(\mathfrak d=\aleph_1\), every analytic subset of the reals is the union of at most \(\aleph_1\) compact subsets, by writing it as a continuous image of Baire space and taking the usual dominating-family cover of Baire space by compact boxes (include countably many finite coordinate changes to obtain pointwise domination). The same holds for every coanalytic set by its standard decomposition into \(\aleph_1\) Borel pieces. Enumerate the compact sets by an ordinal at most \(\omega_1\), then subtract from each the countably many preceding compact sets. The pieces are intersections of closed and \(G_\delta\) sets, hence \(G_\delta\). This observation is not claimed as new; the compact-cover part was explained by Arnie Miller in his 2012 response to [MO 96639](https://mathoverflow.net/questions/96639), linked in the original question. The argument here for the negative directions is different.

**Priority/status.** The original question's comments link to the compact-cover result of MO96639. This proof handles the bounded-complexity negative side of Q2/Q3 rather than the already-known compact-cover direction. As checked on December 27, 2026 UTC, the original page still listed no answers, the [Left to Solve entry](https://lefttosolve.com/p/mo-440926) still listed its formalized Q2 as open, and exact-title/source-id plus mathematical-keyword searches against WRS, Aixiv, Hexagon, and indexed literature found no matching solution. The quantifier-rank/Vaught-transform and ordinal-block techniques are standard kinds of methods; the paper proof above makes the needed quantitative argument self-contained. This search cannot establish priority definitively. Q1 is not resolved by the proof, because the category obstruction uses the strict reverse of Q1's hypothesis.

**Independent AI review (2026-12-27 UTC).** Checked the exact Q2, Q3 and QIII at the original MathOverflow source and the public Left to Solve problem entry, including the explicit distinction from Q1. The category transformation's complement rule and uniform quantifier-rank bounds were checked through limit levels; the ordinal-block splitting proof was checked for initial blocks, interior blocks, and the shared terminal remainder. The category argument requires the strict hypothesis on cov(M), and CH supplies the opposite consistency direction for the uncountable interpretation. The actual Hexagon catalog was searched for 440926, Borel partition, bounded complexity, Will Brian and well-orders; no relevant matching work was identified. This is a candidate written proof, not a Lean formalization or independently human-reviewed result.
