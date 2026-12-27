# A well-orderably based ultrafilter excludes the double countable-union decomposition of the reals

## Original questions

E. Tachtsis, [*On Free Ultrafilters on \(\omega\) with Well-Orderable Bases in ZF*](https://doi.org/10.1017/jsl.2024.71), *Journal of Symbolic Logic* 91(4), December 2026, [final PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B6BC8DDE55EE586AE76A29479F01521F/S0022481224000719a.pdf/on_free_ultrafilters_on_omega_with_wellorderable_bases_in_mathsf_zf.pdf), Remark 5.10, p. 1584, leaves two questions:

1. Does \(\mathsf{UF}_{\rm wob}(\omega)\) imply that the real line cannot be written as a countable union of countable unions of countable sets?
2. Does \(\mathsf{UF}_{\rm wob}(\omega)\) fail in Arnold Miller's variant of the Feferman–Lévy model, in which that double decomposition holds?

**Both have affirmative answers.** The first holds as a theorem of ZF, independently of any forcing model, and the second is an immediate consequence. The key is that the least well-orderable cardinality of an ultrafilter base has uncountable cofinality even without choice.

## 1. A choice-free cofinality lemma for a well-orderable base

Use the usual notion of base: \(\mathcal B\subseteq\mathcal U\) and each member of \(\mathcal U\) contains a member of \(\mathcal B\).

**Lemma.** Suppose \(\mathcal U\) is a free ultrafilter on \(\omega\) possessing a well-orderable base. Let \(\kappa\) be the least well-ordered cardinal which is the cardinality of a base of \(\mathcal U\). Then
\[
                            \operatorname{cf}(\kappa)>\omega.
\]

The uncountable-cofinality property of ultrafilter character is classical in ZFC; see, for example, A. Blass, [*Nearly Adequate Sets*](https://sites.lsa.umich.edu/ablass/wp-content/uploads/sites/1471/2025/10/near-ad.pdf), Theorem 3.1 and Corollary 3.2. We give a direct ZF proof in the well-orderable-base situation, including a canonical choice of all witnesses in the recursion.

**Proof.** Choose a base \(\mathcal B=\{b_\xi:\xi<\kappa\}\) enumerated without repetitions. If it were a finite base, the finite intersection of its members would be a member \(d\in\mathcal U\) contained in every member of the base, hence in every member of \(\mathcal U\). Choose \(k\in d\), and use the cofinite set \(\omega\setminus\{k\}\in\mathcal U\) to obtain a contradiction. Thus \(\kappa\) is an infinite initial ordinal.

Suppose towards contradiction that \(\operatorname{cf}(\kappa)=\omega\), and fix an increasing cofinal sequence of ordinals \((\kappa_n)_{n<\omega}\) below \(\kappa\). Recursively construct a decreasing sequence \((x_n)_{n<\omega}\) of members of \(\mathcal U\), starting with \(x_0=\omega\).

At stage \(n\), the family
\[
          \mathcal F_n=\{b_\xi\cap x_n:\xi<\kappa_n\}
\]
is a well-orderable subfamily of \(\mathcal U\) of cardinality at most \(|\kappa_n|<\kappa\). The well-orderability here is valid in ZF because an image of a well-ordered set can be ordered by the least preimages. By minimality of \(\kappa\), \(\mathcal F_n\) is not a base. Thus some \(w\in\mathcal U\) contains no member of \(\mathcal F_n\). Since \(w\) contains a member of the original base, the set of ordinals
\[
        T_n=\{\eta<\kappa:\forall c\in\mathcal F_n\
                                               c\not\subseteq b_\eta\}
\]
is nonempty. Take its least member \(\eta_n\) and set
\[
                         x_{n+1}=x_n\cap b_{\eta_n}.
\]
This is a uniquely specified construction from the fixed original enumeration and cofinal sequence. Consequently its recursion on \(\omega\) exists in ZF, with no countable choice. Each \(x_{n+1}\) belongs to \(\mathcal U\). The definition of \(T_n\) gives, for every \(\xi<\kappa_n\),
\[
                    b_\xi\cap (x_n\setminus x_{n+1})\ne\varnothing.     \tag{1}
\]

The layers \(x_n\setminus x_{n+1}\) are pairwise disjoint. Form the set
\[
                            D=\bigcup_{n\text{ even}}(x_n\setminus x_{n+1}).
\]
For each \(\xi<\kappa\), equation (1) holds at every sufficiently large \(n\), because \((\kappa_n)\) is increasing and cofinal. The sets \(b_\xi\cap D\) and \(b_\xi\setminus D\) therefore meet infinitely many disjoint layers, and in particular are nonempty (indeed each is infinite).

Consequently no \(b_\xi\) is contained in \(D\), and none is contained in its complement. But \(\mathcal U\) is an ultrafilter, so one of \(D,\omega\setminus D\) belongs to \(\mathcal U\) and must contain a base member. Contradiction. An infinite initial ordinal is a limit ordinal with cofinality at least \(\omega\), so the only possibility left is \(\operatorname{cf}(\kappa)>\omega\). \(\square\)

This does not assert that \(\kappa\) is regular, or that \(\omega_1\) itself is regular. In particular no such regularity assumption has been used.

## 2. Bounding double countable unions in such an ordinal

The following elementary ZF observation will be used twice. Let \(\lambda\) be an ordinal with \(\operatorname{cf}(\lambda)>\omega\). Every at most countable subset of \(\lambda\) is bounded below \(\lambda\), by the definition of cofinality.

More generally, any subset \(A\subseteq\lambda\) expressible as a countable union of at most countable sets is bounded below \(\lambda\). To prove this, choose a single decomposition \(A=\bigcup_{j<\omega}A_j\); a finite family may be padded by empty sets, and an at most countable family can be enumerated from one witnessing injection into \(\omega\). For each \(j\), define
\[
                           a_j=\sup\{\xi+1:\xi\in A_j\}.
\]
Since \(A_j\) is at most countable, \(a_j<\lambda\). The set of these uniquely defined suprema is at most countable, so its supremum is again below \(\lambda\). That supremum bounds \(A\). We did not need to choose an enumeration of every \(A_j\): its being countable suffices for the local bounding statement and its supremum is canonical.

The same reasoning applies to a countable union of subsets which are individually countable unions of countable sets, **even if the inner decompositions cannot be chosen as a single sequence**. Namely, for every such subset \(A_i\), the preceding existential argument proves that the canonically defined \(s_i=\sup\{\xi+1:\xi\in A_i\}\) is below \(\lambda\). Replacement now gives the sequence of suprema from the outer sequence of actual sets \(A_i\), regardless of whether their decompositions can be chosen uniformly. Their countable supremum is below \(\lambda\).

## 3. Application to the real line

Suppose \(\mathsf{UF}_{\rm wob}(\omega)\) holds in ZF. Fix the free ultrafilter, the least well-ordered base cardinality \(\kappa\), and its base enumeration as above. Since \(\mathcal B\subseteq\mathcal P(\omega)\), the enumeration composed with a fixed ZF injection \(\mathcal P(\omega)\hookrightarrow\mathbb R\) gives an injection \(e:\kappa\hookrightarrow\mathbb R\). By the lemma \(\operatorname{cf}(\kappa)>\omega\).

Suppose contrary to the desired conclusion that
\[
             \mathbb R=\bigcup_{i<\omega}C_i,
\]
where each \(C_i\) is a countable union of at most countable sets. For each \(i\), define
\[
                     S_i=\{\xi<\kappa:e(\xi)\in C_i\}.
\]
Since \(e\) is injective, the inverse images of at most countable subsets of \(C_i\) are themselves at most countable. Therefore \(S_i\) is a countable union of at most countable sets. Section 2 shows that each \(S_i\) is bounded below \(\kappa\), and even that their outer countable union is bounded. But their union is all of \(\kappa\), a contradiction.

This proves in ZF the first assertion requested in Remark 5.10:
\[
 \mathsf{UF}_{\rm wob}(\omega)\;\Rightarrow\;
 \text{the real line is not a countable union of countable unions of countable sets}.
\]
The proof also works for every fixed finite iteration of the countable-union operation, by applying the same canonical-supremum argument inductively.

## 4. The Miller variant

A. W. Miller, [*Long Borel Hierarchies*](https://people.math.wisc.edu/~awmille1/res/longbor.pdf), *Mathematical Logic Quarterly* 54 (2008), 301–316, online-only Appendix, Theorem 9.2, p. 3, proves that in his variant of the Feferman–Lévy symmetric model, the power set of \(\omega\) is a countable union of countable unions of countable sets but is not a countable union of countable sets. Since \(\mathcal P(\omega)\) and \(\mathbb R\) are equipotent in ZF, the double decomposition used above holds there.

The just-proved ZF theorem therefore yields \(\neg\mathsf{UF}_{\rm wob}(\omega)\) in precisely Miller's model, answering the second question of Remark 5.10.

This argument does not require the stronger assertion that all ultrafilters on \(\omega\) in Miller's model are principal. The Miller variant uses a finitary row-preserving automorphism group, a detail that matters for independent symmetry arguments but is not needed for this ZF implication.

## Sources and status

- Tachtsis's original two questions appear explicitly in Remark 5.10, p. 1584, of the final December 2026 JSL article.
- Blass, *Nearly Adequate Sets*, Corollary 3.2, is the corresponding classical (ZFC) statement of uncountable cofinality of ultrafilter character. Section 1 supplies the needed choice-free proof, using a well-orderable base to make the recursion canonical. We do not claim the classical cofinality fact as new.
- Miller's original online Appendix, Theorem 9.2, was checked directly, including the exact double-countable-union property.
- Searches for the exact source questions, the title, the two-layer countable-union property and ultrafilter character, and the WRS answer and paper indexes, have not identified an earlier explicit answer to these two original questions. The proof is a ZF adaptation and application of established combinatorial ideas, not a priority guarantee.

Status: complete ZF implication proof, plus the second requested consistency-model consequence. No Lean formalization or human peer review is claimed.


Independent mathematical audit: each stage of the recursion uses the least index of the fixed well-orderable base satisfying the noncofinality constraint; this gives an actual ZF recursion. Eventual intersections with every layer split every base member. The boundedness argument uses only canonical suprema, not simultaneous selections of enumerations. The exact source explicitly asks both questions in Remark 5.10. Previous direct Hexagon searches for the source had no relevant hit; the additional targeted catalog query was unavailable at this time.
