# All filters on \(\omega\) have bases smaller than the continuum in the basic Cohen model

## Original questions and answers

E. Tachtsis, [*On Free Ultrafilters on \(\omega\) with Well-Orderable Bases in ZF*](https://doi.org/10.1017/jsl.2024.71), *Journal of Symbolic Logic* 91(4), December 2026, [final published PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/B6BC8DDE55EE586AE76A29479F01521F/S0022481224000719a.pdf/on_free_ultrafilters_on_omega_with_wellorderable_bases_in_mathsf_zf.pdf), §6, p. 1593, asks in Question (6) whether \(\mathrm{BPI}(\omega)\) implies that some free ultrafilter on \(\omega\) has no base of cardinality strictly smaller than \(2^{\aleph_0}\). Question (7) asks the status of that same ultrafilter-existence assertion in the Basic Cohen Model.

**Both answers are negative.** In fact every proper filter on \(\omega\) has a base of cardinality \(<2^{\aleph_0}\) in the Basic Cohen Model, although such a base need not be well-orderable. This is a direct application of Monro's classical decomposition of the continuum in that model and an elementary finite-partition lemma.

By \(|C|<|D|\) we mean that \(C\) injects into \(D\) but they are not equipotent, exactly as in Tachtsis's Notation 1.1(1)(b)–(c). This comparison is not restricted to well-orderable sets.

## 1. A finite-partition lemma in ZF

**Lemma.** Let \(\mathcal F\) be a proper filter on any set \(X\), and suppose that
\[
                           \mathcal F=\bigcup_{i<k}\mathcal F_i
\]
for some positive integer \(k\). At least one \(\mathcal F_i\) is a filter base for \(\mathcal F\).

**Proof.** A subfamily of \(\mathcal F\) is a base if and only if every member of \(\mathcal F\) contains a member of that subfamily. If every \(\mathcal F_i\) fails this condition, for each \(i<k\) there is \(a_i\in\mathcal F\) such that no \(b\in\mathcal F_i\) satisfies \(b\subseteq a_i\). We can take these finitely many witnesses at once in ZF. Then
\[
                       a=\bigcap_{i<k}a_i\in\mathcal F.
\]
Choose \(j<k\) with \(a\in\mathcal F_j\). But \(a\subseteq a_j\), a contradiction. Thus some piece is downward cofinal and accordingly is a base. \(\square\)

No infinite choice principle is used.

## 2. The classical cardinal decomposition

G. P. Monro, [*Decomposable cardinals*](https://www.impan.pl/shop/en/publication/transaction/download/product/98833), *Fundamenta Mathematicae* 80 (1973), 101–104, Theorem 4 on p. 104, proves that in the Halpern–Lévy model every non-well-orderable cardinal decomposes into two incomparable cardinals. The theorem is explicitly stated for the usual choiceless Halpern–Lévy/Basic Cohen construction over \(L\), as described on p. 101 of the paper. In particular Monro's abstract and introductory statement explicitly include the continuum. Thus this model has a partition of the real line into two sets \(A_0,A_1\) with
\[
      |A_0|<2^{\aleph_0},
      \qquad |A_1|<2^{\aleph_0}.
\]
Indeed, the two pieces inject into the union; neither can be equipotent to the union because Monro's two piece cardinals are incomparable, while an equality with the union would make the other piece inject into it.

Tachtsis's own Remark 5.21 (completed on p. 1589 of the source paper) explicitly records precisely this property of the Basic Cohen Model \(\mathcal M1\), citing Monro [19] and Howard–Rubin, Form 369. The original Monro article is also sufficient here.

The ZF bijection \(|\mathbb R|=|\mathcal P(\omega)|\) transports this partition to one
\[
       \mathcal P(\omega)=C_0\sqcup C_1,\qquad
        |C_i|<2^{\aleph_0}\quad(i=0,1)
\]
inside the model.

## 3. Applying the lemma in the model

Work now in that very Basic Cohen Model. If \(\mathcal F\) is any proper filter on \(\omega\), partition it into the two subfamilies
\[
                   \mathcal F_i=\mathcal F\cap C_i,\qquad i=0,1.
\]
By §1 one of them is a base. Each \(\mathcal F_i\) injects into \(C_i\). Consequently
\[
                         |\mathcal F_i|<2^{\aleph_0}.
\]
For the strictness, if a bijection between \(\mathcal F_i\) and \(\mathcal P(\omega)\) existed, composing with the inclusion in \(C_i\) would give an injection from \(\mathcal P(\omega)\) into \(C_i\). Together with the inclusion of \(C_i\) in \(\mathcal P(\omega)\), Cantor–Bernstein in ZF would contradict its strict cardinal inequality.

Thus a base of strictly smaller cardinality than the continuum exists for **every** filter, and in particular for every free ultrafilter. Let \(S\) be the assertion that some free ultrafilter on \(\omega\) has no base of size \(<2^{\aleph_0}\). We have proved \(\neg S\) in the Basic Cohen Model. This answers §6(7).

The Basic Cohen Model satisfies BPI by the classical Halpern–Lévy theorem (see also Jech, [*The Axiom of Choice*](https://gwern.net/doc/math/1973-jech-theaxiomofchoice.pdf#page=102), Theorem 7.1). In particular \(\mathrm{BPI}(\omega)\), the extension of arbitrary proper filters on \(\omega\) to ultrafilters, holds there. The same model therefore proves
\[
                      \mathrm{BPI}(\omega)\not\Rightarrow S
\]
over ZF, answering §6(6).

This conclusion is not about the existence of a free ultrafilter with no **well-orderable** base: in this choiceless model the two properties differ. A base smaller than \(2^{\aleph_0}\) need not be well-orderable.

## Sources and priority

- Tachtsis's original §6(6)–(7), final JSL p. 1593, and cardinal notation on p. 1571.
- Monro, [*Decomposable cardinals*](https://doi.org/10.4064/fm-80-2-101-104), 1973, Theorem 4, p. 104. The actual scan of the paper verifies both the precise model on p. 101 and strict decomposition (indeed with incomparable summands) on p. 104. The source Tachtsis already recalls the continuum partition in Remark 5.21, p. 1589.
- J. D. Halpern and A. Lévy, *The Boolean prime ideal theorem does not imply the axiom of choice*, Proc. Symp. Pure Math. 13, Part I (1971), 83–134; Jech §7.1, Theorem 7.1.
- Public web queries for the original article, exact questions, Monro and small ultrafilter bases, including site-restricted Hexagon/aiXiv, and both WRS indexes did not identify a prior explicit answer to these two original questions.

Status: two complete model-specific answers by a short ZF consequence of a cited established result; this is a **literature-derived solution**, not a new model construction or an asserted priority claim. No Lean formalization or human peer review is claimed.


Independent mathematical audit: the finite-partition lemma requires only finite choice; Monro’s incomparable summands yield the strict injective cardinal inequalities under Cantor–Bernstein. The source’s Remark 5.21 explicitly concerns small-set union closure, not the two filter questions. The already checked Hexagon searches for Tachtsis and Basic Cohen gave no relevant precedent; an additional exact Monro query could not be retrieved through the browser or web tool at this time.
