# Canonical versus finite-color Ramsey finiteness: a direct literature solution

**Status:** Literature-derived answer, not a new theorem about permutation models.

**Source:** Brinda Venkataramani, *Ramsey-Theoretic Finiteness in Choiceless Set Theory: The Gowers' Collapse, Rainbow and Canonical Separations*, [arXiv:2607.22196v1, Question 8.1, p. 14](https://arxiv.org/pdf/2607.22196#page=14). The question asks for which finite \(n\ge2\) the inclusion \(R_n\text{-}\mathrm{Fin}\subseteq\mathrm{CRT}\text{-}\mathrm{Fin}\) can consistently be strict.

**Answer:** All finite \(n\ge2\), already in one suitable model. This is a direct combination of known properties of the basic Fraenkel model.

By Section 2 of the source paper, \(R_n\)-finiteness is failure of the statement that every coloring of the pairs of a set by \(n\) colors has an infinite homogeneous subset. Theorem 5.3 of that paper proves the inclusion in ZF, so only the strictness issue remains.

Work in the basic Fraenkel permutation model, with infinite atom set \(A\), full symmetric group on \(A\), and finite supports. Its atom set is amorphous. Indeed for a supported subset \(B\subseteq A\), any finite support \(F\) fixes \(B\) while its stabilizer is transitive on \(A\setminus F\); therefore \(B\) contains none or all of that complement. This proves amorphousness.

The source's Corollary 5.2 states that every amorphous set is CRT-finite, so \(A\) is CRT-finite. Explicitly, an amorphous set has no infinite linearly ordered subset: in an infinite linearly ordered amorphous set each element has either finitely many predecessors or finitely many successors. Map it to a tagged natural number given by the size of its predecessor set if finite, and otherwise by the size of its successor set. Distinct points of the same tag have different sizes by strict linear order, so this is an injection into the countable set \(2\times\omega\). The infinite linearly ordered set would then be Dedekind infinite, contradicting amorphousness. Thus the linearly ordered witness required in the source's Definition 4.2 cannot exist even for a constant coloring.

On the other hand, let \(n\ge2\) be any fixed natural number and \(c:[A]^2\to n\) any internal coloring. Choose a finite support \(E\) for \(c\). The stabilizer of \(E\) acts transitively on \([A\setminus E]^2\); the values of \(c\) are pure finite ordinals, fixed by the group. Hence \(c\) is constant on \([A\setminus E]^2\). Its domain set \(A\setminus E\) is an infinite internal set. Therefore \(R_n\)-finiteness fails for \(A\).

In fact this proves the stronger same-model assertion for all finite color counts simultaneously. By the Jech–Sochor embedding theorem, the assertion transfers to ZF: amorphousness and the relevant coloring and homogeneous-set assertions are bounded in a fixed iterated power-set hierarchy over \(A\), with pure finite ordinals as color counts. One can equivalently represent finite colorings by their finite partitions of the pair set or by finite-indexed families of its subsets. All finite color counts can be included by choosing a rank bound also containing the necessary pure ordinal tags. Combine this with the known ZF inclusion to obtain consistent strictness for every \(n\ge2\).

## Prior results

The Ramsey property in the basic Fraenkel model substantially precedes the source question. See Andreas Blass, [*Ramsey's theorem in the hierarchy of choice principles*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/ramseys-theorem-in-the-hierarchy-of-choice-principles/929A11D7F1897B65F0D1378BB4097910), *Journal of Symbolic Logic* 42 (1977), 387–390. The same model also appears in Joshua Brot, Mengyang Cao and David Fernández-Bretón, [*Finiteness classes arising from Ramsey-theoretic statements in set theory without choice*](https://arxiv.org/abs/1910.11025), *Annals of Pure and Applied Logic* 172 (2021), 102961. The direct finite-support argument above avoids needing the full global Ramsey theorem of Blass. Corollary 5.2 and Theorem 5.3 of Venkataramani's new paper supply the other direction.

Thus the stated Question 8.1 is answered by combining already established phenomena. It is recorded as a literature consequence rather than claimed as an original mathematical result.
