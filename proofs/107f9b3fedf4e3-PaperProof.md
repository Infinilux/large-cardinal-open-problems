# Singular Jónsson cardinals with the stronger color-omission property

**Source:** Shimon Garti, *Jónsson cardinals, Magidor cardinals, and the number of omitted colors*, [arXiv:2610.34189v1](https://arxiv.org/abs/2610.34189), Question 1.6, printed p. 8 ([PDF](https://arxiv.org/pdf/2610.34189v1#page=8)).

**Answer:** Affirmative, relative to one measurable cardinal. Furthermore, the uncountable-cofinality variant raised in the paragraph immediately after Question 1.6 holds relative to an increasing sequence of sufficiently many measurable cardinals. More generally, if a singular cardinal is a limit of measurable cardinals and its cofinality is not Jónsson, then it has the requested color-omission property, with its first omission threshold exactly the successor of its cofinality. The proof uses classical Prikry/Rowbottom results and a short cofinality obstruction. No new forcing construction or new partition theorem of Prikry is claimed.

## 1. Precise question and notation

We work in ZFC. For infinite cardinals \(\alpha\leq\lambda\), the relation
\[
\lambda\longrightarrow[\lambda]^{<\omega}_{\alpha,<\alpha}
\]
means that every \(f:[\lambda]^{<\omega}\to\alpha\) has an \(A\subseteq\lambda\) of cardinality \(\lambda\) such that \(|f''[A]^{<\omega}|<\alpha\). Without the subscript \(<\alpha\), the conclusion instead requires only that \(f''[A]^{<\omega}\ne\alpha\). When \(\lambda\) is Jónsson, \(\alpha_J(\lambda)\) denotes the least cardinal \(\alpha<\lambda\) satisfying this latter relation (with Kleinberg's existence theorem, as cited in the source, or directly in the situations here). We use the source's convention that finite subset colorings include all finite arities simultaneously.

Question 1.6 asks whether it is consistent that there is a singular Jónsson \(\lambda\), with unboundedly many Jónsson cardinals below it, such that
\[
(\star)\qquad \lambda\longrightarrow[\lambda]^{<\omega}_{\alpha,<\alpha}
\quad\text{for every }\alpha_J(\lambda)\leq\alpha<\lambda.
\]
The paragraph following the question also asks about a positive answer when \(\operatorname{cf}(\lambda)>\omega\). We treat both. Question 1.7, concerning models in which the stronger relation fails, is not answered here.

## 2. A general threshold observation

Let \(\lambda\) be a singular cardinal of cofinality \(\mu\), and suppose \(\mu\) is not Jónsson. Here \(\mu=\omega\) is included in the combinatorial sense: the map \(u\mapsto |u|\) from finite subsets of \(\omega\) onto \(\omega\) witnesses the failure on every infinite subset.

Choose a nondecreasing \(\pi:\lambda\to\mu\) whose preimage of any bounded subset of \(\mu\) is bounded in \(\lambda\). For example, take \(\pi(\xi)=\min\{i<\mu:\xi<\eta_i\}\), where \(\langle\eta_i:i<\mu\rangle\) is increasing and cofinal in \(\lambda\). Choose a coloring \(h:[\mu]^{<\omega}\to\mu\) whose image on the finite subsets of every \(\mu\)-sized subset of \(\mu\) is all of \(\mu\). Define
\[
g(s)=h(\pi''s)\qquad(s\in[\lambda]^{<\omega}).
\]
If \(|A|=\lambda\), then \(A\) is unbounded in \(\lambda\), and \(\pi''A\) is unbounded in the regular cardinal \(\mu\), hence has cardinality \(\mu\). Every finite subset of \(\pi''A\) has the form \(\pi''s\) for some finite \(s\subseteq A\), by choosing one preimage in \(A\) of each member. Consequently \(g''[A]^{<\omega}=\mu\). Thus
\[
\lambda\not\longrightarrow[\lambda]^{<\omega}_{\mu}.
\]
Omission is upward-monotone in the number of colors (source Lemma 0.2): if \(\beta\leq\mu\) satisfies the omission relation, replace all colors at least \(\beta\) by one fixed color below \(\beta\), apply omission there, and any resulting omitted color below \(\beta\) also was omitted in the original coloring. It follows that, whenever the threshold exists, \(\alpha_J(\lambda)>\mu\).

Now suppose additionally that \(\lambda\) is \(\mu^+\)-Rowbottom, meaning that for every cardinal \(\alpha<\lambda\) and every finite-subset coloring into \(\alpha\), some full-size set uses at most \(\mu\) colors. Since \(\mu^+<\lambda\) for the singular \(\lambda\) here, the omission relation holds at \(\mu^+\). The existence of this relation also implies Jónssonicity: given a coloring into \(\lambda\), compose with any surjection from \(\lambda\) onto \(\mu^+\); the composite omits a color on a full-size set, so the original cannot be onto \(\lambda\) there. We obtain
\[
\boxed{\alpha_J(\lambda)=\mu^+.}
\]
For every \(\alpha_J(\lambda)\leq\alpha<\lambda\), Rowbottomness now bounds the number of used colors by \(\mu<\alpha\). This proves (\(\star\)).

## 3. Uncountable cofinality directly from limits of measurables

**Theorem.** Let \(\mu\) be an infinite regular non-Jónsson cardinal. Assume there are \(\mu\) many measurable cardinals above \(\mu\). There exists a singular Jónsson cardinal \(\lambda\) of cofinality \(\mu\) with unboundedly many Jónsson cardinals below it, \(\alpha_J(\lambda)=\mu^+\), and property (\(\star\)).

**Proof.** Choose a strictly increasing sequence of measurable cardinals \(\langle\kappa_i:i<\mu\rangle\), all larger than \(\mu\), and put \(\lambda=\sup_{i<\mu}\kappa_i\). Cofinality is exactly \(\mu\): the sequence gives the upper bound, while any subset of smaller cardinality is bounded in one of the \(\kappa_i\), because \(\mu\) is regular. The measurable cardinals are Jónsson, giving the required unboundedness below \(\lambda\).

Prikry's classical theorem, as stated in Kanamori, *The Higher Infinite*, second edition, Theorem 8.7, says that a singular limit of measurable cardinals is \(\operatorname{cf}(\lambda)^+\)-Rowbottom. For completeness the standard finite-block argument is included here.

Fix a cardinal \(\alpha<\lambda\) and a coloring \(f:[\lambda]^{<\omega}\to\alpha\). Discard an initial segment of indices so that \(\alpha<\kappa_i\) on the remaining tail. For each remaining \(i\), choose a normal measure \(U_i\) on \(\kappa_i\), and let
\[
I_i=[\sup_{j<i}\kappa_j,\kappa_i).
\]
We take \(\sup\varnothing=0\). The intervals are pairwise disjoint and each is in \(U_i\): the earlier sequence has length at most \(\mu<\kappa_i\), so its supremum is below the regular cardinal \(\kappa_i\).

A nonempty finite type is a list \(T=((i_1,n_1),\ldots,(i_r,n_r))\) with \(i_1<\cdots<i_r\) among the remaining indices and each \(n_j\) a positive integer. Its tuples correspond to the finite sets of the form \(s_1\cup\cdots\cup s_r\), \(s_j\in[I_{i_j}]^{n_j}\). There are only \(\mu\) such types.

For one fixed type, there are measure-one subsets \(B_{i_j,T}\subseteq I_{i_j}\) on which the corresponding product coloring is constant. To see this, work backwards over the finitely many blocks. For every fixed choice of all the earlier finite subsets, use the normal-measure homogeneous-set theorem (Rowbottom's theorem for one finite arity) in the last block to find a measure-one homogeneous set for the resulting \(\alpha\)-coloring. There are fewer than \(\kappa_{i_r}\) choices of earlier subsets because each earlier block has size smaller than \(\kappa_{i_r}\) and there are finitely many. The intersection of all the last-block sets is still measure-one, by \(\kappa_{i_r}\)-completeness, and on it the last-block color is a function of the earlier tuple alone. Apply the same argument to this function at the next-to-last block, and continue. This ends with a constant. The normal-measure theorem used here follows by induction on arity: for arity one use completeness to choose a color, and for the next arity use diagonal intersection of the sets chosen for all smaller tuples, followed by the induction hypothesis on the induced coloring of the smaller tuple.

For every remaining index \(i\), intersect \(I_i\) and all the sets \(B_{i,T}\) for types containing \(i\), obtaining \(A_i\in U_i\). This intersects at most \(\mu<\kappa_i\) sets, so is legitimate. Put \(A=\bigcup_i A_i\) over the remaining indices. Each \(A_i\) has cardinality \(\kappa_i\), so \(|A|=\lambda\). Every nonempty finite subset of \(A\) belongs to one of the \(\mu\) types, and its color depends only on that type. Including the empty subset adds at most one color. Thus \(|f''[A]^{<\omega}|\leq\mu\), establishing \(\mu^+\)-Rowbottomness. Apply Section 2. \(\square\)

In particular, put \(\mu=\aleph_2\), a non-Jónsson cardinal (the source itself recalls on p. 8 that double successor cardinals are not Jónsson). The theorem gives a model satisfying the original question with \(\operatorname{cf}(\lambda)=\aleph_2>\omega\), assuming the existence of \(\aleph_2\) many measurable cardinals. Already their supremum in the given universe works; neither Magidor forcing nor control of all Jónsson cardinals in a canonical inner model is necessary.

The same argument gives more generally the desired model at every infinite regular non-Jónsson cofinality \(\mu\) below such a sequence. This is a sufficient assumption, not an assertion of minimum consistency strength at uncountable cofinality.

## 4. Countable cofinality from one measurable cardinal

For the original numbered question a single measurable cardinal suffices. Work in the usual inner model \(L[U]\) for a normal measure \(U\) on a measurable \(\lambda\). As noted in the source's Corollary 1.5 and its proof, there are unboundedly many Ramsey, hence Jónsson, cardinals below \(\lambda\) in this model. Force with the ordinary Prikry forcing on \(\lambda\).

The classical Prikry theorem gives an extension preserving cardinals and all bounded subsets of \(\lambda\), changing \(\operatorname{cf}(\lambda)\) to \(\omega\), and making \(\lambda\) Rowbottom in the ordinary sense (every coloring into fewer than \(\lambda\) colors is reduced to at most countably many). For references see Prikry [P70], Jech [J03, §21, the discussion following Corollary 21.13], and also the explicit recollection in the paragraph preceding Garti's Question 1.6: the ground measure generates a Rowbottom filter in the Prikry extension. The uniform Rowbottom filter form implies the usual cardinal form without any completeness of the generated filter.

Since forcing adds no bounded subsets of \(\lambda\), Jónssonicity of each ground cardinal \(\kappa<\lambda\) is preserved: the cardinality of \(\kappa\) is unchanged, and every coloring on finite subsets of \(\kappa\) is coded by a bounded subset of \(\lambda\) using a ground bijection. Hence the old unboundedly many Jónsson cardinals remain Jónsson.

Apply Section 2 with \(\mu=\omega\). The Rowbottom conclusion is precisely \(\omega_1\)-Rowbottomness, so \(\alpha_J(\lambda)=\omega_1\) in the Prikry extension, and (\(\star\)) holds for every relevant \(\alpha\). Thus the answer to the original consistency question is affirmative relative to one measurable cardinal, even via the starting model and forcing suggested in the source.

The apparent obstruction concerning the generated filter's lost \(\aleph_1\)-completeness is unnecessary: the Rowbottom partition property already gives the desired bound on colors once \(\alpha\geq\alpha_J(\lambda)=\aleph_1\). No use of the completeness-based Theorem 1.4 of the source is needed.

## 5. Attribution, scope and literature

- [G26] Shimon Garti, *Jónsson cardinals, Magidor cardinals, and the number of omitted colors*, [arXiv:2610.34189v1](https://arxiv.org/abs/2610.34189), 25 October 2026. Question 1.6 and the uncountable-cofinality extension are on printed p. 8. The general failure question 1.7 remains open here.
- [P70] Karel L. Prikry, *Changing measurable into accessible cardinals*, Dissertationes Mathematicae 68 (1970), 1–55. Both the singular-limit partition theorem and the classical Prikry forcing consequences are attributed to Prikry.
- [K03] Akihiro Kanamori, *The Higher Infinite: Large Cardinals in Set Theory from Their Beginnings*, 2nd ed., Springer (2003), Theorem 8.7.
- [J03] Thomas Jech, *Set Theory*, 3rd millennium ed., Springer (2003), [Chapter 21](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/21-large_cardinals_and_forcing.pdf), Theorem 21.10 and discussion near p. 406.
- [BG25] Omer Ben-Neria and Shimon Garti, *Jónsson and Magidor filters*, [arXiv:2503.13744](https://arxiv.org/abs/2503.13744), [author-hosted text](https://math.huji.ac.il/~omerbn/jmf1.pdf), §1 Theorem 1.1 explicitly generalizes Prikry's singular-limit argument to complete Rowbottom filters. The block proof above is the classical measurable-cardinal case, not a claim of novelty for this partition theorem.

The contribution is the observation that the classical Rowbottom bounds settle the precise simultaneous omission question once one controls the first omission threshold, together with the uncountable-cofinality instances. This is a candidate answer to the 2026 question, not a claim that the underlying techniques or the singular Rowbottom examples are new. No minimum relative consistency strength or answer to Question 1.7 is asserted.

**Bounded prior-result check (29 December 2026).** Searches for the exact arXiv identifier and title, author plus Question 1.6 and Jónsson/Rowbottom keywords, and variants involving the first omission threshold and singular uncountable cofinality located the source paper, standard classical partition results, the earlier Ben-Neria–Garti filter theorem, and bibliographical mirrors, but no separate published answer explicitly connecting these facts to Question 1.6. The Hexagon Math queries `2610.34189`, `Garti omitted colors`, `Jonsson Magidor omitted colors`, `Garti Question 1.6`, and `alpha_J Rowbottom` each returned zero indexed matches; a longer query was rejected and supplies no evidence. These are bounded searches only; the classical results cited above already contain the mathematical ingredients, and no absolute priority claim follows from a negative search.

**Independent paper check.** A separate reading verified the cofinality projection, backwards finite-block pruning, and the preservation of lower Jónsson cardinals by Prikry forcing. The original question and its uncountable-cofinality strengthening are counted together. No Lean verification or external peer review has been completed.
