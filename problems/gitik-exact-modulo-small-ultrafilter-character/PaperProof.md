# Exact and modulo-small character of every uniform ultrafilter coincide

## Source and result

**Source question.** Moti Gitik, *On spectrum of strongly uniform ultrafilters over a singular cardinal*, dated February 18, 2019, §3, Question 4, PDF page 6, [author's manuscript](https://www.math.tau.ac.il/~gitik/str-spectrum2.pdf#page=6). The question asks whether the use of almost inclusion, with exceptions of cardinality strictly smaller than the underlying singular cardinal, can be replaced by exact inclusion in the definition of an ultrafilter basis and character. The motivating setting of the manuscript is a strong limit singular cardinal, particularly \(\aleph_\omega\), but the result below does not need the strong-limit assumption.

**Theorem.** In ZFC, for every infinite cardinal \(\kappa\) and every uniform ultrafilter \(U\) over \(\kappa\),
\[
\boxed{\ \chi(U,\supseteq)=\chi(U,\supseteq^{*})\ },
\]
where \(A\subseteq^*B\) means \(|A\setminus B|<\kappa\). In particular the exact and modulo-small ultrafilter numbers coincide at every infinite cardinal, and the two conventions give exactly the same character spectrum, even pointwise on individual uniform ultrafilters. This gives a positive answer to the full Question 4, not merely its first singular example.

The proof requires neither large cardinals nor hypotheses on cardinal arithmetic. It uses an ordinal-rank descent on partitions with bounded branching, performed separately for each bound on the size of the small exceptional set.

### 1. Definitions and the reduction to small-set avoidance

Let \(\chi^*(U)\) be the least size of \(\mathcal B\subseteq U\) such that for every \(A\in U\) there is \(B\in\mathcal B\) with \(B\subseteq^* A\). Let \(\chi(U)\) use literal inclusion instead. Fix an almost base \(\mathcal B\) of size \(\chi^*(U)\).

For all infinite \(\kappa\), \(\chi^*(U)>\kappa\). Indeed, a nonempty family of uniform sets of size at most \(\kappa\) can be enumerated in \(\kappa\) steps with each member repeated \(\kappa\) times. At each step choose two distinct previously unused elements of the current set; fewer than \(\kappa\) elements have been used, even when \(\kappa\) is singular. The set of all first choices splits every family member into two parts of size \(\kappa\), contradicting the almost-base property whichever side of the split belongs to \(U\).

It suffices to find a family \(\mathcal C\subseteq U\) of size at most \(\chi^*(U)\) such that
\[
  (\forall Y\in[\kappa]^{<\kappa})(\exists C\in\mathcal C)\quad C\cap Y=\varnothing. \tag{1}
\]
For if \(A\in U\), choose \(B\in\mathcal B\) with \(Y=B\setminus A\) of size \(<\kappa\); choose \(C\) as in (1). Then \(B\cap C\in U\) and \(B\cap C\subseteq A\). Thus \(\{B\cap C:B\in\mathcal B,C\in\mathcal C\}\) is an exact base of size at most \(\chi^*(U)\). The reverse inequality is automatic.

When \(\kappa\) is regular, the \(\kappa\) tails \(\kappa\setminus\alpha\) satisfy (1), since every \(<\kappa\)-sized subset of \(\kappa\) is bounded. We henceforth assume \(\kappa\) singular.

### 2. A fixed size bound and normalized cells

Fix an infinite cardinal \(\xi<\kappa\). A nonempty set \(P\) of cardinality \(<\kappa\) is called *normalized* (for this \(\xi\)) if either \(|P|\leq\xi\), called small, or \(\operatorname{cf}(|P|)>\xi\), called good. The good case necessarily has \(|P|>\xi\).

**Normalization lemma.** Every nonempty set of size \(<\kappa\) admits a partition into at most \(\xi\) normalized sets. If it is not already normalized, each resulting cell has strictly smaller cardinality.

**Proof.** Induct on the cardinality \(\mu\) of the set. The already normalized case needs no splitting. Otherwise \(\mu>\xi\) and \(\operatorname{cf}(\mu)\leq\xi\), so \(\mu\) is singular. A set of size \(\mu\) can be partitioned into at most \(\operatorname{cf}(\mu)\leq\xi\) nonempty sets of cardinality \(<\mu\), using a cofinal increasing sequence of smaller cardinals. By induction each of these partitions into at most \(\xi\) normalized pieces. Since \(\xi\) is infinite, the total number of pieces is at most \(\xi\cdot\xi=\xi\). All have size \(<\mu\). \(\square\)

A normalized partition \(\mathcal P\) of \(\kappa\) will always have fewer than \(\kappa\) cells, each nonempty and of size \(<\kappa\). For every good cell \(P\), fix a well-order \(<_P\) of order type \(|P|\) (the initial ordinal). The union of all small cells has cardinality at most \(|\mathcal P|\cdot\xi<\kappa\). In particular its complement belongs to every uniform ultrafilter.

For a function \(g\) assigning an ordinal \(g(P)<|P|\) to each good cell \(P\), put
\[
 I_P(g)=\{x\in P:\operatorname{otp}(\{y\in P:y<_P x\},<_P)<g(P)\},
\qquad
 T_{\mathcal P}(g)=\bigcup_{P\text{ good}} (P\setminus I_P(g)).
\]
Thus \(I_P(g)\) is the initial segment of length \(g(P)\), and its size is strictly less than \(|P|\). Call the partition *terminal* for \(U\) if every such tail set \(T_{\mathcal P}(g)\) belongs to \(U\).

### 3. Partition descent lemma

For the fixed \(\xi\), at least one of the following holds:

1. There is a terminal normalized partition of \(\kappa\) into fewer than \(\kappa\) cells.
2. There is a sequence \(\langle A_\alpha:\alpha<\kappa\rangle\subseteq U\) such that each point of \(\kappa\) belongs to only finitely many of the \(A_\alpha\).

Here clause 2 is the usual finite-membership, or \((\omega,\kappa)\)-regularizing, condition; it is not an assumption about \(U\).

**Proof.** Begin with a partition of \(\kappa\) into \(\operatorname{cf}(\kappa)\) many nonempty sets of size \(<\kappa\), and normalize every cell by the normalization lemma. There are at most \(\max\{\operatorname{cf}(\kappa),\xi\}<\kappa\) initial cells. Give these distinct labels in an index set \(J\). At all stages a cell has a label and its *rank* is its cardinality. A label may be retained when its set shrinks but its cardinality stays unchanged; a new label is assigned only when the cardinality strictly decreases. Labels are finite histories: an initial label from \(J\), followed by pairs consisting of a stage ordinal and a child index below \(\xi\). We maintain nested refining partitions.

Suppose the partition \(\mathcal P_\alpha\) at stage \(\alpha<\kappa\) has been constructed and is normalized. If it is terminal, stop. Otherwise choose \(g\) with \(T_{\mathcal P_\alpha}(g)\notin U\). Set
\[
 A_\alpha=\bigcup_{P\in\mathcal P_\alpha\text{ good}}I_P(g).
\]
The complement of \(T_{\mathcal P_\alpha}(g)\) is \(A_\alpha\) together with the union of the small cells. Since that latter union has size \(<\kappa\), its complement belongs to \(U\); since \(U\) is an ultrafilter, \(A_\alpha\in U\).

For each good cell \(P\), keep the nonempty remainder \(P\setminus I_P(g)\) with its existing label and rank, since this remainder still has cardinality \(|P|\). Normalize \(I_P(g)\) by the normalization lemma if it is nonempty. Each resulting child has cardinality \(<|P|\); at stage \(\alpha+1\), its label is the old label with \((\alpha+1,j)\) appended, where \(j<\xi\) distinguishes the children of this particular cell. Keep small cells unchanged. This produces the next normalized partition. Every point of \(A_\alpha\) changes label and its cardinal rank strictly decreases; every other point keeps its label and rank.

We next describe all limit stages, since at a singular \(\kappa\) it is not enough to rely on the union of fewer than \(\kappa\) earlier partitions remaining small. Suppose \(\eta<\kappa\) is a nonzero limit and the process has not stopped at any stage below \(\eta\). For each \(x\in\kappa\), let \(P_\beta(x)\) be its cell at stage \(\beta<\eta\). The nonempty distinct intersections
\[
 R_x=\bigcap_{\beta<\eta}P_\beta(x)
\]
are a partition. The ranks of the cells containing \(x\) are nonincreasing ordinals; every label change has been accompanied by a strict rank decrease, including any earlier limit refinements. There can be only finitely many such changes, since there is no infinite strictly descending sequence of ordinals. Consequently the label of \(x\) is eventually constant below \(\eta\). Its eventual label is precisely its initial label with its finitely many change stages and child indices appended. Equal eventual labels yield equal histories at every earlier stage (truncate at that stage), and hence the same intersection cell. Different intersection cells therefore have different eventual labels. Their number is at most
\[
 |J|\cdot(\max\{\aleph_0,|\eta|,\xi\})^{<\omega}
 \leq \max\{|J|,|\eta|,\xi,\aleph_0\}<\kappa. \tag{2}
\]
This argument counts histories, rather than multiplying independent choices from all previous partitions.

For each resultant intersection cell \(R\), let \(\mu\) be the cardinal rank attached to its eventual label. Then \(|R|\leq\mu\). If equality holds, retain its label and rank, and choose a well-order of its cardinality if it is good. It is already normalized. If the size is smaller, normalize \(R\) by the normalization lemma and give each resulting cell a new label, appending \((\eta,j)\) to the former label with distinct \(j<\xi\) for its at most \(\xi\) many normalized children. All these ranks are strictly below \(\mu\). This completes the limit stage. The number of cells after the extra normalization is still \(<\kappa\) by (2) and multiplication by the fixed \(\xi\). Each history is still finite and each new appended pair has incurred a strict decrease. Hence the induction is valid. The successor-stage cell counts are likewise bounded by the cardinality of the finite histories at that stage (or directly by the previous size times \(\xi\)).

The described recursion either finds a terminal partition at some stage \(<\kappa\), giving clause 1, or defines all \(A_\alpha\) for \(\alpha<\kappa\). In the latter case, if a point belonged to infinitely many of these sets, the corresponding successor-stage changes would give an infinite strictly decreasing sequence of cardinal ranks. Thus each point belongs to only finitely many, proving clause 2.

The transfinite construction only concerns set-sized objects and uses ordinary choice. One may fix well-orders of the relevant collections for each choice, including normalization, to realize the recursion as a set recursion. No closure of \(U\) beyond finite intersections and ultrafilter dichotomy is used. \(\square\)

### 4. Using the two alternatives

If clause 2 occurs for any \(\xi\), the family \(\{A_\alpha:\alpha<\kappa\}\) satisfies (1) for all small sets, even ones larger than that \(\xi\). Indeed for any \(Y\in[\kappa]^{<\kappa}\),
\[
 |\{\alpha<\kappa:Y\cap A_\alpha\neq\varnothing\}|
 \leq |Y|\cdot\aleph_0<\kappa,
\]
so one can choose \(\alpha\) outside this collection. The family has size at most \(\kappa<\chi^*(U)\).

Otherwise clause 1 occurs for the fixed \(\xi\); fix a terminal partition \(\mathcal P_\xi\) with good cells well-ordered as above. We now build a *fixed* family \(\mathcal C_\xi\subseteq U\) of size at most \(\chi^*(U)\) that avoids every set of size at most \(\xi\). For \(B\in\mathcal B\) and any ordinal \(\sigma<\kappa\), let
\[
 C(B,\sigma)=
 B\setminus\left(
 \bigcup_{P\text{ small}}P \cup\bigcup_{P\text{ good}}\operatorname{First}_{<_{P}}(B\cap P,\sigma)
 \right),
\]
where \(\operatorname{First}_{<_P}(B\cap P,\sigma)\) consists of the first \(\sigma\) elements in the restricted well-order, or all elements if its order type is below \(\sigma\). The total number removed is at most
\[
 |\mathcal P_\xi|\cdot\max\{\xi,|\sigma|,\aleph_0\}<\kappa.
\]
In particular \(C(B,\sigma)\in U\). Let \(\mathcal C_\xi\) consist of all these sets; it has size at most \(\chi^*(U)\cdot\kappa=\chi^*(U)\).

Take an arbitrary \(Y\subseteq\kappa\) of size at most \(\xi\). For every good cell \(P\), the positions of \(Y\cap P\) in its well-order are bounded below \(|P|\), since \(\operatorname{cf}(|P|)>\xi\). Choose \(g(P)<|P|\) so that \(Y\cap P\subseteq I_P(g)\). Then \(T=T_{\mathcal P_\xi}(g)\in U\) by terminality, and \(T\cap Y=\varnothing\). The almost base supplies \(B\in\mathcal B\) with \(B\subseteq^*T\). Write \(\mu=|B\setminus T|<\kappa\). For each good cell \(P\), the set \(B\cap I_P(g)\) is an initial segment of the restricted well-order on \(B\cap P\) and has cardinality \(\leq\mu\). Its order type is therefore smaller than \(\mu^+\), with the obvious trivial interpretation when \(\mu\) is finite. Because \(\kappa\) is singular and hence a limit cardinal, we can take an infinite cardinal \(\sigma<\kappa\) strictly above \(\mu\). Deleting the first \(\sigma\) elements from each \(B\cap P\) removes all those initial segments. The definition of \(C(B,\sigma)\) also removes all small cells, so
\[
 C(B,\sigma)\subseteq T\subseteq\kappa\setminus Y.
\]
This proves the avoidance property for \(\mathcal C_\xi\).

Finally, take an increasing cofinal sequence of infinite cardinals \(\langle\xi_i:i<\operatorname{cf}(\kappa)\rangle\) below \(\kappa\). Apply the partition descent lemma for each \(\xi_i\). If it ever gives clause 2, we have (1) directly. If not, choose the terminal partitions and corresponding families as above and put \(\mathcal C=\bigcup_{i<\operatorname{cf}(\kappa)}\mathcal C_{\xi_i}\). Since \(\chi^*(U)>\kappa\), this union has size at most \(\chi^*(U)\). Every set \(Y\) of size \(<\kappa\) is covered by one of the bounds \(\xi_i\), so (1) holds. Section 1 yields an exact base of size \(\chi^*(U)\), proving the theorem. \(\blacksquare\)

## Relation to earlier work and bounded novelty check

- Gitik's Question 4 compares the definitions by exact and modulo-small inclusion; this proof handles individual uniform ultrafilters, so it also gives equality of their minima and spectra. It does not assume an ultrafilter is strongly uniform.
- F. Wu, *A large ultrafilter number at \(\aleph_\omega\)*, arXiv:2611.17643, [current PDF](https://arxiv.org/pdf/2611.17643), Lemma 1, proves an important dichotomy for \(\aleph_\omega\): a uniform ultrafilter is finitely regularizing or lies Rudin–Keisler above a strongly uniform ultrafilter. His regressive-descent proof (explicitly compared there to Kanamori, *Weakly normal filters and irregular ultrafilters*, Trans. AMS 220 (1976), Theorem 2.5) inspired our finite-movement method. Wu's theorem addresses Gitik's Questions 1 and 2, not the equality of the two characters for arbitrary singulars. Our bounded-branching partition descent avoids any need to find a strongly uniform quotient, and works at arbitrary singular cardinals, including aleph fixed points.
- Garti–Shelah, *The ultrafilter number for singular cardinals*, Acta Math. Hungar. 137 (2012), 296–301; Garti–Gitik–Shelah, *Cardinal characteristics at \(\aleph_\omega\)*, Acta Math. Hungar. 160 (2020), 320–336, [arXiv:1812.05291](https://arxiv.org/abs/1812.05291); and Benhamou–Jirattikansakul, *A small ultrafilter number at every singular cardinal*, Acta Math. Hungar. 171 (2023), 12–38, provide the context of small characters via PCF and forcing. These constructions exhibit particular small-character ultrafilters, rather than an all-ultrafilter equality for the two definitions.
- T. Usuba, *Monotonicity of the ultrafilter number function*, Archive for Mathematical Logic 65 (2026), 545–568, [DOI:10.1007/s00153-026-01010-w](https://doi.org/10.1007/s00153-026-01010-w), uses literal inclusion in the definition of a base and studies monotonicity. The definition with **bounded** (rather than cardinality-small) exceptions already agrees with literal inclusion at any infinite cardinal by adjoining all ordinal tails; our argument is for the genuinely weaker modulo \([\kappa]^{<\kappa}\) definition at singular \(\kappa\).
- Searches of author-hosted manuscripts, arXiv, and ordinary scholarly web indices for Gitik's exact question, modulo-small versus exact ultrafilter character at singular cardinals, and related papers (including Wu's late-2026 result) did not reveal a prior proof of this pointwise equality. This observation is bounded, not a claim of exhaustive novelty. A further Hexagon index check using the four queries “Gitik ultrafilter spectrum”, “strongly uniform ultrafilter”, “ultrafilter character singular”, and “exact almost ultrafilter” returned no indexed works (0 in each query); this low-recall negative check is only supplementary to the primary-source searches. The repository tree at commit `fca6b309b3ff64fb240337d0dc7758a9aabcebb5` and its problem index had no corresponding Gitik Q4 proof.
- No Lean formalization or external peer review is claimed.


**Independent audit.** A second reader checked the exact question and definition in the author's PDF, the finite-history bound at all limit stages, the strict cardinal-rank descent, and the uniform size bound for all correction sets at arbitrary singular κ. The proof passed this internal audit. This is not human peer review.
