# Non-Galvin filters extending the club filter at every regular uncountable cardinal

**Source problem.** Tom Benhamou, *Saturation properties of ultrafilters in canonical inner models*, Journal of Mathematical Logic **26**(2) (2026), 2550005, [DOI](https://doi.org/10.1142/S0219061325500059), [arXiv:2212.14096v2](https://arxiv.org/html/2212.14096v2) (9 December 2025).

In the latest arXiv version, after Remark 4.7 the author conjectures that ZFC alone suffices to construct a non-Galvin \(\kappa\)-complete filter extending the club filter at every regular cardinal (in the uncountable setting of club filters). **Question 5.4** then asks whether there can consistently be a regular cardinal with no non-Galvin filters. Theorem 4.5 of that version proves existence of such a club-extending filter under \(\diamondsuit(\kappa)\); Proposition 4.8 proves another sufficient condition using Cohen generic subsets. The older version numbers the diamond result Theorem 4.6. The latest version's “Added in proof” discusses solutions or partial solutions to Questions 5.1–5.3 but does not list one for Question 5.4.

The later paper Tom Benhamou, J. Tatch Moore and Luke Serafin, *Ultrafilters over uncountable cardinals and the Tukey order*, [DOI:10.4064/fm250916-29-1](https://doi.org/10.4064/fm250916-29-1), [arXiv:2507.22307](https://arxiv.org/abs/2507.22307) (also circulated as *Ultrafilters over Successor Cardinals and the Tukey Order*), Section 4.1, Propositions 4.4–4.5 and Corollary 4.6, pp. 13–14 of the [publisher PDF](https://www.impan.pl/shop/en/publication/transaction/download/product/116311?download.pdf=) (same numbering in the [author's paper](https://sites.math.rutgers.edu/~tb822/Justin_Luke_Tom.pdf)), explicitly answers the literal Question 5.4 by taking \(\mu=\omega\). This gives finitely complete Tukey-top ultrafilters extending the club filter. The same paper constructs a \(\mu\)-complete club-extending filter whose ultrafilter extensions are \((\mu,2^\kappa)\)-Tukey-top under the hypothesis \(\kappa^{<\mu}=\kappa\); that result at \(\mu=\kappa\) still assumes \(\kappa^{<\kappa}=\kappa\).

Here we prove the **stronger explicitly stated conjecture of a \(\kappa\)-complete non-Galvin filter in ZFC**, removing the cardinal-arithmetic assumption. The proof uses a weaker, one-negative-coordinate property of stationary sets rather than full normal or stationary \(\kappa\)-independence. It does not require GCH, diamond, forcing, or large cardinals. We do not count the already answered literal Question 5.4 as a separate new solution.

This is a paper proof, not a Lean-checked formalization.

## 1. Statement

For a filter \(F\) on an infinite cardinal \(\kappa\), write \(\operatorname{Gal}(F,\kappa,\kappa^+)\) for the assertion that every sequence of \(\kappa^+\) members of \(F\) has a subfamily, indexed by a subset of \(\kappa^+\) of size \(\kappa\), whose intersection is in \(F\). This is exactly the Galvin property in the introductory definition of the source.

**Theorem.** In ZFC, for every regular uncountable cardinal \(\kappa\), there is a proper uniform \(\kappa\)-complete filter \(F\) on \(\kappa\) containing the club filter such that
\[
\neg\operatorname{Gal}(F,\kappa,\kappa^+).
\]
There is also a proper uniform (finitely complete) non-Galvin filter on \(\omega\), containing the cofinite filter.

Here \(\kappa\)-complete means closed under intersections of strictly fewer than \(\kappa\) members, as usual.

## 2. Two elementary families

### Lemma 1 (an almost-disjoint family)

For every infinite cardinal \(\kappa\), there are sets
\[
\langle B_\alpha:\alpha<\kappa^+\rangle\subseteq[\kappa]^\kappa
\]
such that \(|B_\alpha\cap B_\beta|<\kappa\) whenever \(\alpha\ne\beta\).

**Proof.** Fix in ZFC a family of injections \(e_\alpha:\alpha\to\kappa\) for \(\alpha<\kappa^+\). Recursively construct functions \(f_\alpha:\kappa\to\kappa\) by setting, for each \(\xi<\kappa\),
\[
f_\alpha(\xi)=\min\bigl(
 \kappa\setminus\{f_\beta(\xi):\beta<\alpha,\ e_\alpha(\beta)<\xi\}
\bigr).
\]
The set of excluded values has size strictly below \(\kappa\) because \(e_\alpha\) is an injection and fewer than \(\kappa\) ordinals precede \(\xi\). Thus the minimum exists. For \(\beta<\alpha\) and \(\xi>e_\alpha(\beta)\) the values \(f_\alpha(\xi)\) and \(f_\beta(\xi)\) differ, so their graphs agree on fewer than \(\kappa\) coordinates. Fix a bijection \(\kappa\times\kappa\to\kappa\) and let \(B_\alpha\) be the image of the graph of \(f_\alpha\). These sets have the desired cardinalities and intersections. \(\square\)

If \(\kappa\) is regular, this immediately gives the useful property
\[
\tag{*}
\left| B_\alpha\setminus\bigcup_{j\in J}B_j\right|=\kappa
\qquad
(J\in[\kappa^+]^{<\kappa},\ \alpha\notin J).
\]
Indeed \(B_\alpha\cap B_j\) is smaller than \(\kappa\) for every \(j\in J\). Its union over \(J\) is still smaller than \(\kappa\), by regularity.

### Lemma 2 (stationary blocks)

For every regular uncountable \(\kappa\), there are pairwise disjoint stationary subsets \(S_i\subseteq\kappa\), \(i<\kappa\).

This is a standard consequence of Solovay's stationary splitting theorem. For completeness, the following elementary proof suffices for the family we need.

Let \(S=\{\delta<\kappa:\operatorname{cf}(\delta)=\omega\}\), which is stationary: in any club of \(\kappa\), the supremum of a strictly increasing sequence of length \(\omega\) belongs to the club, is below \(\kappa\) by regularity, and has cofinality \(\omega\). For each \(\delta\in S\) fix a strictly increasing cofinal sequence \(c_\delta:\omega\to\delta\).

Given \(\beta<\kappa\), the stationary tail \(S\setminus(\beta+1)\) is the union over \(n<\omega\) of the sets
\[
S_{\beta,n}=\{\delta\in S:\delta>\beta,\ c_\delta(n)>\beta\}.
\]
Since the nonstationary ideal is \(\kappa\)-complete, at least one \(S_{\beta,n}\) is stationary. On such a set the map \(\delta\mapsto c_\delta(n)\) is regressive. By Fodor's lemma a stationary subfamily has a constant value \(\gamma>\beta\). Choose \(n_\beta\) and \(\gamma_\beta\) witnessing this. Recall that Fodor's lemma follows from the diagonal intersection of clubs avoiding the allegedly nonstationary fibers, and \(\kappa\)-completeness of the nonstationary ideal follows from closure of clubs under fewer than \(\kappa\) intersections.

As \(\kappa\) is regular uncountable and there are only countably many possible \(n_\beta\), one \(n_*\) occurs for a set \(T\subseteq\kappa\) of size \(\kappa\). That set is unbounded. The corresponding values \(\{\gamma_\beta:\beta\in T\}\) are unbounded too, since \(\gamma_\beta>\beta\), and hence there are \(\kappa\) distinct such values. Enumerate \(\kappa\) of them as \(\langle\eta_i:i<\kappa\rangle\), with no repetitions. Put
\[
S_i=\{\delta\in S:c_\delta(n_*)=\eta_i\}.
\]
Each \(S_i\) contains one of the stationary constant fibers obtained above and is therefore stationary. They are pairwise disjoint by their distinct values. If one wants a partition of all of \(\kappa\), simply add the remaining points to \(S_0\); pairwise disjointness and stationarity are preserved. \(\square\)

## 3. The construction

Let \(\kappa\) be regular uncountable. Fix the family \(\langle B_\alpha:\alpha<\kappa^+\rangle\) from Lemma 1 and the stationary blocks \(\langle S_i:i<\kappa\rangle\) from Lemma 2. Define
\[
T_\alpha=\bigcup_{i\in B_\alpha}S_i,
\qquad A_\alpha=\kappa\setminus T_\alpha.
\]

The crucial property is that for all \(J\in[\kappa^+]^{<\kappa}\) and \(\alpha\notin J\),
\[
\tag{1}
\left(\bigcap_{j\in J}A_j\right)\setminus A_\alpha
\quad\text{is stationary in }\kappa.
\]
In fact choose \(i\in B_\alpha\setminus\bigcup_{j\in J}B_j\) using (*). Then \(S_i\subseteq T_\alpha\), and the pairwise disjointness of the stationary blocks implies \(S_i\cap T_j=\varnothing\) for every \(j\in J\). Thus the set in (1) contains the stationary set \(S_i\).

In particular every \(<\kappa\)-sized intersection \(\bigcap_{j\in J}A_j\) is stationary: choose any \(\alpha\notin J\) and use (1). The sets \(A_\alpha\) are pairwise distinct as well, by (1) applied to a singleton \(J\).

Let
\[
\tag{2}
F=\left\{X\subseteq\kappa:
 \exists C\subseteq\kappa\text{ club}\ \exists J\in[\kappa^+]^{<\kappa}\
 C\cap\bigcap_{j\in J}A_j\ \subseteq X
 \right\}.
\]
The basic sets \(C\cap\bigcap_{j\in J}A_j\) are nonempty, indeed stationary. They are closed under intersections of fewer than \(\kappa\) members: the intersection of fewer than \(\kappa\) clubs is a club, and a union of fewer than \(\kappa\) index sets of size below \(\kappa\) again has size below \(\kappa\) by regularity. Formula (2) therefore defines a proper \(\kappa\)-complete filter. It contains every club and hence the club filter, and it contains all \(A_\alpha\). Every member is stationary, so has size \(\kappa\), proving uniformity.

We claim that \(\langle A_\alpha:\alpha<\kappa^+\rangle\) witnesses failure of the Galvin property. Suppose, toward a contradiction, that for some \(I\in[\kappa^+]^\kappa\),
\[
\bigcap_{\alpha\in I}A_\alpha\in F.
\]
By (2) there are a club \(C\) and a set \(J\in[\kappa^+]^{<\kappa}\) with
\[
C\cap\bigcap_{j\in J}A_j\subseteq\bigcap_{\alpha\in I}A_\alpha.
\]
Choose \(\alpha_*\in I\setminus J\), since \(|I|=\kappa>|J|\). By (1), the set \((\bigcap_{j\in J}A_j)\setminus A_{\alpha_*}\) is stationary and therefore meets \(C\). A point in that intersection belongs to the left side of the displayed inclusion but not to its right side. This contradiction proves the claim and the uncountable case of the theorem.

## 4. The countable endpoint

At \(\kappa=\omega\) the ordinary closed-unbounded sets do not themselves form a proper club filter: there are disjoint infinite closed unbounded subsets of the discrete order topology below \(\omega\). The conventional club-filter question therefore concerns uncountable regular cardinals. If Question 5.4 allows \(\omega\) as a regular cardinal, it also has a negative answer there.

Use Lemma 1 at \(\omega\) to obtain \(\omega_1\) pairwise almost disjoint infinite subsets \(B_\alpha\subseteq\omega\), and simply set \(A_\alpha=\omega\setminus B_\alpha\). For every finite \(J\) and \(\alpha\notin J\),
\[
\left(\bigcap_{j\in J}A_j\right)\setminus A_\alpha
   =B_\alpha\setminus\bigcup_{j\in J}B_j
\]
is infinite. Replace clubs in (2) by cofinite sets and replace \(<\kappa\)-sized families by finite ones. The resulting filter is proper, contains every cofinite set, and all its members are infinite. If the intersection over a countably infinite \(I\subseteq\omega_1\) belonged to this filter, there would be a finite \(J\) and a cofinite \(C\) witnessing the analog of (2). Choose \(\alpha_*\in I\setminus J\). The infinite set displayed above meets \(C\), giving the very same contradiction. This proves the countable case.

## 5. Relation to prior results

The filter-generation argument is deliberately the same kind of argument used in Benhamou's diamond theorem, now Theorem 4.5 in arXiv v2. Its proof needs only stationarity of all the intersections in (1), with one distinguished negative factor. Lemmas 1 and 2 produce that property within ZFC, without a normal independent family. In fact the construction applies even where \(\kappa^{<\kappa}>\kappa\). The Benhamou–Moore–Serafin construction requires all Boolean intersections of fewer than \(\mu\) terms to be stationary so that the filter can also contain complements of the \(\mu\)-sized intersections. This ensures persistence of its non-Galvin witness in **every ultrafilter extension**. Our proof does not add those complements and does not make that stronger persistence assertion. The resulting filters are not asserted to be normal, to extend to \(\kappa\)-complete ultrafilters, or to have the stronger normal-independence consequences used in the source's large-cardinal results. This distinction avoids any conflict with Galvin's theorem for normal filters.

The older questions of Benhamou–Gitik (arXiv:2105.11700v2, Q5.20 and Q5.22) about special instances under GCH already had affirmative consistency results in the literature, including the source's diamond result; they are not counted here as new solutions. The point of this note is the **unconditional ZFC theorem for every regular uncountable cardinal**, which is precisely the stronger conjecture stated after Remark 4.7 of the latest source. The literal weaker Question 5.4 has the prior answer just discussed.

The latest arXiv version and the author's published-paper metadata were checked, including the added-in-proof discussion. Searches by exact title, DOI, arXiv ID, question number, and the terms non-Galvin, almost-disjoint family, stationary partition, and club filter found the prior diamond/forcing results and the related Benhamou–Moore–Serafin results. No matching unconditional \(\kappa\)-complete solution without \(\kappa^{<\kappa}=\kappa\) was located. The current repository research index and both local WRS indexes had no match for this source or argument; public indexed Hexagon and aiXiv searches found no matching answer. These are bounded priority checks rather than a guarantee of priority over all unpublished or unindexed work.

**Independent review (28 December 2026).** The eventually-different recursion, stationary block construction, one-negative-factor property, filter completeness and failure of Galvin have been checked. The prior Benhamou–Moore–Serafin Corollary 4.6 at μ=ω answers the weaker literal question, but does not provide κ-completeness without cardinal arithmetic. The direct Hexagon catalogue returned no results for `2212.14096`, `non-Galvin complete filter`, and `Benhamou stationary partition`. This is a candidate paper proof of the stronger conjecture; no claim of peer review or exhaustive priority is made.
