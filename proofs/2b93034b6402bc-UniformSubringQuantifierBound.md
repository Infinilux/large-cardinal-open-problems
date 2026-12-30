# Ten universal quantifiers suffice for finitely generated subrings of global fields

**Source.** Nicolas Daans, *Universally Defining Finitely Generated Subrings of Global Fields*, Documenta Mathematica 26 (2021), 1851–1869, [Question 8.6, p.1868](https://ems.press/content/serial-article-files/26638#page=18), [DOI](https://doi.org/10.4171/dm/858), asks for a uniform bound on the number of universal quantifiers needed to define a finitely generated subring of a global field in its fraction field. We answer affirmatively with bound ten, using the later sharp quantitative results for S-integers and finite intersections of valuation rings and reorganizing the original conductor argument to avoid a growing number of quantifiers.

All formulas use the language of rings with parameters from the fraction field, as in the original question. This is a bound on the number of quantified variables, not a uniform bound on formula length or number of parameters.

**Theorem.** Let R be any finitely generated domain with fraction field K a global field. Then R is universally definable in K using at most ten universally quantified variables.

**Proof.** Let R' be the normalization of R in K. By Lemmas 8.1 and 8.3 of the 2021 paper, R'=O_S for a finite set S of nonarchimedean valuations of K, and some nonzero r∈R has rR'⊆R. The quotient R'/rR' is finite: R' is a finite module over R and R/rR' is finite (or use the finite quotients of the S-integer Dedekind domain). Consequently R is a union of some cosets of rR' inside R'.

Use Daans's later *Universally defining Z in Q with 10 quantifiers*, [arXiv:2301.02107v2, Theorem 5.6 and Proposition 4.2](https://arxiv.org/html/2301.02107v2). Theorem 5.6 defines O_S by ten universal variables, and Proposition 4.2 defines a finite intersection of discrete valuation rings with three existential variables, uniformly in the field and finite set as far as quantifier count is concerned. Both hold in all global-field characteristics. Although the printed Theorem 5.6 states nonempty S, its proof explicitly permits first enlarging S and adding the omitted individual maximal ideals by a finite existential disjunction; this gives the empty S case too (as also stated in the introduction). Hence K∖R' has a definition with ten existential variables.

Put T={v∉S:v(r)>0}, a finite set, and A=∩_{v∈T}O_v with A=K if T is empty. Since r∈R' and v(r)≥0 outside S, valuation inequalities give exactly

    rR' = R' ∩ rA.

Choose representatives a_j∈R' for the finitely many cosets of R'/rR' *not* belonging to R. Then

    K ∖ R = (K ∖ R') ∪ ⋃_j (a_j + rA).

Indeed inside R' each displayed translate a_j+rA cuts out precisely the forbidden coset a_j+rR', and outside R' the first term already applies. The second kind of set is definable with three existential variables using the formula for A at (x−a_j)/r; multiplication by the parameter r^{-1} is allowed. Finite existential disjunctions of formulas with at most ten existential variables require only ten variables: pad and rename their witnesses to the same variables, then place the disjunction in the common existential scope (K is nonempty). So K∖R has an existential definition with at most ten variables. Negating gives a universal definition of R with at most ten variables. ∎

The key is to define the forbidden congruence classes as semilocal existential sets on the entire field, then take one finite disjunction along with the complement of the normalization. This avoids the growth of universal witnesses across allowed cosets identified in the original Remark 8.5. The number of forbidden classes can still affect the quantifier-free matrix and its parameters, as allowed in the question.

## Prior literature and audit

The quantitative ingredients are precisely Theorem 5.6 and Proposition 4.2 of Daans's 2024 paper, not claimed here as new. Related conductor and localization arguments occur in the 2021 source and the proof of Proposition 5.10 of Daans–Dittmann, [arXiv:2404.02749](https://arxiv.org/abs/2404.02749), but the latter handles a different setting and does not supply the independent ten-variable bound here. Searches of the original question, author's publication list, later paper and actual WRS, IIS, Transoperability and Luminary catalogs did not find this direct uniform bound previously stated. The author's [2022 doctoral thesis](https://repository.uantwerpen.be/docman/irua/0c69fa/190376.pdf#page=184) was also subsequently inspected: Proposition 7.4.6, Remark 7.4.7 and Question 7.4.8 explicitly retain this uniform-bound problem; the later S-integer improvements in its §7.5 do not give the general subring bound. The migrated TruReTuring directory was unavailable, so no global priority claim is made. Question 8.7 on arbitrary finitely generated domains is not answered by this global-field method. External review pending.
