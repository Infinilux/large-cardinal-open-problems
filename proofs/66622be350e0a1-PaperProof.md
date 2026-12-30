# The expansion hierarchy of arithmetic with indiscernibles collapses at a finite level

**Source:** Ali Enayat, *Indiscernibles and satisfaction classes in arithmetic*, Archive for Mathematical Logic 63 (2024), 655–677, [DOI 10.1007/s00153-024-00915-8](https://doi.org/10.1007/s00153-024-00915-8), [Questions 7.6 and 7.7, PDF p.22](https://d-nb.info/1332800319/34#page=22). The earlier arXiv:2212.08411v1 states the same questions as 6.4 and 6.5.

**Answers:** negative to both numbered questions, in ZFC. A fixed finite amount of induction with the indiscernible predicate suffices to construct a genuinely nonstandard-depth partial compositional satisfaction class, which can then be replaced by an inductive partial satisfaction class on the same arithmetic model.

The source defines PAI as PA with full induction in the language containing the unary predicate I, unboundedness of I, and order indiscernibility for all parameter-free arithmetic formulas. PAIₙ consists of ordinary PA, the same unboundedness and indiscernibility axioms, and induction for Σₙ(I) formulas (Section 6).

- Q7.6 asks whether at every finite level n, every model of PA has an elementary end extension expandable to PAIₙ but not to PAIₙ₊₁.
- Q7.7 asks whether one PA model can admit an expansion to each PAIₙ separately while admitting no expansion to PAI.

**Theorem.** There is a standard natural number N such that every arithmetic model expandable to PAI_N also admits an expansion to full PAI, without changing the arithmetic model. Consequently the expansion classes for all levels n≥N coincide with the expansion class for PAI.

The predicate implementing full PAI may be different from the original predicate. In particular, we do not claim that full expanded induction for the original I follows from a finite induction fragment for that same I; the parenthetical weaker strict-theory question mentioned in Q7.6 is not being separately settled.

## 1. Established results used

We will use:

1. **Nonstandard partial satisfaction upgrade (Wcisło).** A model of PA admitting a partial compositional satisfaction class through a nonstandard logical depth also admits a fully inductive partial satisfaction class on that same arithmetic model. For the precise satisfaction-class formulation, see [Mateusz Łełyk, *Model Theory and Proof Theory of the Global Reflection Principle*, JSL 88 (2023), 738–779, Definitions 2.12, 2.27 and Theorem 2.33](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/model-theory-and-proof-theory-of-the-global-reflection-principle/0A19B0BE4D761FD35A91113376794C07). The depth counts only logical connectives and quantifiers, starting with atomic formulas at depth zero. The clauses apply to arbitrary internal formula codes and assignments, not merely standard formula codes. This formulation is also supported by the partial compositional truth argument following Proposition 4.14 of [Łełyk–Wcisło, *Models of weak theories of truth*, Archive for Mathematical Logic 56 (2017), 453–474, DOI 10.1007/s00153-017-0531-1](https://doi.org/10.1007/s00153-017-0531-1), [arXiv:1712.00471v1, p.24](https://arxiv.org/pdf/1712.00471#page=24). In Section 5 below we give the direct reduction to their sentence-truth version as well.
2. **Enayat's Theorem A / Theorem 4.6.** A nonstandard model of PA that admits an inductive partial satisfaction class has an expansion to PAI on the same arithmetic structure.

The argument below independently constructs the hypothesis of result 1 using two fixed expanded induction instances. We do not need to rely on the UTB₀(c)-to-PAI direction of the source's Theorem 5.1(a).

## 2. Finite induction and arithmetic apartness

Begin with an arbitrary model (M,I) of ordinary PA, unboundedness of I, and the indiscernibility scheme for all arithmetic formulas. Such an M is nonstandard: if some standard numeral n belonged to I, a unary arithmetic formula x=n would distinguish it from a larger I-member, which exists by unboundedness.

### 2.1 Arbitrary internal finite sequences

Let Seq(s,k,a) express that s is an ordinary arithmetic code of a strictly increasing sequence of length k, every entry of which belongs to I and exceeds a. It is one fixed first-order formula in the expanded language, with the usual PA-definable sequence coding and entry functions.

Put

$$
E(k,a):=\exists s\,\operatorname{Seq}(s,k,a).
$$

The empty sequence witnesses E(0,a), and a witness for E(k,a) can be extended by choosing a member of the unbounded predicate I above a and all its entries. (The last entry bounds the entries of a nonempty increasing sequence.) PA's sequence coding then appends this member. Thus E(k,a) implies E(k+1,a). The single induction instance for E(k,a), with parameter a universally quantified, yields coded sequences for every internal k and every a∈M. This is crucial: merely having infinitely many externally indexed indiscernibles would not suffice.

### 2.2 The whole arithmetic apartness scheme requires no expanded induction

For each fixed ordinary arithmetic formula φ(x̄,y), fix i∈I. By ordinary PA collection for φ, there is one internal bound on a witness y to φ(x̄,y) for every tuple x̄<i for which a witness exists. Choose j∈I above this bound and i. The following arithmetic formula holds of this increasing pair:

$$
\forall\bar x<i\bigl((\exists y\,\varphi(\bar x,y))\to
         \exists y<j\,\varphi(\bar x,y)\bigr).
$$

Since its only free variables are i,j and it does not mention I, indiscernibility shows that it holds of every increasing pair from I. This recovers the source's Theorem 3.5(a) using only the arithmetic collection scheme and no collection involving I.

Two useful consequences will be used repeatedly:

- A witness to any fixed arithmetic existence formula with all its parameter values below i can be found below the next chosen indiscernible j>i.
- Any fixed PA-provably total arithmetic coding operation applied to inputs below i has output below j. Apply the preceding observation to its functional graph.

There is no assertion here of apartness for a variable internal formula interpreted by a nonarithmetical truth predicate.

## 3. Uniform partial arithmetic truth at each standard logical depth

We explain the arithmetization carefully, since merely checking each standard formula separately would not prove the nonstandard-depth hypothesis in Section 1.

Let e denote an internal arithmetic formula code, and let a be a valid internal assignment code for e. Use the logical primitives atomic formulas, negation, disjunction, and existential quantification. The internal logical depth h(e) counts the maximum number of logical connectives and quantifiers along a path, starting at zero for atoms, just as in Łełyk's Definition 2.12. Terms and assignments may have arbitrary internal codes, even for formulas of depth zero. Taking subformulas, restricting and updating assignments, and evaluating internally coded arithmetic terms are PA-provably total on the appropriate domains. We do not assume that these operations decrease the numerical codes.

For each **fixed standard** integer d there is an arithmetic formula Tr_d(e,a) for the satisfaction of all internal formulas of logical depth at most d. To construct it, start with the uniform arithmetic term-evaluation relation for atoms. At the next depth, use the preceding arithmetic formula for the subformulas, with the appropriate arithmetic operations on assignments; the existential clause quantifies over arbitrary values in M. Recursion here is an external construction of a finite arithmetic formula for each standard d. On the common domains these arithmetic predicates agree, by external induction on d. They satisfy the exact compositional clauses uniformly for arbitrary codes at those depths, including substitution of equal-valued internal terms.

### 3.1 One internal bounded evaluation formula

For an internally coded sequence s of length 2h(e), define an arithmetic syntactic transformation B(e,s) whose output is a bounded arithmetic formula. At each logical depth level consume two slots of s; unused slots are harmless.

- Leave atoms unchanged.
- At a Boolean connective (negation or disjunction), transform its immediate subformula(s) using the tail after the first two slots, truncated if their depth is smaller.
- At an existential quantifier, replace it by an existential bounded strictly by the numeral for the first slot; transform the scope using the tail after the first two slots.

Thus the odd-position indiscernibles bound existential witnesses and the even-position indiscernibles will serve as guards for arithmetic coding. These instructions specify a primitive-recursive syntax transformation, using internally coded numerals, valid also on nonstandard formula codes. There are no newly free bound variables; bound values are inserted as closed numeral terms. Hence the assignments for the original and transformed formulas agree.

Write

$$
\operatorname{BEval}(e,a,s):=
   \operatorname{Sat}_{\Delta_0}(B(e,s),a),
$$

using PA's canonical arithmetic bounded-satisfaction relation (also used in the source's Theorem 4.1). This is a single fixed arithmetic formula. PA can carry out the evaluation for internally coded bounded formulas: term evaluation is primitive recursive, and iterating an elementary upper bound on term values through the internal formula length gives a PA-provably total bound for evaluating the finite bounded quantifier tree. Equivalently one uses the usual primitive-recursive bounded truth computation. It satisfies the bounded Tarski clauses on internal codes.

BEval therefore obeys the ordinary recursive evaluation rule on B(e,s). In particular, if the first two slots are u,v, at an existential node it tests whether some y<u makes the scope true by the BEval predicate using the tail after u,v and the updated arithmetic assignment. At a Boolean node its recursion simply ignores u,v. All sequence slicing uses PA-provably total ordinary coding operations.

### 3.2 Uniform correctness at each *standard logical depth*

**Claim.** Fix d∈ω externally. For every internal e of logical depth exactly d, every valid internal assignment a, every j∈I above both e and a (the **codes**, not just the assigned values), and every coded increasing sequence s of length 2d from I above j, we have

$$
\operatorname{BEval}(e,a,s)\quad\Longleftrightarrow\quad
\operatorname{Tr}_d(e,a).
\tag{1}
$$

All quantifiers in this assertion except the fixed metatheoretic depth range over the arithmetic model. We prove the claim simultaneously at each standard d by external induction. Smaller-depth subformulas use the corresponding initial segments of the remaining sequence.

For d=0, both predicates evaluate the original atomic formula by the same PA term-evaluation function; even nonstandard term codes are covered.

Suppose d>0 and let u<v be the first two entries of s, so that j<u<v are indiscernibles.

**Boolean case.** Each required subformula code e' and restricted assignment code a' is the output of a fixed PA-provably total arithmetic operation on inputs e,a<j. Arithmetic apartness ensures both codes are below v (in fact already below u). The induction hypothesis can therefore be applied to the subformula and assignment, with v as the guard and the appropriate portion of the tail after u,v as bound sequence. The ordinary Boolean clauses for BEval and Tr_d now agree.

**Existential case.** Write e as ∃x e'. The condition that a value y yields satisfaction of e' under the updated assignment is a **fixed ordinary arithmetic formula** in e,a,y, namely the result of composing the arithmetic parsing and assignment-update functions with Tr_{d−1}. The standard depth of the scope is d−1. If Tr_d(e,a) holds, there is such a witness y∈M. Arithmetic apartness for j<u, with e,a<j, supplies a witness y<u.

For every y<u, whether it was obtained this way or comes from the bounded evaluation, the codes e' and a' for the scope and its updated assignment are outputs of fixed PA-provably total arithmetic operations on e,a,y<u. Applying apartness again, now to the pair u<v, puts both resulting codes below v. We can use the induction hypothesis for the scope, the updated assignment, guard v, and the tail of the sequence. It follows that the witness y<u obtained above makes BEval of the scope true. Conversely any witness y<u detected by BEval makes Tr_{d−1}(e',a') true by exactly this argument, and is therefore an actual unrestricted witness for Tr_d(e,a).

This proves (1). In particular no monotonicity assumption on syntax codes or assignment codes was used. Reserving the second bound at each logical level prevents the numerical code for a newly updated assignment from exceeding the induction guard.

### 3.3 Remove the choices of bounds

Define one fixed expanded-language binary predicate S(e,a):

$$
\begin{split}
 S(e,a)\iff {}&\operatorname{Form}(e)\land
                 \operatorname{Asn}(a,e)\\
   &\land\exists j\in I\ \exists s\,
     [j>e\land j>a\land
        \operatorname{Seq}(s,2h(e),j)\land
        \operatorname{BEval}(e,a,s)].
\end{split}
$$

All syntax and evaluation operations appearing in this definition are ordinary arithmetic. Its only extra predicate is I. The one induction instance for E ensures that suitable sequences exist for every internal depth. We make no correctness assertion about S at an arbitrary nonstandard depth yet.

For each standard d, claim (1), unboundedness, and the sequence existence give:

$$
\forall e\,(h(e)\le d)\ \forall a\in\operatorname{Asn}(e)
   [S(e,a)\leftrightarrow\operatorname{Tr}_d(e,a)]
\tag{2}
$$

for all internal well-formed e and valid a. In particular S satisfies the compositional assignment-satisfaction clauses for **all internally coded formulas** whose logical depth is at most any prescribed standard d. This is much stronger than verifying the disquotational biconditionals one standard formula at a time.

## 4. Overspill into a genuinely nonstandard logical depth

Let H(q) be the fixed first-order expanded-language formula asserting that S satisfies all the compositional assignment-satisfaction clauses on internal formulas of logical depth at most q, with all valid assignments. Explicitly it asserts the atomic term-evaluation clause, negation clause, disjunction clause with assignment restriction, existential clause with assignment update, and the condition that S has no invalid formula-assignment pairs. Also include the fixed uniform substitution/extensionality assertions on this domain: in particular, for each internal formula e of depth at most q, valid assignment a, and internally coded family t of closed terms indexed by its free variables, if the evaluated values of t agree with a, then S(e[t],empty assignment) iff S(e,a). For the independent sentence-truth reduction in Section 5, put T(e)=S(e, empty assignment) on internally coded sentences and include the exact partial extensional compositional clauses for T on formula codes below q, as in the four clauses on p.21 of arXiv:1712.00471v1, with the atomic term-evaluation clause for all internal atoms. In these clauses all substituted closed terms are unrestricted. These too are fixed formulas quantifying over ordinary syntax codes, assignments and term codes, not schemes.

All of H is one first-order formula once the definition of S is substituted. There is no use of an external truth predicate or of an induction scheme for formulas of unbounded complexity in defining H.

By (2), H(d) holds for every standard d, since the fixed arithmetic satisfactions Tr_d obey the assignment clauses, including substitution/extensionality. The sentence-truth clauses below any standard code bound additionally follow from (2): only standard formula codes are below that bound, their one-step combinations have some finite standard logical depth, and substituting any internally coded closed terms does not increase logical depth. Thus the same uniform argument covers all the nonstandard term substitutions in those clauses. By the induction instance for H(q), H must hold at some nonstandard q. To see this directly, if it held only at standard q, it would define the standard cut of M, contain zero and be closed under successor, contrary to that induction instance. The model is nonstandard by Section 2.

Restrict S to formulas of logical depth at most q. Set c=q−1, which is still nonstandard. This satisfies the defining CS⁻(dp(c+1), V,S) sentence of Łełyk's Definition 2.27, using its definition of depth and satisfaction relative to a formula domain. The displayed equivalent list in that definition has a harmless one-level discrepancy in indexing; our clauses cover every main formula through depth q. This is a partial compositional satisfaction class through a nonstandard logical depth, not merely a relation satisfying a countable external list of standard-formula instances.

Both E(k,a) and H(q) are fixed first-order formulas in the language with I, after expanding all coding notation and the definition of S. By ordinary first-order prenex conversion and trivial quantifier padding, there is one fixed standard N such that both are equivalent to Σ_N(I) formulas. Thus both induction instances used above hold in every model of PAI_N. N depends only on the fixed arithmetization and these two formulas, and not on M or on any desired formula depth.

## 5. Full expansion on the same arithmetic structure

In every PAI_N expansion (M,I), Section 4 supplies the hypothesis of Wcisło's partial satisfaction upgrade as stated in Łełyk's Theorem 2.33. It follows that M itself admits an inductive partial satisfaction class. By Enayat's Theorem A (equivalently Theorem 4.6, together with the elementary conversion between inductive partial satisfaction and UTB(c)), M has a full PAI expansion on the very same arithmetic structure.

For an additional independent application of the original 2017 result, the Łełyk–Wcisło argument following Proposition 4.14 uses a partial **sentence truth** predicate compositional and extensional for formulas below a nonstandard syntactic code bound. Use T(e)=S(e,empty assignment) on sentences, with the unrestricted S of Section 3.3 before restricting its depth domain. The sentence-truth clauses built into H(q) give exactly the four partial extensional compositional conditions stated in their proof (arXiv:1712.00471v1 p.21, formulas (1)–(4)), as well as the atomic clause, for the nonstandard bound q obtained in Section 4. This verifies directly the hypothesis of their p.24 argument, which produces UTB on the same M. It avoids depending on any relationship between the numerical size of a formula code and its logical depth. As M is nonstandard, adjoining any nonstandard constant gives UTB(c), and Enayat's Theorem 4.6 supplies the full PAI expansion. This route uses the original 2017 sentence-truth result as well as the 2023 satisfaction formulation.

The easy converse (full PAI implies every finite-level expansion) gives the claimed equality of expansion classes for every n≥N.

## 6. Answers to the numbered questions

**Question 7.6:** at n=N there can be no PA model with an expansion to PAI_N but no expansion to PAI_{N+1}, because any PAI_N expansion guarantees a full PAI expansion on that same arithmetic model. In particular no elementary end extension of any original model can exhibit this property. The universal assertion of the numbered question is false.

**Question 7.7:** if a model admits a PAIₙ expansion for every standard n, then it admits one at n=N and consequently a full PAI expansion. The hypothesized model does not exist.

There is no cardinality restriction in either argument.

## 7. Credits and exact scope

Arithmetic apartness and bounding quantifiers come from Enayat's 2024 paper, Theorems 3.5(a) and 4.1. The additional work is a uniform proof on arbitrary internal formula codes of each fixed standard logical depth, with enough indiscernible guard room for **assignment-code** changes, followed by overspill with only a fixed finite induction requirement. Wcisło's partial-truth upgrading result and Enayat's Theorem A then supply the full inductive expansion. This concerns only classes of arithmetic models admitting expansions, never the collapse of theories on the same named I, and it invokes neither numbered question as a premise. In particular no claim is made here about Question 7.1 on full satisfaction classes or Questions 7.3–7.5 on retracts.

### Bounded source and priority audit

The source question numbers, fragment definitions, and both question wordings were verified against the final journal article (DOI above) including the rendered and extracted PDF page 22, not inferred from the old arXiv numbering. Enayat's preprint is arXiv:2212.08411v1, pp.15–16; arXiv:1712.00471v1 is the independent Łełyk–Wcisło result cited with its own DOI above.

Targeted scholarly-web searches for the two modern question numbers, the old numbers 6.4/6.5, and the PAI induction/expansion hierarchy found the source and adjacent literature, but no matching published answer. Four actual Hexagon searches ("Enayat PAI finite collapse", "Enayat PAI Question 7.6", "Enayat PAI Question 7.7", "PAI indiscernibles induction hierarchy") returned no matching works. The upgrade theorem of Wcisło and its 2017 antecedent are explicitly credited; the new step is the finite-induction construction of a relation compositional through nonstandard logical depth in a PAI fragment. This is a candidate complete answer with a bounded prior-art check, not certified global novelty.
