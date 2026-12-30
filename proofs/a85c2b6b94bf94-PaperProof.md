# A PCF obstruction to a counterexample to Lücke's Question 7.1

**Status:** a conditional affirmative resolution and a new necessary obstruction to an unconditional negative answer. This does **not** settle the full question; it does not assume or claim to prove the open cov-versus-pp conjecture.

Source: Philipp Lücke, *Weak compactness cardinals for strong logics and subtlety properties of the class of ordinals*, J. London Math. Soc. 112 (2025), DOI 10.1112/jlms.70215, [arXiv:2411.17568v3, Question 7.1, PDF p. 31](https://arxiv.org/pdf/2411.17568v3#page=31). The question asks whether, assuming Ord is essentially faint, for every natural number n>0 and cardinal eta there exists a C^(n)-weakly shrewd cardinal kappa such that delta^eta<kappa for every delta<kappa. The source Corollary 6.8 treats eventual SCH, and the surrounding discussion points out the substantial large-cardinal strength required for a negative answer.

We prove that a negative answer would, considerably more specifically, require proper-class-many failures of the cov-versus-pp equality at countable-cofinality singular aleph-fixed points. We also show that the full question reduces to its countable-exponent instance. In particular the usual cov-versus-pp equality, even restricted to a small local class of singular cardinals, suffices for a positive answer. This conclusion requires no assumption that the common value is the successor cardinal.

## 1. The uniform small-parameter nondefinability lemma

Let phi(v,p) be any fixed set-theoretic formula. Choose a positive integer N such that phi is equivalent over ZFC to a Sigma_N formula. If kappa is C^(N)-weakly shrewd, then there is no p in H(kappa) such that phi(v,p) uniquely defines the ordinal kappa in V.

Proof. Suppose otherwise. Choose a cardinal theta in C^(N) sufficiently high above kappa, and a cardinal rho<kappa such that p is in H(rho). The existence of rho follows because C^(N)-weakly shrewd cardinals are weakly Mahlo (source Proposition 3.2 and the discussion following it), hence regular limit cardinals. Since theta is C^(N)-correct, H(theta)=V_theta satisfies phi(kappa,p). Apply source Lemma 3.3 with the parameter pair (p,rho). We obtain an elementary embedding

    j : X -> H(theta),  X prec H(theta_bar),  theta_bar in C^(N),
    kappa_bar+1 subset X, j|kappa_bar=id, j(kappa_bar)=kappa,

where kappa_bar<min(kappa,theta_bar), and (p,rho) belongs to the range of j. Its preimage rho_bar is below kappa_bar, since rho<kappa. Therefore rho_bar=rho. Its preimage p_bar is in H(rho) as computed in H(theta_bar).

Here is the reason that j fixes p_bar, even though we do not assume kappa_bar is strongly inaccessible. In X there is an enumeration of the transitive closure of {p_bar} by an ordinal of size less than rho. Because every ordinal below kappa_bar belongs to X and is fixed by j, the whole transitive closure is contained in X. The image enumeration enumerates the transitive closure of {j(p_bar)}. These enumerations show that the restriction of j to the transitive closures is a surjective membership isomorphism; by well-founded induction it is the identity. Thus p_bar=p. By elementarity phi(kappa_bar,p) holds in H(theta_bar), and Sigma_N-correctness implies it holds in V, contrary to uniqueness.

All applications below use only a finite list of fixed formulas. We may pick one integer N for all those formulas, for all eta and all cardinals kappa under consideration. We do **not** assert that every C^(1)-weakly shrewd cardinal has no definition by an arbitrarily complex formula. This argument is the ordinal-equals-kappa specialization of the reflection reasoning in source Lemma 4.3; it does not require the additional hypothesis of failing strong unfoldability.

## 2. Pseudopower cannot cross a sufficiently high weakly shrewd cardinal

Notation: pp(mu) is the ordinary pseudopower of a singular cardinal mu. For a cardinal xi with cf(mu)<=xi<mu, pp_xi(mu) is the supremum of cofinalities of ultraproducts of sets A of at most xi regular cardinals below mu, with ultrafilters containing no subset of A bounded in mu. In particular pp(mu)=pp_cf(mu)(mu). Let PP_xi(mu) be the regular cofinalities in this supremum.

We use Shelah's **Convexity Theorem**: PP_xi(mu) is an interval in the class of regular cardinals, with least element mu^+. See Saharon Shelah, *Cardinal arithmetic for skeptics*, Bulletin of the AMS 26(2) (1992), 197–210, Theorem 5.3 (primary [author archive PDF](https://shelah.logic.at/files/95288/400a.pdf#page=7)). In the notation just defined, if mu<lambda<pp_xi(mu) and lambda is regular, there is a set A of at most xi regular cardinals below mu and an ultrafilter on A with ultraproduct cofinality lambda. We need no stronger representation on the bounded ideal.

For a set A of regular cardinals, let pcf(A) be the set of cofinalities of the ultraproducts of A. The direct cardinality bound

    |pcf(A)| <= number of ultrafilters on A <= 2^(2^|A|)

does not assume the stronger open PCF cardinality conjecture. The operation pcf, the ordinary and fixed-exponent pseudopowers and the increasing enumeration of any set of ordinals are all definable by fixed first-order formulas of set theory. Take N sufficiently large for the small-parameter nondefinability lemma to apply to the following statements: "v=pp_xi(mu)" and "v is the i-th member (zero-based ordinal index) of the increasing enumeration of pcf(A)". The corresponding formulas are fixed, irrespective of the sizes of the input parameters.

**Lemma.** If kappa is C^(N)-weakly shrewd and 2^(2^eta)<kappa for an infinite cardinal eta, then pp_xi(mu)<kappa for every singular cardinal mu<kappa and every xi with cf(mu)<=xi<=eta and xi<mu.

Indeed, equality would define kappa from the parameter pair (mu,xi) in H(kappa). If pp_xi(mu)>kappa, then the convexity theorem applies because kappa is regular and mu<kappa. It gives A subset Reg intersect mu, |A|<=xi, with kappa in pcf(A). We may discard the bounded initial portion with cardinals <=xi, since the witnessing ultrafilter concentrates above xi; this makes A progressive if desired. Such A belongs to H(kappa), since its elements are below mu<kappa. Its pcf set has size at most 2^(2^eta)<kappa. In particular its order type has cardinality less than kappa and so is an ordinal strictly below the initial ordinal kappa. Let i<kappa be the unique ordinal index of kappa in its increasing enumeration. This defines kappa from (A,i) in H(kappa), again impossible.

This is a pointwise pcf conclusion in ZFC, not a use of any global cardinal-arithmetic hypothesis.

## 3. Any first exponent jump across kappa is a covering-pseudopower gap

Include the fixed formula defining cardinal exponentiation in the choice of N. Fix eta infinite, and let kappa be as in the lemma. Suppose delta_0<kappa and delta_0^eta>=kappa. Let delta be the least cardinal with delta^eta>=kappa. Then delta<kappa and:

1. delta>2^eta, since if delta<=2^eta then delta^eta<=2^eta<kappa.
2. For every cardinal nu<delta, nu^eta<delta. Otherwise delta<=nu^eta<kappa by minimality, and delta^eta<=(nu^eta)^eta=nu^eta<kappa, impossible.
3. delta is singular, with chi=cf(delta)<=eta. If cf(delta)>eta every function eta->delta is bounded, so delta^eta is the cardinality of a union of delta-many sets each of cardinality below kappa. Regularity of kappa and delta<kappa make that union smaller than kappa, a contradiction. Since delta>eta, cofinality at most eta means singularity.
4. delta^eta=delta^chi. To prove the nontrivial inequality, fix increasing cofinal nonzero cardinals (delta_i:i<chi) below delta. Code any function f:eta->delta by the function assigning to each t<eta the least i with f(t)<delta_i, together with the chi-tuple of functions g_i:eta->delta_i defined by g_i(t)=f(t) at the assigned i and g_i(t)=0 elsewhere. There are at most chi^eta<=2^eta<delta possibilities for the assignment and at most product_{i<chi} delta_i^eta <= delta^chi possibilities for the tuple, using (2). This bounds delta^eta by delta^chi; the reverse inequality is immediate.
5. In fact delta^eta>kappa, because equality would define kappa from (delta,eta), contrary to the nondefinability lemma.

Here cov(delta,delta,chi^+,2) denotes the minimum size of a family P of subsets of delta of size strictly below delta that contains each chi-element subset of delta in some member (equivalently, each subset of size at most chi). We have

    cov(delta,delta,chi^+,2) = delta^chi.

For completeness, |[delta]^chi|=delta^chi: each function chi->delta has its range contained in some chi-element subset, and there are at most chi^chi=2^chi<delta functions into a fixed such subset. On the other hand every B of size less than delta contains fewer than delta members of [delta]^chi by (2). Thus any covering family P must have |P|*delta >= delta^chi. Since delta^chi=delta^eta>kappa>delta, we get |P|>=delta^chi. Taking all chi-element subsets gives the reverse inequality.

Finally the lemma gives pp(delta)<kappa, since chi<=eta. In fact for every allowed xi between chi and eta the same lemma yields the stronger bound pp_xi(delta)<kappa. We conclude

    pp(delta) < kappa < cov(delta,delta,cf(delta)^+,2) = delta^cf(delta) = delta^eta.

This is the announced gap. In particular delta must be an aleph-fixed point: the non-fixed-point case of cov(delta,delta,cf(delta)^+,2)=pp(delta) is already a theorem of Shelah, summarized in [Sh:E12, Note 7.11](https://shelah.logic.at/files/155919/E12.pdf#page=22), with his reference to [She94g, 3.7(1)].

## 4. The first jump has countable cofinality

A further established PCF result removes all uncountable-cofinality first jumps. Shelah, *Cardinal Arithmetic*, Chapter II, Conclusion 5.7 (printed p. 94; [primary archive scan Sh:355, PDF p. 33](https://shelah.logic.at/files/94577/355.pdf#page=33)), states that if cf(lambda)>omega, lambda>2^theta, cf(lambda)<=theta, and there is no lambda_1<lambda with lambda<=lambda_1^theta, then

    lambda^theta
       = cov(lambda,lambda,cf(lambda)^+,cf(lambda))
       = pp_{Gamma(cf(lambda))}(lambda).

Here the Gamma(cf(lambda)) pseudopower uses ideals containing the bounded ideal that are cf(lambda)-complete, on cofinal sets of regular cardinals of size cf(lambda). Its value cannot exceed the ordinary pp(lambda). The scanned formula at Conclusion 5.7 explicitly includes the alternative for cf(lambda)>theta or some such lambda_1; neither alternative applies to our first jump delta.

Apply this with lambda=delta and theta=eta. If chi=cf(delta)>omega, all its hypotheses follow from Section 3(1)–(3). Consequently delta^eta<=pp(delta)<kappa, contradicting delta^eta>kappa. Therefore

    cf(delta)=omega,    delta^eta=delta^omega.

In particular every sufficiently high C^(N)-weakly shrewd cardinal kappa>2^(2^eta) satisfies the equivalence

    (for all delta<kappa, delta^eta<kappa)
       iff
    (for all delta<kappa, delta^omega<kappa).

The implication to the countable exponent is immediate for eta infinite. For the converse, if a first eta-exponent jump existed, the preceding argument gives a countable exponent jump at exactly that cardinal.

This uses the existing uncountable-cofinality pseudopower theorem, where the union parameter cf(delta) is indeed uncountable. It does not apply any cov-versus-pp theorem with a countable union parameter to the residual case.

## 5. Consequence for the original question

Assume Ord is essentially faint. Fix eta infinite and n>0. The source Theorem 3.5 yields a proper class of C^(N)-weakly shrewd cardinals for the fixed finite N above, increased if needed to be at least n. By source Proposition 3.2(1) these are all C^(n)-weakly shrewd. Therefore there are arbitrarily large such cardinals kappa>2^(2^eta).

If the conclusion of Question 7.1 fails for this n and eta, then every one of these high-complexity cardinals fails exponent closure. Section 3 then assigns to each of them a singular aleph-fixed point delta<kappa with cf(delta)<=eta and

    for all nu<delta, nu^eta<delta,
    pp(delta)<kappa<cov(delta,delta,cf(delta)^+,2).

By Section 4 they all have cofinality omega. Such delta must form a proper class: if they were bounded by some ordinal, then Replacement applied to delta -> delta^eta on this bounded set would bound all those larger kappa too, a contradiction.

The rigorously established reduction is to the unbounded-countable-exponent version: for every n there are arbitrarily large C^(n)-weakly shrewd cardinals closed under countable exponentiation. This *unbounded* version suffices for all eta, by the pointwise equivalence above. No equivalence between unboundedness and mere existence for eta=omega is asserted here without further argument. Conversely, the full Q7.1 implies this unbounded countable-exponent version: given any ordinal bound β and n, apply Q7.1 with an infinite cardinal η>β. The witness κ satisfies 2^η<κ (use δ=2), hence κ>β, and is closed under countable exponentiation. Thus these two schemes are equivalent.

Consequently, an affirmative answer to Question 7.1 follows already from either of the following local covering-cardinal assumptions, together with Ord being essentially faint:

* The class of singular cardinals delta of countable cofinality at which cov(delta,delta,omega_1,2) exceeds pp(delta) is bounded.
* More precisely, the class of countable-cofinality singular aleph-fixed points delta that satisfy nu^omega<delta for every nu<delta, but fail cov(delta,delta,omega_1,2)=pp(delta), is bounded. This single fixed-exponent hypothesis suffices for every eta.

Finite eta is immediate for any infinite regular limit kappa, by elementary cardinal arithmetic. The covering assumptions constrain only the equality of the covering number and the pseudopower; they impose no SCH value on the common cardinal.

## 6. Prior literature and what is not being claimed

The reflection and definability arguments use the machinery of Lücke's Lemmas 3.3/4.3 directly; the interval representation is explicitly credited to Shelah's Convexity Theorem. The new combination is the pointwise prohibition of pseudopowers crossing these weakly shrewd cardinals and the resulting necessity of proper-class-many genuine covering-pseudopower gaps for failure of Question 7.1. It improves the type of additional hypothesis used in the source's Corollary 6.8: here equality of two PCF invariants at the relevant first jumps suffices without requiring that either invariant be delta^+.

This is not an invocation of the general cov-versus-pp theorem beyond its known range. The distinction is emphasized in Todd Eisworth, *The Pseudopower Dichotomy*, [Theorem 1.5.1](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/pseudopower-dichotomy/F625A332CFCF3BEEAE39AA5A16E31178): the equality in its general four-parameter form is proved when the covering-union parameter sigma is uncountable; the extension to smaller sigma is a major open problem. Here the relevant parameter is 2, so that theorem cannot be silently applied. Shelah, Sh:E12 Note 7.11, gives an unconditional non-fixed-point result, which is all we use to delimit the remaining counterexamples.

More recent work by Eisworth, *Covering numbers and PCF theory*, [arXiv:2611.17157v1](https://arxiv.org/pdf/2611.17157) (November 2026), still states its ordinary cov-versus-pp equality with the uncountable regular union parameter (Theorem 1). It does not establish the missing fixed-point cases needed here.

The unconditional general Question 7.1 therefore remains open in this manuscript. The result narrows its possible failure to a proper-class phenomenon in the unresolved cov-versus-pp region of PCF theory, not merely a large failure of SCH.

Independent verification: the source's Lemma 3.3/Question 7.1, Shelah's Convexity Theorem (Sh:400a, Th. 5.3), the exact `=+` notation and non-fixed-point result (Sh:E12 Note 7.11), and the printed Conclusion 5.7 (Sh:355, scanned page 94) were checked. The latter explicitly assumes uncountable cofinality; this argument does not extend that equality to countable cofinality. Targeted searches for the source and the pseudopower/weakly-shrewd connection returned no matching answer, and the latest repository main had no corresponding result. This is bounded novelty verification and not a complete resolution of the original question.
