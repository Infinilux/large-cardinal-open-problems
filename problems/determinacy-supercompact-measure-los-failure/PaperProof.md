# Łoś's theorem can fail for a supercompactness measure under AD⁺

**Source:** William Chan, Stephen Jackson and Nam Trang, *∞-Borel codes in natural models of AD⁺*, January 2024 title date, [current author-hosted version, Question 8.1(ii), p. 27](https://williamchan-math.github.io/papers/infty_borel_codes_natural_models.pdf#page=27). The [earlier version, Question 6.1(ii), pp. 29–30](https://sites.math.unt.edu/~ntrang/BorelCodes_10.pdf#page=30) has the same question. It asks whether AD⁺ guarantees Łoś's theorem for all ultraproducts of transitive ZF⁻ models indexed by P_{ω₁}(X) modulo a supercompactness measure. Here supercompactness measures are countably complete, fine and normal ultrafilters.

**Answer:** negative, relative to the consistency of ω² Woodin cardinals. Indeed the index base can be X=R, the supercompactness measure can be the unique normal fine measure on P_{ω₁}(R), all factors can be one and the same transitive set model of ZF⁻, and the ambient determinacy model can satisfy full DC as well as AD⁺.

The obstruction is that the proposed Łoś theorem would uniformize arbitrary total relations on the reals. Some natural AD⁺ models with a fine normal measure do not satisfy this uniformization principle.

## 1. A uniformization consequence of Łoś's theorem

Work in any ZF universe V with AC_ω(R). Identify R with ω^ω (the binary-real convention works identically). Let I=P_{ω₁}(R) denote the set of countable subsets of R and let μ be a fine, countably complete ultrafilter on I. Let A⊆R×R be a total relation.

Suppose there is a transitive **set** M satisfying ZF⁻ (without Power Set, with Collection), with R,A∈M, containing every real of V. We claim:

**Lemma.** If the constant-factor ultraproduct M^I/μ satisfies Łoś's theorem, then A has a uniformizing function in V.

**Proof.** Every countable subset σ of R belongs to M. In fact σ has a real code for a finite or countably infinite enumeration. That code is in M and its decoding, including the set of entries, is a basic recursive operation on ω available in transitive ZF⁻ and absolute between M and V.

More generally, for every σ∈I there is a function f_σ in M with domain σ such that (x,f_σ(x))∈A for all x∈σ. To see this for any individual σ, take an enumeration of σ in V and use AC_ω(R) to choose a witness from the A-section of each enumerated real. By keeping the first occurrence of each real we obtain a function. Its graph is countable and has a real code listing the ordered pairs of input and output reals. Such a code lies in M, and decoding it inside M yields the genuine f_σ. The empty and finite cases are immediate. All statements expressing that this function has domain σ and chooses A-witnesses are absolute to M. We have not simultaneously chosen one such function for every σ.

Let d:I→M be the identity function d(σ)=σ, and let c_A be the constant function with value A. Write
\[
 \varphi(f,s,A)\equiv
 \text{“}f\text{ is a function of domain }s
          \text{ and }(x,f(x))\in A\text{ for all }x\in s\text{”.}
\]
For every σ∈I, M⊨∃f\,\varphi(f,d(σ),A). By Łoś the ultraproduct satisfies
\[
 M^I/\mu\models\exists f\,\varphi(f,[d]_\mu,[c_A]_\mu).
\]
Select a function F:I→M representing one such witness. Applying Łoś to \varphi itself gives a set
\[
 D=\{\sigma\in I:M\models\varphi(F(\sigma),\sigma,A)\}\in\mu.
\]
Transitivity of M means F(σ) is a genuine local uniformizing function on σ whenever σ∈D.

We show that F already yields a uniformization on all of R. Fix x∈R. Fineness gives
\[
 D_x=D\cap\{\sigma:x\in\sigma\}\in\mu.
\]
For each n<ω the measurable sets
\[
 D_{x,n,k}=\{\sigma\in D_x:F(\sigma)(x)(n)=k\},
       \qquad k<\omega,
\]
partition D_x. As μ is a countably complete ultrafilter, exactly one of them has measure one. Define y_x(n) as that unique k. This is a definition, not a choice from arbitrary sets. Countable completeness gives
\[
 E_x=\bigcap_{n<\omega}D_{x,n,y_x(n)}\in\mu.
\]
In particular E_x is nonempty. For any σ∈E_x we have F(σ)(x)=y_x and therefore (x,y_x)∈A. Replacement now yields the function x↦y_x on all of R, uniformizing A. ∎

This shows that the proposed Łoś principle for even one constant transitive model containing a given relation has strong global choice consequences. The proof uses no normality, only fineness and countable completeness of μ. We will nonetheless use a genuinely normal supercompactness measure in the counterexample.

## 2. A total relation without uniformization in a natural AD⁺ model

We use known theorems of Woodin as presented by Nam Trang, *Structure theory of L(R, μ) and its applications*, Journal of Symbolic Logic 80(1), 2015, 29–55, [DOI 10.1017/jsl.2014.65](https://doi.org/10.1017/jsl.2014.65) ([author's PDF, Theorems 1.1–1.2, Lemmas 2.2 and 2.4](https://www.math.uci.edu/~ntrang/StructureLRmu.pdf)). The derived-model direction of Theorem 1.1, specifically Lemmas 2.2 and 2.4, produces from ZFC with ω² Woodin cardinals a set-forcing extension W satisfying ZFC with an inner model
\[
 V=L(\mathbb R^*,F^*)\models
     \mathrm{ZF}+\mathrm{DC}+\mathrm{AD}^+
             +\text{“there is a normal fine measure on }P_{\omega_1}(\mathbb R)\text{”.}
\]
More explicitly W is the Lévy-collapse extension used for the symmetric reals R*, F* is its tail filter predicate, and the trace of F* as the measure μ in the inner model V satisfies the displayed fine normal measure assertion. The relative construction using the predicate and using its internal measure trace agrees stage by stage, so V=L(R,μ), where R is V's full set of reals. The measure is countably complete. This also follows directly from fine normal ultrafilterhood as follows if one uses Trang's set-valued normality formulation. Fix distinct reals (r_n:n<ω) and a function taking each r_n to r_{n+1}. Normality and fineness imply that μ-almost every σ is closed under that function: otherwise on a measure-one set the nonempty regressive set of witnesses to nonclosure would pick a fixed x∈σ with the function-value outside σ, contradicting fineness. Together with fineness at r_0 this gives a measure-one set of σ containing every r_n. For a sequence (B_n:n<ω) of measure-one sets, if the complement of their intersection had measure one, normality applied on such σ to the regressive singleton containing the first r_n with σ∉B_n would give a fixed n with μ(I\B_n)=1, contradiction. Thus μ is indeed a countably complete, fine, normal ultrafilter.

By Trang's Theorem 1.2(2), the normal fine measure on P_{ω₁}(R) is unique in this inner model. Consequently μ is ordinal definable there (indeed definable without parameters). In the relative constructible universe V=L(R,μ), every set is ordinal definable with the parameter μ and a real: at the base, elements of the transitive closure of R are definable using a real and ordinal parameters; at a successor stage definitions use finitely many previous-stage elements, whose real parameters can be combined into one real, together with the ordinal coding the stage and the fixed predicate μ. The limit-stage assertion is immediate. This is induction on the relative hierarchy, which is uniformly definable from R and μ; the set of all reals R itself is definable without parameters. Because μ is uniquely definable in V, the μ parameter can be eliminated. Hence **every set in V is ordinal definable from a real**.

From now on take the inner model V as the ambient universe for the counterexample. For x∈R let OD_x be the sets ordinal definable from x, computed in V by the usual first-order definition using rank-level satisfaction. Consider the total real relation
\[
 A=\{(x,y)\in\mathbb R\times\mathbb R:y\notin\mathrm{OD}_x\}.
\]
It is a set of V by Separation. Each OD_x∩R is well-orderable via canonical ordinal-definition codes. By AD the reals admit no well-ordering, so every x has a y outside OD_x. This proves totality. On the other hand, no function F uniformizes A in V: by the preceding paragraph F∈OD_{x_0} for some real x_0, so evaluation at x_0 gives F(x_0)∈OD_{x_0}, whereas a uniformizing function would require F(x_0)∉OD_{x_0}. This contradiction proves the claimed failure.

## 3. Building the required transitive ZF⁻ factor as a set

We verify the set-model requirement in the original question explicitly; reflection of an entire ZF⁻ schema inside an arbitrary choiceless universe is not being assumed.

Recall the ZFC outer universe W supplied by Trang's construction. The inner V is transitive and has all ordinals of W. Work temporarily in W. Let
\[
 B=\operatorname{TC}(\{\mathbb R,A,\omega\})
\]
be the transitive closure containing the displayed sets as elements. Here R and A are the actual sets of the inner V; they need not be the full reals or all real relations of W. Choose an uncountable regular cardinal γ in W with |B|^W<γ. Let M=L_γ(B) denote the hierarchy over the fixed transitive base B, starting with B, taking definable subsets at successor stages, and unions at limit stages. This is an actual set. For every ξ<γ the stage L_ξ(B) is transitive and has W-cardinality <γ: the base has size <γ, the cardinality of the next definability stage is at most the maximum of ℵ₀ and the size of its domain, and regularity of γ bounds the unions at limits below γ. In particular every given a∈M has W-cardinality <γ.

We prove that M satisfies ZF⁻ with Collection. Extensionality and Foundation follow from transitivity; Empty Set, Pairing, Union and Infinity follow from the definable-subset construction and the base containing ω. For Separation fix a first-order formula ψ, a set a∈M, and its parameters in M. Inside W choose an initial level L_η(B) containing a and all its parameters and reflecting ψ together with its relevant subformulas for tuples of elements of that level. The usual finite-formula Tarski–Vaught construction works here: start with a sufficiently high stage below γ, and at step n consider each existential subformula and every tuple from the current stage for which the existential statement is true in the set M. There are <γ such tuples. Using Choice in W, choose witnesses in M and bound their construction stages strictly below γ by regularity. Iterate these extensions ω times and take their supremum, still below the uncountable regular γ. The Tarski–Vaught induction gives the desired agreement for the finite list of formulas. Hence
\[
 \{x\in a:M\models\psi(x,\text{parameters})\}
\]
is definable over L_η(B) and belongs to the next stage, and thus to M.

For Collection, suppose M⊨∀x∈a∃y\,ψ(x,y,parameters). In W choose one such y∈M for each x∈a, possible because a is a set in W. There are <γ witnesses, whose construction ranks are bounded below γ. Some fixed level L_η(B) therefore contains a witness for each x. This whole level belongs to L_{η+1}(B), as the definable subset of itself given by the tautological formula, so it is a collecting set in M. Replacement follows from Collection and Separation in the usual way. This argument is uniform for formulas and proves every instance of these schemes. Power Set is not claimed.

Finally all these objects may be used inside V. The ordinal γ belongs to V, as do R,A and the fixed transitive base B; the relative constructible hierarchy over B is absolute between the transitive models V and W by recursion on γ and absoluteness of definability over fixed set structures. Hence M is the same set computed in V and belongs to V. Set satisfaction is absolute, so V too sees that M is a transitive set model of ZF⁻. Its base includes R and A as elements and therefore all reals of V. This proves all hypotheses of the lemma in §1 using only a set model.

## 4. The counterexample and its scope

Return wholly to V, which satisfies AD⁺+DC. Let X=R, I=P_{ω₁}(R), and take its unique countably complete fine normal measure μ as above. Set M_σ=M for every σ∈I, using the transitive set model constructed in §3. This is a legitimate constant family in V.

If Łoś's theorem held for \prod_{σ∈I} M_σ/μ, the lemma in §1 would yield a uniformizing function for the total relation A. Section 2 proves that no such function exists. Therefore Łoś's theorem fails for this ultraproduct in the AD⁺ universe V.

This is a relative-consistency counterexample from the hypothesis of ω² Woodin cardinals, using the standard derived-model and uniqueness theorems explicitly cited in §2. No stronger determinacy axiom, failure of DC, ill-founded ultrapower, multiple competing measures, or arbitrary X beyond R is required. In fact, because V satisfies DC and μ is countably complete, the ultrapower is well-founded: an externally descending countable sequence would have countably many representatives by DC, whose membership comparisons hold on a countable intersection of μ-large sets, contradicting Foundation in the transitive factors. The failure is logical (existential witness selection), not a failure of well-foundedness.

Thus this answers precisely Question 8.1(ii) negatively (equivalently the earlier Question 6.1(ii)). It does not resolve the separate questions 8.1(i) or 8.1(iii).

## Independent audit and prior-work scope

The latest available author manuscript (the paper is listed as submitted on the author's site; no DOI for that manuscript was located) states Question 8.1(ii) at p. 27. The earlier Q6.1(ii) is the same question. An independent mathematical reviewer checked Trang's derived-model existence, internal uniqueness of the measure, the OD-from-real construction, the finite-formula reflection and Collection for the set model M, real-coded local choices, fine countable-measure averaging, and well-foundedness under DC. The argument passed the review. Targeted literature searches and direct Hexagon searches for the manuscript title, supercompact measure Łoś ultraproduct, and Chan Jackson Trang Łoś theorem found no matching answer; related prior works discuss failures of Łoś's theorem in general ZF, not this AD⁺ counterexample. The check is bounded, and does not certify absolute novelty. This is a complete candidate relative-consistency negative answer to the indicated subquestion, not peer-reviewed or Lean-verified.
