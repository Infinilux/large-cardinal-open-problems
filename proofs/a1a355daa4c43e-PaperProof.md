# Destruction of higher coherent families by forcing with distributive powers

## Source and exact statement

Jeffrey Bergfalk and Chris Lambie-Hanson, *The Cohomology of the Ordinals I: Basic Theory and Consistency Results*, [arXiv:1902.02736v2](https://arxiv.org/pdf/1902.02736v2#page=44), Question 4.2 (p.44). The question asks whether, given (n>1), a height-δ non-n-trivial n-coherent family must remain non-n-trivial after forcing with P if P×P preserves δ's cofinality to be at least ω_n. The paper is still listed as submitted on the [second author's research page](https://clambiehanson.github.io/papers.html). This note gives a negative answer in every dimension n≥2, and even with the stronger requirement that P and all its finite powers are <λ-distributive. In fact arbitrary products with supports of size <λ are <λ-distributive, where δ=λ remains regular. If one starts from GCH with |A|≤λ, each finite power is cardinal- and cofinality-preserving at *all* cardinals.

**Status:** complete relative-consistency counterexample on paper, not Lean formalization. No large-cardinal consistency assumption. This is not a claim that every ground-model n-coherent family can be destroyed this way. It establishes that the proposed preservation theorem is false, at every dimension and every regular height λ≥ℵ_n.

## Theorem

Let W be a ZFC universe, (2≤n<ω), A a nonzero abelian group in W, and λ≥ℵ_n a regular cardinal. Suppose W has an A-valued non-(n−1)-trivial (n−1)-coherent family on ω_{n−1}. There is a forcing extension V of W preserving all cardinalities and cofinalities ≤λ, in which there exist an A-valued non-n-trivial n-coherent family Φ on λ and a forcing P such that

1. P forces that Φ becomes n-trivial;
2. every product of copies of P with supports of size <λ is <λ-distributive;
3. consequently λ remains regular and ℵ_n is unchanged after P×P (indeed after each such product).

In particular, apply the theorem in W=L. Corollary 3.27 of the source gives the premise for every nonzero A in L, at the successor cardinal ω_{n−1}. Thus the negative answer is relatively consistent with bare ZFC, for each n≥2; for n=2 the needed premise is already the ZFC Corollary 2.20. If it is desired to start in an arbitrary W rather than L, Theorem 2.34 supplies an appropriate coefficient group A at ω_{n−1}; alternatively choose a finite succession of generic coherent-family forcings as at the end of Lemma 3.31.

## 1. Definitions and a successor-segment extension lemma

For an ordinal η and integer r≥1, a family of degree r here means an indexed collection f=(f_b : min(b)→A : b∈[η]^r), where the r-element sets are written as increasing tuples. Write b^i for the tuple obtained by deleting entry i. Define

  (df)_b = sum_{i=0}^{r} (−1)^i f_{b^i}|min(b),

for b∈[η]^{r+1}. A family is r-coherent iff each (df)_b has finite support, and it is r-trivial iff there is a family h of degree r−1 with f_b=^*(dh)_b for all b, meaning equality except on finitely many arguments. For r=1, the degree-zero primitive is a single function h:η→A, with (dh)_{(α)}=h|α. This is the exact convention of the source (Definition 2.24 and the discussion in §2.5); restrictions to the smallest ordinal in a tuple are implicit there. The identity d²=0 holds by pairing the two orders of deletion of distinct entries, and the restriction maps commute. Each finite sum of restricted finite-support functions has finite support.

**Cone lemma.** Every coherent family of degree r on a successor segment η=m+1 has a primitive modulo finite support. For r=1 use h=f_{(m)} extended arbitrarily to m+1. For r≥2 put
  h_a=(−1)^{r−1} f_{a⌢(m)}
when a∈[m]^{r−1}, and put h_a=0 when m∈a. If b∈[m]^r, the coherence equation at b⌢(m) gives (dh)_b=^*f_b. If m∈b, every term in (dh)_b except the one deleting m is zero, and its two signs cancel, giving equality. This also proves the successor case of the source's Claim 2.32.

Now let Φ be an n-coherent family on η'=m'+1, and let t_0 be a specified *literal* family trivializing its restriction to η=m+1≤η'. Then there exists a trivializer t_1 of Φ on η' which agrees literally with t_0 on every old tuple. Indeed, take any trivializer w of Φ on η' from the cone lemma. On η, t_0−w is an (n−1)-coherent family c. Use the cone lemma for c, writing c=^*dh, where h has degree n−2 (a single function when n=2). Extend h by zero to higher tuples, or by zero on extra arguments if n=2; call the extension h'. The old family e=c−dh is pointwise finitely supported. Extend e by zero at new tuples to e', and put c'=dh'+e'. Then c' is (n−1)-coherent since d²=0 and de' is pointwise finitely supported, and c' agrees exactly with c on all old tuples. Therefore t_1=w+c' trivializes Φ and end-extends t_0 exactly. The use of the last vertex m is why we insist on successor segments.

## 2. The two-stage construction

Use the source's forcing S=P(n,λ,A) (Definition 3.29, p.35): conditions p are n-coherent families on δ_p+1 for δ_p<λ, ordered by literal end extension, with height retained as part of the condition. Its height sets are dense and S is λ-strategically closed (Lemma 3.30), hence does not add sequences of ground elements of length <λ. If G⊂S is generic, put V=W[G] and Φ=⋃G. By the assumed lower-dimensional family and Lemma 3.31 (pp.36–37), Φ is non-n-trivial in V. S preserves all cardinalities and cofinalities ≤λ.

In V, define P=P^+(Φ) as follows. A condition t consists of a height δ_t<λ and a degree-(n−1) family t on the **successor** segment δ_t+1 such that
  (dt)_b=^*Φ_b,     b∈[δ_t+1]^n.
The order is literal end extension, with nondecreasing height. The cone lemma gives some condition at each height, and its exact extension lemma shows every condition can be extended to every larger height below λ. Thus a P-generic filter H gives a full trivializer Ψ=⋃H of the original Φ. The forcing is nontrivial because Φ had no such trivializer.

This uses a successor-height variation of the source's Definition 3.35; we do not assume density or extendibility of arbitrary limit-height partial trivializations. The proof below is independent of Lemma 3.36's unrestricted trivializing-poset claim.

**Dense closed presentation:** S*Ṗ has a dense <λ-closed suborder U in W. The elements are pairs (p,č t) with t a W-family on precisely δ_p+1 and dt=^*p pointwise. The second component is the check name for t. This pair is a legal iteration condition, since p fixes Φ on that segment.

*Density.* Given any iteration condition (p_0,ṫ_0), strengthen p_0 to decide ṫ_0 as a W-object t_0, including its height. This is justified by <λ-distributivity of S: after deciding its height, the entire bounded family can be flattened into an A-valued sequence indexed by all pairs (a,ξ), a∈[δ_{t_0}+1]^{n−1}, ξ<min(a). This fixed ground index set has size <λ. Such a sequence is already in W, and a further condition decides it as a particular W sequence. Next extend p to have δ_p≥δ_{t_0}, using the density of the height sets. Since p forces that t_0 is a trivializer, dt_0=^*p on the old segment (finite support of a fixed function is absolute). Apply the literal extension lemma in §1 to the n-coherent family p on δ_p+1 to obtain t there, trivializing p and exactly extending t_0. This gives (p,č t)∈U below the original condition.

*Closure.* Suppose ((p_i,č t_i):i<ε) is a descending chain in U of nonzero length ε<λ. If the supremum of its heights is attained, the chain is eventually constant: an end extension at the same height fixes the full data, and a forced comparison of two check names for such conditions is absolute. Otherwise δ*=sup_i δ_{p_i}<λ is a limit. Let p_∞=⋃_i p_i and t_∞=⋃_i t_i. These are literal families on δ*, and dt_∞=^*p_∞; any individual finite tuple lies in a common old segment. Extend t_∞ to t* on δ*+1 by taking the zero function on all new tuples containing δ*. Define p* on δ*+1 as follows:
  p*_b = p_∞,b       if b∈[δ*]^n;
  p*_b = (dt*)_b     otherwise.
Then p*=^*dt* on every tuple, so dp* has finite support at every (n+1)-tuple, by d²=0. Hence p* is n-coherent and (p*,č t*)∈U is a common lower bound. This closes U.

Since S*P has a dense <λ-closed suborder in W, it adds no sequences of W ordinals of length <λ. It follows that P adds no such sequences over V, because V is intermediate between W and W[G*H]; arbitrary sequences of elements of a V-set can be coded by ordinals via a V wellorder. Thus P is <λ-distributive over V (in ZFC the no-new-ordinal-sequences formulation is equivalent to the corresponding dense-open formulation). In particular all cardinalities and cofinalities ≤λ are preserved.

## 3. The translation isomorphism in the first extension

Work in V[H] with Ψ=⋃H the full trivializer. There is an isomorphism from the *old* poset P^V to the source's P(n−1,λ,A) as computed in V[H]. It preserves heights and sends
  t ↦ c(t)=t−(Ψ|(δ_t+1)).
Because dt and dΨ are both equal modulo finite error to the same Φ on that segment, dc(t)=^*0. Thus c(t) is (n−1)-coherent. Conversely if c is an arbitrary coherent family in P(n−1,λ,A) of V[H], form t=c+Ψ|(δ_c+1). Then dt=^*Φ and t is a valid successor-height trivializing family. We must verify it is in V, not just V[H]. Its array of A-values has the same <λ-sized indexing set of pairs as in §2, which is in V. As P adds no <λ sequences, the entire array, including its ordinal height, belongs to V. The pointwise assertion dt=^*Φ on that bounded segment is absolute (all values and the same finite tuples are involved); hence t is indeed a condition of P^V. Translation and addition are mutually inverse and preserve literal end-extension order. In particular this really is an isomorphism onto the poset of **all** successor-height coherent families, not merely a subposet of ground conditions which would require a separate dense argument.

For the second generic copy of P, Lemma 3.30 of the source now applies in V[H] with dimension n−1≥1. The cardinals ≤λ have been preserved, so λ≥ℵ_{n−1} still holds. Hence the second generic forcing is λ-strategically closed, thereby adds no short ordinal sequences. This proves P×P is <λ-distributive in V, and in particular keeps λ regular.

## 4. All powers

For any nonempty V-set J, let P_J be the old product of copies of P with supports of cardinality <λ. Both P and P(n−1,λ,A) have a natural top (the unique height-zero family). Fix j_0∈J and factor P_J in V as
  P × (P_{J\{j_0}}).
In V[H] the ground product in the second factor is exactly the <λ-support product of the same old poset, now computed in V[H]: every support is a <λ-sized subset of the fixed V-set J, and a support/condition list of that length is in V by the no-new-short-sequences result. Cardinalities <λ are preserved. Apply the isomorphism from §3 in each coordinate. It maps tops to tops and hence does not change supports. The second factor is isomorphic in V[H] to the <λ-support product over J\{j_0} of P(n−1,λ,A).

Such products are λ-strategically closed. For completeness, use the factor winning strategies provided by Lemma 3.30. Before each even move in the λ game, the union of active supports in the preceding play has size <λ by regularity. In each active coordinate follow a factor strategy, beginning the coordinate's local play when the opponent first makes its coordinate nontrivial (with the local play's initial top and that first odd move); keep inactive coordinates at top. Subsequent stages of a coordinate's tail play have the corresponding parity, with global limit stages local limits. Earlier idle stages do not count as plays in that coordinate. At a limit stage each active coordinate has a local strategy response extending its previous moves. Putting all responses together gives a legal condition of support <λ. This supplies a product winning strategy and hence <λ-distributivity. Therefore P_J is <λ-distributive for every J, since the first factor is <λ-distributive and so is the remaining factor. The empty product is trivial.

For the additional cardinal-preservation assertion about finite powers, take W=L (or assume GCH), |A|≤λ. Then λ^{<λ}=λ in W, |S|=λ and S preserves all cardinals/cofinalities (by <λ distributivity and the λ^+-cc). In V the same cardinal arithmetic still holds because no new functions of length <λ into λ are added. Each condition of P is coded by <λ elements of a λ-sized set, so |P|≤λ. Every nonzero finite product has size ≤λ and hence λ^+-cc. Together with its <λ-distributivity, this gives preservation of all cardinals and cofinalities. The product theorem itself does not require GCH or small A.

The claims prove the theorem. Taking δ=λ gives the negative answer to original Q4.2. The explicit strong counterexample is distinct from dimension one: for n=1 the original Lemma 3.10 already proves that square-cofinality preservation prevents destruction of nontrivial coherence, and the translation argument would then land in dimension zero, where Lemma 3.30 is not available.

## Prior work and search limitations

- Credit Bergfalk–Lambie-Hanson, arXiv:1902.02736v2, Definitions 3.29, 3.35 (forcings adding/removing coherence), Lemmas 3.30, 3.31 (strategic closure and generic nontriviality) and Corollary 3.27 for the initial model; Claim 2.32 also proves successor-height cone triviality. The new argument is the successor-height exact extension variant, dense closed alignment, and the product-translation proof. Their Q4.2 itself is on p.44, and the paper's Lemma 3.10 is exactly the positive dimension-one result. We do not need the unrestricted trivializing forcing and do not claim to refute any theorem about that unmodified poset.
- Lambie-Hanson and Pedro Marun, *Higher walks and squares*, [arXiv:2512.08633](https://arxiv.org/abs/2512.08633), Fact 5.7 near its end (also [author PDF pp.40–41](https://pedromarun.github.io/files/higher_walks_clean.pdf#page=40)), attributes to forthcoming Bergfalk–Lambie-Hanson–Zhang work the fact that under 2^{ℵ_k}=ℵ_{k+1}, an arbitrary integer-valued coherent (k+2)-family at ω_{k+2} is trivialized by some cardinal-preserving forcing. This is a related and in other respects stronger known *single-forcing* result, and must be credited. It does not establish the square-preservation or all-product condition in Q4.2. Bergfalk's 2026 [Winter School lecture III](https://www.winterschool.eu/files/1541-The_cohomology_of_the_ordinals_III.pdf) likewise discusses fragility and remarks that behavior under iterations was unclear. The forthcoming manuscript itself was not located as a public full text, so unreported overlaps are possible. The result here is specifically about generic coherent families and product cofinality preservation, not arbitrary-family universal destruction.
- Exact-term web searches of arXiv, author pages, subsequent papers, Hexagon and WRS public indices found no identified prior proof of Q4.2 with square or all-product distributivity. GitHub code searches for Bergfalk and 'Cohomology of the Ordinals' in Infinilux/xiaoti-kuangzuo returned zero on the default branch. Hexagon public front page and API documentation loaded, but direct live query endpoints for Bergfalk, 1902.02736 and coherent families were inaccessible via web tool; no exhaustive priority claim. Direct WRS public pages not accessible in this pass. No human peer review or Lean verification.


Status: AI-assisted paper-proof candidate, internally checked against the original source and its exact forcing definitions. Not Lean-verified or peer-reviewed.
