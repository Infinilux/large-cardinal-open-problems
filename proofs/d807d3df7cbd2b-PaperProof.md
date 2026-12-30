# Strong compactness descends to the ultrafilter-definable ground

> **Priority correction (30 December 2026): known result, not a new solution.** Gabriel Goldberg, [*The uniqueness of elementary embeddings*, arXiv:2103.13961](https://arxiv.org/abs/2103.13961), author manuscript dated 3 March 2024, [JSL DOI 10.1017/jsl.2024.60](https://doi.org/10.1017/jsl.2024.60), §4.1 Proposition 4.3 and Theorem 4.14 ([author's PDF, pp. 12–13](https://math.berkeley.edu/~goldberg/Papers/UniquenessOfElementaryEmbeddings.pdf#page=13)), already proves the \(\kappa\)-approximation and cover properties of \(\mathrm{HCD}(\kappa)=\kappa\text{-HOD}\) from strong compactness. Its proof explicitly extracts the same stationary-reflection envelope and obtains, for every \(\lambda\geq\kappa\), a fine \(\kappa\)-complete ultrafilter concentrating on \(\mathrm{HCD}(\kappa)\). The amenability/trace argument in §2 below gives the internal measure, so Q8.3 and the weak extender conclusion follow from Goldberg's prior work. The earlier priority search in §7 was incomplete. Keep the exposition below as a reproduction and clarification of the known proof; **exclude this entry from counts of novel solved questions**.

**Problem:** Gabriel Goldberg, *Some combinatorial properties of Ultimate L and V*, arXiv:2007.04812v1 (9 July 2020), Question 8.3 (Section 8, paper p. 32; PDF page 32/33). The source asks whether a strongly compact cardinal κ of V is strongly compact in κ-HOD.

**Result:** Affirmative answer in ZFC, conditional on strong compactness alone, with no further large-cardinal assumption. More strongly, κ-HOD is a weak extender model for the strong compactness of κ in the sense of Goldberg's Definition 3.14; it is also a κ-pseudoground. This is an AI-assisted candidate paper proof, not a formal verification or independent peer review.

**Sources and attribution.**
- [Goldberg, *Some combinatorial properties of Ultimate L and V*, arXiv:2007.04812v1](https://arxiv.org/pdf/2007.04812v1), Definition 7.3, Theorems 7.4 and 7.8, Question 8.3, Definition 3.14 and Theorem 3.17.
- [Goldberg, *Strongly compact cardinals and ordinal definability*, arXiv:2107.00513](https://arxiv.org/pdf/2107.00513), Proposition 2.3, in particular its second case (the stationary-partition/strongly compact embedding argument). See also the Solovay-theorem argument for supercompactness in Theorem 7.11 of the first paper. Stationary extraction itself is classical and is not claimed as new. The point here is that the entire partition is definable from a κ-complete ordinal ultrafilter, and that the ground theorem ensures arbitrarily large stationary partitions; the extraction therefore lands in the ultrafilter-definable ground without requiring normality.

## 1. Setup and known inputs

Work in ZFC. Let κ be strongly compact in V. For an inner model W and its cardinal ν, write ν-HOD^W for the inner model whose sets and their transitive closures are W-ordinal-definable from a W-ν-complete ultrafilter over an ordinal. Set N = κ-HOD^V.

This is precisely Goldberg's Definition 7.3: x is κ-OD if x belongs to OD_U for some κ-complete ultrafilter U over an ordinal. Thus finitely many ordinal parameters are allowed in addition to one such ultrafilter. Membership in N is first-order definable from κ (using the ordinary first-order definition of ordinal definability). All ordinals belong to N. A set of ordinals that is κ-OD is automatically in N.

By Goldberg's Theorem 7.4, N satisfies ZFC. By Theorem 7.8, N is a ground: there exist a set forcing P in N and an N-generic filter G such that V=N[G]. Only the existence of this set forcing is used, not its size bound.

For a set X in a transitive ZFC model W, P_κ^W(X) denotes the collection of its W-subsets of W-cardinality less than κ. Since κ is a cardinal in V, it is a cardinal in N as well. For any ordinal λ,

P_κ^N(λ) = P_κ^V(λ) ∩ N.                              (1)

Indeed, if a belongs to the right side and N computes |a|=γ, its N-bijection with γ exists in V, and γ≥κ would imply |a|^V≥κ. The other inclusion is immediate. The same observation applies to M and (j(κ))-HOD^M below.

We use the standard fine-ultrafilter characterization of strong compactness: for each ordinal θ≥κ there is a κ-complete fine V-ultrafilter on P_κ^V(θ). Its well-founded ultrapower j:V→M has critical point κ, M is a transitive inner model of ZFC, and the seed [id] is an M-set of M-cardinality less than j(κ) containing j[θ]. Square brackets on the argument of an embedding denote its pointwise image.

## 2. All κ-complete ultrafilter traces on N-sets belong to N

**Lemma 1.** If X belongs to N and U is a V-κ-complete ultrafilter on X, then U∩N belongs to N.

**Proof.** By choice in N, fix an N-bijection e:γ→X for an ordinal γ (the empty-set case has no proper ultrafilter). Pull U back to γ:

D = {a⊆γ : e[a]∈U}.

The pullback is a V-κ-complete ultrafilter on an ordinal. The set D∩N is κ-OD directly from D and the ordinal κ, because N itself is definable from κ. Every member of D∩N already belongs to N. Therefore D∩N is hereditarily κ-OD, so D∩N∈N. Working in N with e and D∩N gives

U∩N = {e[a] : a∈D∩N}∈N.

For the equality, if Y∈U∩N then e^{-1}[Y] is an N-subset of γ and belongs to D; the reverse inclusion is immediate. This does not assume U itself belongs to N. □

## 3. Arbitrarily many disjoint V-stationary sets can be put together inside N

Fix an arbitrary ordinal λ≥κ. Choose a V-regular cardinal θ strictly above λ and the N-cardinality of the set forcing P with V=N[G]. Regularity and cardinality of θ are downward absolute to N: an N-cofinal sequence or N-bijection witnessing their failure would still exist in V. Thus θ is regular in N and P is θ-c.c. there.

By stationary splitting in ZFC, applied in N to the stationary set of ordinals of N-cofinality ω below θ, choose a single sequence

S = ⟨S_α : α<λ⟩ ∈ N

whose entries are pairwise disjoint N-stationary subsets of (S^θ_ω)^N. Only λ disjoint pieces, not a partition covering the whole stationary set, are needed.

Every S_α remains V-stationary. For completeness, given p in P forcing that a name C is club in θ, for each ξ<θ choose in N a maximal antichain below p deciding a point of C above ξ. Since each such antichain has size less than θ and θ is N-regular, choose b(ξ)<θ strictly bounding all the points decided by the antichain. The set of nonzero limit δ<θ with b[δ]⊆δ is a club D in N. For each δ∈D, p forces C∩δ unbounded in δ, hence δ∈C. Thus p forces D⊆C, so every ground stationary subset of θ meets C. Also, an ordinal of N-cofinality ω still has V-cofinality ω, since a ground cofinal ω-sequence remains cofinal and the ordinal is a nonzero limit. Therefore

S_α ⊆ S^θ_ω in V (α<λ).                               (2)

The sequence S, not merely its individual terms, lies in N and hence is κ-OD in V with one κ-complete ordinal-ultrafilter parameter and finitely many ordinal parameters. This distinction is essential.

## 4. Extract one small set in the shifted ultrafilter-definable model

Take a κ-complete fine ultrafilter on P_κ^V(θ), and let j:V→M be its well-founded ultrapower, as above. Set

N* = (j(κ))-HOD^M,
d = sup(j[θ]),
⟨T_β : β<j(λ)⟩ = j(S).

The class N* is the interpretation in M of the first-order class definition of N with parameter j(κ). If A=P_κ^N(λ), then

j(A) = P_{j(κ)}^{N*}(j(λ)).

This is by elementarity applied to the first-order definition of A from κ and λ. It does not identify N* with j[N], or require closure under long sequences.

The sequence j(S) is j(κ)-OD in M, by elementarity of the defining formula for S. The image of the allowed parameter ultrafilter is a j(κ)-complete ultrafilter on an ordinal as computed in M, just as required by the definition of N*.

The ordinal d belongs to M. An M-set B contains j[θ] and satisfies |B|^M<j(κ), namely the fine ultrapower seed. Since j[θ] has no largest element, B∩d is cofinal in d. Thus M computes cf(d)<j(κ), and in M choose a club C⊆d of M-cardinality less than j(κ).

Define in M

s = {β<j(λ) : M models that T_β∩d is stationary in d}.  (3)

We claim that j[λ]⊆s, |s|^M<j(κ), and s∈N*.

**First:** Fix α<λ and any club C' of d belonging to M. Closedness and unboundedness of C' in the ordinal d are absolute to V. In V define a continuous strictly increasing cofinal map f:θ→d by f(0)=j(0), f(ξ+1)=j(ξ+1), and f(ξ)=sup_{ζ<ξ} j(ζ) at nonzero limit ξ. For ξ∈S_α we have f(ξ)=j(ξ) by (2), since j is continuous at V-cofinality ω<κ. As cf^V(d)=θ>ω, any two clubs of d have cofinal intersection; in particular the closed cofinal range of f meets C' in a closed cofinal set. It follows that f^{-1}[C'] is club in θ. By V-stationarity of S_α there is ξ∈S_α with j(ξ)∈C'. Also j(ξ)∈j(S_α)=T_{j(α)}. Thus T_{j(α)}∩d meets every club of d in M, proving j(α)∈s.

**Second:** The T_β are pairwise disjoint in M. For every β∈s the stationary set T_β∩d meets the fixed club C. Hence β↦min(T_β∩C) is an injection in M from s into C, giving |s|^M<j(κ).

**Third:** Equation (3) is a first-order definition over M from j(S) and the ordinals d and j(λ). Since j(S) is j(κ)-OD in M, composing the definitions shows that s is j(κ)-OD in M. It is a set of ordinals, so it is hereditarily j(κ)-OD there, hence s∈N*.

This is also a small set inside N*. By elementarity M satisfies that j(κ) is strongly compact, and by Theorem 7.4 relativized to M, N* satisfies ZFC. The ordinal j(κ) is a cardinal of M and thus also of N*. If N* thought |s|≥j(κ), its witnessing injection would belong to M, contradicting the bound |s|^M<j(κ). Therefore the crucial seed statement is

j[λ] ⊆ s ∈ P_{j(κ)}^{N*}(j(λ))
          = j(P_κ^N(λ))
          ⊆ j(P_κ^V(λ)).                                (4)

Notice the difference from the supercompact case: we need neither s=j[λ] nor a club C belonging to N*. The club is taken in M; only the definably extracted set of indices s is passed to N*. The M-size bound then gives the N*-size bound by cardinality absoluteness in the required direction.

## 5. Derive an actual fine measure and prove the conclusion

Let X=P_κ^V(λ) and A=P_κ^N(λ). By (4), define the V-ultrafilter

U_λ = {Y⊆X : s∈j(Y)}.

As j is a set-ultrafilter ultrapower, its restrictions are amenable and the displayed collection is a set in V. The standard derived-ultrafilter argument shows it is proper, κ-complete, and fine: crit(j)=κ ensures that j commutes with intersections indexed by ordinals less than κ; and for each α<λ, (4) gives j(α)∈s. By (4) and (1),

A = X∩N ∈ U_λ.

Let W_λ = {Y⊆A : Y∈U_λ}, the restriction to A, which is again a V-κ-complete fine ultrafilter. Since A∈N, Lemma 1 gives W_λ∩N∈N. Moreover,

W_λ∩N = U_λ∩N,

because each Y∈U_λ∩N is a subset of X and every member of Y already belongs to N by transitivity; hence Y⊆X∩N=A. Thus U_λ∩N∈N, and this is an actual ultrafilter on the N-power set of A, fine and κ-complete inside N (each sequence or subset tested in N is also tested by the external ultrafilter).

Since λ≥κ was arbitrary, N contains a fine κ-complete ultrafilter on P_κ^N(λ) for every λ≥κ. By the fine-ultrafilter characterization inside the ZFC model N, κ is strongly compact in N. This answers Question 8.3 affirmatively.

Moreover, for every λ≥κ we have constructed the external fine ultrafilter U_λ with

P_κ^V(λ)∩N ∈ U_λ and U_λ∩N∈N.

These are exactly the requirements of Goldberg's Definition 3.14 for a weak extender model for **strong compactness**. Normality is not claimed.

## 6. Corollary: κ-HOD is a κ-pseudoground

For any a⊆λ of V-size less than κ, fineness and κ-completeness give {b∈X : a⊆b}∈U_λ. Since A∈U_λ, there is b∈A extending a. This is the κ-cover property for ordinal sets. For an arbitrary V-set a⊆N of size less than κ, use an N-bijection from an ordinal onto an N-rank initial segment containing a, apply ordinal covering, then transfer the cover back. Thus N has the full κ-cover property in V.

Lemma 1 says every V-κ-complete ultrafilter on a set in N extends an ultrafilter belonging to N. By Goldberg's Theorem 3.17, this and the κ-cover property imply the κ-approximation property. Consequently N is a κ-pseudoground (it has both properties), supplementing the ground conclusion of Theorem 7.8.

## 7. Scope and priority check

This is Question 8.3 in *Some combinatorial properties of Ultimate L and V*, not another HOD hypothesis question, not the already-known Theorem 7.11 for supercompact cardinals, and not a claim about ordinary HOD. Theorem 7.8 of that source is an indispensable existing input. The source author's December 22, 2020 manuscript still explicitly states the uncertainty for strongly compact cardinals (author-hosted PDF, page 35). The arXiv listing records only v1, which explicitly contains Q8.3. Goldberg's 2021 stationary-partition proposition is credited above; it treats ordinary HOD and does not explicitly state the conclusion for κ-HOD.

On 2026-12-29, targeted public-index searches for the exact paper, question, κ-HOD, strong compactness, weak extender models, and the author's subsequent results returned the original question and adjacent work rather than an identified proof of this exact statement. Searches including public references to Hexagon, WRS, aiXiv, GEWU and MathOverflow found no exact duplicate; direct complete catalog access for all AI-preprint venues was unavailable, so absolute novelty is not certified. The Infinilux/xiaoti-kuangzuo default-branch code search for κ-HOD, kappa-HOD, 2007.04812 and Goldberg 8.3 found no exact proof (Goldberg 8.3 returned unrelated matches). Candidate proof status only; independent human assessment and formalization remain appropriate.
