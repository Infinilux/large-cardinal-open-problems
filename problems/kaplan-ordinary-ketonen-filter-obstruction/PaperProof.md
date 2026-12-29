# A diagonal-intersection obstruction to ordinary ultrafilter witnesses in finite normal iterations

**Target.** Eyal Kaplan, *A note on the Ketonen order and Lipschitz reducibility between ultrafilters*, [arXiv:2512.12835v1](https://arxiv.org/pdf/2512.12835v1), §3, p. 11, the explicit conjecture concerning the set Z in Theorem 3.1: Z is not even a filter. The paper is published in *Annals of Pure and Applied Logic* **177** (10), 103805 (2026), [DOI 10.1016/j.apal.2026.103805](https://doi.org/10.1016/j.apal.2026.103805). The exact conjecture is verified in the public preprint and author-hosted copy; the accessible journal metadata/snippets do not expose the full conjecture discussion. This manuscript addresses that exact preprint conjecture, not the already solved Goldberg Question 9.2.10.

## Abstract

In ZFC, let U and V be normal measures on the same measurable cardinal κ, and let i_m be any nonzero finite normal iteration of V. Every ordinary ultrafilter in its iterated ultrapower model on i_m(κ) whose trace under i_m is U is internally κ-complete. The proof uses U's normal diagonal intersection to capture one cell of every internal partition of length less than κ, separately on each interval between consecutive critical points. It follows that in both of Kaplan's forcing models separating the Lipschitz and Ketonen orders, the displayed ultrafilters are incomparable even in the ordinary (ω-complete) Ketonen order. In particular a set witness in the relevant ultrapower, with the trace prescribed by the paper, cannot be a proper filter; this proves Kaplan's explicit conjecture and does not depend on how the canonical name well-order is chosen. The general equality question for the two Ketonen orders on arbitrary countably complete ultrafilters remains open here.

## 1. The diagonal lemma

Work in ZFC. Let U and V be normal nonprincipal ultrafilters on the same measurable cardinal κ. Write M_0 for the universe, i_0 for its identity, and recursively let M_{r+1} be the transitive ultrapower of M_r by i_r(V) (computed in M_r), with internal ultrapower map k_r:M_r→M_{r+1}, and i_{r+1}=k_r∘i_r. Write κ_r=i_r(κ). We use the following standard finite-iteration facts (each follows from the normality of the iterated measure and Łoś's theorem):

* crit(k_r)=κ_r, and the sequence κ_0=κ<κ_1<⋯ is strictly increasing.
* M_{r+1}⊆M_r, since the ultrapower and well-founded collapse are computed inside M_r. The restriction of k_r to ordinals below κ_r is the identity. Consequently for any A⊆κ and 1≤s≤m, $$i_m(A)\cap\kappa_s=i_s(A).$$ In particular i_m(A)∩κ=A.
* Every object of M_s has the form i_s(f)(κ_0,…,κ_{s-1}) for a ground function f with domain the strictly increasing s-tuples from κ. The finite seed tuple belongs to i_s([κ]^s). This representation follows inductively: a normal ultrapower is generated over the image by the critical point; a representing function at the next stage is itself an earlier seed-term, and the parameters from earlier stages are fixed by the later map. Using Łoś or directly elementarity for the seed evaluation, restricting f on irrelevant inputs does not change the term's value provided i_s(f) agrees at that seed.
* Each M_r is closed under κ-sequences in the universe. For r=1 this is the usual closure of a normal measure ultrapower under κ-sequences. Inductively, M_r is externally κ-closed, and M_{r+1} is internally κ_r-closed relative to M_r; since κ≤κ_r, any universe κ-sequence of M_{r+1} elements belongs first to M_r and then to M_{r+1}. Only internal completeness is needed below, but this also gives external countable completeness for sequences of members of any internal ultrafilter shown internally countably complete.

**Lemma 1.** For any integer m≥1, suppose D∈M_m is an ordinary (proper, finitely complete) ultrafilter on the ordinal κ_m in M_m, and assume that its trace is U:

$$\forall A\subseteq\kappa\qquad A\in U \quad\Longleftrightarrow\quad i_m(A)\in D.\tag{1}$$

Then M_m satisfies that D is κ-complete.

**Proof.** Fix any internal partition ⟨Y_ξ : ξ<ν⟩ of κ_m in M_m of nonzero length ν<κ. The usual partition criterion for ultrafilter completeness says it suffices to prove some Y_ξ belongs to D. Indeed, if a family of fewer than κ D-members had intersection outside D, adjoining the intersection to the partition obtained by assigning each point to the least index of a set it misses would give such a partition with no D-positive cell. The length remains less than κ, which is regular (indeed measurable).

The following finite partition of κ_m belongs to M_m:

$$[0,\kappa),\quad \{\kappa_r\}\ (0\le r<m),\quad (\kappa_r,\kappa_{r+1})\ (0\le r<m).$$

Exactly one of its pieces is in D. If a singleton is in D, D is principal and there is nothing to show. If [0,κ)∈D, the sets A_ξ=Y_ξ∩κ partition κ in the universe. Choose ξ<ν with A_ξ∈U, by κ-completeness of U. By (1), i_m(A_ξ)∈D; its intersection with [0,κ) is A_ξ itself, so Y_ξ∈D.

Otherwise, put I=(κ_r,κ_{r+1})∈D for some r<m and set s=r+1. The restricted partition ⟨Y_ξ∩κ_s : ξ<ν⟩ belongs to M_s, since M_m⊆M_s. Represent it as

$$i_s(f)(\kappa_0,\ldots,\kappa_{s-1}).\tag{2}$$

Here f can be chosen as a function assigning to every increasing s-tuple a⃗ from κ a partition ⟨f(a⃗)_ξ:ξ<ν⟩ of κ. Indeed the represented value is such a partition of i_s(κ) in M_s, and i_s(ν)=ν, so one can replace all nonpartition ground values by any fixed ν-indexed partition of κ (allow empty cells). Elementarity ensures the replacement does not alter (2).

For each tuple a⃗, let n(a⃗) be the unique ξ<ν for which f(a⃗)_ξ∈U. Existence follows from κ-completeness of U and uniqueness from disjointness. Set

$$A_\eta=\bigcap\{f(a⃗)_{n(a⃗)}:a⃗\in[\kappa]^s,\ \max a⃗=\eta\},$$

with empty intersection interpreted as κ. There are fewer than κ tuples at each fixed η<κ (since s is finite), and hence A_η∈U. By normality of U, its diagonal intersection

$$A=\{\beta<\kappa:\forall\eta<\beta\ (\beta\in A_\eta)\}$$

belongs to U. Equivalently, for all a⃗ and β∈A with every entry of a⃗ below β, one has β∈f(a⃗)_{n(a⃗)}. Apply i_s to this statement and evaluate at the seed tuple (κ_0,…,κ_{s-1}). Since n has range ν and i_s(ν)=ν, the resulting value n*=i_s(n)(κ_0,…,κ_{s-1}) is an ordinal below ν, and (2) yields

$$i_s(A)\cap(\kappa_{s-1},\kappa_s)\subseteq Y_{n*}\cap\kappa_s.\tag{3}$$

Every entry of the seed tuple is strictly below every β in that interval, so no equality/boundary case is used. By (1), i_m(A)∈D, and I∈D. As i_m(A)∩κ_s=i_s(A), equation (3) implies i_m(A)∩I⊆Y_{n*}. Finite intersection and upward closure of D give Y_{n*}∈D. This proves the partition criterion in all cases, and the lemma follows. □

**Corollary 2 (smaller domains and proper filters).** Suppose τ≤κ_m and D∈M_m is an ordinary ultrafilter on τ in M_m with A∈U iff i_m(A)∩τ∈D for all A⊆κ. Its pullback to κ_m by restriction to τ,

$$\widehat D=\{X\in\mathcal P(\kappa_m)^{M_m}:X\cap\tau\in D\},$$

is an ordinary ultrafilter in M_m having trace (1), so both it and D are internally κ-complete by Lemma 1. Further, if Z∈M_m is merely a proper filter on τ with the same exact trace, M_m can extend Z to an ordinary ultrafilter D by its axiom of choice. This extension preserves the exact trace: for A∈U the required set is in Z, whereas for A∉U the relative complement τ\i_m(A) equals τ∩i_m(κ\A) and belongs to Z. Thus no proper extension can accept τ∩i_m(A). Lemma 1 then makes D internally κ-complete. Only the trace decision, not completeness of Z, was assumed.

## 2. Ordinary and countably complete Ketonen comparison

For countably complete ultrafilters U and W on κ, write U <_{ωk} W when the ordinary-ultrafilter version of the strict Ketonen relation holds: there are I∈W and ordinary ultrafilters D_α on the ordinals α for α∈I such that

$$A\in U \quad\Longleftrightarrow\quad \{\alpha\in I:A\cap\alpha\in D_\alpha\}\in W.$$

By Łoś this is equivalent to the existence in M_W of an ordinary ultrafilter D on s=[id]_W with A∈U iff j_W(A)∩s∈D for all A⊆κ. Requiring D_α to be countably complete is precisely Kaplan's strict Ketonen order <_k, and by the same Łoś argument this is equivalent to requiring that M_W see D as countably complete. For completeness, the non-strict version in Goldberg's *The Ultrapower Axiom*, §9.2.3 (Question 9.2.9), uses concentration on α+1, corresponding to s+1 internally. For distinct U,W that makes no difference: any witnessing ultrafilter on s+1 either concentrates on s, giving the strict witness, or contains {s}, in which case the trace is W, contrary to distinctness.

**Corollary 3.** If U is normal on κ and W is an ultrafilter on κ Rudin–Keisler equivalent to a nonzero finite power V^m of another normal measure V on κ, then

$$U<_{\omega k}W\iff U<_kW.$$

Indeed the transitive ultrapower M_W=M_m and j_W=i_m by Rudin–Keisler equivalence and uniqueness of the transitive collapse; s=[id]_W<i_m(κ)=κ_m. Apply Corollary 2 to a putative ordinary witness on s; the witness is internally countably complete and hence gives the standard strict Ketonen relation. The other implication is immediate. The same equivalence holds for the corresponding non-strict versions (with concentration on s+1).

In addition, if U is any normal measure on κ and W any countably complete ultrafilter on κ, then W<_{ωk}U iff W<_kU. Since [id]_U=κ, a witnessing ultrafilter D in M_U on κ has trace W under j_U(A)∩κ=A. The normal ultrapower contains all subsets of κ, so D=W and is internally countably complete. Again the non-strict formulation makes no difference for distinct ultrafilters. This reverse comparison uses no hypothesis on W beyond countable completeness.

## 3. Application to Kaplan's two forcing constructions

In §3 of arXiv:2512.12835v1, Kaplan starts with L[U_ground] and uses an Easton-support product. In the forcing extension his Claim 3.1 supplies two normal measures U_0,U_1 on κ. Theorem 3.1 takes V=U_0, and W the measure on κ derived from the twofold normal iterate of U_1 using the seed κ_1+κ, where κ_1=j_{U_1}(κ)=j_{U_ground}(κ). The source identifies W as Rudin–Keisler equivalent to U_1²; its strict Lipschitz relation V<_L W and standard countably-complete Ketonen incomparability V,W are proved there (using Claim 3.3 and the subsequent comparison contradiction). We need not modify that forcing construction. All of Lemma 1 can now be applied *inside the actual forcing extension* to its genuine normal measures U_0,U_1, with m=2.

In particular the second critical point is κ_1 and j_W(X)∩κ_1=j_{U_1}(X) for every X⊆κ. The standard closure of that second internal normal ultrapower under κ_1-sequences in M_{U_1} gives

$$\mathcal P(\kappa_1)^{M_W}=\mathcal P(\kappa_1)^{M_{U_1}}.$$

The conjectured set Z is defined in Theorem 3.1 in M_W, and Claim 3.3 provides exactly the trace

$$X\in U_0\iff j_W(X)\cap\kappa_1\in Z.$$

The underlying domain κ_1 is strictly less than [id]_W=κ_1+κ. Assume Z is a proper filter. Corollary 2 gives in M_W a countably complete ultrafilter D on κ_1 extending Z and retaining its precise trace. Regard D as concentrated on κ_1 within [id]_W; this is a legitimate strict Ketonen witness, by the Łoś characterization of §2. It contradicts Kaplan's Theorem 3.1, which rules out U_0<_k W. Hence Z is not a filter, as conjectured (and even its finite-intersection property must fail, since any set of subsets of κ_1 in M_W with the finite-intersection property generates a proper filter in M_W). The trace condition also rules out an improper filter. This argument is independent of the choice of the canonical-name well-order.

Moreover Corollary 3 rules out *any* ordinary ultrafilter witness on [id]_W, not merely an extension of the particular Z. The reverse comparison is ruled out by the last paragraph of §2. Thus in exactly Kaplan's theorem,

$$U_0<_L W\quad\text{but}\quad U_0,W\text{ are }\omega\text{-Ketonen incomparable}.\tag{4}$$

In the nonstationary-support product construction of §5 (Theorem 1.1), Kaplan explicitly uses the same normal measures U_0,U_1, the same derived seed κ_1+κ, and again W≡_RK U_1² and the same countably-complete Ketonen incomparability. The proof above applies verbatim. The corresponding set Z of the §5 proof also cannot be a proper filter, and (4) holds there, so the separation of the strict Lipschitz order from the ordinary Ketonen order is relatively consistent with Weak UA from one measurable cardinal, using the author's existing forcing theorem. No additional forcing, GCH requirement beyond the source construction, or large-cardinal hypothesis is added by the diagonal lemma.

## 4. Scope and attribution

This is an affirmative resolution of the explicit §3 conjecture, with the independent stronger theorem that the ordinary and countably complete Ketonen comparisons agree for the indicated entire class of finite normal-iteration comparisons (including the reverse comparison against a normal measure). It does not settle Goldberg's Question 9.2.9 for arbitrary countably complete ultrafilters, the open linearity implication in Kaplan Question 5.2, or supply a new proof of Kaplan's forcing constructions and original Lipschitz separation. Those are credited as external results exactly as stated in the source. The new proof is the diagonal capture of one partition cell, which rules out even ordinary filter traces in his examples.

### Bounded priority check (29 December 2026)

The arXiv source (including its explicit §3 conjecture and §5 extension) and author-hosted public copy were checked. The published APAL metadata and accessible journal snippets confirm the paper and original consistency results, but its subscription full text is unavailable, so we do not claim to have verified the conjecture wording in that version. Crossref currently reports zero indexed citations to the journal DOI. Targeted searches on the exact title/identifier, author, conjecture phrase, ordinary Ketonen comparison and finite normal iteration found no matching published proof. In particular Fernandes et al., [arXiv:2611.34850](https://arxiv.org/abs/2611.34850), *Well-foundedness of the strict Lipschitz order on countably complete filters*, was checked in full text: it addresses a different problem and does not establish this diagonal-iteration trace lemma or Kaplan’s filter conjecture. Direct Hexagon public API metadata searches for `Ketonen`, `Kaplan Lipschitz`, `2512.12835`, `Ultrapower Axiom`, `ordinary Ketonen`, and `normal iteration ultrafilter` each returned total zero. Site-restricted WRS, TheoremResearch and GitHub queries furnished no matching result. The latest repository tree checked before this work (main `92f9092e0cc01db3688efed8a588a1bac13a8eba`) contains no matching paper. These checks are bounded and do not establish exhaustive priority. This is a paper-proof candidate pending independent verification, not a Lean formalization or peer-reviewed result.
