# Countably closed mutually embeddable inner models with one ordinal action

**Candidate complete relative-consistency answer to Eskew–Friedman–Hayut–Schlutzenberg, Question 3.** The source is *Mutually embeddable models of ZFC*, APAL 175 (2024), 103325, DOI [10.1016/j.apal.2023.103325](https://doi.org/10.1016/j.apal.2023.103325), [arXiv:2108.12355v1, §4, PDF p.15](https://arxiv.org/pdf/2108.12355v1#page=15). The question asks whether distinct countably closed inner models can admit elementary embeddings in both directions with the same restriction to the ordinals. We prove the affirmative, relative to GCH and a +2-strong cardinal. This is an upper bound, not a claim about the optimal consistency strength.

The proof combines EFHS's Theorem 15 (their swapping construction, which does not give countable closure) with their Proposition 19 (a single finite extender seed and tree-Prikry closure). The new point is that the swapping construction can be performed with a **single finite seed measure**, rather than the entire extender, while preserving the common iterated ultrapower. Gitik's 2025 [On countably closed mutually embeddable models](https://doi.org/10.1007/s00153-025-00975-4), Theorem 1.1, solves EFHS Question 2 from one measurable; its two maps do not have the same ordinal action. We do not claim a new answer to Question 2 or Question 1.

## Theorem

Assume GCH and that κ is +2-strong, in the sense used by EFHS: a (κ,κ^{++})-extender has ultrapower containing V_{κ+2}. There is a set-forcing extension W of V with distinct inner models N_0,N_1 of ZFC such that both are closed under κ-sequences in W and there are elementary embeddings u:N_0→N_1 and v:N_1→N_0 satisfying u↾Ord=v↾Ord.

All ultrapowers and iterations below are the well-founded transitive ultrapowers. We work with the usual definable class embeddings from set ultrafilters; equivalently these can be treated in the NBG background of the source. We distinguish external cardinalities from cardinalities computed inside the transitive models.

## 1. Reduce the extender to one finite seed

Write λ=κ^{++} in V. Let e:V→L be the ultrapower by the given (κ,λ)-extender E, and let U be its normal measure at seed κ. Thus U∈L, since L contains V_{κ+2}. Every element of L is represented using a finite seed below λ. Choose one finite tuple a of ordinals below λ such that κ is an entry of a and U=e(f)(a) for some f. We may sort the tuple and add unused coordinates to achieve these two properties; coordinates below κ can be absorbed into f, since e fixes them. Thus we may also arrange that κ is its least entry. Let d=|a| and D=E_a, the derived κ-complete ultrafilter on X=[κ]^d (regard members as increasing d-tuples). Put M=Ult(V,D), j=j_D, and let b=[id_X]_D be the canonical tuple in M. The factor h:M→L has h∘j=e and h(b)=a. In particular the coordinate of b corresponding to κ is exactly κ: it is at least κ by the uniform measure calculation and its h-image is κ, so it is κ. Equivalently this is the normal-projection factor calculation. The projection of D to that coordinate is U. Let N=Ult(V,U), i=j_U, and k:N→M be the normal-projection factor, so k∘i=j and k(κ)=κ.

For any κ-complete ultrafilter on a set of size κ, its ultrapower is closed under κ-sequences from its universe. Indeed choose representatives of the entries of a sequence of length κ; combine these into one function with sequence-valued outputs and evaluate at the canonical seed; restrict the resulting sequence to the first κ indices (all indices <κ are fixed). Thus N,M both have κ-sequence closure in V and contain all Vκ and P(κ) of V. In particular h fixes every subset of κ. The element j(f)(b) maps to U; since M and L have all subsets of κ in V and hκ=κ, this element is precisely U. Hence **U∈M**.

We spell out a low-rank comparison used several times. The same U can be used for the internal ultrapower N^M=Ult(M,U). The natural comparison map into N, given by identical function representatives, preserves membership and is an order embedding on the ordinal classes (no elementarity of M⊆V is asserted). The systems of representatives for elements of V_{i(κ)} in N and of V_{i^M(κ)} in N^M coincide: these elements use functions κ→Vκ, and all such functions are in M. The same holds for ordinal classes below i(κ), using functions κ→κ. By the uniqueness of a well-founded extensional collapse, i^M(κ)=i(κ) and the two rank segments just specified agree literally. More generally, if B∈M has hereditary size ≤κ in V and every element of tc(B) is in M, then all functions from κ into B and into its transitive closure are present in M. The same representative argument yields literal agreement of the ultrapower versions of B and their transitive closures. This also applies to the power set of B: every subset of B lies in M (κ-closure), and every κ-sequence of such subsets lies in M. The comparison therefore agrees on the actual objects i(B) and P(i(B)) in the two ultrapowers, as well as on the image of any specified subset of B.

Let η=(κ^{++})^N and ζ=(κ^{++})^M. GCH holds in N,M; the above comparison gives (κ^{++})^{N^M}=η<i(κ). Within M, i^M(κ) has cardinality at most (2^κ)^M=κ^+ (there are only κ^κ functions κ→κ in M). Hence

    κ^+ < η < i(κ) < ζ < j(κ),      ζ ≤ λ.

In fact ζ<λ since j(κ)<λ by the analogous external cardinality bound for D on a set of size κ. All inequalities here are inequalities of actual ordinals. The successor κ^+ is the same in V,N,M by κ-closure. Since k fixes κ, it fixes the order types of all wellorders on subsets of κ in N and fixes κ^+ as an ordinal. The critical point of k is a cardinal of N (the usual surjection argument), while k(η)=ζ>η. Thus crit(k)=η. Also h(ζ)=λ, because hκ=κ and L computes κ^{++} correctly from its strength. Indeed the indicated rank agreement gives all subsets of P(κ); using GCH and a wellordering of P(κ) in L, it gives all subsets of κ^+ and hence the correct κ^{++}. As h(b)=a with each coordinate below λ, each coordinate of b is <ζ. Every x∈M has the form j(g)(b)=k(i(g))(b), where g:X→V. Restrict i(g) to [η]^d to obtain the following finite-seed version of EFHS Claim 16:

    for every x∈M there is F∈N with domain [η]^d and x=k(F)(b).       (1)

Only the single set ultrafilter D, not E, will be iterated.

## 2. The forcing and its simultaneous lifts

Use precisely the Easton-support products from EFHS Theorem 15. Let P(γ,δ) be the Easton-support product of Add(ν^+,ν^{++}) for inaccessible ν∈[γ,δ), computed in whichever ground model is indicated. At an inaccessible endpoint δ the supports are bounded in δ. Set P=P(0,κ), Q=Add(κ^+,λ) in V, and let (G,H) be V-generic for the **ground product** P×Q. Write W=V[G,H]. P has hereditary size κ, and standard Easton arithmetic here preserves cardinals. For the specific assertion used below, it suffices that |P|=κ and the ground Q is κ^+-closed: the Easton lemma implies Q is κ^+-distributive over V[G], so P(κ)^W=P(κ)^{V[G]}. Nice P-names for subsets of κ have hereditary size at most κ.

The two images of the lower product factor, respectively, as

    i(P)=P × Add(κ^+,η)^N × T_N,
    j(P)=P × Add(κ^+,ζ)^M × T_M,
    T_N=P(κ+1,i(κ))^N,  T_M=P(κ+1,j(κ))^M.

The displayed initial Add posets agree with the corresponding subposets of Q in V. Their conditions have size at most κ, and N,M are κ-closed and compute κ^+ correctly. The lower P agrees because all conditions have rank below κ and the lower rank segments agree. The factor k fixes P pointwise, fixes each condition of Add(κ^+,η)^N pointwise, maps the latter poset to Add(κ^+,ζ)^M, and maps T_N to T_M. The product decompositions are the usual Easton support decompositions at a fixed inaccessible cut.

### 2.1. The common tail filters

Build K⊆T_N in M, generic over N. Here are the details behind this use of EFHS's guiding-generic argument. In M, form the internal N^M above. The product i(P), hence T_N (defined by the cut at κ), is the same in N^M and N; their actual subsets of i(P) agree by the representative comparison in §1. Therefore all dense subsets of T_N in N are exactly those in N^M. The internal ultrapower N^M is κ-closed in M. In M there are at most 2^κ=κ^+ many such dense sets: i(P) and its power set in N^M have representatives by κ-sequences of elements of P or P(P), respectively. The model N^M regards T_N as <ρ-closed, where ρ is its first inaccessible above κ; if no stage occurs the forcing is trivial. Since ρ>η>κ^+, the standard descending construction in M of length κ^+ meets all dense sets. At every intermediate limit at most κ preceding choices are in N^M by its internal κ-sequence closure, and have a lower bound by the stated closure. Let K be the generated filter. It lies in M and is generic over N.

Let K′ be the filter generated by k[K], in V. It is T_M-generic over M. For any dense open B⊆T_M in M, (1) gives B=k(F)(b) with dom(F)=[η]^d; replace any value not a dense open subset of T_N by T_N. Within N, intersect all F(t), t∈[η]^d, which is a dense open subset of T_N since |[η]^d|^N=η<ρ and T_N is <ρ-closed. A member p of K in this intersection has k(p)∈B. This proves the claim. Both K,K′ were chosen in V before (G,H). These are fixed for the rest of the argument.

### 2.2. Swapping two columns and lifting

Choose α with η≤α<ζ. Let H_0=H and H_1=π(H), where π is the ground automorphism of Q interchanging the 0th and αth Cohen subsets of κ^+. Set h_t=H_t↾η and c_t=H_t↾ζ, for t=0,1. The labeled filters c_0,c_1 differ, but c_1 is the ground permutation of c_0, so M[G,c_0,K′]=M[G,c_1,K′]. The two h_t carry distinct column sets: h_0 contains column 0 but not α, h_1 column α but not 0. As K,K′∈V, product genericity of G,H and the stated coordinate projections show that (G,h_t,K) is N-generic for i(P), (G,c_t,K′) is M-generic for j(P). Their inclusions under k are the required ones, including k[h_t]⊆c_t.

Let H′ generate the filter of i[H] over i(Q), and H″ the filter of j[H] over j(Q). These choices are independent of t. They are generic first over N and M, respectively. For example a dense set in j(Q) is j(F)(b) for a function from X=[κ]^d of size κ into the dense open subsets of Q. Intersect these κ dense open subsets in V, using κ^+-closure of Q; an element of H in that intersection meets the given target dense set after applying j. The normal case is the same with domain κ. To justify genericity also over the corresponding lower-forcing extensions, we use the following elementary uniform dense-set observation. If R has size <θ and S is <θ-closed in a model, then every R-name forced to be a dense open subset of the *fixed ground poset* S has an old dense open refinement forced to be included in it. Starting below any s∈S, enumerate all r∈R, successively strengthen the S-condition and some extension of r to force the S-condition to be in the named dense set; at the end the common lower bound is forced by all of R to lie in that dense set. Thus every S-generic over the original model is S-generic over each R-extension in which S is this fixed forcing. Apply this with R=i(P), θ=i(κ)^+, S=i(Q), and with j in place of i; in the respective ground models |R| is the critical image and S has this closure. Finally k[H′]⊆H″ because k∘i=j and these filters are generated by the indicated images.

We have the usual commuting lifts for each t:

    I_t: W → N_t^1=N[G,h_t,K,H′],
    J_t: W → M^1=M[G,c_0,K′,H″]=M[G,c_t,K′,H″],
    k_t:N_t^1 → M^1,       k_t∘I_t=J_t.

They lift i,j,k, respectively. In particular I_0,I_1 agree on Ord, J_0,J_1 agree on Ord, and k_0,k_1 agree on Ord. The equations on the actual generic filters are

    I_t(G)=G×h_t×K,      I_t(H)=H′,
    J_t(G)=G×c_t×K′,     J_t(H)=H″.                   (2)

All generic filters in (2) are for the indicated ground-poset decompositions; in particular H″ is the filter generated from the fixed ground set function j↾Q and H. The factor lifts commute by the forcing truth lemma. The lifted J_t is the ultrapower by its derived D_t on X with canonical finite seed b, and I_t is the normal ultrapower by its derived U_t with seed κ. Indeed each target name in the original ultrapower has a representation j(f)(b), or i(g)(κ), and evaluating the representing names after lifting yields the same representation with functions from W. Thus the target of each lifted embedding is generated by its range and its specified seed; the usual ultrapower factor map is surjective.

### 2.3. The two normal measures are present in M^1

For all x⊆κ in W, x∈V[G], by the Easton lemma above. Every nice P-name for such x belongs to M, because it has hereditary size at most κ and M is κ-closed. The internal normal ultrapower of M by U can compute i(P) and the actual i-images of all these names, by §1. (Equivalently test each possible name-pair in i(P)×i(κ) with identical function representatives.) In M^1 we have U∈M, G, h_t=c_t↾η (recover c_t from c_0 by the ground swap), and K∈M. Thus M^1 can calculate, for each x⊆κ, choose a P-name τ for x and test

    κ∈i(τ)_{G×h_t×K}.

The test is independent of the chosen name by the lifting. It defines exactly U_t. All subsets of κ in W are available in M[G] from the same nice names, so P(κ)^{M^1}=P(κ)^W. We conclude U_0,U_1∈M^1. Each has rank at most κ+2 (or a fixed finite increment under a chosen coding), below j(κ).

The corresponding N_t^1 differ already over subsets of κ^+. Neither K nor H′ adds any subsets of κ^+ over N[G,h_t]: the product T_N×i(Q) is <ρ-closed in N, where ρ is the first inaccessible above κ, and the preceding P×Add(κ^+,η) has N-cardinality η<ρ. The Easton lemma gives the asserted distributivity. If T_N is trivial use the closure bound of i(Q). In particular column α of H is absent from N_0^1 and column 0 from N_1^1, since N[G,h_t]⊆V[G,h_t] and the omitted column is a mutually generic coordinate of the ground product Q. Column 0 belongs to N_0^1 and column α to N_1^1. This will witness distinctness after closure restoration.

## 3. A common iteration despite the swap

This is the finite-seed version of EFHS Claim 18, with the restriction to ζ tracked explicitly. We prove

    J_1(D_0)=J_0(D_0).                                      (3)

Here D_0 is the *lifted ultrafilter in W*, not D in V. First, J_t(D)=j(D) for both t because D∈V, and D⊆D_0. Thus J_t(D_0) is an ultrafilter in M^1 extending j(D), with domain j(X) and seed J_t(b)=j(b), the same ground ordinal tuple.

Let Φ_t be the internal ultrapower embedding of M^1 by J_t(D_0). Its restriction to the ground M is the common next ultrapower embedding j_1,2 of M by j(D). To see this with exact classes and not just a claim about extension of measures, start from the first lifted ultrapower J_0 of W, whose restriction to the definable forcing ground V is literally the ground ultrapower by D, with target M. Apply J_t, which sends that ground to M, to this defining relationship (ground definability with a set parameter, plus the set-ultrafilter definitions). More explicitly choose a usual uniform ground parameter r=P(δ)^V for a regular δ larger than the forcing size; r∈V, J_t(r)=j(r), and the definition with j(r) in M^1 gives M because M^1=M[A_t] by the j-image forcing, with the corresponding size/approximation and cover properties. Thus the ground predicate used in relativization really has the claimed image. The resulting relationship asserts exactly that Φ_t is a literal lift of j_1,2. Their critical point is J_t(κ)=κ_1=j(κ), which is greater than ζ.

Write A_t=(J_t(G),J_t(H)); by (2) this is the generic tuple (G×c_t×K′,H″) for the indicated ground product in M, and M^1=M[A_t]. Because J_0 is the ultrapower by the set D_0, we may apply J_t to the defining equality J_0(G,H)=A_0. The result is

    Φ_t(A_t)=J_t(A_0).                                     (4)

We check that the right sides of (4) differ only in the stage-κ labeled filter c_t. The first coordinate of A_0 is G×c_0×K′, so its J_t-image decomposes at κ_1 as J_t(G)×J_t(c_0)×J_t(K′). Here J_t(G)=G×c_t×K′, while c_0=H↾ζ implies J_t(c_0)=H″↾j(ζ), independent of t. Also K′∈V, so J_t(K′)=j(K′). Finally H″ is generated by (j↾Q)[H], and j↾Q is a ground set function in V. Thus J_t(H″) is generated by j(j↾Q)[H″], again independent of t. All these concatenations and coordinate projections are the canonical factor operations, and only the coordinate c_t at the original stage κ differs.

The tuples A_0,A_1 differ only by swapping c_0,c_1 at stage κ. Since Φ_t has critical point κ_1>ζ, it fixes c_0,c_1 and the stage κ (the filters have rank below ζ plus a finite increment). Consequently replacing c_1 by c_0 in Φ_1(A_1) is exactly Φ_1(A_0); by the preceding description and (4) the result is J_0(A_0)=Φ_0(A_0). Therefore Φ_1(A_0)=Φ_0(A_0). Thus Φ_0 and Φ_1 agree on A_0, and already agree on M. Every element of their common domain M[A_0] is an evaluation of a name in M, so the two embeddings agree everywhere. Their canonical seed is the same tuple j(b): this follows by applying each J_t to the seed description for D_0. Hence the derived measures J_t(D_0) agree, proving (3).

Now iterate W internally by D_0 for ω steps. The standard Gaifman iteration theorem for a countably complete set ultrafilter gives well-foundedness of this direct-limit iteration, including when the ultrafilter is not normal (as in EFHS Proposition 19). Write B_n (n≤ω) for the transitive iteration models and ℓ_{n,m} for the embeddings; in particular B_0=W and B_1=M^1. Applying either J_t to the definable iteration merely removes the initial model, by (3). The direct limit of the tail is the very same B_ω. Therefore

    J_t↾B_ω : B_ω → B_ω

is elementary for each t, by relativizing formulas to the definable direct-limit class. These restrictions still have the same ordinal action, namely that of j.

## 4. Restore closure using the single finite-seed measure

Write κ_n=ℓ_{0,n}(κ), D_n=ℓ_{0,n}(D_0), and b_n=ℓ_{0,n}(b), the canonical tuple for the nth step. Each entry of b_n is an ordinal below κ_{n+1}; the coordinate projecting to the normal measure is κ_n. Put C=⟨b_n:n<ω⟩. This is a set in W. We give explicit justification of the tree-Prikry genericity and closure, to avoid any appeal to a normality assumption on D_0.

Let D_ω=ℓ_{0,ω}(D_0) and X_ω=ℓ_{0,ω}(X). In B_ω use the tree-Prikry forcing for D_ω: conditions are trees of finite sequences from X_ω with a specified finite stem, and above that stem each node's successor set belongs to D_ω. A stronger condition extends the stem along the tree and prunes the successors. We permit all finite sequences of tuples; no monotonicity restriction is needed. A single ultrafilter on tuples, not an extender forcing with infinitely many coordinate supports, is being used. This is the setting of EFHS Proposition 19, Gitik 2025 footnote 2, and the canonical-seed tree forcing of Hamkins, *Canonical seeds and Prikry trees*, JSL 62 (1997), 373–396.

Here is the direct genericity argument. In any model with this tree forcing and a countably complete ultrafilter, a dense open set D can be met by narrowing a tree with its stem unchanged and finding m<ω such that the subtree at every node of level m above the stem belongs to D. Indeed label a node good if a stronger tree with that node as stem can lie in D; for each good node choose such a subtree, and prune along all relevant finite ancestors. For each fixed level m, homogenize the binary good/bad labels by backwards induction on the finite tree, making the set of immediate successors with the chosen propagated label measure one at each node; intersect the resulting countably many trees. All successor sets remain measure one. On the final tree every level has one label, and density guarantees some good node, hence a wholly good level. Its subtrees lie in D by the ancestor pruning. This is the usual strong Prikry property for tree forcing.

Now take any dense open D of the forcing in B_ω. It is ℓ_{n,ω}(D̄) for a dense open D̄ in a sufficiently late B_n, by the direct-limit representation. The finite stem C↾n is in B_n and is fixed by all subsequent iteration maps, since all its entries have rank below κ_n. Apply the preceding strong Prikry argument in B_n to this stem and D̄, obtaining a D_n-splitting tree T and a level m. The tail b_n,b_{n+1},... follows ℓ_{n,ω}(T): if the finite prefix ending just before b_r lies in ℓ_{n,r}(T), its successor set belongs to D_r, and by the defining property of the canonical seed b_r it lies in the image of that successor set in B_{r+1}. The subsequent maps fix this finite prefix. Starting at r=n proves the assertion inductively. The subtree at the indicated level m in the final tree therefore belongs to D and contains the entire remaining tail of C. The collection of all conditions whose stems are initial segments of C and whose trees contain the rest of C is a filter (intersect the measure-one successors at a common stem), and meets each dense open D by this argument. Thus C gives a genuine set-forcing generic over B_ω.

Put B=B_ω[C], the resulting ZFC inner model. This model is closed under κ-sequences in W. We give a name-based proof directly for the actual D_0. The finite-iterate representation theorem, proved inductively from the ultrapower representation and then taking the direct limit, says that every x∈B_ω has the form

    x=ℓ_{0,ω}(f)(b_0,...,b_{m-1})

for some m<ω and function f in W (with the appropriate m-tuple domain from X). Given a κ-sequence of elements of B in W, choose B_ω-names τ_ξ for its entries, ξ<κ, and choose such finite representations (m_ξ,f_ξ) for all the names, using AC in W. All these choices can be made as a set in W, since the iteration and its representation are definable and set-sized witnesses can first be rank-bounded. Apply ℓ_{0,ω} to the sequence of pairs (m_ξ,f_ξ). For each ξ<κ the index and natural number m_ξ are fixed. In B=B_ω[C] we can recover the entire original sequence of names by evaluating the indicated functions on the finite prefixes of C. Evaluate the names in the generic filter determined by C. This reconstructs the requested κ-sequence inside B.

We also record low-rank preservation without needing an extra form of the Bukovský–Dehornoy intersection theorem. The first tuple b_0 belongs to B_1=M^1, and the later tuples are the canonical seeds of the iteration of B_1 by D_1, computable internally there. Thus C∈B_1. Since B_ω⊆B_1, evaluating the B_ω forcing names with the generic filter determined by C gives B⊆B_1. Conversely all elements of V_{κ_1}^{B_1} belong unchanged to B_ω, because all critical points in the tail iteration are at least κ_1. In particular U_0,U_1∈B_ω⊆B; also Vκ^W⊆B and P(κ)^B=P(κ)^W by the κ-closure just proved. Both U_t are normal ultrafilters in B on this same power set.

The two embeddings J_t send C to its tail. For each finite tuple b_n, their actions agree because their ordinal actions agree, and J_0(b_n)=b_{n+1} by the iteration identities; the countable indexing is fixed. The image generic gives B_ω[C↾[1,ω)]=B_ω[C], because the finite omitted tuple is in B_ω. For precision, the tail of C is generic for the same tree forcing: the genericity argument above applies with any finite initial segment of C removed, since its relevant entries are below the critical points of sufficiently late models. Equivalently J_t maps the canonical generic filter by the definable forcing relation to the one determined by the image sequence, and J_t fixes D_ω as it does the iteration limit. Applying elementarity to this definable forcing-extension class, or applying the lifting criterion, yields elementary maps

    S_t=J_t↾B : B→B,       t=0,1,

with the same restriction to Ord. The maps still derive U_t at seed κ, by the agreement of all P(κ) just established.

## 5. The mutually embeddable, κ-closed models

Within B form the normal ultrapower A_t=Ult(B,U_t), with map q_t:B→A_t. It is a transitive inner model of ZFC; its well-foundedness follows already from external countable completeness of U_t. Since B is κ-closed in W, the usual κ-closure of a normal ultrapower calculated in B shows that A_t is κ-closed in W too. The factor formula

    r_t([f]_{U_t})=S_t(f)(κ)

is a well-defined elementary embedding r_t:A_t→B. It is the usual factorization for U_t derived from S_t, using the set of all B-subsets of κ.

We verify exact ordinal agreement and distinctness. All κ-sequences of ordinals in W belong to B. Hence the equivalence classes and ordering of ordinal-valued functions in the B-ultrapower by U_t are identical to those of the W-ultrapower by U_t. Their actual ordinal collapses agree. The latter ultrapower is exactly N_t^1 with map I_t by §2. Thus q_0↾Ord=q_1↾Ord=i↾Ord. Moreover, on an ordinal represented by such a function f in B, the factor r_t evaluates J_t(f)(κ), exactly the defining factor formula for k_t at that class in N_t^1. Consequently r_0↾Ord=r_1↾Ord=k↾Ord. It follows that the mutually embeddable maps

    u=q_1∘r_0 : A_0→A_1,
    v=q_0∘r_1 : A_1→A_0

have the same ordinal action i↾Ord∘k↾Ord.

Finally the two transitive A_t are genuinely distinct. In their ambient versions N_t^1 we saw that column 0 and column α distinguish the two models over subsets of κ^+. Those differences survive the internal B-ultrapowers. Indeed the two ultrapowers (inside B and inside W, at the same U_t) agree on the complete rank segment below i(κ): every element of that segment uses a representative κ→Vκ^W; all these functions belong to B because Vκ^W⊆B and B is κ-closed. Comparing the identical representatives and their predecessor relations gives the literal equality of the transitive collapses of that segment, just as in §1. Each relevant column is a subset of κ^+ and hence has rank below i(κ), since i(κ)>η>κ^+. Thus column 0 belongs to A_0 but not A_1, and column α belongs to A_1 but not A_0. The proof gives two incomparable inner models, stronger than their required distinctness. This proves the theorem and answers EFHS Question 3 affirmatively relative to the stated large-cardinal hypothesis.

## Scope and source checks

The relevant original numbered question is §4 Question 3, arXiv v1 p.15. The extenders, forcing product, dense-set pulling, and swap argument were inspired directly by EFHS Theorem 15, pp.12–14; finite-seed localization and tree-Prikry restoration are inspired by EFHS Proposition 19, pp.14–15. All combinations and the precise common-iteration and final factor checks are written out here. See also [Gitik 2025](https://doi.org/10.1007/s00153-025-00975-4) on countably closed mutually embeddable models; its solution to Question 2 uses maps with different critical points and does not settle ordinal agreement. We did not claim the optimal strength of this stronger problem. Bounded exact-source search (arXiv, authors and follow-up papers, web index, Hexagon index and repository search for `2108.12355` / EFHS / mutual embeddability) found no explicit later answer to this stronger question. Direct Hexagon API access has been unreliable, so global first discovery is not asserted. This is a candidate paper proof pending external review; no Lean validation is claimed.
