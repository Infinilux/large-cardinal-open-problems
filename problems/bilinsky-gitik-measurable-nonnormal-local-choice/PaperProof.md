# A measurable cardinal without a normal measure, with Choice at its rank

**Candidate answer to the final question of E. Bilinsky and M. Gitik, "A model with a measurable which does not carry a normal measure", Archive for Mathematical Logic 51 (2012), 863–876, DOI 10.1007/s00153-012-0302-y.** [Author's May 11, 2012 PDF](https://www.math.tau.ac.il/~gitik/complete-notnormal.pdf), §7, p.17; [journal metadata](https://doi.org/10.1007/s00153-012-0302-y).

## Theorem

Relative to the consistency of ZFC with a measurable cardinal, it is consistent that ZF has an uncountable measurable cardinal κ with no normal measure on κ and with $V_\kappa$ a model of ZFC (indeed $V_\kappa$ is identical to that of an intermediate ZFC universe in which κ is measurable). Thus the consistency strength is exactly one measurable cardinal.

The construction builds on Bilinsky–Gitik's published forcing and their equivariant coherent ultrafilters. The change is to the normal filter of subgroups: permit arbitrarily many lower coordinates to be supported below a single bound, but still permit only finitely many full coordinates at the top. The proof explicates the equivariance input, finite-top capture, and the preservation of the entire rank segment, rather than treating low-rank Choice as a consequence merely of capture of some functions.

## 1. The inputs from Bilinsky–Gitik

Use the notation of §§4–6 of the author PDF, with indices shifted by one for convenience. Start in ZFC + GCH with a measurable κ. The atomic Easton iteration chooses natural numbers $n_\nu$ at inaccessible $\nu<\kappa$, giving $V_1$. The Cohen iteration adds $f_\nu:\nu\to\omega$ at the inaccessibles through κ, giving $V_2$. Set
\[
S_i=\{\xi<\kappa:f_\kappa(\xi)=i\}\quad (i<\omega).
\]
Write $P_i=P^{i+1}_\kappa$ for the Easton iteration below κ of the club-shooting posets specified in §5: at a relevant Mahlo $\nu$ it shoots a club avoiding the $i$th color, whenever $n_\nu\ge i+1$. Let $P=\prod_{i<\omega}P_i$, with full support on this countable product below κ. For each i, $Q_i$ is the final club-shooting poset in $V_2[G_i]$: its conditions are bounded closed subsets of $\kappa\setminus S_i$, ordered by end-extension. In particular these top conditions are computed in their designated individual lower extensions, not indiscriminately in the full lower extension.

Use the mixed-support forcing
\[
R=P*\dot{\prod}_{i<\omega}^{\rm fin}Q_i.
\]
Equivalently the lower coordinates are all present, but only finitely many coordinates have nontrivial conditions at κ. This is the finite-top support convention needed in the localization argument of §3. For a finite $F\subseteq\omega$ let
\[
R_F=\Big(\prod_{i\in F}(P_i*Q_i)\Big)\times\Big(\prod_{i\notin F}P_i\Big),
\qquad
B_F=V_2[G(P)][C_i:i\in F].
\]
Write B for $B_\varnothing$ and $B_n$ for $B_{\{0,\ldots,n-1\}}$. These are ordinary ZFC forcing extensions. Each $R_F$ embeds regularly into R by making the other top conditions trivial: restrictions of conditions to $R_F$ are projections, since strengthening the lower condition does not invalidate a top condition it already forced to belong to its corresponding poset.

The inputs from the source are:

1. The lower forcing P has size κ and the κ-chain condition; all lower coordinate iterations are direct limits at κ, and each condition is a bounded-stage condition in its individual coordinate. See Lemma 5.2 and the direct-limit discussion in §6. Because κ is regular and the product is countable, every P-condition is supported below some common ordinal less than κ. Lemmas 5.3–5.4 give measurability of κ in B and all $B_n$.
2. The source's coherent construction (§4, continued after Lemma 5.4 and completed in §6) supplies names $U_n$ for κ-complete nonprincipal ultrafilters on κ in $B_n$, with $U_m\subseteq U_n$ for $m<n$. These are the full ultrafilters in the ordinary finite-top ZFC extensions, prior to any restriction to a symmetric model.
3. The source defines a restricted product group $\Gamma$ in §6 with finitely many active coordinates. In each coordinate, its generators are the simultaneous prefix changes $\pi_{pq}$ of §6. Given equivalent lower parts and top stems having the same order type and final point, the generator interchanges those stems at κ and makes the related changes in the lower iteration at the specified matching-color stages. The generator fixes the lower coordinates below its cutoff η. The cutoff is above the common lower support and the names of the top stems and their maximum. These are precisely the properties in Lemmas 6.1–6.2 and their preceding definitions. Work with their induced automorphisms of the Boolean completions when the source works on dense subsets.
4. **Equivariance input.** Use the actual symmetry assertion proved in Lemmas 6.3–6.4, not just the fact that the old symmetric model contains an ultrafilter. Namely, the source's revised master sequences make the positive-membership relation of the coherent $U_n$ equivariant under the simultaneous prefix changes. In semantic forcing notation, $\pi\dot U_n$ and $\dot U_n$ have equal interpretations for each $\pi\in\Gamma$ (hence so does the union $\dot{\mathcal U}=\bigcup_{n<\omega}\dot U_n$). In the source this is the assertion that the master-condition generating sets used in the proof of Lemma 6.4 remain positive after the automorphism, including their final segments. That proof starts with an arbitrary name for an element of $U(n)$, uses the generating set from the end of §5 and the invariant master sequences, and concludes that the ultrafilter is unchanged. It does not use a symmetry-support hypothesis on the input subset name. We use this equivariance for the full finite-stage ultrafilters; we do not infer that a symmetric name for the unrestricted union is hereditarily symmetric. The hereditary restriction is instead made explicitly below.

For clarity, none of these inputs depends on introducing the enlarged subgroup filter later. If the product notation in §6 is read as full support also at the top, the same finite-coordinate automorphisms and their symmetry calculation can be used on R. Each fixed $U_n$ is a name on $R_{\{0,\ldots,n-1\}}$, and a given automorphism has finite active coordinate set a. Its action and the asserted equality of the two $U_n$ interpretations take place on $R_{\{0,\ldots,n-1\}\cup a}$. This is a complete subforcing of either top-support convention. Thus the equivariance calculation uses only finite-top stages. In particular no assumption that the entire sequence of top clubs belongs to any of the $B_n$ is made.

## 2. Finite top clubs add no bounded subsets over B

This slightly strengthened version of the source's combined Cohen/club termspace argument is useful. Put $A=V_1[\langle f_\nu:\nu<\kappa\rangle]$. Then $V_2=A[f_\kappa]$ is obtained by $\mathbb C=\operatorname{Cohen}(\kappa)$, the partial functions $\kappa\to\omega$ of size less than κ. Here κ is regular and strongly inaccessible, and the lower posets $P_i$ and P are already defined in A and unchanged by $\mathbb C$: all canonical conditions below κ have hereditary size less than κ and bounded stage, and full countable sequences of such conditions are not added by this less-than-κ-closed Cohen forcing. They are κ-cc in A, since they are κ-cc in $V_2$ and any old antichain remains an antichain. We can therefore commute the independent $\mathbb C$ and P forcings. Note that we do not assume the ground Cohen poset is closed after P.

Fix n finite. Over A, form
\[
T=\mathbb C*\Big(\prod_{i<n}\operatorname{Term}_{P_i}(\dot Q_i)\Big),
\]
where the termspaces are computed after the Cohen step. A term is a $P_i$-name forced by its largest condition to be a member of $Q_i$, ordered by the everywhere-forced extension relation. This is the source's termspace convention from Lemma 5.2.

**Claim.** T has a dense less-than-κ-closed suborder.

To construct a dense condition, first replace each term by a canonical name for a bounded closed set of ordinals. The κ-cc of $P_i$ bounds all possible maxima below κ. For a bounded subset of κ the usual nice-name construction uses fewer than κ conditions: for each potential ordinal choose an antichain deciding its membership, and use regularity. Because $\mathbb C$ adds no sequences of length less than κ of ground objects, these nice names can be taken from A after strengthening the Cohen condition to decide them. This step is performed for finitely many i.

Choose an ordinal δ below κ above all possible maxima and every ordinal in the current Cohen domain. Strengthen the Cohen condition to be defined on all of δ+1, with its value at δ outside $\{0,\ldots,n-1\}$. Extend every club term by adjoining the common new maximum δ. This is forced to be a legitimate extension, even if old stems were only names and not decided pointwise: δ is above all their possible maxima and belongs to the allowed color complement. Thus we have obtained a dense class of pairs where the Cohen stem has domain δ+1, all club terms have decided common maximum δ, and every term is a fixed $P_i$-name from A.

At a limit of a decreasing sequence from this class, of length less than κ, take the union of the Cohen stems and of the corresponding end-extending club names. If the supremum δ of their common maxima is not attained, the Cohen value at δ has not yet been set; set it outside the finitely many forbidden colors and adjoin δ to all the club terms. The union plus δ is closed, since the earlier stems were closed and were end-extended, and any possible new limit point other than δ lies in one of the earlier stems. If the supremum is attained then the relevant union already has that maximum and is a condition. An additional fresh common maximum can be adjoined if desired. At each step the union of the club names, and the name adjoining the new point, are in A. The end-extension relation between these fixed names is absolute across the Cohen step: it is a forcing assertion about bounded sets of ordinals for the unchanged poset $P_i$. This gives a lower bound in the dense class and proves the claim.

There is a projection from $P\times T$ onto the actual finite-top forcing over A, which is $(\mathbb C\times P)*\prod_{i<n}Q_i$. It evaluates the terms by the coordinate generics. Here is the lifting property in this situation. Given an extension of the projected condition, strengthen the lower and Cohen parts to represent each of its finitely many top conditions by a local $P_i$-name. Such representation is possible because the designated $Q_i$ is the poset of its individual coordinate extension. On the stronger $P_i$-condition this local term extends the original term. Mixing it with the original name off that $P_i$-condition yields an everywhere-valid term extending the original term. Doing this finitely many times provides a stronger preimage. This is the usual termspace projection; it works with the product of the individual coordinate termspaces rather than requiring that top conditions be chosen in the entire lower extension.

Now apply Easton's lemma in A to the κ-cc P and the less-than-κ-closed dense suborder of T: forcing with T after P is less-than-κ-distributive. It follows that $P\times T$ adds no ordinal sequences of length less than κ over $A[G(P)]$, and the same holds of the indicated finite-top projected extension. In particular the actual finite-top model $B_n$ and B have the same bounded subsets of κ (both lie between $A[G(P)]$ and such a projected extension; the comparison can be made over any fixed generic by lifting along the projection in a further outer model). Equivalently,
\[
\mathcal P(\alpha)^{B_n}=\mathcal P(\alpha)^B\quad(\alpha<\kappa).
\tag{1}
\]
The argument is a top-stage specialization of the source's Lemmas 2.1 and 5.2. The finite set of forbidden colors is essential: with all countably many there is no value available at the new common maximum.

## 3. The enlarged normal filter

Let $\operatorname{Fix}(F)$ be the subgroup of Γ acting trivially in every coordinate in the finite set F. For $\eta<\kappa$, let $H_\eta$ be the subgroup consisting of automorphisms which fix pointwise the Boolean subalgebra of the full lower initial-stage product $\prod_{i<\omega}P_{i,\eta}$ (and hence fix its Boolean names for ordinal subsets). Use the usual complete initial-segment embeddings for the lower iterations. Set
\[
K(F,\eta)=\operatorname{Fix}(F)\cap H_\eta.
\]
Let $\mathscr F'$ be the filter generated by all these subgroups. They form a downward-directed base: the subgroup indexed by the union of the finite sets and by the maximum of the bounds is contained in both given subgroups.

The filter is normal even without claiming that each $H_\eta$ is normal. Indeed, if $\gamma\in\Gamma$ has finite active coordinate set a, then every $h\in K(F\cup a,\eta)$ is trivial on a and therefore commutes with γ, as the group is a coordinatewise restricted product. Such h belongs to $K(F,\eta)$, hence to $\gamma K(F,\eta)\gamma^{-1}$. This establishes closure of the filter under conjugation.

Let N be the model obtained by evaluating the hereditarily $\mathscr F'$-symmetric Boolean names in the R-extension over $V_2$. The standard symmetric extension theorem gives ZF. The change from the old filter is only that names can use the entire lower product up to a bounded η. A full top coordinate still requires a member of the finite set F.

## 4. Finite-top capture survives the change

**Claim.** Every set of ordinals in N belongs to some $B_n$.

Fix a Boolean name for a subset of an ordinal γ, whose stabilizer contains $K(F,\eta)$. If originally forced to be such a subset only in the actual generic, replace it by its canonical name for the intersection with γ. This preserves the support and forces it globally to be a subset of γ. Take n with $F\subseteq n$.

We need to check that truth of $\xi$ belonging to this name, for $\xi<\gamma$, is determined by the restriction to $R_n$. As in the source's proof of its Lemma 3.1, suppose two conditions p and q with compatible $R_n$ restrictions force opposite truth values. Strengthen their entire lower restrictions to a common extension, and strengthen their top restrictions on $i<n$ to be compatible. There are only finitely many remaining coordinates with nontrivial and conflicting top conditions.

For each such i, the two top stems can be treated as names over a bounded initial segment of $P_i$. To see this, bound their maxima using κ-cc, decide an upper bound for lengths, and take bounded nice names whose antichains have size less than κ. The direct limit and regularity give one bound for all their lower supports. Extend both stems to have the same order type and last point as required by the generator definition in §6. Explicitly the Cohen function $f_\kappa$ has arbitrarily far intervals of any prescribed length less than κ on which it has a constant value different from i; the relevant dense sets already exist in A. Choose one beyond both stems, with closed tail of order type $\tau+1$, where $\tau$ is an additively indecomposable ordinal bigger than both original order types. Appending this common tail gives the same new order type and maximum.

The BG generator interchanges these two top stems and fixes all lower conditions below its cutoff. We can arrange the cutoff above η as well as every name bound. In the source's definition one is allowed to increase the cutoff past the stem bounds. Alternatively require the common lower part to have a nontrivial coordinate above this bound before using the generator: there are cofinally many relevant Mahlo coordinates for each fixed i, since the initial atomic iteration can specify $n_\nu\ge i+1$ at a new Mahlo above any bounded support. Thus the generator acts trivially on the whole lower Boolean initial segment through η. These tail generators lie in $H_\eta$ and affect only their own i-coordinate.

Take the product of these finitely many generators outside n. It belongs to $K(F,\eta)$, fixes the ordinal-subset name, and takes the strengthened p to a condition compatible with the strengthened q. Both opposite truth values would therefore hold at compatible conditions, a contradiction.

Thus for each ordinal ξ the positive and negative decisions have disjoint projections into $R_n$. Equivalently one can make an $R_n$-name from the projections of all p forcing ξ to belong. Its evaluation equals the original set in the given generic. This proves the claim.

The proof handles sets of ordinals of arbitrary length, not only subsets of κ. In particular any N-sequence of subsets of κ indexed by an ordinal is captured by one finite-top model: code its graph by an ordinal pairing in $V_2$. A function from an ordinal less than κ to κ can be captured in the same way. Lemma 5.4 now implies that κ is regular uncountable in N; it has not collapsed even though the full collection of top clubs in the outer universe destroys its regularity.

Each individual club $C_i$ has a name supported by $\operatorname{Fix}(\{i\})$, so is in N, and the Cohen coloring $f_\kappa$ is in the ground $V_2$ of our symmetric forcing, hence in N.

## 5. The enlarged model's entire low rank is a ZFC rank segment

First prove $V_\kappa^B\subseteq N$. Fix $x\in V_\kappa^B$. As B is a ZFC universe with measurable κ, the transitive closure of x has size less than κ there. In B choose a well-founded extensional relation on an ordinal β less than κ coding that transitive closure with a distinguished element coding x. Using a ground ordinal pairing, its relation can be coded by a subset of some ordinal less than κ.

This code has a nice P-name consisting of fewer than κ many conditions, by the κ-chain condition of P. Each condition lies in the full lower product up to a bounded stage, and the sup of fewer than κ such bounds is less than κ. It is therefore a name on one complete lower initial-stage product. All automorphisms in $H_\eta$, for a suitable common η, fix its nice Boolean name, whose immediate subnames are check names for ordinals. The name is hereditarily symmetric for the enlarged filter; its code belongs to N. The distinguished point and domain are ordinals in N. Mostowski collapse performed in N recovers x, by absoluteness of the collapse of this genuinely well-founded extensional relation. This proves the inclusion.

For the reverse inclusion, finite-top capture and (1) show that
\[
N\cap\mathcal P(\alpha)=B\cap\mathcal P(\alpha)\qquad(\alpha<\kappa).
\tag{2}
\]
Only ordinal subsets have been used so far. To upgrade (2) to all low ranks, proceed by rank induction. If $V_\alpha^N=V_\alpha^B$ for $\alpha<\kappa$, there is in B a well-ordering enumeration $e:\beta\longrightarrow V_\alpha^B$ for some $\beta<\kappa$, because κ is inaccessible there. This enumeration has rank less than κ, so by the already proved inclusion it belongs to N. Every N-subset X of the common rank segment has index set $e^{-1}[X]\subseteq\beta$ in N by Separation, and this index set belongs to B by (2). Therefore X belongs to B. Limit ranks are handled by taking their unions. The induction yields
\[
\boxed{V_\kappa^N=V_\kappa^B}.
\]
Since κ is measurable hence inaccessible in B, this common rank segment satisfies ZFC. In particular local Choice is genuinely verified; it is not inferred merely from properties of ordinal sequences.

## 6. The coherent ultrafilter now measures all the enlarged model's subsets

Set $\mathcal U=\bigcup_{n<\omega}U_n$ in the outer forcing extension, and define externally
\[
U^*=\mathcal U\cap\mathcal P(\kappa)^N.
\]
We show this restriction is a member of N. Let $\mathscr A$ be the set of all hereditarily $\mathscr F'$-symmetric nice Boolean names for subsets of κ. Such names are a set, since they are represented by κ-indexed sequences of Boolean values and check names for the ordinals. Every N-subset of κ has a name in this collection by the usual canonical Boolean regularization, which preserves symmetry. The collection is invariant under Γ because $\mathscr F'$ is normal.

Use the equivariant ambient name $\dot{\mathcal U}$ from §1, item 4, to define
\[
\dot U^*=\{(\dot X,b):\dot X\in\mathscr A,\ b\leq\Vert\dot X\in\dot{\mathcal U}\Vert\}.
\]
The truth values transform equivariantly under Γ, and $\mathscr A$ is Γ-invariant. Hence this name is fixed by all of Γ. Every subname $\dot X$ appearing is hereditarily symmetric for the enlarged filter, so the whole name is hereditarily symmetric. Its evaluation is precisely $U^*$. This argument is the reason it is important to use the symmetry calculation for the actual finite-stage ultrafilters, not simply the existence of an ultrafilter in the original smaller symmetric model.

For every X in $\mathcal P(\kappa)^N$, choose n such that X belongs to $B_n$, by the capture lemma. Exactly one of X and its complement belongs to $U_n$, and coherence ensures the decision is unchanged at every later finite stage. The same common-stage argument proves finite intersections and upward closure among N-subsets, and nonprincipality (every $U_n$ is nonprincipal).

For κ-completeness take a sequence $\langle X_\xi:\xi<\delta\rangle$ of members of $U^*$ in N, with $\delta<\kappa$. Its ordinal graph code belongs to some $B_n$, so the entire sequence belongs to that model. Each $X_\xi$ belongs to $U_n$: it is in $B_n$ and in some $U_m$ externally; either m≤n and coherence applies directly, or an $U_n$-decision for the complement would contradict membership in $U_m$ by coherence. Since $U_n$ is κ-complete in $B_n$, the intersection belongs to $U_n$. Its membership in N follows from the sequence being in N. Thus $U^*$ is κ-complete in N.

We have shown directly that κ is measurable in N in the ordinary ZF sense.

## 7. No normal measure remains

The partition $\langle S_i:i<\omega\rangle$ of κ given by $f_\kappa$ belongs to N. Each $S_i$ is disjoint from the individual closed unbounded set $C_i$ belonging to N. There need not and does not exist one N-sequence of such clubs.

Suppose W were a κ-complete nonprincipal normal ultrafilter in N. The countable partition has a W-large piece $S_i$, by κ-completeness. On $S_i$ above $\min C_i$, the function mapping $\nu$ to the largest element of $C_i\cap\nu$ is defined and regressive: $C_i$ is closed and $\nu\notin C_i$. Its fibers are bounded because $C_i$ is unbounded. All bounded subsets of κ are W-null by uniformity, which follows from κ-completeness and nonprincipality. Thus this function on a W-large domain has no W-large fiber, contrary to normality. This proves there is no normal measure.

## 8. Consistency strength and scope

The reverse consistency implication is immediate using a relativized constructible model. In any ZF universe with a κ-complete nonprincipal ultrafilter U on an uncountable cardinal κ, form the standard predicate construction L[U]. It satisfies ZFC. The restriction of U to its subsets of κ is a set in this inner model: after its power set of κ is contained in one level, the U-predicate defines that restriction at a subsequent level. The restriction is again a κ-complete nonprincipal ultrafilter for all internally indexed sequences, since their intersections and complement operations agree with the ambient ZF operations. Thus the inner model has a measurable cardinal. Conversely one can start the above forcing in ZFC+GCH with a measurable without increasing the strength of ZFC+measurable, by the standard one-measure inner model construction from a normal measure in ZFC.

Consequently the new assertion is equiconsistent with ZFC plus a measurable. It answers exactly the §7 question of Bilinsky–Gitik and strengthens local Choice to equality of the full indicated rank segments. The original source's measurability, master-sequence invariance, and ordinary forcing constructions are credited; the new steps are the bounded-lower-support filter, its localization proof, the top-stage distributivity calculation in this setting, and the hereditary restriction of the ambient coherent measure name. The argument does not claim to answer the distinct Hayut–Karagila Question 3.14 concerning the *first* inaccessible cardinal.

## Audit / priority limitations (2026-12-29)

The author PDF specifies the question verbatim in §7, p.17. The final journal DOI is 10.1007/s00153-012-0302-y. Source §§4–6, Lemmas 5.2–5.4, 6.1–6.4 are the inputs enumerated explicitly above. The source's final symmetry proof is stated for an arbitrary name of an element of the finite-stage ultrafilter, and claims the ultrafilter is unchanged; this exact unrestricted nominal symmetry assertion is the key published input and should be independently checked in the published version if available. The author PDF is accessible; final journal full text was not retrieved. No new claim is made about reconstructing the source's master-sequence proof from scratch.

GitHub code search in Infinilux/xiaoti-kuangzuo at default branch state 693ed00 found no hits for Bilinsky or complete-notnormal, and broad searches for nonnormal measures / local rank Choice found neighboring but distinct results, not this problem. The later Bilinsky–Gitik paper "On ultrafilters in ZF models and indecomposable ultrafilters" (AML 65 (2026), 99–108, DOI 10.1007/s00153-025-00983-4, arXiv:2403.09329) concerns uniform-ultrafilter spectrum and does not state this local-Choice result in its abstract or displayed results. Exact author/question/title searches returned principally the 2012 paper and bibliographic/citation entries. Public-index searches for Bilinsky + normal measure with Hexagon and WRS did not yield an exact solution. These checks are not exhaustive, especially the authenticated/unindexed Hexagon corpus, and no priority guarantee is made. Candidate paper proof internally audited against the author manuscript (in particular Lemma 6.4 explicitly concludes that U(n) remains unchanged for an arbitrary name of one of its members). The full journal version and a fully independent verification of the imported master-sequence theorem remain outstanding. Not Lean-verified or peer-reviewed.