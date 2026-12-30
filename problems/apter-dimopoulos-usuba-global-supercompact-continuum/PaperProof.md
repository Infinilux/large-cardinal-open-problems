# A simultaneous continuum violation preserving all supercompacts and their measurable limit points

Candidate paper proof; the Theorem 4.3 branch only.

**Source and scope.** A. W. Apter, S. Dimopoulos and T. Usuba, *Strongly compact cardinals and the continuum function*, Annals of Pure and Applied Logic 172 (2021), 103013, [DOI](https://doi.org/10.1016/j.apal.2021.103013), [arXiv:1901.05313v3, §4–5, pp.12–13](https://arxiv.org/pdf/1901.05313v3#page=12). The **published Question 5.5** ([publisher, §5](https://www.sciencedirect.com/science/article/pii/S0168007221000713)), numbered 5.4 in arXiv v3, asks for analogues of Theorems 4.1, 4.2 and 4.3 preserving all supercompact limits of supercompact cardinals. We prove the unrestricted analogue of Theorem 4.3 (the simultaneous violation branch), removing both its hypothesis of a unique supercompact limit of supercompact cardinals and its upper bound on inaccessible cardinals. This does not claim the arbitrary Easton-function branches of Theorems 4.1 and 4.2.

**Theorem.** Suppose V satisfies ZFC+GCH. There is a set-forcing extension, or a progressively closed definable class-forcing extension in the proper-class case, W satisfying ZFC, such that:
1. The supercompact cardinals of W are exactly the supercompact cardinals of V.
2. The measurable limit points of the supercompact cardinals of W are exactly those of V.
3. For every ordinal κ in either of those two classes, κ, κ⁺ and κ⁺⁺ are preserved as cardinals, and W satisfies 2^κ=κ⁺⁺.

In particular every ground-model supercompact limit of supercompact cardinals is preserved. When V satisfies compactness coincidence, all its strongly compact cardinals are preserved, by the usual Menas theorem for measurable limits of supercompact cardinals. We do not assert preservation of every other ground-model cardinal, nor of arbitrary strongly compact cardinals in models without compactness coincidence.

The main innovation is a lottery with two independent coordinates, a set forcing and a delay. At a target cardinal the arbitrary forcing alternatives must themselves preserve measurability and give precisely the desired continuum value; a special Cohen alternative is always admitted. The target-model measurability requirement is checked using an *independently proved local measurable preservation theorem*, not assumed from the supercompact conclusion. A minimal normal measure at a measurable limit point makes that point unmeasurable in the target, thereby permitting a trivial or Cohen lottery choice with a long delay. Supercompactness is then recovered separately by anticipating an entire set-length tail.

## 1. Ground model bounds

Let T be the definable ground class of supercompact cardinals together with measurable limits of supercompact cardinals, and L be the definable class of inaccessible limits of supercompact cardinals (not necessarily measurable). For every ordinal α define:
- h(α)=the least cardinal λ≥α for which α is not λ-supercompact if α is an infinite cardinal which is not supercompact, and 0 otherwise;
- a(α)=the least member of T strictly above α if α∈L and there is such a member, and 0 otherwise;
- b(α)=max(h(α),a(α), (|α|⁺⁺⁺)^V, α+ω). At inaccessible stages α the third term is α⁺⁺⁺.

All these are first-order definable in the ground universe, not being recomputed after forcing. For every κ∈T and α<κ, h(α)<κ. Indeed for κ supercompact, if α were λ-supercompact for every λ<κ, a sufficiently strong embedding at κ fixing α, with j(κ) above any prescribed cardinal λ and target containing all sets relevant to λ-supercompactness at α, would transfer λ-supercompactness of α to V. Thus α would be supercompact, when h(α)=0. If κ is merely a measurable limit of supercompacts, apply this argument at a supercompact between α and κ.

Also a(α)≤κ for α<κ. Equality can hold for at most one such α. If a(α)=κ, then α is an inaccessible limit of supercompacts, and there is no supercompact in (α,κ). No distinct α'∈(α,κ) can therefore be a limit of supercompacts. If κ is itself a limit of supercompacts, all a(α) for α<κ are strictly below κ. Consequently

(*) b(α)<κ for all α<κ except possibly one α₀ with b(α₀)=κ; the exception requires κ not to be a limit of supercompacts.

The point of restricting the a-coordinate to L is precisely this one-exception property. All actual lottery delays below κ will be strictly below κ. The exceptional earlier stage, if it is active, will be handled by selecting its actual lottery branch before comparing iterations.

We need two kinds of embeddings.

**1A. Supercompact embedding with a long h-bound.** Suppose κ is supercompact. Given any cardinal τ, choose θ≫τ a strong limit cardinal of cofinality at least κ. Then θ^{<κ}=θ. On P_κ(θ) choose a Mitchell-minimal normal fine measure U, and write j:V→M for its ultrapower. The ordinary Mitchell order on normal fine measures on a fixed P_κ(θ) is well founded (see e.g. E. Carmody, *Mitchell rank for supercompactness*, [published text, p.596](https://api-diamond-oa.lib.cam.ac.uk/server/api/core/bitstreams/b5226c7b-1d94-4e15-a3c9-e80b36123fec/content#page=10)). M^θ⊆M and j(κ)>θ. For every cardinal ξ<θ all subsets of P_κ(ξ) and every old normal fine measure thereon are in M: the relevant objects have hereditary cardinality <θ, except for harmless ordinal elements, and θ-closure suffices. Thus M regards κ as ξ-supercompact for every ξ<θ. But M cannot regard κ as θ-supercompact, since M and V agree on P_κ(θ) and its power set (of size θ and 2^θ respectively, with each individual subset coded by a θ-sequence), and a normal fine measure there in M would be a genuine ground measure strictly below U in the Mitchell order. Hence j(h)(κ)=θ and j(b)(κ)≥θ. In particular κ is not fully supercompact in M. If κ is not a limit of supercompact cardinals in V, it is not such a limit in M either: for each α<κ, being fully supercompact is agreed by elementarity, since j fixes α. So in the isolated case κ∉T^M.

**1B. A nonmeasurable target at a measurable limit point, with a long cover.** Let κ be a measurable limit of supercompacts, including the case κ is itself supercompact. Given any sufficiently large ordinal cardinal θ, take a Mitchell-minimal normal measure on κ and its ultrapower i:V→N. N^κ⊆N. N thinks κ is inaccessible but not measurable; it thinks κ is a limit of supercompacts by elementarity on ordinals below κ, and i(κ) is a measurable limit of supercompacts. Let γ be the least supercompact above κ in N. It exists below i(κ). It is also the least member of T^N above κ: between κ and γ the supercompact cardinals are bounded by κ, so no point can be a measurable limit of them. By supercompactness of γ in N, take k:N→M with critical point γ, k(γ)>i(θ), and closure at least i(θ) within N. Put j=k∘i. Then M^κ⊆M in V, κ remains nonmeasurable in M (k fixes the low-rank universe containing all putative measures on κ), and κ∈L^M. In particular

    j(a)(κ)=k(γ)>i(θ),     j(b)(κ)>i(θ).

The set s=k''i(θ) belongs to M, has order type i(θ), and covers j''θ. Its M-size is less than k(γ) and therefore less than j(κ)=k(i(κ)).

There is a map π:s→θ in M satisfying π(j(ξ))=ξ for every ξ<θ. To construct it, fix in V for each ξ<θ an ordinal-valued function f_ξ on κ representing ξ in the normal ultrapower N. In N the function p on i(θ) given by

    p(β) = i(⟨f_ξ : ξ<θ⟩)(β)(κ)

satisfies p(i(ξ))=ξ. Because p is a sequence of ordinals of length i(θ), the closure of M within N gives p∈M. Compose p with the increasing enumeration inverse of s (the map sending k(ζ) to ζ for ζ<i(θ)), replacing values outside θ by 0. This proves the assertion, without needing j to be a single-ultrafilter ultrapower.

All embeddings used here are definable from set parameters. In particular j restricted to any set is available in V for the subsequent reconstruction of measures.

## 2. Delayed lottery iteration

Define an Easton-support iteration P (all set-length initial segments of one definable recursion). First add one Cohen real. Its remaining potential active stages are ground inaccessible cardinals α. At stage α, if a previously selected delay d is ≥α, the stage is trivial. Also make the stage trivial unless α is still inaccessible in the current extension. Otherwise take the following lottery, using the ground bounds b(α) and ground classification α∈T.

An alternative is a pair (d,Q), where d is an ordinal with

    (α⁺⁺)^V < d < b(α),

and Q is an underlying-ordinal-coded partial order on some ordinal of cardinality and order-code domain <d in the current model. Require Q to be α-directed closed (directed sets of size <α have lower bounds). It is convenient to choose underlying ordinal <d, so that the branch has density ≤|d| in the ground cardinal bound calculation. The lottery first chooses this pair, then forces with Q. The selected d becomes the new delay marker: all stages in (α,d] are trivial.

If α∉T, allow every such Q, including the trivial forcing. If α∈T, allow:
- the Cohen forcing Add(α,(α⁺⁺)^V), whenever the ordinal code fits and the current model regards α⁺,α⁺⁺ as the ground values and 2^α=α⁺; and
- every such α-directed closed Q which forces that α is measurable, the two successor cardinals of α in the current ground of Q remain cardinals, and 2^α equals that second successor.

The Cohen alternative is the special unconditional alternative with respect to measurability (it has the stated elementary arithmetic precondition). We shall show that at every κ∈T this precondition holds and hence the lottery is nonempty. For definiteness if an attempted stage has no eligible choices, use trivial forcing; this provision is never used at a target cardinal, as proved below. All forcing alternatives are taken with their actual underlying ordinal-coded presentations, so a large set forcing can enter a lottery if it is isomorphic to a code of size <d; the generic extension and directed closure are unchanged by the isomorphism.

The iteration uses ordinary reverse/Easton supports, with direct limits at ground inaccessible cardinals. In quotient presentations after fixed generics, coordinates forced trivial are omitted. This convention is forcing-equivalent to including trivial coordinates. This is a definable forcing recursion from ground T,L,b, so it is also the recursion used by every elementary image, with these ground predicates interpreted in the image ground.

If T is bounded, run the iteration through every member of T, i.e. for length sup{κ+1:κ∈T} (the trivial T=∅ case is immaterial). If T is unbounded, run the proper class iteration. We first reason about its set-length prefixes. P_κ denotes the iteration up to, but not including, stage κ, so it includes the initial Cohen real.

## 3. Size, agreement, and closure facts about the iteration

Fix κ∈T.

**3.1. Small presentations below κ.** Every actual selected d at an earlier stage α<κ satisfies d<κ by (*). Apart from the possible single exceptional α₀, b(α)<κ. Induction through α<κ (with the usual nice-name set presentation of a bounded ordinal-coded forcing) makes P_α of size <κ when there is no earlier exceptional lottery. At each step all names for bounded ordinal-coded partial orders are of hereditary cardinality <κ; power sets of sets of size <κ and support sets bounded below κ have size <κ because κ is strongly inaccessible in V. At the exceptional lottery α₀, the collection of alternatives can have size κ, but each branch individually has size <κ and is selected by extending a condition in P_{α₀} to decide its marker and the underlying ordinal bound, and a name for the actual poset. Such names may be taken of hereditary cardinality <κ. Restriction to this chosen branch restores the <κ-sized presentation for every prefix below κ. If the stage is inactive, decide that instead; there is then no exceptional forcing. There are at most κ such branch-restriction conditions in a dense presentation, since there are κ many bounded graph names of size <κ over P_{α₀}. This gives a dense set of P_κ of size ≤κ by the direct limit at the inaccessible κ. More explicitly, the presentation is the union of κ many size-≤κ restricted presentations, each a direct limit of κ many forcing sets of size <κ. Every bounded prefix has a dense set of conditions below which its forcing is equivalent to one of size <κ.

**3.2. A bounded-marker cone lemma and closure of tails.** We use the following general elementary size observation, not an assumption that all ground inaccessibles survive. Suppose γ is a ground inaccessible, α<γ, and p∈P_α forces that every active delay chosen before α is at most a fixed ordinal ν<γ. Then P_α below p has a dense presentation of size <γ. Indeed restrictions p↾β force the corresponding assertions about all coordinates below β: a contrary extension of a restriction could be concatenated with p's tail, contradicting p's forcing assertion. At an active coordinate β, the permitted lottery branches below this restriction and p(β) now all have markers ≤ν and underlying ordinal-coded forcings of size ≤|ν|. If p(β) is still the lottery top, all choices under this prefix must satisfy the bound, since otherwise one could extend p through a forbidden branch. Hence below the successive restrictions of p, at every step the available alternatives have codes drawn from bounded ordinal graphs, and the nice names for them over a <γ-sized presentation form a set of size <γ. At a limit <γ, the usual supports and names give the same size bound by regularity and strong limit of γ. This induction constructs dense presentations of the cones below p↾β, translating its fixed names when necessary. In particular the bound is uniform for *every* ground inaccessible γ>max(α,ν). No global restriction on lottery choices in unrelated cones is asserted.

Now fix any actual generic prefix G_α. There is at most one previously selected delay d that is ≥α, since after its selection no further active stage occurs through d. All other actual delays are <α. If there is such a crossing, put ν=max(α,d); otherwise put ν=α. By the forcing theorem some p∈G_α forces that all earlier markers are ≤ν and forces the dormant interval from α through d if a crossing occurs (choose a condition deciding the existence and value of the crossing). The bounded-marker cone lemma shows that every ground inaccessible β>ν remains regular in V[G_α]. All potential support coordinates from α through d, when d is present, are forced trivial and are omitted from the quotient. The usual quotient presentation by the corresponding Easton-support tail in V[G_α] is valid here even for supports newly chosen in V[G_α]. In fact fix a prefix name for such a tail support and a condition forcing its boundedness at the ground inaccessible limits above ν and its avoidance of the dormant interval. Below the bounded-marker cone this prefix forcing has density <β at every such inaccessible β. For each β the name for a bound on the support below β has <β possible values on a maximal antichain, so their supremum is <β in V. The set of all possible support coordinates is consequently a ground Easton support containing the named support. Padding with trivial conditions and recursively translating the coordinate names gives the usual full-iteration presentation of the tail condition. This proves the support-covering clause needed for factoring the ground iteration; the same proof applies to the union of supports in a directed-family lower-bound argument. Therefore for every ordinal ξ<α, the tail starting at α is closed for directed systems of size ≤|ξ| in V[G_α]: union the supports in that model. At every ground inaccessible limit β>ν, their union is bounded by regularity of β and |ξ|<α≤β; at α≤β≤ν there are no intervening nontrivial coordinates (except if ν=α, when there is no interval). Recursion through this union produces a lower bound using the local directed closure at every active stage, which is a still-inaccessible cardinal >ξ. This is the standard directed-closure proof of an Easton-support quotient, and it only uses regularities in the quotient ground, not regularity after later forcing.

The same argument proves the stronger closure after a selected branch at stage α: cut at α+1, with its selected marker d>α. Every earlier delay is <α and this one is d, so the cone lemma gives regularity of all ground inaccessible limits β>d in that extension. The rest of the tail, dormant through d, is closed for directed systems of size ≤ρ for every size bound ρ<d. In fact it adds no sequences of length ρ. This applies equally in each elementary target's own forcing ground.

Finally, for a target κ, the entire tail beginning at κ (including its stage-κ lottery) is <κ-directed closed in V[G_κ]. All ground inaccessible limits strictly above κ are regular there by the size-κ presentation in §3.1, and their union-of-support bounds hold for <κ many conditions; the support-covering argument in the preceding paragraph works with the uniform density κ<β. Each local nontrivial stage is a still-inaccessible cardinal ≥κ and hence supplies the needed directed lower bound. This closure uses no forced preservation of an inaccessible by an unrelated earlier large lottery.

**3.3. κ stays inaccessible before its stage.** All actual earlier delays are <κ, by (*). For any ordinal ξ<κ choose a cut α with ξ<α<κ. The unique crossing delay at α, if any, is still <κ. Thus the argument of §3.2 gives in the chosen generic prefix a condition under which P_α is of density <κ, and the remainder through P_κ adds no ξ-sequences. Such a prefix preserves regularity of κ and has 2^{|ξ|}<κ by the ground strong limit and the name count. Since this applies to every ξ<κ, P_κ cannot singularize or collapse κ, and κ remains strong limit. Thus κ is inaccessible in V[G_κ]. The size-κ dense presentation from §3.1 additionally preserves κ⁺ and κ⁺⁺; the nice-name count under ground GCH gives 2^κ=κ⁺ there.

**3.4. Initial segment agreement under the embeddings of §1.** Both kinds of embeddings have target closed under κ-sequences. For α<κ the ground classification α∈T, α∈L is agreed by elementarity at the fixed α, and b(α) is fixed if <κ. Thus below κ the only possible discrepancy in the iteration definition is the single exceptional α₀ of (*), whose lottery may be enlarged in the target. Restrict both to the *actual* chosen branch there, including the delay. More precisely, choose a condition in the earlier generic together with the low-rank P_{α₀}-name for the chosen ordinal-coded Q and its delay, which decides the branch; the interpretation of Q need not already be in V. Its ordinal bound and this name are fixed by j; all α₀-directed closure, successor, continuum and measurable-preservation eligibility tests for this bounded Q are the same in V and M, since they concern rank <κ and the two models have the same V_κ before the exceptional stage under their common small forcing. Thus the branch is available in the image lottery, and its restricted forcing agrees.

After this restriction, inductively the presentations of both iterations below κ agree, under the canonical low-rank naming and support convention. At every bounded later prefix their common <κ-sized presentation and M^κ⊆M give agreement on the bounded forcing alternatives and their tests, and on all support sets. At the direct limit κ this yields identical restricted forcing presentations. Consequently the actual G_κ gives an M-generic initial segment in j(P_κ) up to κ, containing the images of the ground P_κ conditions in G_κ. Indeed a condition in G_κ can be strengthened in G_κ to decide the exceptional branch and represented in that cone, where its bounded code is fixed. We identify this image generic prefix with G_κ, since both give the same extension M[G_κ] under the branch isomorphism. This also gives (M[G_κ])^κ⊆M[G_κ] in V[G_κ]; for the supercompact embedding from §1A the corresponding θ-closure holds. This is the usual closure lemma for common forcing of size ≤κ, applied to the identical restricted presentation. Its proof collects, along an antichain of size ≤κ for each coordinate, the possible names for a sequence of target-model objects, and uses the ground model closure to put the collected name in the target.

All earlier actual delays are <κ and κ is inaccessible after P_κ in V and M, so stage κ is active in both the ground iteration and the lifted image iteration. The delay chosen at stage κ of the latter can be as large as the large value of j(b)(κ) permits. In particular it can be chosen strictly above any bound in §1A below θ, or above i(θ) in §1B while below k(γ). The tails after that choice start strictly beyond the chosen delay.

## 4. Local measurable preservation

We prove, for every ground κ∈T, that P_κ already preserves its measurability, and that Cohen forcing Add(κ,κ⁺⁺) over V[G_κ] preserves its measurability. This is independent of any later assertion that κ remains supercompact.

### 4A. κ a measurable limit of supercompacts

Use §1B, choosing θ larger than the cardinality of the nice-name supply for subsets of κ under P_κ followed by Add(κ,κ⁺⁺), say θ>2^{κ⁺⁺} in V. The size of these forcings is bounded by κ⁺⁺ after a dense presentation and the nice-name bound in V is enough; also Q=Add(κ,κ⁺⁺) has its usual κ⁺⁺ size in V[G_κ], using κ inaccessible and κ⁺⁺^{<κ}=κ⁺⁺ under GCH and the size-κ prefix. The target thinks κ is *not measurable in its ground* and thus is not in T^M. Its stage κ lottery is unrestricted. Choose a marker d>i(θ) with d<j(b)(κ). For preservation under P_κ alone, choose the trivial alternative at stage κ. For preservation after the Cohen forcing, choose that exact Cohen forcing at stage κ, using the actual generic g. Since M[G_κ] is κ-closed, the Cohen conditions of size <κ in the two models agree, and this forcing admits an ordinal code fitting below d in M[G_κ]. (Its external cardinality is κ⁺⁺, so its internal cardinal size as an ordinal is below the ground (κ⁺⁺)⁺, and d>i(θ) exceeds this.) Use the isomorphic coded generic if the lottery uses a code. In both cases, by §3.4 we can extend the image generic by forcing externally with the target tail Ptail. Lift

    j:V[G_κ] → M[G_κ][g][Gtail],

with g omitted in the trivial case. Internally the tail is closed for directed systems of size ≤i(θ), hence adds no subsets of s=k''i(θ).

If g is the Cohen generic, write δ=κ⁺⁺ and C=⋃g:κ×δ→2. In M[G_κ][g] use the map π from §1B to define q with domain κ×(s∩j(δ)) by

    q(β,ζ)=C(β,π(ζ)) if π(ζ)<δ, and 0 otherwise.

This set has size at most |s|·κ<j(κ) in the target and extends every j(p), p∈g: p has size <κ, hence j(p)=j''p, and π(j(ξ))=ξ. The image j(κ) is in T of the target ground by elementarity and is inaccessible after its image prefix by §3.3, so q remains a condition in j(Add(κ,δ)). Force beneath q externally to add the image generic and complete the lift

    j:V[G_κ][g] → M[G_κ][g][Gtail][j(g)].

In the trivial case simply use the previous lift. The last image Cohen forcing in the Cohen case is <j(κ)-directed closed internally, so the internal tail followed by that forcing adds no subsets of s. This is precisely the cover-seed master argument used in Usuba's Theorem 3.1 of the source, with the cover and inverse map explicitly supplied in §1B.

To recover a normal measure in the desired extension V[G_κ][g] (or V[G_κ]), let e:θ→P(κ) enumerate all its subsets of κ, with repetitions if needed. In the fully lifted target form

    t = {ζ∈s∩j(θ) : κ∈j(e)(ζ)}.

The set t⊆s already lies in M[G_κ][g] (or M[G_κ]) by the internal closure just proved. Since j''θ⊆s, the derived measure is exactly

    U* = {e(ξ) : ξ<θ and j(ξ)∈t}.

This belongs to V[G_κ][g] (or V[G_κ]), since t does and the original embedding's restriction to θ is a ground set. Critical point κ and seed κ give a genuine normal κ-complete nonprincipal ultrafilter on κ, measuring every subset there. No external θ-closure of the composite target was assumed.

### 4B. κ an isolated supercompact

Use §1A, selecting θ very large. Its target regards κ as neither supercompact nor a limit of supercompacts, hence κ∉T^M, so again the image lottery stage κ can choose the trivial alternative or the actual Add(κ,κ⁺⁺) and a long marker d<θ beyond all bounds for the measure argument. Initial agreement is §3.4 (including its one exceptional stage). Lift through the target tail, and in the Cohen case take the usual directed master for j''g, available by the high closure. More explicitly the target after the common prefix and chosen branch is closed under θ-sequences in the ambient extension; its tail, internally ≤ρ-directed closed for all ρ<d, is externally so for ρ<d. After forcing with that tail closure under such sequences is retained, since the tail adds no such sequences of old names, so j''g of size <d belongs to the target. The image Cohen forcing supplies its lower bound, and the lift is completed. The tail and final image forcing add no sequences up to the chosen sufficiently large bound ρ<d, so the derived normal measure on κ is already in the desired extension. This is also the general supercompact lift argument in §5 with a trivial or Cohen choice at the image lottery.

### 4C. Actual local and later preservation

By §3.3 and §§4A–B, at every κ∈T its actual stage is active, the preceding model has 2^κ=κ⁺ and κ is measurable, and the special Cohen option fits in the lottery. Hence the actual lottery is never empty. If it chooses that option, §§4A–B prove measurability of κ after the stage and the ordinary Cohen arithmetic gives 2^κ=κ⁺⁺, preserving κ⁺ and κ⁺⁺. If it chooses another allowed forcing, these same conclusions hold by its defining eligibility condition. All later stages after the selected branch are dormant through d>(κ⁺⁺)^V and then have the tail closure of §3.2, sufficient to preserve κ's measure, power set, and the two successor cardinals. Thus every ground member of T remains measurable and has the desired continuum value in every set-length continuation of the iteration that includes its stage.

This argument used no anticipation of the full supercompactness theorem. In particular the check that a whole tail preserves measurability in the next section is not circular.

## 5. Global supercompact preservation

Fix a ground supercompact κ and any ordinal λ≥κ. Choose a set-length cutoff of the actual iteration after the κ-stage, at a target cardinal η>λ if T is unbounded; in the bounded case take the entire set forcing. Let Q be the full quotient forcing for this segment starting *at* stage κ, in V[G_κ]. By §3.2 it is <κ-directed closed; take an isomorphic ordinal code of the whole poset (not merely a dense subset, so directed closure is retained). By §4C, Q forces that κ is measurable, preserves its two current successors, and 2^κ=κ⁺⁺.

Choose in V θ a strong limit cardinal of cofinality at least κ, very far above the size of Q (use a ground ordinal/name bound), the desired λ, and the number of subsets of P_κ(λ) that can exist after this set forcing. For example one can bound the name supply by using a ground dense presentation of P_κ (size ≤κ) and a P_κ-name for the ordinal-coded Q whose domain is bounded by a ground ordinal; strengthen the initial condition to decide this bound. Fix τ<θ above all these bounds. Use §1A to get j:V→M, M^θ⊆M, j(b)(κ)≥θ.

By §3.4 the prefix up to κ has the common generic G_κ, and closure under θ-sequences is retained. In particular Q (in its ordinal coding) is in M[G_κ] and has the same directed closure. Also M[G_κ] recognizes that Q forces the three properties just established in V[G_κ]. For completeness, Q has size <θ, so the common generic extension by Q maintains θ-sequence closure between the two models. They consequently agree on P(κ), its successor calculations, and on every normal measure on κ when 2^κ=κ⁺⁺; a measure is a set of size ≤κ⁺⁺<θ of subsets of κ. If the internal forcing relation disagreed, choose a V[G_κ]-generic through a condition asserting disagreement; agreement in that extension contradicts it. The current successor cardinals are the same by the high closure as well.

Accordingly Q is an allowed image stage-κ lottery alternative, whether κ∈T^M or not. If κ∈T^M the restrictive eligibility test is satisfied by the preceding paragraph, and if not it is unrestricted. Choose Q together with a delay d between τ and θ. The image iteration factors below that choice as its common initial forcing P_κ, the forcing Q, and an internally ≤τ-directed closed tail Ptail (by §3.2).

Let g be the actual Q-generic. The model M[G_κ][g] is still θ-closed in V[G_κ][g]. Thus Ptail is actually ≤τ-directed closed in V[G_κ][g] (every ambient directed system of that size is in the target). Force externally with it and lift

    j: V[G_κ] → M[G_κ][g][Gtail].

In the outer forcing extension the last target is τ-closed: to see this, name each term of a τ-sequence by an old target name for the tail forcing; the sequence of names may be chosen in the outer extension and, by ≤τ-distributivity of the tail, is in the earlier ambient model, hence in the earlier target by its closure. Evaluating this sequence establishes the assertion.

Now j''g is a directed set of size ≤τ in this target, so there exists a master condition in j(Q), by its internal <j(κ)-directed closure and j(κ)>θ>τ. Force externally below that master to obtain j(g) and the full lift

    j: V[G_κ][g] → M[G_κ][g][Gtail][j(g)].

The same closure argument transfers the internal <j(κ)-directed closure of j(Q) to external ≤τ-directed closure at this step. Thus the combined two external tail forcings add no sequences of length ≤τ. The lifted embedding derives the normal fine measure

    U_λ = {X⊆P_κ(λ) in V[G_κ][g] : j''λ∈j(X)}.

Here j''λ belongs to the ground M by θ-closure. The measure is a subset of a set of size ≤τ from V[G_κ][g], since τ was chosen above the name supply. The external tail forcings cannot add it, so U_λ belongs to V[G_κ][g] itself. Therefore κ is λ-supercompact there.

In the proper-class case, the actual cutoff η is inaccessible in V[G_η] by §3.3. The tail from η is <η-directed closed, so it adds no subsets of P_κ(λ), which has size <η, nor any relevant small sequences, and U_λ remains a normal fine measure in the final class extension. In the bounded case the cutoff already is the final forcing. Since λ was arbitrary, every old supercompact is fully supercompact in the final extension. This includes those which are themselves measurable limit points of supercompact cardinals.

## 6. Final class, exactness and prior work

For an unbounded T, the definable class iteration is progressively closed: for every desired set-rank/closure bound choose a sufficiently large κ∈T; its set prefix has density ≤κ, and the tail from κ is <κ-directed closed with the Easton support argument of §3.2. The usual progressively closed Easton class forcing construction therefore gives a ZFC extension (equivalently work in a GBC ground expansion, using the definable set-length recursion). There is no reliance on a new class of ordinals as an extra parameter in the definition. In the bounded case use the stated set prefix.

By the initial nontrivial Cohen real and the directed-closed tail (all later active stages are inaccessible), each relevant set forcing admits a closure point at ω. Hamkins' gap forcing theorem, in the form recorded as source Theorem 2.7 and its following paragraph, precludes new measurable cardinals and new degrees of supercompactness. In a proper-class extension, apply this to a set prefix containing a putative new measure, sufficiently long that its domain and all relevant subsets are stabilized; progressive closure supplies such a prefix. In particular a final supercompact must have been λ-supercompact in V for every λ, and a final measurable must have been measurable in V. Combining §§4–5, the SC class is exact and the measurable SC-limit class is exact. The continuum and cardinal assertions follow from §4C. This proves the theorem.

References used:
- Apter–Dimopoulos–Usuba, above, especially Corollary 2.6 (Menas measurable limit of supercompacts strongly compact), Theorem 2.7 (gap), Theorem 3.1 (Cohen cover-seed master), Theorem 4.3 and Question 5.4 (arXiv v3).
- J. D. Hamkins, *The Lottery Preparation*, Ann. Pure Appl. Logic 101 (2000), 103–146, [arXiv:math/9808012](https://arxiv.org/pdf/math/9808012), Theorems 3.7–3.10 and Corollary 4.6 (seed coding and directed master).
- Standard normal-measure and normal fine two-cardinal Mitchell orders. The latter is used in the normal fine setup, not the ill-founded general rank-into-rank extender order.

Novelty check (bounded, not a universal priority claim): refreshed Infinilux/xiaoti-kuangzuo main and searched for arXiv:1901.05313, the paper title and the phrase “supercompact limits of supercompact cardinals”; no match. Searched web/arXiv for exact question phrasing and combined author names + global simultaneous continuum violation, retaining the original source, Menas continuum work, and older lottery-preparation literature as precursors. No later direct solution surfaced. Hexagon Math indexed-works searches returned zero results for “supercompact limits continuum function”, “supercompact measurable limits GCH failure”, and “global continuum violation supercompact” (one longer combined-author query returned HTTP 400 and is not treated as a negative result). The publisher text confirms the final question is 5.5: its additional referee question 5.3 causes the renumbering from arXiv v3. Theorem 4.3 is unchanged. The paper proof has been independently checked internally, including the bounded support cones, local measure recovery, master condition, and scope. No Lean or external peer review.
