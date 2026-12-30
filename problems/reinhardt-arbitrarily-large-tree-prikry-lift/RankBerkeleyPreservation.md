# Preservation of rank-Berkeley cardinals by tree-Prikry forcing

**Supplementary candidate paper proof to CHEESE Problem 22.** This is an independently stated preservation theorem related to the same fixed-point method. We have not identified a precise separately numbered open question asking exactly this theorem, so it is not presented as a separate original-question solution. The result concerns set forcing in ZF, not class forcing or arbitrary forcing.

## Theorem

Suppose ZF holds, λ is rank Berkeley, and U is a well-founded ultrafilter on an ordinal d (not necessarily normal or uniform). The tree-Prikry set forcing P(U) preserves that λ is a cardinal and is rank Berkeley.

More precisely, for every ground ordinal θ>λ and ζ<λ, in the forcing extension there exists an elementary e:V_θ→V_θ with ζ<crit(e)<λ and e(λ)=λ. Here V_θ denotes the rank segment computed in the extension. This also holds for U on a well-orderable set, by transporting U to an ordinal through a ground bijection. In particular all ground rank-Berkeley cardinals are simultaneously preserved by this forcing.

When U is uniform on a ground uncountable regular d, this shows that its cofinality can be changed to ω while preserving rank-Berkeleyness, without supposing a global Reinhardt class. Indeed, each condition can extend its stem by an arbitrarily high member of its U-large successor set, so the new countable sequence is cofinal in the same ground ordinal. The forcing need not preserve other cardinals or cofinalities. This theorem does not assert that every class-forcing iteration of these posets preserves rank-Berkeleyness.

## 1. Ingredients and the finite reflection step

We use two existing ingredients.

* A rank-Berkeley cardinal λ gives, for each rank V_b with b>λ and each lower bound ζ<λ, an elementary self-map of V_b with critical point between ζ and λ that also fixes any prescribed finite tuple of ordinals in V_b. This is the ordinal-coding observation of Adkisson–Ben Neria, [arXiv:2511.07622v1, Remark 10, PDF p.4](https://arxiv.org/pdf/2511.07622v1#page=4): one moves to a higher successor rank whose last ordinal codes b and the tuple, chooses the rank-Berkeley embedding there, and restricts to V_b. No arbitrary set parameter is required to be fixed.
* For an ordinal d the Ketonen order on the set B(d) of well-founded ultrafilters on d is well-founded in ZF. Its definition is recalled in Goldberg, *Choiceless cardinals and the continuum problem*, [author manuscript p.25, before Lemma 7.6](https://math.berkeley.edu/~goldberg/Papers/ChoicelessCardinalsContinuum.pdf#page=25), where it is used to show invariance of ultrafilters with fixed underlying ordinal and Ketonen rank. Use the same order and its set-ranking function. If U is an ultrafilter on d, well-founded here means that for every ordinal ν, the order on ν^d/U induced by the ordinal order is a wellorder.

For precision, all the following are first-order properties of sets in ZF: being such a well-founded ultrafilter, the Ketonen order on B(d), being assigned rank ξ by that set order, the tree-Prikry ordered set P(U) on d, the canonical name levels and forcing-relation set constructed in §2, and the checked-name and finite-tuple-name constructions. In the case of the Ketonen rank, one first defines B(d) by Separation on P(P(d)), defines the set relation, and then asserts that there is a rank function for that relation with the specified value at U. For well-foundedness, the quantified ordinal ν is allowed to range over all ordinals of the universe. For the uniform satisfaction and forcing-relation set of §2, the use of the set-structure satisfaction predicate is important: one fixed first-order formula defines it, rather than requiring correctness for infinitely many formulas at once.

Given any prescribed bounds and any particular finite list of these defining formulas (including their subformulas), the ordinary finite-formula Lévy reflection theorem in ZF yields arbitrarily high limit ordinals b such that V_b and V agree on those formulas with parameters in V_b. We will choose such a b strictly above all ranks and ordinals of the data we use. In particular b exceeds d+ω. Reflection is used only for a **finite** list of fixed formulas, not an assertion that V_b is fully elementary in V.

## 2. Canonical bounded names and a uniform satisfaction-forcing set

Let P=P(U) as defined in Adkisson–Ben Neria, [Definition 19, p.7](https://arxiv.org/pdf/2511.07622v1#page=7). Its conditions are finite stems together with U-large trees, ordered by finitely many direct and one-point extensions. Write 1 for its weakest condition. We use the name convention that a name is a set of pairs (σ,p), where σ is a name and p∈P.

For each ordinal θ define the set of names N_θ recursively by

    N_0 = ∅;
    N_{α+1} = P(N_α × P);
    N_θ = ⋃_{α<θ} N_α, for nonzero limit θ.

On the right the first P denotes the power set operation, and the second denotes the underlying forcing set. All these are genuine names, by induction, and the sequence is increasing. For every P-generic G,

    {τ_G:τ∈N_θ}=V_θ^{V[G]}.                                  (1)

Proof is by induction. At a successor stage, every name in N_{α+1} evaluates to a subset of V_α^{V[G]}. Conversely, if X⊆V_α^{V[G]} has a (possibly high rank) ground name σ, then

    τ = {(ρ,p)∈N_α×P : p forces ρ∈σ}

is a name in N_{α+1}. For every x∈X use the induction hypothesis to take a single ρ∈N_α evaluating to x and the truth lemma to find p∈G forcing ρ∈σ. The two inclusions give τ_G=X. At limit stages take unions. This uses no maximal principle or sequence of witness choices.

Let

    Vdot_θ = {(τ,1):τ∈N_θ}.

This is a name for the entire set V_θ of the extension, by (1). Use a fixed coding of first-order formulas by natural numbers, and the standard uniformly definable satisfaction relation for each **set** structure (A,∈). For fixed θ define the ground set R_θ of triples (n,t,p) where n is a code of a formula with the appropriate number of free variables, t is a finite tuple of N_θ-names, and p∈P such that

    p forces Sat(Vdot_θ, check n, tuple-name(t)).

In this expression tuple-name(t) is the usual ground name whose evaluation is the finite tuple of evaluations of the component names; check n is the canonical ground name. The displayed forcing test is a first-order predicate in V from P and θ: it is the forcing relation for **one fixed formula** defining satisfaction of a set structure, evaluated at the variable code n. It is not a truth predicate for the universe, nor a uniform forcing relation for arbitrary expanded-language formulas. Consequently R_θ is a set definable from P and θ. Moreover for any generic G and tuple of these names, satisfaction of the formula in V_θ^{V[G]} is equivalent, by the truth lemma, to the existence of p∈G with (n,t,p)∈R_θ.

We use standard canonical checked names \check a, recursively defined from P. If rank(a)=α, then \check a∈N_{α+1}, by induction and the monotonicity of the N_α. In particular \check ν∈N_θ for each ordinal ν<θ.

## 3. A local embedding fixing the ultrafilter and a chosen stem

Fix θ>λ, ζ<λ, and an arbitrary condition p₀=(s,T)∈P. Let ξ be the Ketonen rank of U in B(d). Choose a finite-formula reflecting limit rank b as in §1, high enough to contain all of d,U,ξ,λ,θ,P,N_θ,Vdot_θ,R_θ,s,T and with enough rank margin for sets of rank d+finite. In particular b is chosen before the embedding below. It reflects the checked-name defining formula with its parameters in V_b, the well-foundedness property of ultrafilters, and the related property at a specified ordinal ν (the order of the ordinal ultrapower being a wellorder).

By rank-Berkeleyness and the ordinal-coding observation, choose

    j:V_b→V_b

with ζ<crit(j)<λ and fixing the ordinals d,ξ,λ,θ and each entry of the finite stem s. A finite tuple formed from fixed ordinals is fixed. We do **not** suppose that j fixes the arbitrary ground set U simply because it is present in V_b; that is the next step.

By reflection and elementarity j(U) is a well-founded ultrafilter on d with Ketonen rank ξ, computed in V itself. Put F={α<d:j(α)=α} and I=d\F. These are sets because j is here a set embedding, not a class. For α∈I define

    D_α={A⊆α:α∈j(A)}.

This is an ultrafilter on α because α<j(α). All subsets of α lie in V_b. The family ⟨D_α:α∈I⟩ is a set by ordinary Replacement, and its rank is at most d plus a finite constant, hence below b. We show D_α is well-founded, including for ordinal ultrapowers arbitrarily large in V. For every ordinal ν<b, the functions f:α→ν and their equivalence classes have ranks below b, since b is a limit ordinal and α,ν<b. The map [f]↦j(f)(α) is a well-defined order embedding of the quotient into the ordinal j(ν), by the defining test for D_α. Thus the ordinal ultrapower at ν is well-ordered in V. If D_α were not well-founded in V, the reflected first-order statement of failure would produce an ordinal ν<b witnessing failure in V_b; reflection for the property at ν gives the same failure in V. This contradicts the preceding order-embedding argument. This addresses the potential problem of applying a rank embedding to a function with values beyond its domain. In particular each D_α∈B(α).

If I∈j(U), then for every A∈U,

    {α∈I:A∩α∈D_α}=j(A)∩I ∈ j(U).

This uses α∈j(α) and the ordinary subset/intersection operations below b. Thus the family is a witness to U<_k j(U), contradicting their equal rank ξ. Hence F∈j(U). For each A∈U, j(A)∩F=A∩F belongs to j(U), yielding A∈j(U). Maximality gives U=j(U), and hence F∈U. This is the local form of Goldberg's Lemma 7.6, with rank correctness and the well-foundedness verification made explicit.

It follows that j(P)=P, j(N_θ)=N_θ, j(Vdot_θ)=Vdot_θ and j(R_θ)=R_θ. In fact each of the uniquely determined sets is first-order definable from the corresponding fixed parameters d,U,P,θ. The selected reflection formulas make these definitions correct in V_b, and elementarity preserves them. We are not applying j to a proper-class forcing predicate.

## 4. Lifting densely to the desired rank extension

Strengthen p₀ directly by intersecting its future tree with F^{<ω}, obtaining

    q=(s,T∩F^{<ω})≤p₀.

At each remaining node this tree's successor set is the intersection of its former U-large successor set with F∈U, hence U-large. Thus q is a valid condition. Every entry of the stem s was fixed by j; every possible future entry below q is also fixed.

For any P-generic G containing q, let x∈d^ω be the union of its stems. The generic-filter characterization is

    G={(x↾n,R)∈P : x after n is a branch through R}.          (2)

Indeed stems in a filter are comparable, and longer stems form a dense set. Any condition in its filter must have the branch property; conversely a ground condition with that property is compatible with all members of G by moving to the longer comparable stem and intersecting the two U-large trees. The generic meets the dense set of extensions of the condition or conditions incompatible with it, so must contain it. (This is also Adkisson–Ben Neria Definition 42(2), p.13.) No DC is needed to intersect two trees or extend any finite stem. Every entry of x belongs to F, since the stems of all conditions in G extending q have this property, and such conditions may have arbitrarily long stems.

For p=(r,R)∈G, j(r)=r, and every finite initial segment t of the branch tail after r lies in R and is fixed by j. Consequently every such t=j(t) is in j(R). Since j(P)=P, p's image has the branch property of (2) and belongs to G. Therefore j''G⊆G.

Define a **set** map on V_θ of the extension by

    e(τ_G)=j(τ)_G,  τ∈N_θ.                                 (3)

The graph is the evaluation of the ground set-name containing pairs (τ,j(τ)) for τ∈N_θ, with their usual ordered-pair names and condition 1. This makes sense because N_θ and j↾N_θ are ground sets and j(N_θ)=N_θ. To check that it is a function, use equality as a formula in R_θ. If τ_G=σ_G, some p∈G witnesses that equality by membership in R_θ. By elementarity of j and j(R_θ)=R_θ, j(p) witnesses the corresponding equality of j(τ),j(σ), and j(p)∈G. Thus the evaluation in (3) is unambiguous and has domain and range included in V_θ, with total domain by (1).

Exactly the same R_θ argument gives, for every formula and finite tuple of elements of V_θ, one direction of satisfaction preservation; apply it also to the negation of the formula to obtain both directions. The lifted map is therefore elementary on (V_θ,∈) in the extension. The checked-name identity j(\check ν)=\check{j(ν)} for ν<θ follows by reflection of the canonical checked-name defining formula, since these checked names are in N_θ⊆V_b. Thus e(ν)=j(ν) for all ordinals ν<θ. In particular e(λ)=λ and ζ<crit(e)<λ.

This argument works below a condition q extending the originally arbitrary condition p₀. All the maps and names above are ground sets; as a forcing proof it shows q forces the existence of (3) with the stated properties. Therefore the set of conditions forcing the desired elementary embedding exists by Separation and is dense. Meeting it for each ground θ>λ and ζ<λ shows that every generic extension has the stipulated family of elementary rank self-maps. No simultaneous choice of these maps is asserted or required.

## 5. Preservation of the cardinal λ

So far λ is the original ordinal. We show it remains a cardinal, rather than presupposing that a possibly very incomplete ultrafilter could not collapse it.

Suppose in V[G] there is a surjection f:ν→λ for some ordinal ν<λ. Choose θ>λ sufficiently high that f and its domain and range belong to V_θ and the statement that f is a surjection between these ordinals is correctly evaluated there (this is a bounded property of the displayed function). By §4 with ζ=ν, there is e:V_θ→V_θ elementary, fixing λ and with critical point c satisfying ν<c<λ. Then e(f):ν→λ is a surjection, and for every i<ν,

    e(f)(i)=e(f)(e(i))=e(f(i)).

It follows that ran(e(f))=e''λ. But e''λ omits c: ordinals less than c are fixed, and those at least c have images at least e(c)>c. This contradicts that e(f) is surjective onto λ. Thus no such surjection exists and λ remains a cardinal.

The result in §4 now witnesses rank-Berkeleyness in the extension. Under the convention including the boundary rank V_λ itself, choose θ sufficiently above λ and restrict the elementary map fixing λ to its definable set V_λ; relativized elementarity gives the desired boundary rank map. This completes the proof. QED.

## 6. Scope and relation to the literature

Goldberg's fixed-point Ketonen lemma and Adkisson–Ben Neria's Theorem 17 already provide suitable embeddings fixing a well-founded ultrafilter and concentrating on fixed points. The present theorem combines this invariance with the generic fixed-point branch and bounded-name lift, using the ordinal-fixing refinement at the required critical-point bound and proving the cardinal λ itself is not collapsed. We credit those ingredients and make no claim that the elementary rank-reflection technique itself is new.

The main CHEESE Question 22 manuscript concerns lifting a given *global* Reinhardt embedding and is not a consequence merely of preservation of the first-order rank-Berkeley property. This supplement provides a corresponding set-forcing preservation theorem without the global-class assumption, not a solution to the much stronger consistency or HOD questions about rank-Berkeley cardinals. Adkisson–Ben Neria arXiv:2511.07622v1 §§6–7 use a proper-class forcing and symmetric construction to obtain models with all uncountable cardinals singular; no claim here extends the preservation theorem to those class/symmetric extensions.

Bounded prior check (2026-12-30): direct searches for rank-Berkeley plus preservation under Prikry forcing, and examination of Adkisson–Ben Neria's cited results (including Theorem 17 and Remark 10), located the foundational ingredients but no matching stated preservation theorem. Since these ingredients are close to the conclusion and no separate numbered open question was identified, this is recorded as a scoped supplement, not a claimed first solution to another open problem.

