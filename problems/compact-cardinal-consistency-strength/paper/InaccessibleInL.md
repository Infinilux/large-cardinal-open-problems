# An inaccessible in L from local infinitary compactness

**Candidate complete affirmative answer to the fourth bullet of Feller–Holy [Question 29](https://arxiv.org/html/2608.20883v1#S10), Large cardinal characterizations via compactness for list colourings, 21 August 2026.** They ask whether existence of an (ω₁,κ)-compact cardinal κ has consistency strength beyond ZFC. We prove in ZFC that any such cardinal implies the existence of an inaccessible cardinal in L. We do not claim an exact equiconsistency, and do not solve the question at κ=ℵ_{ω₁}.

## The theorem

If κ is (ω₁,κ)-compact in the paper's Definition 1, there is an uncountable regular cardinal λ≤κ of V which is strongly inaccessible in L. In particular it provides a relative consistency lower bound of ZFC plus an inaccessible cardinal, and implies Con(ZFC) internally.

### 1. A genuinely well-founded local embedding

Choose a regular θ large enough that X=P_κ(κ), all subsets of X, the relevant functions, and the constructible hierarchy up to κ belong to H(θ). For example take θ>2^{κ^{<κ}}. Take M≺H(θ) of cardinality κ with κ+1⊆M and X∈M. By Proposition 10, κ has the (ω₁,κ)-filter extension property. Indeed, as in Proposition 25, start with the fine cones {x∈X:γ∈x} for γ<κ, together with X and their upward closure among M's subsets of X. Every subfamily of size <κ has a common point (the set of designated ordinals), even for singular κ. The filter extension property yields a fine M-ultrafilter U on X with every externally countable family of its members having nonempty intersection, using the paper's precise Definition 8. The family E=P(X)∩M is closed under relative complement, and has size at most κ. Because E is closed under finite intersections, a measuring filter in the source's sense is an ordinary ultrafilter on this algebra: if A,B are members, the complement of A∩B cannot be in U by finite intersection nonemptiness. Every cone belongs to U.

Take the ultrapower of M by functions f∈M which H(θ) regards as functions on X. The relation [f]∈[g] holds exactly when {x∈X:f(x)∈g(x)}∈U, and equality is similar. Although elements x∈X need not belong to M, actual functions in H(θ) are defined on all of X. The usual Łoś induction works with H(θ) as the structure for the pointwise satisfaction sets. For any fixed first-order formula, separation in H(θ) and elementarity put the resulting subset of X in M. For the existential step, an actual witness function belongs to H(θ) by regularity of θ and |X|<θ, and a witness function in M can be chosen by elementarity. Thus the constant-function map is elementary.

Crucially the ultrapower is well-founded externally, even though M need not be countably closed. If [f_0]∋[f_1]∋⋯ were a descending chain, each set
$$\{x\in X:f_{n+1}(x)\in f_n(x)\}$$
would belong to U. Their countable intersection is nonempty as a subset of the true X, by Definition 8. A point in it would give an infinite membership-descending chain in V, contradicting Foundation. Extensionality follows from Łoś. Both M and its ultrapower have transitive collapses, say W and N, and we obtain an elementary embedding j:W→N between actual transitive sets. They satisfy ZFC without power set with collection (as H(θ) does). No assumption that U∈M, or that M is externally closed under countable sequences, is needed.

The collapse of M fixes every ordinal ≤κ, since all of them are in M. The seed D represented by the identity function on X satisfies, in N, D⊆j(κ), |D|^N<j(κ) and j[κ]⊆D. Since D contains a strictly increasing sequence of order type κ in V (the external sequence of images), its actual order type is at least κ. N is transitive; its computation of the order type of D is absolute. Internally j(κ) is a cardinal, and |D|^N<j(κ) implies ot(D)<j(κ), because an ordinal of the same internal cardinality as D is below the next internal cardinal, which is ≤j(κ). Hence j(κ)>κ. In particular the least moved ordinal λ exists and is at most κ.

### 2. The critical point is uncountable and regular in V

Every countable ordinal γ of W is fixed: if a class lies below j(γ), its representative can take a value in γ on a U-large set. The countably many fibers (which are all in M because γ≤κ and γ+1⊆M) cannot all be U-small, since then their complements together with that U-large set would have empty countable intersection. It follows that every such class is a constant ordinal class. Transfinite induction gives j(γ)=γ. Thus λ≥ω₁.

If cf^V(λ)=η<λ, choose a cofinal map η→λ in H(θ). Since η,λ∈M and M≺H(θ), one such map f belongs to M. Its collapse is the very same function, since all ordinal arguments and values and their ordered pairs belong to M. In W, f is cofinal in λ. In N, j(f) is cofinal in j(λ). But j(η)=η and for i<η,
$$j(f)(i)=j(f(i))=f(i)<\lambda.$$
Because λ<j(λ), the last cofinality assertion fails. (An elementary embedding of transitive sets is increasing on ordinals and fixes all ordinals below its critical point, so j(λ)>λ.) Thus λ is regular in V, and is an uncountable V-cardinal. It is also regular and a cardinal in L: a smaller cofinal sequence or bijection in L would be one in V.

### 3. The critical point is strong limit in L

We spell out the constructible-set absoluteness needed here. For every ordinal β≤κ, H(θ) computes the actual sequence (L_ξ:ξ≤β), because this sequence and all its levels have hereditary size <θ; the defining recursion of L and satisfaction in its set-sized levels are absolute. In particular L_κ∈M. There is a surjection from κ onto L_κ in H(θ), and hence one in M. Since κ⊆M, this shows L_κ⊆M. The collapse of M fixes L_κ pointwise, by membership induction on this transitive set, and fixes the object L_κ itself. Consequently W's constructible hierarchy at κ really is L_κ, and by elementarity j(L_κ)=L_{j(κ)}^N. For a transitive set model of collection and separation, every constructible level it computes is the actual corresponding level: by induction, Def over a fixed set is absolute, with the finite formula codes and all parameters in that set present. In particular j(L_κ)⊆L.

Suppose λ were not a strong limit cardinal in L. There would be α<λ such that L satisfies |P(α)|≥λ. In L, cardinal λ is uncountable regular, and GCH and the condensation theorem imply that every constructible subset of α occurs before L_{(|α|^+)^L}; here (|α|^+)^L≤λ≤κ. Hence
$$S=\mathcal P(\alpha)\cap L=L_\kappa\cap\mathcal P(\alpha).$$
The latter set is definable from L_κ and α in H(θ) and belongs to M. Its cardinality in V is ≤κ, and a surjection S→λ exists (already in L), so a surjection f:S→λ belongs to H(θ) and may be chosen in M by elementarity. Both S and f are unchanged by the collapse: all elements of S are in the pointwise fixed L_κ, all values of f are in κ, and the necessary ordered pairs are in M.

By elementarity, N sees j(S) as the subsets of α belonging to j(L_κ), because j(α)=α. Since N is transitive and j(L_κ)⊆L, we have j(S)⊆S externally. Also every x∈S is a subset of α, so j(x)=x (all ordinals below α are fixed, and j(x)⊆α). Thus S⊆j(S), giving equality. Now j(f) is a surjection from j(S)=S to j(λ) in N. But for every x∈S,
$$j(f)(x)=j(f)(j(x))=j(f(x))=f(x)<\lambda,$$
contradiction. This proves λ is strong limit in L.

The uncountable regular strong limit λ is inaccessible in L, and L_λ is a transitive set model of ZFC, giving Con(ZFC) internally. Also L is an interpreted inner model of ZFC plus an inaccessible, giving the relative consistency lower bound: consistency of ZFC with the compactness assertion implies consistency of ZFC plus an inaccessible. We do not infer the stronger internal assertion Con(ZFC + an inaccessible) merely from this proper-class interpretation. By Gödel's second incompleteness theorem, assuming consistency, the compactness existence assertion is of nontrivial strength beyond ZFC. ∎

## Other bullets and attribution

The source already observes monotonicity in the compactness threshold and relates global (ω₁,<Ord)-compactness to ω₁-strong compactness. Consequently, with any globally ω₁-strongly compact cardinal μ, every κ≥μ is (ω₁,κ)-compact: <κ-satisfiability implies <μ-satisfiability. Thus the literal second and third bullets about arbitrary such κ have immediate relative counterexamples at μ^+ and μ^{+ω}. This does not decide corresponding questions about the *least* such cardinal; since these observations are direct consequences of the original paper's definitions, we do not count them as separate new problems. The first bullet remains open here.

The source's Propositions 10 and 25 supply the small-model fine ultrafilter argument. Our additional point is that the externally quantified completeness of Definition 8 permits a real transitive collapse, even when the small domain model lacks countable closure, and this gives an inaccessible in L by the constructible-subset argument. No new general assertion about large cardinal consistency strength beyond this lower bound is made. Actual WRS paper/answer index, TR detailed index, source title, author, identifier and relevant public searches found no direct prior answer to the fourth bullet. Candidate proof pending external review; not Lean formalized or globally priority-certified.


**Subsequent results:** The [weak compactness supplement](WeakCompactInL.md) improves the fourth question's lower bound to exact equiconsistency with a weakly compact cardinal. The [least local compactness cofinality proof](LeastLocalCompactCofinality.md) separately answers the first bullet negatively. This initial paper is retained with its historical scope.
