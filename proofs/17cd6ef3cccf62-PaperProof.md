# Hereditary meta-ordinal inaccessibility and the first epsilon degree

## Original question and scope

Erin Carmody, *Mitchell rank for supercompactness*, Zeitschrift für Mathematische Logik und Grundlagen der Mathematik **72** (2026), 587–602, [DOI 10.60866/CAM.334](https://doi.org/10.60866/CAM.334), §4, Question 26, printed p.601 ([published PDF](https://api-diamond-oa.lib.cam.ac.uk/server/api/core/bitstreams/b5226c7b-1d94-4e15-a3c9-e80b36123fec/content#page=15); [arXiv:2602.08852v2](https://arxiv.org/pdf/2602.08852v2#page=16), open question 1), asks whether one can define ε₀-inaccessible cardinals. The earlier thesis *Force to change large cardinal strength*, [arXiv:1506.03432v2](https://arxiv.org/abs/1506.03432), ending open question 1, instead uses the capital symbol E₀ and asks how high the hierarchy can go.

Here is one natural precise interpretation and affirmative answer: extend Carmody's ordinary-exponent base-Ω normal form to hereditary base-Ω normal forms. At each cardinal ν these have order type E(ν), the first nonzero fixed point of ordinal exponentiation α↦ν^α. For ν=ω this order type is the ordinary ε₀, but the symbol E₀ in our large-cardinal hierarchy is a *meta*-ordinal boundary, not the ordinary countable ordinal ε₀ (which already occurs as an ordinary parameter in Carmody's hierarchy). This interpretation follows the natural hereditary-normal-form analogy; we do not claim it is the unique possible extension of her notation.

We provide a uniform first-order ZFC definition extending Carmody's original Definition 8 on its ordinary-parameter domain. Every Mahlo cardinal has the new degree, and the hierarchy has strictly distinct levels. E₀-inaccessibility is not equivalent to Mahloness. Moreover we extend the earlier soft-killing theorem to the new first epsilon boundary: if κ is E₀-inaccessible and GCH holds below κ, a cardinal- and cofinality-preserving set forcing keeps κ E₀-inaccessible but eliminates *every* E₀-inaccessible cardinal below κ. These are not claims about all possible meta-ordinal systems or all large-cardinal notions (Question 29).

## 1. Hereditary notation

An ordinary parameter is an ordinal. Zero is the empty expression. A nonzero term is a finite list

    Ω^{t_0}·a_0 + ... + Ω^{t_{m-1}}·a_{m-1},

where the exponent terms t_i are themselves finite hereditary terms, each ordinary ordinal coefficient a_i is nonzero, and t_0>...>t_{m-1}. Comparison is recursive lexicographic comparison (exponent first, coefficient second, then suffix; a proper initial list is smaller). Well-formedness and comparison use finite recursion on the expression trees. The ordinary ordinal a>0 is coded by Ω^0·a, and 0 by the empty expression. A term has finitely many ordinary parameters, namely its coefficients at every depth.

For each infinite initial ordinal ν let T_ν be the set of hereditary terms all of whose ordinary parameters are <ν. Evaluate in ordinal operations by

    |0|_ν=0,
    |Ω^{t_0}·a_0 + ... + Ω^{t_{m-1}}·a_{m-1}|_ν
       = ν^{|t_0|_ν}·a_0 + ... + ν^{|t_{m-1}|_ν}·a_{m-1}.

Put b_0=1, b_{n+1}=ν^{b_n}, and E(ν)=sup_{n<ω} b_n. By normality of ordinal exponentiation this is the least nonzero fixed point of α↦ν^α.

**Lemma 1.** Evaluation is an order isomorphism from T_ν onto E(ν). In particular comparison of shared terms is independent of the sufficiently large infinite initial ordinal used as base.

Proof. An infinite initial ordinal ν is additively indecomposable, since the sum of two ordinals of cardinality <ν still has cardinality <ν. It is therefore a power of ω, and ν^x is additively indecomposable for every ordinal x. For x<y and 0<a<ν, ν^x·a<ν^{x+1}≤ν^y. Hence strictly decreasing finite powers of ν with coefficients <ν compare lexicographically. Every finite suffix of strictly lower exponents is below the leading power. If leading exponents agree, the coefficients are compared first; if the coefficients agree, add the same left summand to the suffixes, which preserves their order. Induction on the expression trees proves that syntactic comparison agrees with ordinal evaluation and that evaluation is injective. Induction also shows that all evaluations are below E(ν), because every finite collection of exponent values <E(ν), together with the coefficients <ν, is bounded by a sufficiently high stage b_n.

For surjectivity use the ordinary ordinal division algorithm to obtain base-ν normal form. If 0<ξ<ν^a, continuity and strict increase give a greatest x with ν^x≤ξ, where x<a. Ordinal division yields ξ=ν^x·c+r, with 0<c<ν and r<ν^x. Repeat on the remainder if nonzero; the exponents strictly decrease, so the procedure terminates after finitely many steps. Now inductively every ordinal below b_n is the value of a hereditary term: below b_0=1 use zero, while below b_{n+1}=ν^{b_n} write the base-ν normal form with exponents <b_n and use the inductively obtained terms for those exponents. Every ordinal below E(ν) lies in some such interval. □

Carmody's original meta-ordinals (thesis §1, pp.19–20, Definition 8) are lists Ω^α·β+... with *ordinary* ordinal exponents and coefficients. With parameters strictly <ν, these are precisely the initial segment of the hereditary notation with evaluation below ν^ν. The new term Ω^Ω marks that boundary. Iterated finite exponent towers 1, Ω, Ω^Ω, Ω^{Ω^Ω}, ... are cofinal in T_ν, so E₀ is the natural first meta-epsilon boundary. Carmody also discusses the abbreviation replacing an ordinal parameter equal to κ with Ω. Such boundary abbreviations agree with the corresponding evaluation at κ; the initial-segment statement here concerns the strict <κ version of Definition 8, not a denial of those additional abbreviations.

## 2. Uniform recursion and the new degree

For an ordinal δ and a hereditary term t define P(δ,t) recursively on δ, false unless δ is strongly inaccessible and t∈T_δ. Otherwise require

    ∀s∈T_δ (s<t ⇒ ∀β<δ ∃γ(β<γ<δ and s∈T_γ and P(γ,s))).      (*)

The step reads only values at strictly smaller cardinals. On any ordinal initial segment it is an ordinary set recursion, with uniquely coherent initial recursions. This defines a single first-order class in ZFC, not a recursion along a potentially non-set-like class of all Ω-expressions.

Write δ is t-inaccessible for P(δ,t). The parameter requirement s∈T_γ excludes only a bounded initial segment when s is fixed. For an old term t, every predecessor in T_δ is also old by Lemma 1; hence (*) exactly extends Carmody's Definition 8 (ordinary parameters <δ), by induction on δ. The properties are monotone in t: P(δ,t) implies P(δ,s) for each valid s<t. There is an immediate successor term t+1, obtained by adding a final exponent-zero summand of coefficient 1 or increasing the existing final exponent-zero coefficient by 1. Its parameters remain below δ for δ inaccessible.

**Definition.** Say κ is E₀-inaccessible when it is strongly inaccessible and for every t∈T_κ, cofinally many γ<κ satisfy t∈T_γ and P(γ,t). Equivalently, κ is inaccessible and P(κ,t) holds for every t∈T_κ: one direction is (*), the other follows by applying (*) to t+1. Say κ is E₀+1-inaccessible if it is E₀-inaccessible and a limit of E₀-inaccessible cardinals. The latter limit property at an inaccessible κ already implies the lower degree, since any fixed finite set of parameters is below all sufficiently large such cardinals.

## 3. Existence and strictness

**Lemma 2.** Every Mahlo cardinal κ is E₀+1-inaccessible.

Proof. Let κ be Mahlo, i.e. inaccessible with stationary many smaller inaccessibles. Let

    R={⟨γ,t⟩:γ<κ, t∈T_γ and P(γ,t)}⊆V_κ.

Use standard finite set codes for terms and pairs. All such codes with ordinal parameters <κ belong to V_κ, and likewise for any inaccessible δ. The tests of finite-tree term validity and recursive lexicographic comparison are absolute to these rank segments.

There is a fixed first-order formula φ(t) in (V_κ,∈,R) saying that for every valid hereditary term s<t and every ordinal β there is an ordinal γ>β with ⟨γ,s⟩∈R. Validity quantifies over all finite tree codes in the structure with ordinal coefficients, and needs no parameter naming the height κ. Thus (V_κ,∈,R)⊨φ(t) iff P(κ,t). At an inaccessible δ<κ the same equivalence holds with (V_δ,∈,R∩V_δ) and P(δ,t), provided t∈T_δ. Indeed the restricted predicate is exactly the previously defined lower relation on its own ordinals and codes.

There is a club C⊆κ of δ such that (V_δ,∈,R∩V_δ) is elementary in (V_κ,∈,R): choose Skolem witnesses for countably many formulas and take simultaneous closure points of their rank bounds. Explicitly each V_α has cardinality <κ, so the ranks of witnesses selected on its finite tuples are bounded in κ by regularity; the simultaneous closure points give the Tarski–Vaught property. Intersect with the stationary set of inaccessibles and with any desired tail containing the parameters of t. Consequently whenever P(κ,t) holds there are cofinally many inaccessible δ<κ with P(δ,t), by reflection of φ(t).

Suppose a term t∈T_κ fails P(κ,t), and choose the least such term using the well-order in Lemma 1. Each predecessor s satisfies P(κ,s) and therefore reflects cofinally to smaller s-inaccessible cardinals. This is precisely (*) for t, contradiction. Thus P(κ,t) holds for every term and κ is E₀-inaccessible. The assertion defining E₀ at its height is a single first-order sentence in (V_κ,∈,R): every valid term t has cofinally many ordinal γ with ⟨γ,t⟩∈R. Reflection of this sentence to the same inaccessible elementary initial segments shows cofinally many E₀-inaccessibles below κ. □

The degrees are genuinely distinct. If t is any term with parameters below a Mahlo κ, Lemma 2 supplies smaller t-inaccessible cardinals containing its parameters. The least t-inaccessible cardinal containing its parameters cannot be (t+1)-inaccessible, since (*) would supply a smaller such t-inaccessible. It cannot be E₀-inaccessible either. This applies to the hereditary terms beyond the old initial segment as well.

E₀-inaccessibility does not entail Mahloness, relative to a Mahlo cardinal. Shoot a club in a Mahlo κ through the noninaccessible ordinals by closed bounded conditions ordered by end-extension. This standard forcing is <κ-distributive: to meet μ<κ dense open sets, start with maximum above μ; extend to meet them with strictly increasing maxima, adjoining the suprema at limit stages including the final stage. Each such supremum is strictly above μ and has cofinality ≤|μ|, hence is not inaccessible and is allowed. The forcing gives an unbounded closed club disjoint from the inaccessibles, and adds no bounded subsets of κ. It preserves κ's regularity and V_κ, since every ground rank below κ has size <κ, so κ stays inaccessible. All P(γ,t) for γ<κ are unchanged by the local recursion (*), and hence E₀ at κ persists, while κ is no longer Mahlo. This extends the preservation argument in Carmody's thesis Theorem 12 to the entire hereditary hierarchy.

## 4. Exact soft killing at E₀

**Theorem.** Suppose κ is E₀-inaccessible and GCH holds below κ. There is cardinal- and cofinality-preserving set forcing making κ E₀-inaccessible but with no E₀-inaccessible cardinals below κ.

Proof. In the ground let B be the set of E₀-inaccessible cardinals below κ. First shoot a club C⊆κ\B by closed bounded subsets of κ\B ordered by end-extension. All noninaccessible ordinals are allowed. The <κ-distributivity argument just given applies unchanged. This forcing has size κ because κ is inaccessible, so its κ⁺-cc preserves larger cardinals and cofinalities, while <κ-distributivity preserves those at and below κ. Thus V_κ and all lower hereditary degrees are unchanged; κ remains inaccessible and GCH holds below κ.

The generic can be forced to preserve blocks for every term degree. For any t∈T_κ, any ζ<κ, and any condition p, choose a successor ordinal β>max(p), ζ and all parameters of t (omit max(p) for the empty condition). By the E₀ hypothesis there is a least t-inaccessible α>β. The interval [β,α] avoids B: β is a successor ordinal, any strictly intermediate E₀-inaccessible would itself be t-inaccessible (parameters of t are below it), and α itself cannot be E₀-inaccessible since it would be a limit of t-inaccessibles. Both of the latter possibilities contradict leastness of α. Hence p∪[β,α] is a valid end-extension. For every t and ζ there is therefore a dense family of conditions containing such a closed block above ζ, which the generic club C contains. This includes arbitrary finite exponent depth.

In V[C], for each infinite regular cardinal ρ<κ let c_ρ be the least point of C strictly above ρ. Define the Easton function F(ρ)=|c_ρ|⁺. It takes values <κ, is nondecreasing, and cf(F(ρ))>ρ because F(ρ) is a successor cardinal strictly above ρ. Take the standard set-sized Easton-support product of Add(ρ,F(ρ)) for infinite regular ρ<κ, with the usual supports and bounded supports at κ, to force 2^ρ=F(ρ). The standard Easton theorem uses the available GCH below κ and preserves cardinals and cofinalities. To spell out the endpoint, the part through any regular ρ<κ has size <κ and is ρ⁺-cc by the usual Δ-system argument under GCH, while the tail is ≤ρ-closed in the product ground. Easton's lemma makes the tail ≤ρ-distributive after that initial forcing. Hence every sequence of ordinals of length <κ already occurs in a size-<κ initial extension; κ remains regular. Each condition is bounded at κ, with size <κ and components below κ, so total product size ≤κ, giving κ⁺-cc and preservation above κ as well. The local Easton calculation does not require GCH above κ or prescribe the continuum at singular cardinals.

If a ground inaccessible α≤κ is a limit point of C, then for every regular ρ<α the next c_ρ belongs to α, so F(ρ)<α. Every β<α is below a regular cardinal ρ<α; the continuum values ensure 2^{|β|}<α. Thus α stays inaccessible, using the preservation of regularity. Conversely if ground inaccessible α<κ is not a limit point, choose an infinite regular ρ with sup(C∩α)<ρ<α (there are regular cardinals cofinally below the inaccessible α). Then c_ρ≥α, so F(ρ)>α. Thus α is no longer strong limit. Since C is closed and avoids B, no old B-member remains inaccessible.

Cardinal and cofinality preservation ensures there are no newly inaccessible ordinals: an old failure of strong limit cannot become success because old subsets and cardinalities remain. The term sets and comparison are unchanged, since finite terms with ordinal coefficients are unchanged. Induction on δ in (*) shows no new hereditary degree P(δ,t) is created; the E₀ definition then precludes any new E₀-inaccessible cardinals. Hence no E₀-inaccessibles remain below κ.

Finally for each t and ζ, choose the block [β,α]⊆C above ζ supplied by the first step, ending in a ground t-inaccessible α. Every ground inaccessible δ with β<δ≤α is a limit point of C and stays inaccessible. Simultaneously for all terms, induct on δ within this interval: if ground P(δ,s) holds, then for every predecessor u<s valid at δ, choose its ground cofinal set of u-inaccessibles below δ on the tail above β. These cardinals have their degrees preserved by the induction hypothesis; therefore (*) holds at δ in the final extension. This induction uses the cardinal order, not a possibly problematic global order of all terms. In particular α stays t-inaccessible above ζ. As t and ζ were arbitrary and T_κ is unchanged, κ satisfies E₀-inaccessibility. There are no E₀-inaccessibles below it, so in particular it fails the successor degree E₀+1. □

## Provenance and bounded prior check

The original ordinary-parameter hierarchy and its soft-killing constructions are Carmody's; see [thesis](https://arxiv.org/abs/1506.03432v2), Definition 8 (pp.19–20) and Theorems 1, 9, 12, as well as *Killing them softly: degrees of inaccessible and Mahlo cardinals* (MLQ 63, 2017, pp.256–264). The present answer makes her normal forms hereditary, proves their exact local order and permits a uniform cardinal recursion, establishes nonvacuity/strictness and proves preservation for the full hereditary levels at the first epsilon boundary. The proposed notation is a natural answer, not asserted to be unique. The earlier source's forcing ideas and standard Easton theorem are credited.

Bounded literature checks before drafting included the published 2026 question and its arXiv version, the older thesis's use of E₀, targeted searches for E₀/ε₀-inaccessible, hereditary meta-ordinals, and the author's paper listing. The direct Hexagon works-index queries `Carmody epsilon inaccessible cardinal`, `Carmody E0 inaccessible hereditary meta ordinal`, `hereditary meta ordinal inaccessibility`, and `Carmody epsilon-zero-inaccessible question` each returned zero records. No matching answer was located in those bounded checks; this is a candidate proof and not a guarantee of global priority.
