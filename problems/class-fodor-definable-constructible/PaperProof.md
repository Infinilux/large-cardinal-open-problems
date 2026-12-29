# The class Fodor principle fails in the definable classes of L

**Status:** Complete candidate answer to the original numbered open question, independently mathematically reviewed. Importance 4.5/5. No forcing, 0# assumption, or further large-cardinal assumption needed; not a claim of a failure in the full second-order expansion of L.

Victoria Gitman, Joel David Hamkins and Asaf Karagila, *Kelley–Morse set theory does not prove the class Fodor principle*, Fundamenta Mathematicae 254 (2021), 133–154, [doi:10.4064/fm725-9-2020](https://doi.org/10.4064/fm725-9-2020), [arXiv:1904.04190v2](https://arxiv.org/pdf/1904.04190v2#page=17), §10, Question 25, ask whether, supposing 0# exists, the GBC structure (L,∈,Def(L)) satisfies the class Fodor principle, where Def(L) consists of the first-order definable classes over L with set parameters. The answer is **negative**. We work in the actual constructible inner model L; it is transitive and has standard natural numbers, irrespective of whether 0# exists in the ambient universe.

This note uses the numbered question from arXiv v2 and the corresponding open accepted manuscript on the author's site. The final publisher metadata and DOI have been checked; the full journal version was not accessed.

## 1. Definitions and plan

In (L,∈,Def(L)), a class club is a first-order definable subclass of Ord with set parameters, closed and unbounded in the sense of this GBC model. Closure refers to suprema of nonempty increasing set-length sequences from the model, or equivalently closure at all its ordinal limit points. A class is stationary in this GBC structure if it meets every such class club. In particular this is not stationarity with respect to arbitrary new classes in an outer universe.

The class Fodor principle asserts that every regressive class function on a stationary class of ordinals is constant on some stationary subclass. We will construct the following parameter-free definable stationary class in L:
```
S = { α > ω : (L_α,∈) does not satisfy every axiom of ZFC }.
```
This class is first-order definable because the ZFC axiom codes form a recursive set of natural numbers, and the ordinary satisfaction relation for each set structure L_α is uniformly first-order definable. It is not using a satisfaction predicate for the whole class L.

Given stationarity, letting F(α) be the least code (or index in a fixed recursive enumeration) of an axiom failed by L_α will give the counterexample. The authors already explicitly note, in their introduction, the folklore least-failed-collection-fragment counterexample in ω-standard models with no rank segment satisfying ZFC. The extra step needed for their Question 25 is to establish stationarity here, even though L may have many initial segments satisfying ZFC.

## 2. Fixed finite reflection classes

For a fixed standard n≥1 let
```
D_n = { β ∈ Ord : L_β ≺_{Σ_n} L }.
```
This denotes exact elementarity for all syntactical Σ_n formulas and all their parameters from L_β, equivalently agreement on Π_n formulas as well by negation.

D_n is first-order definable *in L*. Use the standard uniform partial truth predicate Tr_{Σ_n} for Σ_n formulas, a single first-order formula for this fixed n, and the set satisfaction predicate for L_β. Quantify over the (standard) natural-number formula codes in the syntactical Σ_n class and all appropriate finite assignments from L_β, requiring
```
Sat(L_β,e,a) ↔ Tr_{Σ_n}(e,a).
```
For this fixed n no truth predicate for all finite complexities is needed. We use the usual syntax/partial-satisfaction classes of the Lévy hierarchy, with logical equivalence to normal form as necessary.

The ordinary Lévy reflection theorem makes D_n unbounded in Ord. More explicitly, starting from any level L_β, list the set of finite assignments from that level and the formula codes in the fixed finite-complexity fragment (including subformulas in the normal forms). For each existential formula with such an assignment true in L, use the fixed-complexity partial truth predicate to choose the least constructible witness in the canonical L-wellorder. Replacement bounds all these witnesses in a larger L-level. Iterate this step ω times in L and take the union. The fixed-complexity Tarski–Vaught test yields a Σ_n-elementary L-level above the original β. This argument works directly on the constructible hierarchy and does not identify L_β with V_β^L. D_n is also closed at limit points: if L_β is an increasing union of such levels, the union is itself Σ_n-elementary in L by the fixed-complexity Tarski–Vaught test (or induction on the Σ_n and Π_n formulas and their subformulas). Thus D_n is a class club of (L,∈,Def(L)). All this concerns one fixed standard n at a time, not a class sequence of truth predicates.

We need the following elementary agreement property:

**Lemma.** Let α∈D_n and suppose L_α satisfies ZFC. In the transitive model L_α, evaluate the very same defining formula for D_n, now using the model's own partial truth predicate and its own constructible hierarchy. For every β<α its answer agrees with the actual D_n predicate of L.

**Proof.** The constructible hierarchy up to any β<α is computed correctly by the transitive ZFC model L_α: internal levels agree inductively with actual L_ξ, ξ≤β. The set L_β exists in L_α since α is a limit here (indeed an L-level satisfying ZFC and used below is such). Its satisfaction relation is absolute to the larger L. To see this directly, L_α contains the complete satisfaction relation for this set structure, obtained by recursion on formulas, and the Tarski clauses agree externally because the model is transitive, contains all of L_β and has the same standard natural-number formula codes and finite assignments. Uniqueness of the usual set satisfaction relation gives agreement.

The model's fixed-complexity partial truth predicate Tr_{Σ_n} gives actual truth for each Σ_n formula over L_α, as follows by induction on formula complexity and the standard coding of formulas. For each code e in that class and assignment a from L_β, the truth of its formula over L_α agrees with truth over L because α∈D_n. Therefore the internal condition
```
L_β ≺_{Σ_n} L_α
```
is equivalent, for every β<α, to the external condition L_β≺_{Σ_n}L. This establishes the asserted agreement. □

This lemma holds because the partial truth formula for one fixed n can be reinterpreted inside L_α. It does not assert that D_n is defined by a Σ_n formula, and it does not require elementarity for the potentially more complex defining formula of D_n itself.

## 3. Stationarity of the failing-ZFC levels

Take any class club C of the structure (L,∈,Def(L)). Let φ(ξ,p) be one first-order formula defining C in L, with tuple of set parameters p. Choose a fixed standard n≥1 high enough that φ is logically equivalent to a Σ_n formula, so its truth with any parameters from L_α agrees between L_α and L whenever α∈D_n. Put
```
E = C ∩ D_n.
```
This is a definable class club in L: intersection of two class clubs is closed and unbounded, the latter by alternately choosing larger points and taking the supremum of an ω-sequence in L. Choose an ordinal γ>ω such that every member of the parameter tuple p belongs to L_γ. We choose γ based on the actual constructibility stage, not just the ordinary set-theoretic rank of the parameters.

In L form the increasing sequence of the first ω distinct points of E strictly above γ. Explicitly γ_0 is the least element of E above γ and γ_{k+1} is the least element of E above γ_k. This recursion takes place in the ZFC universe L, using the single first-order definition of E with the set parameters p and γ. Unboundedness of E guarantees each next element, and Replacement gives the entire ω-sequence as a set of L. Let α=sup_{k∈ω} γ_k. Then α>γ, α is a limit, and α∈E by closure, in particular α∈C and α∈D_n.

Suppose, towards contradiction, that L_α satisfies ZFC. The same first-order formulas defining C and D_n are available inside L_α. Their internal interpretations agree with C∩α and D_n∩α respectively:

- For C this follows from α∈D_n and the choice of n and p∈L_γ⊆L_α.
- For D_n this is the agreement lemma.

Consequently the internal interpretation E' agrees with E below α. The external sequence (γ_k) consists of points of E∩α cofinal in α, so E' is unbounded in the internal ordinals of L_α. This is unboundedness expressed by the actual first-order predicate; for every β<α the needed point in E' is one of the γ_k<α, hence belongs to L_α.

Now use within L_α the same definable recursion that takes the first ω successive elements strictly above γ of the class E' as defined by those fixed first-order formulas. Both γ and all parameters are available in L_α. By ZFC in L_α, this recursion produces a set function f with domain its ω. By uniqueness of each least point and induction on the standard natural numbers, f(k)=γ_k for every k∈ω. Since f is a set of the transitive ZFC model L_α, the set of its ordinal values has an ordinal supremum in L_α, necessarily less than α. On the other hand, the actual supremum of these very same values is α, a contradiction.

Thus L_α is not a model of ZFC. We have found α∈S∩C. Since C was an arbitrary first-order definable class club (with arbitrary set parameters), S is stationary in the required GBC structure. Indeed this proof gives a member of S of L-cofinality ω in every such club.

## 4. The regressive function

Fix any recursive enumeration (A_k)_{k∈ω} of the ZFC axioms, with every instance of each schema included. Define F:S→ω by
```
F(α) = min { k∈ω : L_α ⊭ A_k }.
```
This is a well-defined first-order definable class function in L. The least k exists by the definition of S and set satisfaction (all codes are standard). It is regressive, since F(α)<ω<α for all α∈S.

For a fixed k, the particular finite sentence A_k is true in L. Choose a sufficiently large fixed finite complexity m depending on A_k. The reflection club D_m then consists of β for which L_β satisfies A_k. Consequently the fiber F^{-1}(k) misses D_m, and is nonstationary in (L,∈,Def(L)). Any subclass of such a fiber misses the same club and is nonstationary as well. Hence no stationary subclass of S can be a domain on which F is constant.

The authors' discussion immediately after Question 25 points out that, if a definable stationary class S reflected to a stationary set S∩κ at a sufficiently high regular κ with L_κ≺L, set Fodor and elementarity could give class Fodor for that class. Our counterexample explains why this strategy cannot hold for all definable stationary classes. Indeed, if κ is regular uncountable in L and L_κ≺L, then for every fixed axiom A_k, ordinary reflection within L_κ gives a club (in κ) of β<κ with L_β⊨A_k: the internal finite-complexity reflection class of L_κ is externally a subset of κ belonging to L, by set satisfaction for L_κ, and it is closed unbounded in κ. Although one cannot uniformly collect the full class truth predicates over L, these clubs are now sets in L. Because all k are standard, L satisfies that every k has such a set-club witness, and ordinary countable choice in L collects them. Their intersection is club in the regular uncountable κ and consists of ZFC-satisfying levels. So S∩κ is nonstationary in L at any such κ, and the reflection route mentioned by the authors fails for our S. This asserts nonstationarity of the *set* S∩κ in L, not an assertion concerning the existence of internal class club witnesses uniformly in all of Ord.

This falsifies even the class ω-Fodor principle, and in particular gives the **negative answer to Question 25** under its exact assumption 0# exists. The proof did not use that assumption; nor did it require restricting the set parameters permitted in Def(L). It does not apply to the different second-order structure obtained by allowing arbitrary external classes, including all classes definable using 0# outside L, because those need not be clubs definable in L. It also does not contradict the authors' positive model-existence results involving ω-nonstandard recursively saturated set models: we are using the actual standard ω of the constructible inner model.

## Literature and source check

The latest arXiv version (v2, 10 December 2020) §10 p.17 explicitly contains Question 25 and discusses the stationary-reflection issue. The author manuscript and independently deposited UEA accepted manuscript have the same question. The original authors' introductory folklore counterexample for ω-standard models with no V_κ satisfying ZFC is credited; the new argument supplies stationarity of the bad levels in L, where that hypothesis cannot simply be invoked. The joint article's [Hamkins author post](https://jdh.hamkins.org/km-does-not-prove-class-fodor/) was also checked.

Search combinations on the exact question, the article identifier, the author names, “class Fodor Def(L)”, indiscernibles, class stationarity, and failing ZFC initial segments did not locate a directly matching general answer. Four actual Hexagon Math searches (“Gitman Hamkins Karagila class Fodor Question 25”, “class Fodor Def(L)”, “class Fodor stationary ZFC initial segments”, “Fodor indiscernibles constructible universe”) returned no works matching those fields. OpenAlex DOI lookup was attempted but returned HTTP 429 and is therefore not claimed as a successful citation audit. Repository main tree checked at 474545e6ac01e4f370e3735144fd218a2434b32a had no matching Fodor/class-reflection project path. This is a bounded search, not a guarantee of priority. No claims are made of external peer review or Lean verification.

Independent mathematical review of the fixed-complexity truth predicates, parameter containment, stationarity proof and axiom-index regressive map passed on 29 December 2026. A fresh main repository search at 49c4525 found no matching Q25/Fodor project. This is not a Lean verification or external peer review.
