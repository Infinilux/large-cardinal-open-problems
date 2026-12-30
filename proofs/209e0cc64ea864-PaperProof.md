# The class Fodor principle fails in the definable classes of L

**Status:** Complete candidate answer to the original numbered open question, independently mathematically reviewed. Importance 4.5/5. No forcing, 0# assumption, or further large-cardinal assumption needed; not a claim of a failure in the full second-order expansion of L.

Victoria Gitman, Joel David Hamkins and Asaf Karagila, *Kelley–Morse set theory does not prove the class Fodor principle*, Fundamenta Mathematicae 254 (2021), 133–154, [doi:10.4064/fm725-9-2020](https://doi.org/10.4064/fm725-9-2020), [arXiv:1904.04190v2](https://arxiv.org/pdf/1904.04190v2#page=17), §10, Question 25, ask whether, supposing 0# exists, the GBC structure (L,∈,Def(L)) satisfies the class Fodor principle, where Def(L) consists of the first-order definable classes over L with set parameters. The answer is **negative**. We work in the actual constructible inner model L; it is transitive and has standard natural numbers, irrespective of whether 0# exists in the ambient universe.

This note uses the numbered question from arXiv v2 and the corresponding open accepted manuscript on the author's site. The final publisher metadata and DOI have been checked; the full journal version was not accessed.

> **Extension, 30 December 2026.** Section 5 gives a paper characterization for arbitrary models of ZF. In the original setting it separates the bounded conclusion, which holds under 0#, from the fixed infinite cardinal range principles, which all fail. Sections 6–7 add a choice equivalence and elementary extensions separating the range principles. The supplements concern the same question and await external review.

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

## 5. A characterization for definable classes

Here is a stronger paper argument for the setting of Question 25. It also distinguishes the bounded and fixed-range principles of [Gitman–Hamkins–Karagila, Definition 1 and Lemma 8](https://arxiv.org/pdf/1904.04190v2#page=2).

**Theorem.** Let $M\models\mathsf{ZF}$ be a model of any cardinality. Use precisely the classes definable by standard first-order formulas over M with arbitrary finite tuples of set parameters. All ordinals, set-length sequences, clubs and rank segments below are interpreted in M.

1. The full class Fodor principle for $(M,\mathrm{Def}(M))$ holds if and only if M is recursively saturated.
2. For an infinite cardinal $\kappa$ of M, the class $\kappa$-Fodor principle holds if and only if every recursive type in one ordinal variable over finitely many parameters for which each finite part has a witness below $\kappa$ has a single witness below $\kappa$.
3. The bounded class Fodor principle holds if and only if for every fixed finite tuple $p$ in M the ordinals individually definable over M from $p$ are bounded in $\mathrm{Ord}^M$. This is an external condition on the standard definitions using that same tuple.

The ambient class theory here needs no global choice. For the full principle the functions are regressive. In (2) they may be arbitrary functions into the indicated range, since one can restrict to the tail above $\kappa$. In (3) the requested conclusion is boundedness on a stationary subclass of the domain of a regressive function. Meeting every definable club is always the stationarity test. In particular, for a definable function, the existence of a stationary subclass on which it is constant is equivalent to stationarity of one of its fibers.

### A stationary domain in every model

Work with the rank hierarchy $V_\alpha^M$ in this section. Write $S_*$ for the definable class of $\alpha>\omega^M$ such that **M** sees its set structure $V_\alpha$ fail some internal axiom of ZF. For $\alpha\in S_*$ let $b(\alpha)$ be the least Gödel number of such a failed axiom. Use a fixed primitive recursive test for axiom codes. With nonstandard natural numbers the value of $b$ can be nonstandard.

We claim that for each infinite regular cardinal $\mu$ of M, $S_*\cap\mathrm{Cof}_\mu^M$ is stationary. Moreover, for every **standard** natural number $r$ there is a definable club on which all points belonging to $S_*$ have $b(\alpha)>r$. The latter assertion follows by reflecting the finitely many actual axioms with codes at most $r$.

For the first assertion fix a club $C$ defined by a standard formula $\theta(\xi,p)$. Close this formula under subformulas after writing it with negation, conjunction and existential quantification, obtaining a finite list $\Delta$. Let $D$ require agreement of $V_\delta$ with M on each formula of $\Delta$ at all assignments from $V_\delta$. Write this requirement at $\delta$ as the finite conjunction of comparisons of each formula with its relativization. By finite reflection D is unbounded. It is closed at limit points by subformula induction. For existential truth with parameters in the union, a level of D containing the parameters already has a witness when M does. Conversely a witness in the union works in M by the induction hypothesis. No assertion about agreement on the defining formula of D itself is needed.

Choose $\gamma>\max(\mu,\omega^M)$ with the parameters in $V_\gamma$. In M recursively take the first $\mu$ members of $E=C\cap D$ above $\gamma$ in increasing order, at each step taking the least member above $\gamma$ and strictly larger than all preceding values. This set sequence exists by Replacement. Its supremum $\alpha$ is in E and has cofinality $\mu$ in M, by regularity. Suppose M thinks $V_\alpha$ satisfies ZF. Internally to M this transitive set model computes $V_\beta$ correctly for every $\beta<\alpha$, by induction on $\beta$. Below $\alpha$ the interpretation of C inside $V_\alpha$ is correct by $\alpha\in D$. The interpretation of D is correct there too. In each defining comparison the smaller structure $V_\beta$ is unchanged and the other side agrees by $\alpha\in D$.

Thus $V_\alpha$ sees E as unbounded in its ordinals and can perform the same recursion with parameters $\gamma,\mu,p$. Both sequences are sets in M. **Induction in M** on all of its $\mu$ identifies them, since at each step the same least eligible point below $\alpha$ is used. This argument does not substitute external induction along a possibly ill-founded order. The sequence in $V_\alpha$ would be cofinal in $\alpha$, impossible by Replacement and Union in that set model. This proves the claim. Taking $\mu=\omega^M$ suffices below. Intersecting with any ordinal tail preserves stationarity.

### A missed type gives a regressive counterexample

Take $I=\mathrm{Ord}^M$ or $I=\{\xi:M\models \xi\in\kappa\}$. We prove that Fodor with this range implies realization of all the one-variable types described in (2), now with range I.

Suppose that a recursive type $\pi(x,p)$ is finitely realizable in I but omitted there. Fix in M a set $P\subseteq\omega^M$ of well-formed formula codes whose standard part is exactly the codes of $\pi$. For example, use Separation for codes accepted by a fixed algorithm deciding the type, with a syntactic check on the allowed free variables. Each standard computation terminates with the right answer in M. No assumption about termination on nonstandard inputs is involved.

On $S_*$ restrict to a tail with $p$ in $V_\alpha$ and, for the set range, $\alpha>\kappa$. In M let $k(\alpha)$ be the largest $k\le b(\alpha)$ for which some $x\in I\cap\alpha$ satisfies

$$
 \forall e\in P\cap k\quad
 \mathrm{Sat}(V_\alpha,e,(x,p)).
$$

Here assignments use the designated free variables. The bounded search uses set satisfaction in M, including for nonstandard codes. The search succeeds at zero and the set of possible lengths is internally finite. Let $F(\alpha)$ be the least such $x$ for the maximum length. This defines a regressive function in $\mathrm{Def}(M)$.

Fix $x\in I$. There is a standard code $e$ in the type whose formula fails at $(x,p)$ in M. Choose $y\in I$ satisfying every formula of the type with code at most $e$, using finite realizability. Take a reflection club for these finitely many formulas and the actual ZF axioms of codes at most $e$, on a tail where $x,y,p\in V_\alpha$. At its points in the domain, $b(\alpha)>e$. The witness $y$ gives $k(\alpha)\ge e+1$, while $x$ fails the test at code $e$. Thus the whole fiber at $x$ misses a definable club. Since this holds for each $x$, F is a counterexample.

### From ordinal realizations to recursive saturation

With the full ordinal range we first obtain a nonstandard integer, by using the type requiring a natural number larger than every standard numeral. For any $\gamma\in\mathrm{Ord}^M$ use the type requiring an ordinal $\delta>\gamma$ together with

$$
 \forall \bar u\in V_\delta\quad
  \bigl(\psi(\bar u)\leftrightarrow\psi^{V_\delta}(\bar u)\bigr)
$$

for each standard formula $\psi$ of the set language. This is a computably listed type, finitely realizable by reflection. Throughout, a computably listed type may be made recursive by tagging each stage's formula with a syntactically recognizable tautology coding the stage. One can use bounded simulation with a tautology at stages without output. Hence we obtain arbitrarily high $V_\delta^M\prec M$ for standard formulas.

This is the classical criterion in [J. S. Schlipf, *Recursively saturated models of set theory*, Proc. Amer. Math. Soc. 80 (1980), 135–142, p. 141](https://doi.org/10.1090/S0002-9939-1980-0574523-6). See also [Enayat, before Theorem A](https://arxiv.org/pdf/2001.09243v5#page=3) for the ZFC setting. For completeness, take a finitely realizable recursive type over a tuple in such an elementary $V_\delta^M$. Use a code set P as above. In M, the set of lengths k such that $V_\delta$ has a witness to the codes in $P\cap k$ contains every standard integer by elementarity. It contains a nonstandard integer by overspill. Indeed if there is a first missing integer it is nonstandard and so is its predecessor. A witness at a nonstandard length satisfies all the standard formulas of the type in the rank segment and therefore in M. This proves recursive saturation. Finite tuples of variables can be coded by one variable.

### Finite uniformity gives a stationary fiber

Suppose every finitely realizable recursive type with variable in I and finite parameter tuple is realized in I. For the full range this follows from recursive saturation by adding the formula saying that the variable is an ordinal. Let $F:S\to I$ be a definable regressive function on a stationary domain, with all parameters bundled into $p$. Suppose every fiber is nonstationary.

List effectively all standard formulas $\chi_i(\eta,z)$ that can define a subclass of the ordinals with a set parameter z. Tuples are coded as single sets. For each i write $B_i(x,z,p)$ for the first-order assertion that this formula with parameter z defines a club missing the fiber at x. Each such assertion is obtained by a syntactic substitution, without using a uniform truth predicate for M. The type

$$
 \{\neg\exists z\, B_i(x,z,p):i<\omega\}
$$

has no realization in I. Hence finitely many formulas suffice to supply clubs for all $x\in I$. This finite uniformity argument is the finitary version of the saturation argument for collecting class witnesses in [Enayat, proof of Theorem 4.1, Stage 2](https://arxiv.org/pdf/2001.09243v5#page=14).

For each x use the first successful index on that finite list. Take **all** successful parameters z of the least possible rank for this index. They form a nonempty set by Separation in a rank segment. Intersect their clubs to obtain $C_x$ missing the fiber. These classes are now uniformly definable over M from $p$ and the fixed finite list. A uniformly given set-indexed intersection of clubs is club in ZF. For unboundedness, start arbitrarily high and at each step take a strict upper bound of the least next points of all these clubs, using Replacement. The supremum after $\omega^M$ steps belongs to every club by closure. No choice of a parameter from each of a proper class of sets was made.

For a set range intersect all the $C_x$. For the full range take the diagonal intersection, requiring $\alpha\in C_x$ for every $x<\alpha$. This too is club. At each step of the same recursion handle just the indices up to the present ordinal. Each index below the supremum is handled on a tail of the recursion, and closure of the diagonal intersection follows by the same tail observation at limit points. Either club contradicts stationarity at any point $\alpha$ of S that it meets, since $\alpha\notin C_{F(\alpha)}$ and $F(\alpha)<\alpha$. This proves (1) and (2).

### The bounded principle

Suppose all ordinals definable over M from any one fixed tuple are bounded for that tuple. If $F:S\to\mathrm{Ord}^M$ were a regressive counterexample to the bounded principle with parameters p, for every ordinal $\xi$ some definable club would avoid the points of S where $F\le\xi$. For each standard i let $H_i$ consist of the $\xi$ for which such a club is defined by $\chi_i$ with some set parameter. Each $H_i$ is definable from p alone. If all were bounded, their least strict ordinal bounds (zero for the empty class) would be individually p-definable and so have a common bound. This contradicts coverage of all ordinals. We need no sequence of those bounds in M.

Fix an i with $H_i$ unbounded. For each $\xi$ take the least $\eta\ge\xi$ in $H_i$ and intersect the clubs witnessing $\eta$ for this formula with parameters of least possible rank. This gives a uniformly definable family of clubs avoiding $F\le\xi$. Their diagonal intersection again contradicts regressivity and stationarity.

Conversely suppose the ordinals definable from p are unbounded. On a tail of $S_*$ containing p in each $V_\alpha$, use the internal formulas of code less than $b(\alpha)$ with the designated variables. For each formula defining a unique ordinal in $V_\alpha$ with parameter p, collect that ordinal, and take the maximum of this internally finite set together with zero. This definable function is regressive. Given any bound $\xi$, choose a standard formula defining an ordinal $\eta>\xi$ in M from p. On a sufficiently high reflection club for this formula and the axioms through its code, every point of the domain includes $\eta$ in the maximum. The function exceeds $\xi$ there. Thus no stationary subclass gives a bound. This proves (3). □

### Consequences for Question 25

The argument with $S_*$ and $b$ already disproves class $\omega$-Fodor in every $\omega$-standard model with these classes, even after restricting the domain to any one prescribed infinite regular cofinality in the model. For the original $L_\alpha$ construction in §§1–4 one can likewise take the first $\mu$ points of E for any infinite regular cardinal $\mu$ of L, choosing $\gamma>\mu$. The agreement argument for $L_\alpha$ and uniqueness of the recursion in L are unchanged. A single function to $\omega$ also witnesses failure for every larger cardinal range.

In contrast, **under the hypothesis of Question 25 the bounded class Fodor principle holds in $(L,\mathrm{Def}(L))$**. For each fixed tuple $p\in L$ choose an uncountable V-cardinal $\kappa$ large enough to have the tuple in $L_\kappa$. By the [Silver indiscernible consequences of 0#, Jech, Chapter 18, Theorem 18.1(i) and the discussion following (18.3)](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf#page=2), $L_\kappa\prec L$. Indeed these levels form an elementary chain with union L. Each ordinal uniquely definable over L from p lies below $\kappa$. The positive argument for (3) applies directly to this fixed bound and an arbitrary proposed counterexample. Equivalently, take a club definition witnessing avoidance for the single bound $\kappa$. Its formula index i must give an unbounded $H_i$, since a least strict bound for $H_i$ would be p-definable and above $\kappa$. This application requires no satisfaction predicate for the proper class L.

[Theorem 23 and footnote 6 of Gitman–Hamkins–Karagila](https://arxiv.org/pdf/1904.04190v2#page=17) concern expansions of countable recursively saturated models, specifying definable classes when a global well-order is definable. [Enayat's Theorems A and B](https://arxiv.org/pdf/2001.09243v5#page=3) concern comprehension and choice in expansions. The equivalences above concern Fodor principles for precisely the first-order definable classes of the given model. They make no assertion that arbitrary class expansions of that same model have those properties.

## 6. Choice for definable classes

The choice implication of [Gitman–Hamkins–Karagila, Theorem 7](https://arxiv.org/pdf/1904.04190v2#page=7) admits a converse in this setting. Use their [class choice convention](https://arxiv.org/pdf/1904.04190v2#page=5). The witness to choice is one class whose slices give the requested classes. In the $\Sigma^1_1$ scheme allow an existential block of class quantifiers followed by a first-order matrix, including set and class parameters.

**Proposition.** For $M\models\mathsf{ZFC}$ with exactly $\mathrm{Def}(M)$ as classes and an infinite cardinal $\lambda$ of $M$, the following are equivalent.

* The class $\lambda$-Fodor principle.
* $\mathrm{CC}_\lambda(\Pi^0_2)$.
* $\mathrm{CC}_\lambda(\Sigma^1_1)$.

If $M$ has a definable global well-order, the full class Fodor principle is likewise equivalent to $\mathrm{CC}(\Pi^0_2)$ and to $\mathrm{CC}(\Sigma^1_1)$ with arbitrary class domains.

**Proof.** The quoted theorem gives the implication from the smaller choice scheme to Fodor. To prove the converse, suppose every index $a$ has the required class witnesses. Include any existentially quantified auxiliary classes among the witnesses, so the test on the tuple is first order. Substitute the fixed definitions of all class parameters. List the possible standard definitions of a witness tuple with a single set parameter $z$ (tuples can be tagged). For each standard index $i$ of this list the assertion $B_i(a,z,p)$ that the indicated definition succeeds is first order by substitution, with the fixed parameters collected in $p$.

If no finite list sufficed for all $a$, the type requiring $a$ to be in the index domain and $\neg\exists z\,B_i(a,z,p)$ for each standard $i$ would be finitely realizable. This type is computably listed as in §5. For the domain $\lambda$ use §5(2), and for an arbitrary class domain use §5(1). Either yields a realization, contrary to existence of the witnesses. Thus a fixed finite list suffices.

Use the first successful definition at each index. On $\lambda$, form the set of all successful parameters of least rank at each index by Separation and Replacement, then use set choice on this set-indexed family. On arbitrary domains use the definable global order to choose from each such nonempty set. The finite disjunction giving the chosen slices is now a single definition with set parameters. Retain the requested components. This proves the proposition. $\square$

We will also use §§5–6 with finitely many additional predicate symbols in the language, assuming ZFC with Separation and Replacement in that language. Take definability, recursive types, and the axiom test in §5 in this same finite language. At each rank restrict the predicates to the corresponding powers of the rank segment. Their restrictions are sets by Separation. The comparison of two smaller rank structures in the reflection proof uses identical restricted predicates. Both the list of axioms and the syntactic substitutions remain effective. This verifies the same arguments for this version.

## 7. Prescribing the first failing cardinal

[Gitman–Hamkins–Karagila, Theorems 17 and 18](https://arxiv.org/pdf/1904.04190v2#page=14) give separations in KM by changing the classes and keeping the sets of a countable model of KM with class choice. Here is a different model-theoretic conclusion for the definable classes in Question 25. It permits the sets to grow by elementary extension and specifies both the cardinal bound and the bounded principle at once.

**Theorem.** Let $A$ be any countable model of ZFC and let $\kappa$ be any infinite regular cardinal in $A$. There are countable elementary extensions $M^-,M^+$ of $A$ such that, using exactly the first-order definable classes with set parameters in each model,

1. the class $\lambda$-Fodor principle holds for every infinite cardinal $\lambda<\kappa$ and fails for every cardinal $\lambda\ge\kappa$,
2. $\mathrm{CC}_\lambda(\Sigma^1_1)$ holds at all the smaller infinite cardinals and even $\mathrm{CC}_\kappa(\Pi^0_2)$ fails,
3. bounded class Fodor fails in $M^-$ and holds in $M^+$.

There is also a countable elementary extension for which every set-cardinal range principle holds but bounded class Fodor fails. In particular all these examples can have $V=L$ if $A$ does. All cardinal comparisons are internal. The counterexamples are allowed stationary domains, as in Definition 1 of the original paper.

Regularity is necessary for a first failing infinite cardinal. At a singular $\kappa$ first press down the index of a strict upper bound for the function value along a fixed shorter cofinal sequence. On the resulting stationary subclass the values lie in a fixed ordinal $<\kappa$. Coding those values into a smaller cardinal and applying its principle gives a stationary fiber. In the case of a finite bound one may equally use the smaller range $\omega$.

### One common ambient model

Choose a countable recursively saturated elementary extension $N$ of $A$ containing a parameter $p$ coding a function on its naturals whose values at standard integers enumerate the original $A$ externally. To arrange this, first use compactness with the elementary diagram, prescribing the value at each standard numeral separately. Each finite prescription can be filled out by a constant default value. Then take a countable recursively saturated elementary extension by the usual elementary chain construction, realizing all finitely realizable recursive types over finite parameter tuples of the previous stage at each step. This works in either of the finite languages just described.

For a finite tuple $q$ in $N$ write $D(q)$ for the external set of ordinals individually definable over $N$ from $q$ by standard formulas. Put $q_0=(p,\kappa)$ and form the external initial segments

$$
I=\{\xi\in\kappa^N:\xi<\eta\text{ for some }\eta\in D(q_0)\cap\kappa^N\},
\qquad
J=\{\xi\in\mathrm{Ord}^N:\xi<\eta\text{ for some }\eta\in D(q_0)\}.
$$

Here $\kappa^N$ denotes the elements of the named ordinal in $N$. Neither defining family has a last member, by successor closure. The plan is to construct $M\prec N$ containing $q_0$ with $M\cap\kappa^N=I$. For every $\lambda<\kappa$ of $M$ this retains **all** elements of $\lambda^N$. Consequently a recursive type over parameters of $M$ finitely realized below $\lambda$ is realized there by saturation of $N$ and elementarity. At $\kappa$ the opposite conclusion holds. Ask for an element of $\kappa$ strictly above every ordinal below $\kappa$ uniquely defined from $q_0$. For each formula use a conditional assertion if it defines such an ordinal. This computably listed type is finitely realizable, but $D(q_0)\cap\kappa^N$ is cofinal in the cut. All these individually defined values belong to $M$ by elementarity. Thus §5 gives exactly the stated range behavior, since a counterexample into $\kappa$ also works into any larger cardinal. Section 6 then applies to choice.

### Preserving the cut while adding parameters

Build $M$ as the union of increasing finite tuples $q$ extending $q_0$, maintaining

$$D(q)\cap\kappa^N\subseteq I.$$

For the minus construction maintain also $D(q)\subseteq J$. The following steps justify the construction without a definable Skolem order.

* **Add any desired $\xi\in I$.** Choose a $q_0$-definable $\eta<\kappa$ above $\xi$. For any fixed standard definition from $q$ and one extra argument below $\eta$, the outputs which are uniquely defined ordinals below $\kappa$ have a strict bound below $\kappa$ by Replacement and regularity in $N$. The least strict bound, with zero for the empty set, is $q$-definable. This places the output at $\xi$ in $I$. For arbitrary ordinal outputs there is likewise a $q$-definable strict ordinal bound by Replacement, giving preservation of $J$ in the minus construction.

* **Add a witness to any true $\exists v\,\psi(v,q)$.** List effectively all formulas defining partial ordinal values from $(v,q)$, making each into a total function $f_i(v,q)$ by using zero when there is no unique ordinal value. For every standard $n$ require $v$ to witness $\psi$ and its first $n$ values to be the lexicographically least tuple attainable on such witnesses. These are ordinary first-order requirements obtained by finite substitution. Minima exist by successively minimizing each ordinal over the remaining nonempty definable class. The minimizing tuples agree on prefixes. This recursive list is finitely realizable, so saturation in $N$ supplies a single witness meeting all the requirements. Each ordinal definable from the enlarged tuple is now individually definable from $q$ by one finite minimization. This step preserves both bounds.

* **For the plus construction, add a high ordinal $c$.** Require $c$ to be strictly above every member of $D(q)$ by the same list of conditional formulas as before. This time list all functions $g_i(c,q)$ given by definitions of ordinals **below** $\kappa$, with default zero. For each standard $n$ require that the first $n$ values form the lexicographically least tuple whose fiber among the ordinals is unbounded. Each such tuple exists. Indeed a definable unbounded class partitioned by a definable map into a set has an unbounded fiber, since otherwise Replacement would bound all fibers together. Applied within a selected fiber, this also shows that the least tuples agree on prefixes. Every finite part of the requirements can therefore be met on an unbounded class above the finitely many indicated ordinals. By recursive saturation take one $c$ meeting them all. Each $g_i(c,q)$ is $q$-definable by a fixed finite minimization, so the cut at $\kappa$ is preserved while $c$ exceeds every ordinal definable from the previous tuple.

All lists here are external lists of standard formulas. Their finite minimization clauses are computably produced without a truth predicate for $N$. The recursion uses no internal enumeration of a definable closure.

Interleave an external enumeration of $I$ with all existential witness requests on tuples entered so far, scheduling each request eventually. In the plus construction interleave the third step cofinally often. By the Tarski–Vaught test the resulting submodel $M$ is elementary in $N$. It contains $A$ since it contains $p$ and every standard numeral. Hence $A\prec M$, and the cut equality follows from the first step and the invariant. In the minus case $D(q_0)$ is cofinal in $\mathrm{Ord}^M$ since every entered ordinal lies in $J$. In the plus case every finite tuple is included before some high-ordinal step, and elementarity makes the ordinal added at that step a bound for all its individually definable ordinals in $M$. The two bounded-principle conclusions follow from §5(3).

### All set ranges, and the consistency comparison

For all set ranges together take instead the union of the rank segments $V_\eta^N$ for $\eta\in D(q_0)$. This is an external union of domains, containing $q_0$ and $A$. For any fixed existential formula and parameters in one such segment, finite reflection gives a larger segment reflecting the formula. Its least suitable height above $\eta$ is definable from $q_0$ by using the fixed reflection formula. Thus the union is elementary in $N$. It retains all elements of each of its sets, so the previous saturation argument works for every set-cardinal range. Its ordinals still have $D(q_0)$ cofinal. This proves the theorem. $\square$

With a definable global well-order these are GBC models using just $\mathrm{Def}(M)$. For arbitrary $A$ the assertions about pure definability above do not presuppose such an order. If GBC is desired over an arbitrary first-order theory, apply the construction in the expanded language with one predicate for a global well-order and take classes definable in that language. One can start with a countable expansion of $A$ satisfying the expanded schemes, as in the [proof of Fuchs–Gitman–Hamkins, Lemma 2, pp. 5–6](https://victoriagitman.github.io/files/incomparableOmega1LikeModels.pdf#page=5). Alternatively, [Gitman–Hamkins–Karagila, Corollary 24](https://arxiv.org/pdf/1904.04190v2#page=17) and compactness give such an expansion of an elementary extension by taking the elementary diagram of $A$ and retaining a global well-order predicate. The construction preserves this expanded first-order theory. Hence the indicated GBC separations are conservative over ZFC for first-order sentences, with the hypothesis of an infinite regular cardinal for the named $\kappa$ in the specified-range versions. This is a result for GBC. It gives no reduction in the strength required for the original authors' KM extensions with unchanged sets.

## Literature and source check

The latest arXiv version (v2, 10 December 2020) §10 p.17 explicitly contains Question 25 and discusses the stationary-reflection issue. The [author manuscript](https://victoriagitman.github.io/files/KMDoesNotProveClassFodor.pdf#page=17) and the [UEA accepted manuscript](https://ueaeprints.uea.ac.uk/id/eprint/77730/1/Accepted_Manuscript.pdf#page=17) have the same question. The original authors' introductory folklore counterexample for ω-standard models with no V_κ satisfying ZFC is credited; the new argument supplies stationarity of the bad levels in L, where that hypothesis cannot simply be invoked. The joint article's [Hamkins author post](https://jdh.hamkins.org/km-does-not-prove-class-fodor/) was also checked.

Search combinations on the exact question, the article identifier, the author names, “class Fodor Def(L)”, indiscernibles, class stationarity, and failing ZFC initial segments did not locate a directly matching general answer. Four actual Hexagon Math searches (“Gitman Hamkins Karagila class Fodor Question 25”, “class Fodor Def(L)”, “class Fodor stationary ZFC initial segments”, “Fodor indiscernibles constructible universe”) returned no works matching those fields. OpenAlex DOI lookup was attempted but returned HTTP 429 and is therefore not claimed as a successful citation audit. Repository main tree checked at 474545e6ac01e4f370e3735144fd218a2434b32a had no matching Fodor/class-reflection project path. This is a bounded search, not a guarantee of priority. No claims are made of external peer review or Lean verification.

Independent mathematical review of the fixed-complexity truth predicates, parameter containment, stationarity proof and axiom-index regressive map passed on 29 December 2026. A fresh main repository search at 49c4525 found no matching Q25/Fodor project. This is not a Lean verification or external peer review.
