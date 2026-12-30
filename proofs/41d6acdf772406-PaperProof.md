# Strict separation of successive pseudo-model levels by dense order cuts

**Status.** Complete candidate affirmative answer to Boney–Dimopoulos–Gitman–Magidor, *Model theoretic characterizations of large cardinals revisited*, Trans. Amer. Math. Soc. **377** (2024), 6827–6861, DOI [10.1090/tran/9067](https://doi.org/10.1090/tran/9067), Question 4.10, author manuscript [PDF p.17](https://victoriagitman.github.io/files/LargeCardinalLogics.pdf#page=17) and [arXiv:2202.00549v1, PDF p.16](https://arxiv.org/pdf/2202.00549v1#page=16). Work in ZFC. The original question asks for an uncountable theory in an abstract logic admitting an omega-pseudo-model but no omega1-pseudo-model. We prove its generalization at every infinite regular cardinal theta with theta^{<theta}=theta, in the standard logic obtained by adjoining a **finitary-occurrence generalized cardinality quantifier** to ordinary first-order logic. All strongly inaccessible cardinals meet the arithmetic hypothesis. No use is made of infinitely supported sentences that an omega-forth system could fail to inspect.

## 1. Precise statement and original definitions

For an infinite cardinal theta, let L = L_{omega,omega}(Q_{theta+}), where Q_{theta+}x phi(x) means that the extension of phi in the structure has cardinality at least theta+. Satisfaction is the ordinary ZFC semantics. This is an abstract logic in the sense of source Definition 2.1: standard first-order and generalized-quantifier syntax, no infinitary conjunctions, sentence sets in any fixed set-sized language, expansion/reduct and isomorphism invariance, and the ordinary functorial renaming of finitely many nonlogical symbols. Its occurrence number is omega. The additional quantifier is a logical symbol, not a member of the nonlogical vocabulary.

Source Definition 4.3 calls F a delta-forth system from a language tau to tau* when its elements are arity- and symbol-kind-preserving bijections between sublanguages of size <delta, the empty map belongs to F, and every f in F can be extended by a g in F whose domain contains any given sublanguage of tau of size <delta. A fixed tau*-structure M is a delta-pseudo-model of T if, for every f in F, it satisfies the renaming of every sentence of T belonging to L(dom f). The target language need not equal the source. Omega-pseudo-model is called pseudo-model. These are exactly the definitions used here. In particular, the forth property requests simultaneous extension to an arbitrary <delta-sized collection of symbols, not merely one more symbol.

**Theorem.** If theta is an infinite regular cardinal and theta^{<theta}=theta, there is an L-theory T of cardinality 2^theta with all of the following properties:

1. Every subtheory of T of size at most theta has an ordinary model of cardinality at most theta.
2. T has a theta-pseudo-model, itself a structure of cardinality theta.
3. T has no theta+-pseudo-model in any target language, on any domain.

Taking theta=omega (and Q_{omega1} the ordinary ``uncountably many'' quantifier), the theorem answers the original Question 4.10 affirmatively, since T is uncountable and the first two bullets in particular give a pseudo-model. The general version is an exact separation at arbitrary regular theta satisfying the stated arithmetic, not a claim that the corresponding pseudo-*compactness cardinals* of Question 4.11 are separated.

## 2. A saturated dense order and its distinct cuts

Construct a dense linear order D of cardinality theta without endpoints having the following interpolation property:

> If L_0,R_0 are subsets of D, each of size <theta, and every member of L_0 is strictly below every member of R_0, then some d in D satisfies L_0<d<R_0. Empty left or right sets are allowed.

Here is an explicit standard construction. Start with any nonempty linear order D_0 of size at most theta, and construct extensions D_alpha for alpha<theta. For each pair of subsets L_0,R_0 of D_alpha as above, select the cut given by the downward closure of L_0 (the set of points at or below some point of L_0). This cut contains L_0 and avoids R_0. Insert a new point in that gap, above every point of the cut and below every point in its complement. If multiple interpolation requests choose the same cut, insert distinct points in any well-order in that same gap. Cuts are linearly ordered by inclusion, so the resulting order extends D_alpha. For empty L_0 insert at the bottom cut; when R_0 is empty there is no upper constraint. The number of pairs is at most theta^{<theta}=theta. Take unions at limit stages and at theta. At every stage cardinality is at most theta, and new points are inserted cofinally many stages, so the final size is theta. Regularity ensures every pair of sets of size <theta in the final union occurs together at some bounded stage; its interpolation point appears at the next stage. Taking singleton and empty bounds shows density and no endpoints.

Let A be the cut completion of D, consisting of all downward closed subsets of D without a greatest element, ordered by proper inclusion; allowing the empty and full cuts causes no difficulty. Identify each d in D with the cut d-hat={x in D : x<d}. Density yields an order embedding d↦d-hat. Its range is dense between any two different cuts: if a is properly contained in b, choose t in b\a, then choose u in b with t<u (b has no greatest element), and d strictly between t,u in D. Then a is properly contained in d-hat, which is properly contained in b. Thus two distinct points of A can always be separated by a point of the fixed embedded D.

We verify that |A|=2^theta rather than merely that it exceeds theta. Since A is a subset of the powerset of D, |A|≤2^theta. For the lower bound construct nonempty open intervals (l_s,r_s) in D for all binary strings s of length <theta. At the root choose any l_empty<r_empty. At a successor split pick

    l_s < l_{s0} < r_{s0} < l_{s1} < r_{s1} < r_s

using density. If s has nonzero limit length alpha<theta, take all earlier left endpoints l_{s↾beta} and right endpoints r_{s↾beta} for beta<alpha. Every one of the former is below every one of the latter, and their sets have size <theta. Interpolate twice to obtain l_s<r_s strictly between these two sets. This preserves the nesting at all levels. For each full branch b in 2^theta define the cut

    a_b = union_{alpha<theta} {x in D : x < l_{b↾alpha}}.

It is nonempty and downward closed, has no greatest element by density, and is proper because the right endpoint at the root bounds it. If b,b' split at s with b extending s0 and b' extending s1, then the former cut lies below r_{s0} whereas the latter contains r_{s0} and strictly larger points. Their cuts differ. This injects 2^theta into A. This proof does not rely on an identification of nonprincipal cuts or on the existence of a Dedekind complete saturated order of size theta.

## 3. The theory and its ordinary local models

Use source vocabulary tau={<} union {c_a : a in A}, with a binary relation symbol < and distinct constant symbols c_a for every a in A. Let T consist of:

* the first-order axioms that < is a strict dense linear order without endpoints;
* the empty-nonlogical-vocabulary sentence not Q_{theta+} x (x=x), requiring the entire domain to have cardinality at most theta;
* the atomic sentence c_a<c_b for every strict cut inequality a<b in A.

The comparison axioms form a set of cardinality 2^theta: the finite square of |A| is |A|, and some fixed a has |A|-many points on one side or, equivalently, the union of endpoint supports of all comparison axioms is A. All the constants are forced pairwise distinct in any ordinary model, so T has no ordinary model. The local satisfiability assertion is nevertheless strong. If S⊆T has size ≤theta, at most theta many constants occur in S. Let A_0⊆A be the corresponding set of cuts. If A_0 is empty, use Q as the universe. Otherwise the lexicographic order A_0 × Q is dense, has no endpoints, and has size at most theta. Interpret each c_a occurring in S as (a,0), and assign the remaining constants arbitrary values in the same universe. This satisfies every sentence in S (indeed every comparison on the selected constants), as well as the cardinality bound and order axioms. Consequently no ≤theta-sized inconsistent subtheory accounts for the separation.

## 4. A theta-pseudo-model in the ordinary order D

Use target vocabulary tau*={<*} union {d_x:x in D}, with <* binary and d_x a distinct constant symbol for each x. Interpret <* by the order of D and d_x by x itself. For a sublanguage sigma⊆tau of size <theta take any order-preserving injection

    e:{a in A : c_a in sigma} → D.

It gives a renaming f on sigma by c_a↦d_{e(a)}, and <↦<* when < belongs to sigma. Let F be the set of all such renamings. Include the empty map. This explicitly requires order preservation of selected constants even when < does not belong to sigma, which is permissible since F need not contain all consistent renamings.

To check forth, fix f in F and another sublanguage sigma_0 of size <theta. Enumerate all the not-yet-mapped constants of sigma_0 by an ordinal <theta. At each step, given a new a, the images of the already mapped points below a form a set L_0 of size <theta, and the images of the points above a form a set R_0 of size <theta, with L_0<R_0. By interpolation choose x strictly between them. Every previously mapped a' lies on one of those two sides; hence x is distinct from all previous images. The extension remains an order-preserving injection. Regularity of theta (or simply the union size of two fixed sets of size <theta and the chosen enumeration) keeps all intermediate domains of size <theta. If requested, map < to <*. The resulting map is in F, extends f, and has the required domain. The argument works at theta=omega with finite interpolation as well.

The target structure D satisfies the renaming under any f in F of every member of T with vocabulary contained in dom f: the order axioms hold, its cardinality is theta, and all renamed comparisons hold by order preservation. Thus D is a theta-pseudo-model in the exact sense of Definition 4.3.

## 5. No theta+-pseudo-model in any target

Suppose for contradiction that a target structure M, in any vocabulary tau', and a theta+-forth system G witness a theta+-pseudo-model of T. The sentence bounding the size of the whole domain has empty nonlogical vocabulary and is therefore tested already by the empty map: |M|≤theta. By the forth property applied to the empty map, choose f in G whose domain contains the entire anchored sublanguage

    {<} union {c_{d-hat}: d in D}.

It has cardinality theta (<theta+). The image of < is now a fixed binary relation R^M; the source order axioms show it is a strict linear order, and the image constants for the anchored D-points are fixed in M. For each a in A, choose an extension f_a of f in G whose domain also includes c_a, and denote the value in M of the image constant f_a(c_a) by m_a. Choice is harmless in ZFC, or one may work with pairwise disjoint nonempty sets of attainable values instead.

If a<b in A, choose d-hat with a<d-hat<b, possible by Section 2. The comparison c_a<c_{d-hat} belongs to L(dom f_a), so

    m_a R^M (f(c_{d-hat}))^M.

Using f_b similarly gives

    (f(c_{d-hat}))^M R^M m_b.

These comparisons use the very same R^M and the very same anchored element, even though f_a and f_b need not be compatible with each other. Transitivity and irreflexivity yield m_a≠m_b. Therefore a↦m_a is injective from A into M. But |A|=2^theta>theta≥|M|, contradicting Cantor's theorem. There is no theta+-pseudo-model, proving the theorem.

## 6. Provenance and scope

The source Example 4.4 already has a different unsatisfiable theory with an omega1-pseudo-model, using many distinct constants constrained to a countable unary predicate. It does not separate adjacent forth levels; indeed sufficiently spare subsets of the countable target support the countable renamings in that example. The new ingredient here is a *single simultaneous anchored dense set*: it determines pairwise disjoint cuts for more than theta prospective new constants, even if all extensions are mutually incompatible. This provides strict adjacent levels while every ≤theta piece of the theory remains satisfiable. The result uses standard cardinality quantifiers and no restriction to specialized weak logics or unsupported infinite-vocabulary sentences. It applies in particular at strongly inaccessible theta (theta^{<theta}=theta follows from regularity and strong limit), extending far beyond the original omega/omega1 case. It does not answer Question 4.11 on pseudo-compactness cardinals, or Question 4.21 on virtual strong compactness for L_{kappa,omega}; those require uniform quantification over all sufficiently locally satisfiable theories at a fixed logic/cardinal.

## Independent audit and prior-work scope

Independent mathematical review checked the exact author manuscript and arXiv question/definitions, finite occurrence of the standard generalized quantifier, the θ-saturated order construction and 2^θ separated cuts, simultaneous <θ forth extension, the anchor comparison in incompatible extensions, and the local θ-sized ordinary satisfiability condition. The proof passed. Targeted web searches and ten direct Hexagon queries (arXiv identifier, pseudo-model, forth systems, Dedekind cuts, pseudo-compactness and source question) returned no matching solution. This is a bounded search, candidate complete answer to Question 4.10, not a claim of absolute priority, not a solution to Q4.11 or Q4.21, and not yet peer-reviewed or Lean-verified.
