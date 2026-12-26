# Reflection for two-coordinate regressive colorings

**Status:** proved restricted case of Cody Q7.2, not the unrestricted problem. The proof gives simultaneous higher indescribability, not just the finite levels, initially for colors using only the first two coordinates of their argument, and more generally for all pairwise-factorizable colorings (see §5).

Sources: Brent Cody, [Large cardinal ideals, Q7.2 and Lemma 3.12](https://arxiv.org/pdf/2102.09591#page=35); Cody–Holy, [Ideal operators and higher indescribability, Theorems 3.1 and 3.4, Q10.8](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/ideal-operators-and-higher-indescribability/6A6CD19BC5C6D7BA99EBE9A1077D9A87). The latter Q10.8 asks the stronger analogous question for arbitrary (omega,S)-sequences, with every higher indescribability level at the witness. We do not claim that stronger statement for unrestricted set-valued sequences.

## Statement

Let S⊆kappa be subtle (hence the result applies when S is pre-Ramsey). Suppose f is regressive on finite nonempty subsets of S, in the usual sense f(s)<min(s) when the minimum is nonzero. Assume that for each m≥2 there is a function g_m on increasing pairs from S such that for a_0<…<a_(m−1) in S,

    f({a_0,…,a_(m−1)}) = g_m(a_0,a_1).

For m=1 let g_1(a)=f({a}). Since S is unbounded, every pair extends to an m-tuple, and g_m(a,b)<a. Define

    A = {alpha∈S : there is X⊆S∩alpha,
                    X is Pi^1_xi-indescribable in alpha for all xi<alpha^+,
                    and X is homogeneous for f}.

Then S\\A is not subtle, and therefore is not pre-Ramsey. In particular, the finite-arity version of Cody's Q7.2 restricted to unary and binary regressions has a positive answer, even with higher indescribability at all levels xi<alpha^+. Arbitrary additional arities determined by the first two coordinates are included.

## 1. Normality of the union of higher indescribability ideals

For a cardinal alpha which is Pi^1_xi-indescribable for every xi<alpha^+, set

    J_alpha = union_{xi<alpha^+} Pi^1_xi(alpha).

The ideals increase with xi and are individually normal and nontrivial; see Cody–Holy §2, citing Cody's higher indescribability theorem. Because alpha^+ is regular and is strictly larger than alpha, the union is itself a nontrivial normal ideal. Indeed, for any alpha-indexed family of members of the union, choose a complexity bound for each member, and take their supremum plus one, still less than alpha^+. All these members belong to one normal ideal, which therefore contains their diagonal union. The same argument handles smaller ordinary unions and proves completeness. No individual ideal contains alpha, so neither does the union.

Equivalently, X is J_alpha-positive iff it is Pi^1_xi-indescribable for every xi<alpha^+. A regressive scalar map on any such X has a fiber with the same simultaneous positivity. If every fiber failed at some level, their fewer-than-alpha^+ many levels could be bounded, contradicting normality of that single ideal.

## 2. Reduce the second coordinate by one list

Suppose for contradiction E=S\\A is subtle. Restrict to the usual club of closure points for a fixed injective coding of triples (m,a,t)∈omega×kappa×kappa into kappa; at each such beta>omega the codes of tuples of ordinals below beta are themselves below beta. Subtlety survives intersecting this club. Write E' for the resulting set.

For beta∈E', define the E'-list

    B_beta = { code(m,a,g_m(a,beta)) :
               m≥2, a∈S∩beta, a>0 } ⊆ beta.

All the coordinates of each coded triple lie below beta. Apply Cody–Holy Theorem 3.4 to this list on E'. There are alpha∈E' and X⊆E'∩alpha with X positive in every Pi^1_xi(alpha), xi<alpha^+, and X∪{alpha} homogeneous for the list. Thus for every beta∈X,

    B_beta = B_alpha ∩ beta.

If a<beta are in X and m≥2, the code of (m,a,g_m(a,beta)) belongs to B_beta and hence B_alpha. Injectivity of the coding yields

    g_m(a,beta) = g_m(a,alpha).

We may therefore define a countable sequence of unary regressive functions on X (remove zero):

    h_1(a)=g_1(a);
    h_m(a)=g_m(a,alpha) for m≥2.

For every finite increasing tuple from X, its f-value depends only on its minimum and the corresponding h_m, irrespective of the other coordinates. This use of the extra endpoint alpha is the substantive point of applying the stronger subtle-list reflection theorem.

## 3. Press down all arities without losing higher indescribability

The witness alpha is inaccessible. Fix an injective coding c:alpha^omega→alpha, possible because alpha is regular strong limit. For every delta<alpha, the set of codes of omega-sequences with values <delta is bounded in alpha. Take a club D⊆alpha closed under the corresponding bounding operation. For any regular uncountable a in D, every countable sequence of ordinals less than a is bounded in a, and its c-code is then less than a.

Shrink X to the intersection with D and the set of inaccessible cardinals below alpha, which preserves all its indescribability positivity: the complement of this intersection is in the Pi^1_1 ideal (for the inaccessible part, reflect inaccessibility), hence in J_alpha. On this subset the map

    a ↦ c(〈h_m(a):m≥1〉)

is regressive: all coordinate values are <a and their countable sequence is bounded in a. Normality from §1 gives a J_alpha-positive fiber H of this map. Injectivity of c means that every h_m is constant on H. By §2, H is homogeneous for f simultaneously in every finite arity, and remains Pi^1_xi-indescribable in alpha for every xi<alpha^+.

This places alpha in A, contradicting alpha∈E'. The claim follows.

## 4. Exact unresolved boundary

For a completely general regressive f on finite subsets, the same coding trick makes the last coordinate in each arity immaterial on the reflected X. However, for a triple coloring one is still left with a binary dependence on the first two coordinates, and for arbitrary arities one loses just one coordinate. The reflected X is highly indescribable, not automatically subtle or pre-Ramsey, so one may not simply iterate the subtle-list theorem inside alpha. Normality of the simultaneous indescribability ideal permits pressing down unary functions, not arbitrary pair colorings. This is a genuine mathematical boundary on this route; it must not be silently ignored.

中文：对于只依赖每个有限元组的前两个坐标的回归着色，先把以 beta 为第二坐标的全部着色值编码为一个 subtle-list。高阶不可描述反射给出与顶点 alpha 协调的高正性集合 X，于是第二坐标可以直接换成固定 alpha，所有着色退化成只依赖第一个坐标的可数列。将这列做成回归编码，利用所有高阶不可描述理想的并仍正规，即可同时压成常数并保留全部高阶正性。原问题的任意多坐标着色仍需要新的机制。

## 5. Extension to pairwise-factorizable colorings

The conclusion actually holds under a strictly broader structural hypothesis. Let (u_i)_{i<omega} be any countable family of unary regressive maps on S and (g_i)_{i<omega} any countable family of regressive maps on increasing pairs from S. Suppose that for each arity m the value f({a_0,...,a_(m−1)}) is a fixed function of the indexed array

    (u_i(a_j) : i<omega, j<m),
    (g_i(a_j,a_k) : i<omega, j<k<m).

The function of the array may vary with m and use all entries. It has no dependence on the points of S other than through the displayed values. This allows genuine dependence on three or more coordinates, such as compositions using the values on all three pairs of a triple, and not merely the first two coordinates.

Proof: repeat §§1–3 with all g_i coded in the list B_beta, and with both u_i(a) and g_i(a,alpha) in the sequence whose code is pressed down. This produces the same simultaneously positive H in which each primitive unary and binary coloring is constant. The entire indexed array above is consequently independent of the increasing tuple for each fixed m. Applying the fixed function of the array gives homogeneity for f in every arity. The contradiction alpha∈A is unchanged. No further reflection is needed.

The hypothesis covers arbitrary compositions of a countable collection of these pairwise primitives. It does not imply that an arbitrary regressive ternary coloring admits such a factorization. In particular, this extension does not remove the obstruction in §4.

## 6. Why separate finite-complexity witnesses do not suffice

A conditional local example illustrates the logical gap: if a given alpha has mutually disjoint H_n (n<omega) that are Pi^1_n-positive but Pi^1_(n+1)-null, restrict to their union above omega. Color a pair by n+1 if both points are in H_n; otherwise color it 0. This is regressive. A homogeneous set of color n+1 is contained in H_n, and a homogeneous set of color 0 meets each H_n at most once and is countable. Hence each finite level can have a positive homogeneous set, but no homogeneous set is simultaneously positive at every finite level. This is an illustration conditional on the specified family H_n, not a construction of a pre-Ramsey counterexample. The full theorem still needs simultaneous reflection, not separate witnesses for each level.

Independent proof exploration contributed the pairwise extension and this finite-level obstruction.
