# Local extraction for Notaro's Q3–Q4: sufficient condition and a barrier

**Status:** rigorous partial results, not a solution of Q3 or Q4. Source: Lorenzo Notaro, [A solution to Ditor's problem, arXiv:2606.28844, §5, Q3–Q4](https://arxiv.org/pdf/2606.28844#page=22). Q4 asks whether a lower finite lattice of breadth three and cardinality aleph_2 contains a cofinal join-subsemilattice that is a 3-ladder; Q3 asks merely for existence of a 3-ladder of cardinality aleph_2. The source gives the breadth-two extraction result using Lemma 2.3. We examine the genuinely new breadth-three obstruction.

## 1. Join-semidistributive case

The following result gives a positive special case in every finite breadth n.

**Proposition.** Let L be a lower finite lattice of breadth at most n. If L satisfies join-semidistributivity,

    y ∨ a = y ∨ b  implies  y ∨ (a ∧ b) = y ∨ a,

then every element of L has at most n lower covers. Consequently L itself is an n-ladder. In particular Notaro's Q4 has a positive answer for join-semidistributive L.

**Proof.** Fix x in L and let Y be its finite set of lower covers. If Y is empty, there is nothing to prove. For each y in Y, consider the finite nonempty set

    A_y = {a ≤ x : y ∨ a = x}.

Nonemptiness holds because x belongs to A_y. Join-semidistributivity makes A_y closed under binary meets. Hence A_y has a least element a_y, namely the meet of its elements. Clearly a_y is not below y. If z is any different lower cover of x, then z is not below y, so y∨z>x is impossible and y∨z>y; since x covers y, y∨z=x. Thus z belongs to A_y, and a_y≤z.

For a fixed y, every a_z with z∈Y\\{y} is below y, while a_y is not. The join of all a_z must equal x: otherwise the join is strictly below x, and, by finiteness of ↓x, is below some lower cover y of x, a contradiction to a_y not below y. The join is irredundant since omitting a_y leaves a join below y<x. The elements a_y are pairwise distinct (a_y≠a_z because a_z≤y). Therefore |Y|≤n by the breadth assumption. This holds at every x.

The argument only needs, for every x and every y covered by x, a least element of the set A_y. That local condition is weaker as a stated sufficient hypothesis; the proof does not assert that arbitrary breadth-three lattices have it.

## 2. A relative extension criterion

Let P be a lower finite lattice, I an ideal, and C⊆I a join-subsemilattice which is a 3-ladder. Fix x∉I, so all points of x∨I are outside I by downward closure. Suppose T⊆x∨I is a cofinal join-subsemilattice of the fiber which, in its induced order, is a 2-ladder, and satisfies

    t∨c∈T for every t∈T and c∈C.                      (⋆)

Then C∪T is a join-subsemilattice of P and is a 3-ladder, provided it has a least element (which can be ensured by putting the bottom of P into C).

**Proof.** Closure within C and T is given; mixed joins follow from (⋆). The union is lower finite as a subposet. A lower finite join-semilattice with a least element is a lattice: the finite nonempty set of common lower bounds of two elements has a join in the semilattice, and that join is their greatest lower bound.

Every predecessor of c∈C inside the union already lies in C, since a T-element dominates x∉I. Thus c retains its bound of three. For t∈T, its lower covers lying in T are lower covers of t in T and hence number at most two. The lower covers lying in C number at most one: if C∩↓t is nonempty, it has a greatest element formed by joining all its finitely many elements. This greatest element is strictly below t. Any lower cover of t in C must equal it, since otherwise that greatest element lies strictly between. The total is at most three.

The apparent plan of first thinning each fiber x∨I (which has breadth at most two by source Lemma 2.3) therefore needs precisely a *relative* thinning that respects the prior joins (⋆), not just an arbitrary cofinal 2-ladder in the fiber.

## 3. A simple obstruction to the unrestricted relative extension

The relative thinning required by §2 is false in general, even with a countable old 3-ladder and a breadth-three ambient lower finite lattice. This explains why a naive transfinite extension of the breadth-two proof does not immediately establish the desired result.

Let D be the countable ordinal sum of copies of the five-element diamond lattice M_3. Identify the top of each diamond with the bottom of the next. Let b_m be the bottom of the m-th diamond, with three incomparable atoms d_(m,1),d_(m,2),d_(m,3) and common top b_(m+1). All nodes from earlier levels are below later levels. Then D is lower finite, has breadth two (every finite join is either a maximum or the join of two atoms of the highest level), and is a 3-ladder (the only elements with three covers are the diamond tops).

Form P = D × {0,1} with coordinatewise operations. This is lower finite and of breadth three. The upper bound follows because a finite join in the first coordinate needs at most two elements and in the second coordinate at most one more. The lower bound is witnessed by the irredundant join of (d_(0,1),0), (d_(0,2),0), and (b_0,1). Put

    I = C = D × {0},       x = (b_0,1).

C is a 3-ladder ideal and x∨I = D×{1}. Suppose T is any nonempty subset of D×{1} satisfying (⋆). Choose (p,1) in T. For every d≥p in D, we have (d,0)∈C and

    (p,1)∨(d,0)=(d,1)∈T.

Therefore T contains a whole final part of D×{1}, including arbitrarily late entire diamonds. Each such diamond top has three lower covers in T. So T cannot be a 2-ladder.

In fact the stronger failure is direct: no join-subsemilattice C' of P that contains **all** C and any upper-layer element can be a 3-ladder. For a sufficiently late diamond with top t=b_(m+1)>p, the element (t,1) has four lower covers in C': the three (d_(m,i),1) and (t,0). They are actual covers already in P, hence remain covers in any subposet containing them. Thus keeping the old layer intact is impossible.

This is not a counterexample to Notaro's Q4. The example is countable, and the fixed-old-C requirement is extra. Indeed P admits a cofinal chain obtained by choosing tops on the upper layer, which is a 1-ladder. The uncovered issue is how, in an ambient size-aleph_2 lattice, to choose compatible old thinnings before later fibers are attached, or to use a fundamentally different construction.

## 中文结论

- 若格满足 join-semidistributive 条件，Q4 的结论在任意基数、任意有限 breadth 下直接成立；证明用每个下覆盖对应的最小 join 见证。
- 若能在新的宽度二纤维里找到与旧层混合并运算兼容的 2-ladder，那么一次拼接就成功。
- 但任意旧层固定后都能兼容拼接这一命题是假的：M3 钻石链乘二元链给出明确反例。因此下一步必须全局选择可兼容的旧层，不能简单重复宽度二构造。原始 Q3/Q4 仍未解决。
