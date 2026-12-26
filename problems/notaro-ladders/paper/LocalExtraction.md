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

## 4. The obstruction persists even for an old 2-ladder

It is tempting to repair the failure in §3 by strengthening the old layer C from a 3-ladder to a 2-ladder. That alone does not suffice: the join image of a 2-ladder can have diamonds with three lower covers, even inside ambient breadth three.

Construct a finite 2-ladder H with bottom 0, atoms a,b,c, elements m=a∨b and n=a∨c, and top 1=m∨n=b∨c. Its order is the transitive closure of these relations. In particular m∧n=a; joins and meets are well-defined, and no element has more than two lower covers. The map h:H→M_3 fixes the bottom, sends a,b,c to the three distinct atoms, and sends m,n,1 to the top. It is a surjective join homomorphism (check joins of atoms and joins of comparable or incomparable higher elements). It need not preserve meets.

Let C be the countable ordinal sum of copies of H, identifying top/bottom between successive copies, and let D be the countable ordinal sum of the corresponding diamonds M_3. The blockwise maps induce a surjective join homomorphism f:C→D; preimages of finite principal ideals of D are finite. C is a lower finite 2-ladder and D is the breadth-two diamond chain of §3.

Form the disjoint union P=C⊔D with their own orders, no d∈D below any c∈C, and with the mixed order c≤d precisely when f(c)≤d. This is a lower finite lattice. For a mixed join it has c∨d=f(c)∨_D d, while same-side joins are the original joins (for two c's, the least upper bound in C is also below every upper bound in D by join preservation). For a mixed meet, take the greatest element of the finite nonempty join-closed set {t∈C:t≤c and f(t)≤d}. For two D-elements, their D-meet is also above every common lower bound in C by the mixed order. Lower finiteness follows from finiteness of the f-preimages of initial ideals.

Its breadth is at most three. A finite join involving D is determined within D by the original D-elements and the f-images of the original C-elements. Breadth two of D lets at most two such elements attain the join; if neither selected element was originally in D, include one original D-element as a third. A finite join only in C has breadth at most two. Breadth exactly three is witnessed by two distinct atoms of the first H-block in C and the bottom of D: the D-join is the first diamond top, and none of these three can be omitted.

C is an ideal in P, and for the bottom x of D we have x∨C=D. If C' is any join-subsemilattice containing C and some d∈D, then every e∈D with e≥d belongs to C', since choose c∈C with f(c)=e and compute d∨c=e. Thus C' contains later whole diamond blocks of D. For a sufficiently late diamond top e∈D, the three D-atoms below e are genuine covers of e in P. There is also a fourth lower cover in C: the greatest element c_e of {c∈C:f(c)≤e}, which is the corresponding block top and satisfies f(c_e)=e. No D-element strictly below e can dominate c_e, by the mixed order, and no C-element larger than c_e can be below e. Hence c_e is also a lower cover of e, distinct from the three D-atoms. All four belong to C'.

So even a 2-ladder old layer cannot in general be kept intact while adding a new layer and maintaining the 3-ladder bound. The examples remain countable and do not decide Q4, which does not require keeping the old layer intact.

## 5. Arbitrarily large cover multiplicities in the join image

An independent second derivation strengthens §4 to every finite k≥3. Replace H by the finite lattice whose nonzero nodes form a rooted full binary tree with k leaves, ordered by ancestry toward the root (root above all leaves), with an extra bottom below all leaves. Joins of nonzero nodes are least common ancestors; if two nodes are incomparable their meet is the extra bottom. Each internal node has two lower covers, each leaf has one, and any finite join is witnessed by at most two points. Map the k leaves bijectively to the k atoms of M_k, the extra bottom to the bottom, and all internal nodes to the top. This is a surjective join homomorphism: comparable nodes are immediate, and incomparable nonzero nodes have an internal least common ancestor; their images join to the top.

Taking ordinal sums and the same disjoint-union mixed-order construction as §4 yields a breadth-three lower finite lattice P with a 2-ladder old ideal C and x∨C=D, where D consists of infinitely many M_k blocks. Every join-subsemilattice containing C and any new-layer element has in a later block an element with at least k+1 lower covers. This shows that no finite uniform bound on cover multiplicity follows merely from controlling the breadth and old 2-ladder width under the mixed-join requirement. Again, this only refutes the fixed-old-layer architecture, not the global Q4.

## 6. A cardinality obstruction for upper semimodularity

A further independent result shows why modular/distributive lattice constructions cannot yield a genuine aleph_2 example here.

**Proposition.** Every lower finite upper semimodular lattice of finite breadth is countable.

Indeed, each finite principal ideal is an upper semimodular finite lattice; its height function is a rank function and satisfies
    r(x∨y)+r(x∧y)≤r(x)+r(y).
These ranks agree between principal ideals because their lower intervals are unchanged. Fix a positive integer k and assume infinitely many elements of rank at most k. For any finite selection of them, breadth n means its join can be expressed as a join of at most n selected elements. Iterating rank subadditivity gives rank at most nk. But recursively choose another low-rank point outside the finite principal ideal of the previous join, making successive finite joins strictly increase. Their ranks then increase by at least one each time, contradicting the uniform bound nk. Thus there are only finitely many points of rank at most k for each k. Every point has finite rank, so the lattice is a countable union of finite sets.

In particular, a lower finite modular or distributive finite-breadth lattice cannot have cardinality aleph_2. The join-semidistributive sufficient result of §1 did not assume upper semimodularity; the proposition warns against replacing that hypothesis by a stronger subclass where the target-cardinality example cannot exist.

## 7. A positive repair: thin the old layer and keep any countable anchors

An independent route repairs the fixed-layer obstruction locally. It does not require the entire original C to survive.

**Lemma.** Every join-subsemilattice S of an n-ladder L, containing a least element in the induced order, is itself an n-ladder.

For, if x in S has distinct induced lower covers y_1,…,y_m, the join of two distinct y_i's equals x (it lies in S and strictly above each of them). For each y_i choose an ambient lower cover z_i of x above y_i, possible in the finite interval ↓x. No z_i can equal z_j for distinct indices, since then y_i∨y_j≤z_i<x. Thus m is at most the number of ambient lower covers of x, at most n. Lower finiteness and the lattice property follow from join closure and a least element.

**Local thinning proposition.** Let P be lower finite of breadth three, I a proper ideal, C⊆I a cofinal join-subsemilattice which is a 3-ladder, and x∉I. Put h(c)=x∨c and D=h(C). The set D is lower finite and of breadth at most two by Notaro's Lemma 2.3; it is a join-semilattice. Choose a cofinal join-subsemilattice T⊆D which is a 2-ladder by the breadth-two extraction result in Q4's motivating paragraph. Define C' = h^{-1}(T)∩C.

Then C' is join closed because h preserves joins, and is cofinal in C: for c∈C choose t=h(d)∈T with h(c)≤t. The element c∨d dominates c and has image h(c∨d)=t, so belongs to C'. It is a 3-ladder by the lemma (a least element may be ensured by the general fact that lower finite join-semilattices with an available bottom are lattices; when needed adjoin the old bottom, which does not increase the maximum number of lower covers except for a zero-cover bottom becoming a one-cover element).

For t∈T and c∈C', the mixed join t∨c=t∨h(c) lies in T. Thus the local extension criterion of §2 applies to C' and T, giving a 3-ladder C'∪T cofinal in the ideal generated by I and x. In detail, T is cofinal in x∨I since C was cofinal in I.

**Countable-anchor improvement at the target cardinality.** Under the target hypothesis |P|=aleph_2, given any countable A⊆C, we can choose x outside I and as high as any prescribed target so that C' contains A. Let J⊆I be the countable ideal generated by A and the old bottom (lower finiteness ensures countability). If J is finite the same argument applies, or enlarge to a countably infinite ideal if I is infinite. By Notaro's Theorem 2.6, for a countably infinite ideal J there is z with z∨J a chain. This property persists on joining z with any higher target, so choose x outside I, above z and the prescribed point. If J is finite, choose x above its greatest member to obtain the same chain property. Then h(A) is a chain in D.

A lower finite join-semilattice of breadth at most two admits a cofinal 2-ladder containing any specified chain. Here is the useful strengthened extraction argument. Adjoin the least element of D if needed. Starting with the chain, enumerate D (at most aleph_1 by Ditor's bound). At each stage, let K be the downward closure of the current join-subsemilattice B, an ideal. If the target is already bounded by B, do nothing. Otherwise choose the target y outside K and add y∨B. By Lemma 2.3, y∨K is a chain; consequently y∨B is a chain. Mixed joins with B stay in y∨B. Each new point has at most one induced lower cover in the new chain and at most one in B, just as in §2. At limit stages take the union of the increasing join-subsemilattices; the old layer at every step is an ideal in the enlarged structure, so its lower-cover counts do not increase. The final union is the required cofinal 2-ladder containing the given chain. The same construction works for a chain not containing the original bottom, after adjoining it.

Apply this with h(A) (including h of the old bottom). Then T can be taken to contain h(A), so C' contains the prescribed A. The local thinning proposition therefore extends the old 3-ladder cofinally upward in a new ideal while preserving any preassigned **countable** subset.

This is genuine progress beyond the fixed-layer counterexamples: one may discard old points yet protect arbitrary countably many anchors. It does not yield a transfinite construction through omega_2, where at an uncountable stage one may need to preserve aleph_1 many committed points and mixed-join compatibility across all layers. The unresolved global fusion is precisely the new obstacle.

## 8. A global structural restriction at the target size

An independent application of Notaro's Theorem 2.2 gives a useful global description. Suppose P is a lower finite lattice of breadth three and size aleph_2, and fix any ideal I⊆P of size aleph_1.

**Claim.** P/I is a chain of size aleph_2, and every principal initial segment of that chain has size at most aleph_1. For each class [x], the join-subsemilattice x∨I is cofinal in the class and has breadth exactly two.

For every x, the map i↦x∨i gives |x∨I|≤aleph_1; the converse inequality holds because I is contained in the union of the finite principal ideals below its image. Thus |x∨I|=aleph_1. It cannot be a chain since a lower finite chain is at most countable. For x∉I Lemma 2.3 gives breadth(x∨I)≤2. If x∈I, x∨I is still of size aleph_1 and breadth at most two: a proper ideal I of a breadth-three semilattice cannot have breadth three and size restrictions alone do not rule that out, so we only assert the exact breadth-two conclusion for the nonzero quotient classes x∉I. The zero quotient class may contain wider configurations.

For any class [x], Theorem 2.2 supplies a representative y with breadth(y∨I)≤3−breadth_(P/I)([x]). Since y∨I is uncountable lower finite, its breadth is at least two. Therefore every local breadth in P/I is at most one, forcing P/I to be a chain. Moreover, every class has at most aleph_1 representatives since, by the quotient definition, any u equivalent to x satisfies u≤x∨i for some i∈I. This also bounds the number of classes below [x]: if [u]≤[x], then u∨x is equivalent to x, so u≤x∨i for some i∈I. Since |P|=aleph_2, the quotient chain must have size aleph_2. Its principal initial segments having size at most aleph_1 implies that its cofinality is aleph_2: otherwise the union of at most aleph_1 such segments would cover the chain, impossible. It therefore has a strictly increasing cofinal sequence of length omega_2. Finally, if u is equivalent to x then u≤x∨i for some i∈I and x∨i remains in [x]; this proves fiber cofinality (including the zero class).

For selected representatives x_alpha of such quotient classes, alpha<beta implies x_alpha∨x_beta is equivalent to x_beta. Hence there exists i_(alpha,beta)∈I such that x_alpha≤x_beta∨i_(alpha,beta). Consequently
    x_alpha∨j ≤ x_beta∨j
for all j∈I with j≥i_(alpha,beta).

This reduces the global geometry to an omega_2-long chain of cofinal breadth-two fibers over one common aleph_1 ideal, with pairwise eventual comparison. It does not furnish a join-compatible system of thinned fibers: the threshold i_(alpha,beta) depends on the pair, and the local countable-anchor argument in §7 does not make all the thresholds compatible simultaneously. The main question remains open.

**Audit note:** the exact breadth-two statement applies to nonzero classes only; the argument for the quotient uses the lower bound of two for all classes and requires no upper bound on the breadth of the zero-class fiber.
