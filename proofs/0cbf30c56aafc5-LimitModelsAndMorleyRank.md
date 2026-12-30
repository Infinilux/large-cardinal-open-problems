# The limit theory of Hamming graphs

**Source and scope.** Bjarki Geir Benediktsson, Dugald Macpherson and Isolde Adler, [Model theory of Johnson Graphs, arXiv:2610.40054v1](https://arxiv.org/html/2610.40054v1#S6), §6 (Open questions), proposes the parallel investigation of Hamming graphs as their parameters grow. The earlier thesis of Benediktsson, [Model-theoretic methods for algorithmically tame graph classes](https://etheses.whiterose.ac.uk/id/eprint/30660/1/Thesis.pdf#page=111), §7, explicitly lists three regimes: both parameters grow, or either parameter is fixed and the other grows. We give completeness, explicit model classifications and stability-theoretic conclusions in all three regimes. The thesis's §6 treats the edge VC-dimension/density and cites the known infinite hypercube stability result; it explicitly leaves the full limit-theory analysis to future work. The \(q=2\) infinite hypercube case of \(\omega\)-stability is known from Aschenbrenner–Dolich–Haskell–Macpherson–Starchenko, [Vapnik-Chervonenkis density in some theories without the independence property, I, Proposition 4.10](https://math.mcmaster.ca/~haskell/papers/VC%20Density%2C%20I.pdf), and is not new here.

For positive integers \(d,q\), the graph \(H(d,q)\) has vertex set \(S^d\), \(|S|=q\), and distinct vertices are adjacent if they differ in exactly one coordinate. All graphs below use only the adjacency language.

## 1. Limit classes and theorem

A *finitary Hamming product* is specified by a nonempty set \(I\) of directions and for each direction a pointed set \((S_i,0_i)\). Its vertices are the functions \(x\in\prod_{i\in I}S_i\) with finite support \(\{i:x_i\ne0_i\}\), with adjacency given by differing in one coordinate. It is connected (any two vertices differ in finitely many coordinates).

There is a unique complete limit theory for each of the following regimes.

* **Both parameters unbounded:** as \(\min(d,q)\to\infty\), all models are the nonempty disjoint unions of finitary Hamming products with infinitely many directions and every \(S_i\) infinite. The cardinalities of different alphabets and the direction sets may vary between components.
* **Fixed \(q\ge2\), \(d\to\infty\):** all models are the nonempty disjoint unions of finitary Hamming products with infinitely many directions and \(|S_i|=q\) for each \(i\).
* **Fixed \(d\ge1\), \(q\to\infty\):** all models are single Cartesian Hamming products with exactly \(d\) directions and each \(S_i\) infinite. The finite support condition is then automatic.

All three theories are \(\omega\)-stable. Their universe has Morley rank \(\omega,\omega,d\), respectively. In the unbounded-both regime the sphere of radius \(r\) about a parameter has rank \(2r\); in the fixed-\(q\) and fixed-\(d\) regimes it has rank \(r\) whenever that sphere is nonempty. The theories with an infinite supply of directions, and the fixed-\(d\) theories with \(d\ge2\), are not monadically dependent. The one-direction complete infinite graph is monadically stable. The degenerate case \(q=1\) is always the one-vertex graph.

A limit theory here means that each first-order sentence has an eventual constant truth value along the indicated regime, not just the existence of one ultraproduct with a specified subsequence. More generally for a nondegenerate sequence (d,q≥2), a first-order limit can exist only if each of d and q is either eventually a fixed finite value or tends to infinity. Indeed the exact finite number of neighbor equivalence classes and exact finite class size each have a first-order test, so oscillation between a bounded value and other values prevents sentence convergence. The analysis here proves sufficiency in each unbounded regime; both parameters eventually fixed gives the fixed finite graph. The one-vertex degeneracies are immediate.

## 2. Components from local first-order identities

Fix a vertex \(o\). For the neighbor set \(N(o)\), define
\[
 a\mathrel{\sim_o}b\quad\Longleftrightarrow\quad a=b\text{ or }E(a,b).
\]
In every Hamming graph this is an equivalence relation; two neighbors are equivalent exactly when they change the same coordinate relative to \(o\). The number of equivalence classes is \(d\) and each class size is \(q-1\).

For \(x\) at distance \(r\) from \(o\), put
\[
 P_o(x)=\{a:E(o,a),\ \operatorname{dist}(a,x)=r-1\}
\]
when \(r>0\), and \(P_o(o)=\varnothing\). Distances equal to a fixed integer are first-order definable by path formulas. In a finite Hamming graph the following hold whenever the radius under discussion occurs.

1. If \(\operatorname{dist}(o,x)=r\), then \(P_o(x)\) consists of exactly \(r\) neighbors, from distinct \(\sim_o\)-classes. Each identifies the changed coordinate and its new value.
2. For any list of \(r\) neighbors from distinct classes there exists a unique vertex at distance \(r\) with precisely that set as \(P_o(x)\).
3. For vertices \(x,y\) at fixed distances from \(o\), they are adjacent precisely when their supports differ by adding/deleting one neighbor, or by replacing one neighbor by another in the same class while leaving the rest unchanged.

For each fixed \(r\), or pair of radii in item 3, these assertions are first-order sentences, including exact finite cardinality and uniqueness conditions. Their verification in finite graphs is immediate by writing the coordinates of \(x,y\) relative to \(o\). The sentences therefore hold in every model of the eventual theories; also the number and sizes of the neighbor classes satisfy the appropriate finite or unbounded conditions.

For any such model and vertex \(o\), let \(C_o\) be its graph-theoretically connected component. Each vertex in it has finite distance from \(o\). Items 1 and 2 identify \(C_o\) bijectively with the finite transversals of the neighbor equivalence classes: in direction \(i\), use a zero value when the support has no representative of that class and otherwise use its unique neighbor as the nonzero value. Item 3 identifies the edges exactly with changing one coordinate. Hence the connected component has precisely the specified finitary Hamming product form, with directions and sizes given by its neighbor classes. In the fixed-\(d\) case the eventual diameter sentence \(\forall x\,\forall y\,(\operatorname{dist}(x,y)\le d)\) also holds, so there is only one component.

Conversely, the possible products in Section 1 will be seen below to be elementarily equivalent to the corresponding finite limits. No uniformity assumption on the varying infinite cardinalities is needed.

## 3. Completeness and converse model classification

Here we use [Gaifman's locality theorem](https://doi.org/10.1016/S0049-237X(08)71879-2): every first-order sentence is a Boolean combination of basic local sentences, asserting the existence of a fixed finite number of widely separated vertices satisfying a fixed local unary property; formulas with free variables also admit locality about their tuple, together with sentence truth values.

For a fixed radius \(R\), a ball about \(o\) is exactly the graph of transversals of at most \(R\) elements of its neighbor equivalence structure. The root is the empty transversal; adjacency is the addition/deletion/replacement relation just established. For \(m\) rounds of an EF game on such a rooted ball, each move picks at most \(R\) neighbor representatives. Match them by maintaining equality and direction-class membership among the at most \(mR\) chosen representatives. In the two-unbounded regime, if \(d\) and \(q-1\) are both at least \(mR+1\), the finite neighbor structures permit the same choices of unused directions and unused alphabet values as all the infinite products; previously used directions and symbols are preserved. If a parameter is fixed at a finite value, match that fixed number of directions or that fixed number of symbols exactly, and use the same argument for the remaining unbounded quantity. The support description ensures that these partial matches preserve the ball's adjacency and the distinguished root. This proves that every fixed-rank formula on a fixed-radius rooted ball eventually has the same truth value as in the infinite models described in Section 1.

For the two regimes with \(d\to\infty\), any fixed finite number \(k\) of vertices at pairwise distance exceeding \(2R\) exists eventually in the finite graph and in each infinite product: use disjoint supports of size \(2R+1\) in distinct directions. All local-root formulas have the eventual value just proved, uniformly at every vertex. Thus every basic local sentence, and hence every sentence by Gaifman, has an eventual constant truth value; every nonempty disjoint union of the asserted products has exactly those same truth values, regardless of the number of components.

For fixed \(d\), instead use the rooted EF argument on the whole graph, which is a ball of radius \(d\). Its finite equivalence-class structure has exactly \(d\) classes, with their sizes growing with \(q\), so the finite-round argument proves convergence to, and elementary equivalence of, every Cartesian product of exactly \(d\) infinite pointed alphabets.

Together with Section 2 this proves all stated completeness and model-classification assertions.

## 4. \(\omega\)-stability

We describe why there are only countably many 1-types over any countable parameter set \(A\) in a sufficiently saturated model. The argument may use bounded local EF games, avoiding assumptions that all infinite alphabet sets in the given model have the same cardinality.

In each component meeting \(A\), choose a parameter \(a\in A\) as the origin. In its finite-transversal description all points of \(A\) in that component together use at most countably many directions and at most countably many nonzero symbols. A further point has finite support, so its combinatorial pattern relative to these parameters consists of the finitely many directions and symbols it shares with the countable named family, together with finitely many new directions and new symbols, recording any coincidences. There are at most countably many such patterns, even if some alphabets have finite size. Points in components not meeting \(A\) have just one additional kind.

Two points of the same pattern have the same type over \(A\). To see this rigorously, fix a finite tuple of parameters from \(A\) and a formula of finite quantifier rank. Apply Gaifman's locality theorem for formulas, choosing a fixed radius for their tuple neighborhoods. Within each relevant component, these neighborhoods lie in a ball of some finite radius about its chosen origin (choose the radius also large enough to contain all the bounded paths used to define the neighborhoods). The finite support patterns of the marked points and parameters give a partial match of the appropriate neighbor equivalence structures. Maintain that match in finite EF games on these balls as in Section 3, with the marked support representatives included initially. Infinite classes/directions provide arbitrary finite fresh choices, while finite classes/directions have the same fixed size and are matched exactly. Components containing other parameters remain unchanged. If a tested point's component does not meet the parameters within the relevant finite radius, its local neighborhood is independent of the parameter neighborhoods and the rooted-ball argument suffices. Hence every local formula about the tuple has the same value, and the sentence components of Gaifman's normal form agree by completeness. This proves the type equality.

There are countably many parameter-meeting components and countably many patterns in each, so the 1-type space over \(A\) is countable. A countable-language theory with this property is \(\omega\)-stable.

## 5. Morley rank

In an \(\omega\)-stable theory the usual finite-rank additivity and finite-to-one invariance of Morley rank apply. We give the relevant ranks explicitly.

Fix \(o\). A neighbor class with infinitely many symbols is strongly minimal: over any finite additional parameter set, only finitely many of its symbols are mentioned in the support descriptions of these parameters. All other symbols have the same type by the preceding local matching argument. Thus every definable subset of such a class is finite or cofinite. Dually, if there are infinitely many directions, the quotient \(N(o)/\sim_o\) is strongly minimal: over finitely many extra parameters, all directions outside their finitely many mentioned ones have the same type. In a finitely sized direction set or alphabet, the corresponding rank is zero.

Consequently the set \(N(o)\) has rank 2 when both quantities are infinite, and rank 1 when exactly one is infinite. Write this rank as \(h\in\{1,2\}\). Consider ordered \(r\)-tuples of members of \(N(o)\) from distinct classes. When directions are unbounded, removing the finitely many classes used by an initial tuple does not change the rank of the admissible next-choice set. When directions are fixed finite at \(d\) and \(r\le d\), removing fewer than \(d\) classes leaves a nonempty finite union of strongly minimal infinite classes of rank 1. Thus in all these cases the projection dropping the last coordinate has fibers of constant rank \(h\). Inductively the ordered-transversal set has rank \(hr\). The support bijection of Section 2 gives a definable finite-to-one map of multiplicity \(r!\) from this set to the sphere of radius \(r\) around \(o\), so the sphere has rank \(hr\). The ball of radius \(r\) has the same rank by finite unions.

When \(d\) is fixed the entire graph is the ball of radius \(d\), giving Morley rank \(d\). In either unbounded-direction regime, balls of all finite radii give universe rank at least \(\omega\).

To see the upper bound in these last two regimes, let a unary formula have a finite tuple of parameters. In Gaifman's locality normal form for formulas, once a tested vertex is at distance larger than \(2R+1\) from every parameter (for sufficiently large fixed locality radius \(R\)), its rooted \(R\)-ball has no edge to any parameter's \(R\)-ball. Its rooted ball has the same fixed-rank theory independently of the component, by Section 3. It follows that the formula has a constant truth value on all vertices sufficiently far from the parameters. Thus each definable subset is either contained in a finite union of finite-radius balls or contains every vertex outside such a finite union. The former has finite Morley rank. Any two sets of the latter kind intersect, since arbitrarily far vertices exist even after excluding balls about finitely many points: in a product meeting those points choose new directions beyond the union of their finite supports and use sufficiently many of them. It follows that there cannot be infinitely many pairwise disjoint definable subsets of rank at least \(\omega\). The universe has rank exactly \(\omega\).

## 6. Failure of monadic dependence

Whenever two distinct directions are available with infinitely many values each, take infinite sets \(A,B\) of neighbors of a root \(o\) in those two classes. When directions themselves are infinite but each alphabet has only finitely many values, choose instead infinite sets of neighbors \(A,B\) each using one value per direction, with disjoint sets of directions. In either case every \(a\in A,b\in B\) changes different coordinates. Their common neighbors consist of the root and one further vertex \(z_{a,b}\), with support precisely \(\{a,b\}\). Different pairs \((a,b)\in A\times B\) give different further vertices.

Name \(A,B\) by unary predicates, and choose a new unary predicate \(P\) on the further vertices encoding an arbitrary binary relation on \(A\times B\), for instance a relation witnessing the independence property. Exclude the root from \(P\). Then the formula
\[
 \exists z\,(P(z)\wedge E(a,z)\wedge E(b,z))
\]
defines exactly the chosen binary relation on \(A\times B\). The unary expansion therefore has the independence property; the original graph theory is not monadically dependent.

For \(d=1\) the infinite limit is a complete graph, interdefinable with a pure set. Any unary expansion of a pure set has stable theory (every formula reduces to Boolean combinations of equalities and unary conditions in the finitely many predicates involved, with sentence conditions on their cardinalities), so this exceptional case is monadically stable.

## Scope and prior results

The fixed-\(q=2\) stability assertion is credited to the known infinitary hypercube result; the source also already studies the VC-dimension and VC-density of the edge relation, which we do not claim here. The main stated contribution is the complete simultaneous-unbounded theory and model classification, with the other regimes included to address the thesis's wider question. The Grassmann/projective Johnson graphs and the general set-defined families in §6 are not answered here. Exact source and topic searches, including the relevant thesis, the actual WRS/TruReTuring indices and repository ledgers, yielded no direct prior complete account of the simultaneous-unbounded Hamming theory. Candidate paper proof, pending peer review.
