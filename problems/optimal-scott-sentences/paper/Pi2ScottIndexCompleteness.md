# The index set of ordinary Π₂ Scott sentences is Π⁰₄-complete

Source: Rachael Alvir, Barbara Csima, Matthew Harrison-Trainor, [On the computability of optimal Scott sentences](https://arxiv.org/abs/2504.09626v2), §4 opening (Journal of Symbolic Logic, [DOI](https://doi.org/10.1017/jsl.2025.10143)). The source explicitly leaves optimality of its Π⁰₄ index-set bound open. We prove Π⁰₄-many-one completeness, even for computable simple undirected graphs. Here the Scott sentence is ordinary infinitary Π₂, not necessarily computable and not with parameters. This is distinct from the source's Π¹₁-complete index set of *computable* Π₂ Scott sentences and from parameterized Scott-rank problems.

By Montalbán's characterization (source Theorem 1.1), a countable structure has an ordinary Π₂ Scott sentence iff every finite tuple's automorphism orbit is definable by a parameter-free finitary existential formula (existential-atomicity). The source §4 proves that the index set is Π⁰₄. We establish hardness.

## 1. Uniform input of cofinite c.e. sets

For any Π⁰₄ predicate P(e), by completeness of the set Cof={a:W_a is cofinite}, there is a computable function f(e,i) with

    P(e) iff for all i, W_{f(e,i)} is cofinite.

For completeness the Σ⁰₃ hardness of Cof follows by the usual movable markers: given ∃j∀k∃s R(j,k,s) for computable R, let ℓ(j,s) be a nondecreasing observed longest initial segment of requirements witnessed for j by stage s, so it is unbounded precisely when j is good. Introduce marker m_n at stage n and maintain all active markers at distinct fresh integer locations. Whenever ℓ(j,s) increases, move all currently active markers n>=j to fresh locations beyond the stage and all used locations, enumerating their old locations into W. At every stage put all unmarked integers <=s into W. Then the complement of W consists of the final locations of stable markers: nonfinal locations are enumerated on moves, and unused integers eventually enter W. If some j is good all markers n>=j move infinitely often, giving a finite complement. If no j is good each n has only finitely many moves caused by j<=n, so infinitely many markers stabilize at distinct locations. This is uniform. Apply it to the Σ⁰₃ predicate within each universal i of P.

Fix e, abbreviate W_i=W_{f(e,i)}. We uniformly construct a computable graph A_e.

## 2. Bouquets encoding root labels

Choose pairwise distinct integers >=5 for formal labels S_i (sorts), L_j and M_j (j∈N). A bouquet at a root is the union of a triangle, a four-cycle, one cycle of the root's S_i length, and zero or more cycles of the corresponding L_j and M_j lengths, all sharing just the root and otherwise pairwise vertex-disjoint. All labels occur at most once in a bouquet. Roots have degree at least six, all other vertices degree two, and the only simple cycles in a bouquet are its individual attached cycles. Hence a root's sort and labels are uniquely recoverable and witnessed by existential formulas: assert the presence of the respective cycle lengths through the root and at least three distinct neighbors of the root. Different bouquets are disjoint connected components.

For each i create roots a_i and b_{i,n} for all n∈N, all with sort S_i. Root a_i receives exactly the labels
    
    A_i={L_j:j∈N} ∪ {M_j:j∈W_i}.

Root b_{i,n} is given one of the following final label sets:

    if n∈W_i: A_i;
    if n∉W_i: {L_j:j<=n} ∪ {M_j:j<=n and j∈W_i} ∪ {M_n}.

These label assignments are uniformly c.e. At b_{i,n}, first enumerate the initial L segment and M_n, and copy the observed M labels in W_i up to n. When n enters W_i, begin copying all current and future labels of a_i (the previously added M_n now belongs to A_i, so it is safe). Dovetail creation of all roots and label enumeration. Attach each new finite cycle at its designated root using entirely fresh vertices. Number vertices consecutively as introduced. Every stage's old-old edges are never changed; any given pair's adjacency is decided by waiting until both numbers are assigned. The stage construction assigns infinitely many vertices and all naturals eventually, so this is uniformly a total computable graph on N. Its connected components and their label sets are precisely those specified.

## 3. If all W_i are cofinite, every tuple orbit is existentially isolated

Fix a sort i. If W_i is cofinite, choose N larger than every n outside W_i (if none, choose any N). Then the predicate asserting a root has labels S_i and L_N defines exactly a_i and its merged b_{i,n} with n∈W_i. All such bouquets are isomorphic. Each remaining b_{i,n} with n∉W_i is uniquely isolated as a root by S_i together with M_n: that M_n is absent from A_i and appears in no other unmerged root in this sort, since all such roots other than b_{i,n} receive only their own exceptional missing-M label and labels actually in W_i. No other sort has S_i. In each case root degree >=3 can be included as a finite existential witness. Thus each root orbit is parameter-free existentially identifiable.

For any finite tuple of graph vertices, choose a finite induced witness subgraph including the roots of its components, complete cycles containing each nonroot entry, each root's finite orbit-isolating witness cycles, and enough neighbors to witness roots. Its relative induced graph diagram with all auxiliary vertices existentially quantified is a parameter-free existential formula satisfied by the tuple. Any other satisfying tuple has matching roots in the same respective root orbits; roots intended distinct remain distinct by the diagram. Within each matched bouquet, the specified cycles are forced to the unique cycles of their lengths (simple cycles cannot combine two distinct branches). Their induced diagrams identify the tuple positions up to the actual root-preserving dihedral symmetries fixing the root, i.e. identity or reflection on each cycle. Consequently the finite matches extend to a global graph automorphism: permute isomorphic rooted components to realize the finitely prescribed assignments and use root-preserving cycle isomorphisms on each component, extending from the specified cycles arbitrarily on remaining cycles. Tuple repetitions are encoded by equality in the diagram. This proves every tuple orbit is existentially definable, so A_e has a Π₂ Scott sentence.

## 4. If some W_i has infinite complement, a_i has no existential orbit definition

Fix such an i. Let φ(x) be any parameter-free finitary existential formula true of a_i, with a fixed finite witnessing vertex tuple. This involves only finitely much of the bouquet at a_i, hence only finitely many of its L and M labels (and the fixed base/sort cycles); the witnesses in other components also meet finitely many roots. Choose n∉W_i sufficiently large to include all the label indices appearing in this finite pattern, and so that the bouquet at b_{i,n} avoids the finitely many other witnessed components. Such n exists by the infinite complement.

All necessary labels of a_i occur at this b_{i,n}: the L prefix is long enough, and all M labels of a_i used in the pattern belong to W_i with indices <=n. Map the a_i portion of the finite induced pattern into that bouquet, preserving the root and actual full cycles of those lengths. Keep all other witness vertices unchanged. The two parts lie in distinct components, so their required absences of edges and inequalities are preserved as well. Thus the same quantifier-free witness pattern realizes φ at b_{i,n}. But b_{i,n} is not in the automorphism orbit of a_i: its M_n cycle is absent at a_i (n∉W_i), a property invariant under graph isomorphisms. Hence no such φ isolates a_i's orbit. The structure is not existential-atomic and has no Π₂ Scott sentence.

We have obtained the uniform equivalence

    P(e) iff A_e admits a Π₂ Scott sentence.

Therefore the index set is Π⁰₄-hard even for graph indices guaranteed total. With the source's Π⁰₄ upper bound (the additional totality check for arbitrary partial indices is only Π⁰₂) this is Π⁰₄-complete, as asked. No parameters, computability requirement on the Scott sentence, or bounded language switch is used. Prior-index searches were carried out but do not establish global priority; external review pending.

## Stronger version with maximum degree five

The reduction can be made in simple graphs of maximum degree five. Instead of placing infinitely many labeled cycles at a root, attach two fixed cycles (lengths three and four) at each root and also a one-way infinite ray from the root. The root has degree five, and every other vertex degree at most four. Injectively assign all formal labels S_i,L_j,M_j to positive ray positions k. For each actual label, attach a triangle with two fresh vertices at its ray position. Construct the rays by dovetailing initial segments, and attach each enumerated label triangle as soon as both the root and the corresponding position exist. No old-old edges are added; adjacency is computable as before.

Existential recognition of a label at position k: require a root of degree at least five (five distinct neighbors), a simple path of length k from it to a vertex x, and a triangle attached at x with its other two vertices disjoint from the entire path. Such witnesses occur precisely at the true ray position k with the corresponding label: if a path enters a side triangle or one of the root's fixed cycles, it cannot continue into the ray without revisiting its entry vertex; any triangle at its endpoint must meet the existing path in another vertex. The degree-five condition recognizes roots, so all root-orbit isolating formulas and nonisolation arguments from the preceding proof work with these label predicates.

For an arbitrary finite tuple, display each relevant root with its isolating labels, the two complete fixed cycles if necessary, and a full simple path along the ray sufficiently long to exceed every relevant tuple ray position by at least three. In every realization its initial segment through the largest relevant position must be the genuine ray, since any deviation into a side cycle can continue for at most two additional edges without revisiting a point (at the root a deviation into the fixed four-cycle lasts at most three edges). Show the complete attached triangles containing the tuple entries and their incidence to these positions. This existential diagram forces tuples into matching positions of isomorphic labeled rays; triangle orientations and fixed-cycle orientations extend to component isomorphisms. As before the finitely many component matches extend to a global automorphism. For the nonisolated root, finite witnesses only explore finitely many positions and their present labels; take an unmerged b_{i,n} large enough for all those labels to match and outside the other witnessed components. The same induced finite diagram embeds. Thus the hardness proof works unchanged with maximum degree five. This stronger restriction is an additional conclusion of the same original problem, not a second count.


## Literature correction (2026-12-27)

The ordinary Π₂ Scott-sentence index complexity is a previously established result: see Andrews–Gonzalez–Zhu, [arXiv:2607.10935, §5.3, Theorems 5.11–5.12 and Lemma 5.9](https://arxiv.org/html/2607.10935v1#S5.SS3), at Scott rank α=1, crediting Gonzalez–Knight for the α=1 case. We retain this as an independent proof and no longer count it as a new answer to the original question. The bounded-degree witness is an additional construction, with its priority status not yet established.
