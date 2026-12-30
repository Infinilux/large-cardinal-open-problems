# Degree three is the sharp threshold for the ordinary Π₂ Scott index set

We consider countably infinite simple graphs on ℕ with decidable adjacency. The index set accepts only total adjacency programs that describe graphs satisfying the specified degree bound. A forest may be disconnected. A Π₂ Scott sentence means a parameter-free infinitary sentence characterizing a graph up to countable isomorphism; it is not required to be computable.

**Theorem.** For degree at most three, having a Π₂ Scott sentence is Π⁰₄-many-one complete, already for forests. For degree at most two the graph index set is Δ⁰₃. Thus three is the least maximum-degree bound at which Π⁰₄-hardness occurs. The degree-two argument also gives a full structural characterization.

**Prior work.** The unrestricted Π⁰₄ result is not new here: see [Gonzalez–Knight, Theorem 4.4 and Lemma 4.5](https://doi.org/10.1017/jsl.2026.10247) and [Andrews–Gonzalez–Zhu, Lemma 5.9 and Theorem 5.12](https://arxiv.org/html/2607.10935v1#S5.SS3). The question appears in [Alvir–Csima–Harrison-Trainor, §4](https://arxiv.org/html/2504.09626v2#S4). We use cofinite coding as in the unrestricted argument and give new, small-degree graph gadgets plus the lower-degree obstruction. This is a paper proof, not a claim of external refereeing or priority.

## 1. The orbit criterion and the general upper bound

By the characterization cited in [Alvir–Csima–Harrison-Trainor, Theorem 1.1](https://arxiv.org/html/2504.09626v2#S1), an ordinary Π₂ Scott sentence exists precisely when each finite tuple has its automorphism orbit defined by a parameter-free existential formula. If the definition is initially a countable disjunction of finitary existential formulas, one true disjunct suffices.

For a tuple a, let T(a) be the c.e. set of finitary existential formulas true of it in the computable graph. Consider the condition
$$
\forall a\ \exists\varphi\in T(a)\ \forall b\;(\varphi\in T(b)\Rightarrow T(b)\subseteq T(a)).
$$
It is Π⁰₄: witnessing φ∈T(a) takes an existential stage, and the consequent can be expressed as universal finite positive evidence in T(b) implying an existential stage of matching evidence in T(a). An orbit definition implies the condition. Conversely, if b satisfies φ chosen for a, then T(b)⊆T(a); applying the condition for b gives the reverse inclusion because its chosen ψ∈T(b) lies in T(a). Equal existential types can be extended in both directions: for an extension (a,c), use its chosen φ(a,c), first transfer the existential assertion that a witness c exists, then use the just-proved equality of existential types for the resulting extensions. A back-and-forth therefore sends a to b. Totality adds a Π⁰₂ condition; simplicity, bounded degree, and acyclicity have finite counterexamples once adjacency is total.

## 2. Hardness on forests of degree at most three

Fix Π⁰₄ predicate P(e). Uniform Σ⁰₃-completeness of Cof yields a computable double sequence of c.e. sets W_i (depending on e) such that P(e) holds iff every W_i is cofinite. For each i have one component A_i and components B_{i,n} for all n. All components for this i carry sort S_i. The other labels are as follows:

| Component | Labels besides its sort |
|---|---|
| A_i | all L_j, plus M_j for j∈W_i |
| B_{i,n}, n∈W_i | the same labels as A_i |
| B_{i,n}, n∉W_i | L_j for j≤n; M_j for j≤n with j∈W_i; plus M_n |

The labels enumerate uniformly. In B_{i,n}, add the finite L prefix, M_n, and observed M labels up to n first; if n enters W_i, switch to copying all labels of A_i. The exceptional M_n then belongs to A_i, so no retraction is needed.

The underlying tree of each component has a root r with three branches: a leaf a; a vertex u with two further leaves b,c; and an infinite ray v₁,v₂,… from r. Attach one fresh leaf at v_k for a label at position k. Use distinct positive even positions, for example positions 6i+2, 6j+4 and 6j+6 for S_i,L_j,M_j respectively. This keeps every added degree-three ray point away from every other degree-three point. In particular r–u is the only edge whose endpoints both have degree three. Build rays and enumerate labels by dovetailing, numbering vertices in order of creation, never changing adjacency between already numbered vertices. Waiting until both numbers appear thus decides adjacency, uniformly; infinitely many vertices are created. The result is an undirected forest of degree at most three.

The root and its oriented branches have a finite existential recognition: exhibit distinct r,u,a,v₁,b,c,v₂ with edges r–u,r–a,r–v₁,u–b,u–c,v₁–v₂. The degree-three edge must be the special edge. Its orientation cannot reverse because u has only leaves away from r, whereas r has a branch with two steps away from u. For even k≥2 require also a simple path extending the displayed first ray step to length k and three distinct neighbors of its endpoint. Any path entering a marker leaf must stop there, and such a leaf cannot be the required degree-three endpoint. Thus the formula recognizes exactly the designated label at position k.

Suppose every W_i is cofinite. In sort i choose N above its missing indices. S_i and L_N identify precisely the isomorphic A_i and merged B_{i,n} roots. Each remaining B_{i,n} is uniquely identified in that sort by M_n, absent from A_i and all other unmerged roots. For a finite tuple, include in a finite induced diagram all relevant roots, their root-orbit witnesses, the fixed branches, and ray segments going at least one step beyond every tuple-relevant ray point or parent of a tuple-relevant marker leaf. Include the tuple's marker leaves. Any realization sends each displayed root to a root of the specified isomorphism type. Up to the requisite positions the displayed path must be the ray, since an early diversion into a leaf would stop it. At tuple-relevant marker parents the displayed neighboring ray vertices force any further displayed neighbor to be their marker leaf. The two leaf children of u can be interchanged by a genuine automorphism. Therefore the matches on each displayed component extend to component isomorphisms, and the finite injective match of components of each type extends to a permutation of all components of that type. The existential diagram defines precisely the tuple orbit.

Conversely, if W_i has infinite complement, take the root of A_i. Given any finite existential witness at that root, choose n outside W_i larger than every index of an L- or M-marker leaf used in A_i's part of the witness and with B_{i,n} outside the finitely many other components used. Map the A_i portion to the corresponding vertices of B_{i,n} and leave the other witnesses unchanged. All required marker leaves are present; the extra leaf for M_n is outside this image and changes no adjacency between its vertices. The full finite induced diagram is preserved, but the roots are not automorphic since M_n holds only at the latter. Thus no existential formula identifies the orbit of the A_i root. By the criterion the resulting graph has a Π₂ Scott sentence iff P(e). This proves the hardness, even with outputs promised to be total forests.

## 3. Structural classification at degree at most two

Write P_m for a path on m vertices and C_m for a cycle on m≥3 vertices. A ray has one endpoint, and a double ray has none. Every connected component of a graph of degree at most two is a finite path, finite cycle, ray, or double ray. The graph has a Π₂ Scott sentence exactly in these cases:

1. All components are finite cycles.
2. There is exactly one double ray; the other components are finite cycles whose lengths are bounded.
3. All components are finite, there is a finite path, and for m equal to the smallest path order there are only finitely many components of order greater than m (counting both paths and cycles).

For necessity we use that a finite existential witness is determined by the finite induced graph of all displayed vertices. A ray endpoint cannot have its orbit isolated: translate all displayed vertices of that ray forward one step, fixing the rest. With two double rays, choose one distinguished point on each; their finite witness portions can be placed far apart in one double ray without changing the induced graph, but the distinguished pair changes from disconnected to connected. With a double ray and a finite path, move the finite-path portion into an unused distant interval of the double ray. With a double ray and unbounded finite-cycle lengths, copy the displayed finite part of the double ray into a fresh sufficiently long cycle; leaving a gap at each end prevents an extra edge. Each move preserves the full witness and changes the distinguished tuple's orbit. Finally, if all components are finite and the shortest path has order m, infinitely many components of order >m would give a fresh component containing an induced P_m for each witness. Move just the portion of the witness belonging to that shortest path into the fresh component. In each of these arguments components other than those explicitly moved may retain their displayed vertices; where two portions move to one double ray they can be placed away from every already used finite set. This proves the exclusions.

For sufficiency, full cycle diagrams force actual cycles by the degree bound. In case 2 a single finite induced interval long enough to outsize every cycle and containing all displayed double-ray entries forces their relative positions up to reflection and translation. In case 3, in addition to every tuple component in full, display all components of order >m in full. Each displayed large component, whether path or circle, must map into the union of those large components, because its full connected diagram has more than m points. The restriction to this finite union is an injective induced self-map, hence an automorphism of that induced (and entire-component) union. It also occupies all its vertices. Each remaining displayed path has order m and must map onto a full path of order m: a circle of order ≤m cannot contain an induced P_m. Every displayed cycle maps onto an actual cycle. These finite component matches extend to an automorphism, by permuting isomorphic components and using the displayed orientations. The finite diagrams in all three cases define tuple orbits.

## 4. Δ⁰₃ upper bound at degree two

All complexities below are uniform in a total decidable adjacency relation. Equivalently, on partial program indices one may define finite pattern tests through convergent positive and negative edge computations (c.e. witnesses) and conjoin totality and valid graph axioms at the end.

Case 1 is Π⁰₂: every vertex lies on a finite cycle. The union of cases 1 and 2 can alternatively be checked as case 1 or the conjunction of bounded cycle lengths, all degrees equal to two, and any pair of vertices lying outside cycles being connected. Bounded cycle lengths is Σ⁰₂. The last two conditions are Π⁰₂; for the pair condition, exhibit a cycle through one member or a connecting path. Consequently this union is both Σ⁰₃ and Π⁰₃.

For case 3, let L_m be the support of all induced P_{m+1} and (when m+1≥3) of all cycles C_{m+1}. Exactly the components whose order exceeds m occur in this support, including every vertex of an infinite component. Indeed each vertex of a path of sufficient order or a ray lies on a suitable induced interval, and in a cycle of length at least m+2 such an interval exists. A cycle of length exactly m+1 instead contributes by the second test; this term is essential.

Modulo case 1, case 3 is equivalent to: for some m≥1, L_m is finite, and each vertex is on a circle or on an induced P_m. Finiteness of the c.e. support L_m is Σ⁰₂ and the universal condition is Π⁰₂, giving Σ⁰₃. To see the Π⁰₃ bound, case 3 is also equivalent to the conjunction:
- there exists a finite path component, a Σ⁰₂ condition;
- for every finite tuple enumerating an entire path component of order m, L_m is finite.

Being a tuple listing an entire path component is Π⁰₁, since being an induced path is a finite diagram and there can be no edges to outside vertices. The implication to finiteness of L_m is thus Σ⁰₂ for each tuple, and its universal quantification is Π⁰₃. On arbitrary partial indices the Π⁰₁ test can be taken as absence of any observed mismatch in the candidate finite diagram and any observed edge to the outside; equivalence is needed only under totality. Validity and totality do not change the Δ⁰₃ bound.

In particular degree two cannot support a Π⁰₄ many-one hardness result. The finite exceptional components in case 3 are essential: infinitely many isolates plus one edge already has a Π₂ Scott sentence, since a witness can display that entire unique edge and force the distinguished vertex to be different from its endpoints.
