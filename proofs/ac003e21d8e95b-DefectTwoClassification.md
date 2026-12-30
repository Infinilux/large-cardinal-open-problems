# Connected graphs with dominated chromatic number n−2

**Candidate paper solution.** Benkaci–Bouchou–Ikhlef Eschouf, [On the dominated coloring in graphs, Filomat 39:18 (2025), 6437–6444, Question 5.1](https://doiserbia.nb.rs/img/doi/0354-5180/2025/0354-51802518437B.pdf#page=8), ask for the connected graphs of order n≥4 with dominated chromatic number n−2. We give both a finite local characterization and a bounded structural-template characterization.

Throughout graphs are finite, undirected and simple. In a dominated proper coloring each class is an independent set contained in the open neighborhood of some vertex; the vertex need not belong to a specified other class. Connectedness and n≥4 guarantee that singletons are legitimate classes. Define the distance-two graph H on V(G) by uv∈E(H) exactly when d_G(u,v)=2. A dominated k-set is an independent k-set with a common neighbor in G.

## Exact local criterion

The following two conditions are necessary and sufficient:

* H contains a matching of size 2, or G contains a dominated triple;
* H contains no matching of size 3, G contains no dominated triple disjoint from an H-edge, and G contains no dominated quadruple.

Proof: a class of size k saves k−1 colors compared with all vertices receiving their own color. A two-element class is exactly an edge of H, and a subset of a dominated class remains dominated. A saving of at least two can be witnessed by either two disjoint pairs or a triple. A saving of at least three can be witnessed by three disjoint pairs, a triple together with a disjoint pair, or a quadruple. Indeed, if a class has size at least four take four of its members; otherwise separate the cases of a triple and of pairs, using subsets of any other nontrivial class if necessary. Conversely any of these disjoint witnesses can be used as classes, giving all remaining vertices singleton classes. It follows that the two tests characterize maximum saving exactly two. This criterion does not require computing any coloring optimum and is a polynomial-time local recognition algorithm.

## Structural characterization by a bounded core and clique types

Let α₀ be the largest independent set lying in an open neighborhood. If α₀≥4 a dominated quadruple prevents equality; if α₀=1 the connected graph is complete and χ_dom=n. The α₀=3 case is already included in the source's equality characterization Theorem 3.2 (χ_dom=n−α₀+1), which describes the appropriate universal-vertex split graphs. We retain that classification and do not claim it is new. For α₀=2 every nonsingleton class is a distance-two pair; consequently χ_dom=n−ν(H) exactly, where ν is maximum matching size. Thus the genuine missing case α₀=2 is ν(H)=2.

We first describe a general bounded-core structure whenever ν(H)=2, independently of α₀. Choose the four endpoints S of a maximum matching in H. There is no edge of H in R=V(G)\S, since such an edge could extend the matching. Hence G[R] is a disjoint union of cliques: otherwise a nonclique connected component would have an induced length-two path whose endpoints are nonadjacent in G, giving an H-edge in R. Each vertex of S is adjacent to vertices of at most one such clique, since otherwise two vertices in two different cliques would be nonadjacent with a common neighbor, again giving an H-edge in R. Every nonempty clique of R touches S by connectedness of G. Therefore R consists of at most four cliques, and the nonempty sets S_i of core vertices having any neighbors in these cliques are pairwise disjoint subsets of S. All attachment patterns are obtained by choosing, for every exterior vertex in clique i, an arbitrary subset of S_i as its core neighborhood. Within each clique vertices with identical chosen subsets are true twins (adjacent vertices with identical closed neighborhoods). There are in total at most 16 exterior types, because ∑_i 2^{|S_i|}≤2^{∑_i |S_i|}≤16 for a nonempty collection of positive sizes. The case R empty is included separately.

### Finite-template classification of the missing α₀=2 case

For each exterior type keep at most three representatives, deleting the rest and retaining all four core vertices. This produces a graph T with at most 4+16·3=52 vertices. Connectedness is preserved: the surviving exterior clique is nonempty and every originally present attachment type still has a representative, so paths through cliques and core are retained. The following tests on T are equivalent to their counterparts in G:

1. existence of an H-matching of size j for j=1,2,3;
2. existence of a dominated triple.

To see this for matching witnesses, the two endpoints of a distance-two pair are nonadjacent, so cannot be in the same true-twin type. For at most three disjoint pairs, at most three endpoints can belong to any such type. Their witnessing common neighbors may be chosen from any retained representative of their respective types. A common neighbor cannot be of the same true-twin type as either endpoint, because it is adjacent to the other endpoint and the twin endpoint would then be adjacent too. The representatives for the endpoints of all pairs can thus be chosen injectively and all required distances verified, with no requirement that different common-neighbor witnesses be distinct. A dominated triple likewise has independent endpoints in distinct true-twin types, with its common neighbor in none of those types. Transfer its witnesses in the same manner. The converses hold by retaining an induced subgraph: an edge of its distance-two graph witnesses a length-two nonedge path also in G, and a dominated triple in T remains one in G.

Consequently the α₀=2 graphs with χ_dom=n−2 are exactly obtained by the following finite-template procedure:

* take a four-vertex labelled core with any internal edges;
* take at most four nonempty cliques, with disjoint allotted nonempty core-subsets S_i, and choose multiplicities 0,1,2,3 for the ≤16 possible neighborhoods; ensure each allotted core vertex is touched and retain only connected templates;
* test the explicit pair graph on this finite graph: ν(H)=2, and the specified core is the set of endpoints of two disjoint H-edges; test that there is no dominated triple (the H-matching ensures α₀≥2);
* arbitrarily enlarge any type of multiplicity 3 by adding true twins (copies within its clique with identical core neighborhood). All other type multiplicities remain fixed.

Every graph constructed this way still satisfies the tests, and every graph in the missing case arises by truncation from one such template. The matching, clique and neighborhood checks make this a genuine structural classification by a finite collection of bounded templates, not a restatement of an optimal dominated coloring. One can enumerate the finite templates if desired; no computational enumeration is necessary for the theorem.

For comparison, when the maximum matching in H has size 1 and a dominated triple exists, that triple forms a triangle in H and every other H-edge would make a matching of size two. So H is exactly a triangle and isolated vertices. In a connected graph any vertex isolated in H is universal (a shortest path to a nonneighbor would contain a vertex at distance two). This case of the local criterion therefore gives exactly K_{n−3} joined to three independent vertices.

Combining the known α₀=3 equality case (or simply using the local criterion, which needs no outside theorem) with this full structural characterization of the α₀=2 case answers Question 5.1.

## General fixed-defect observation

The same reasoning extends to any fixed t: the condition n−χ_dom=t is equivalent to existence of a disjoint collection of dominated classes with total saving t and nonexistence of one with saving t+1. For a test, enumerate partitions of t and t+1 into positive savings, use class sizes one greater, and check independent common-neighbor witnesses. The test is finite and polynomial in n for fixed t. In any such graph ν(H)≤t. Endpoints of a maximum matching form a core of at most 2t vertices with exterior cliques and disjoint allotted core attachments as before. Truncating each exterior type to 3(t+1) representatives preserves all finite witness patterns (at most 3(t+1) vertices including common neighbors). This shows a bounded-template classification for each fixed defect as well.

## Literature and status

We have used the original paper's definitions and explicitly credited its Theorem 3.2 for α₀=3. The new matching reduction and bounded core/template classification handle the missing no-triple case, and the local criterion covers the complete question. Actual WRS research/answer indexes, IIS, Luminary and targeted literature searches using title, author, DOI and chromatic-defect terms found no matching earlier resolution. This is a candidate result, not a global priority claim.
