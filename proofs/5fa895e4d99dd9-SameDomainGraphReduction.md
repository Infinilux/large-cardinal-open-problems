# Escaping Tennenbaum with a single binary relation

Source: Duarte Maia, [Escaping Tennenbaum’s Theorem and a Strong Jump Inversion Theorem](https://doi.org/10.1017/jsl.2026.10219), JSL §5, Question 3 (in the earlier arXiv [2603.04599](https://arxiv.org/html/2603.04599v1#S5), Question 5). The question asks for each n whether a theory in a single ternary predicate, or even binary predicate, is definitionally equivalent to PA plus all true Pi_n sentences while admitting a computable nonstandard model. Affirmative for the stronger binary case. Candidate paper proof, not externally reviewed.

The source's arity-dependent existence theorem (published §4, arXiv Theorem 4.2.1) provides, for each n, a theory in a single finite-arity predicate P which is definitionally equivalent to T_n=PA+true Pi_n and has a computable nonstandard model. We show that any such finite-arity predicate can be replaced by one binary predicate **with same-domain definitional equivalence**. Merely interpreting arithmetic inside a computable graph would not be enough for the question.

## 1. An effective graph with uniquely decodable vertices

Fix the arity k>=1 of P. (Any purely nullary extra symbol could be handled by a marker-edge bit; the cited theorem uses positive arity.) From a P-structure A form a directed graph G(P) with vertex types:
- a finite list of distinct markers m_0,m_T,m_1,...,m_k,m_P;
- one vertex v_a for every a∈A;
- one tuple vertex t_tuple for **every** tuple tuple=(a_1,...,a_k)∈A^k, whether or not P holds;
- k slot vertices p_{i,tuple}, 1<=i<=k, for every such tuple.

Edges are precisely the following. On the linearly listed markers put m_s→m_t iff s<=t in the fixed list, including a loop at every marker. No other vertex has a loop. Each original, tuple or slot vertex has a directed edge to its own sort marker m_0,m_T or m_i respectively. In addition t_tuple→m_P iff P(tuple) holds, t_tuple→p_{i,tuple}, and p_{i,tuple}→v_{a_i}. There are no other edges.

Markers are FO definable without parameters by the property E(x,x), and each individual marker by its position in the finite ordered list. The sorts are definable by incidence to their designated marker, excluding the marker sort. A tuple vertex has a unique outgoing slot vertex of each slot sort, whose unique outgoing original vertex specifies that coordinate. Thus t_tuple is uniquely identified by its k ordered original vertices, even if coordinates repeat; each slot vertex is uniquely identified by its slot i and its unique incoming tuple vertex. The original vertex sort A_0={v_a} carries the recovered P:
  P(v_{a_1},...,v_{a_k}) iff the tuple vertex with those coordinates has an edge to m_P.
Therefore G(P) is computable from any computable presentation of P using ordinary finite tagged tuples as an effective domain, and all its vertices have unique first-order definable tags and coordinates in A_0. Conversely A_0 is FO definable inside the graph.

## 2. Making the graph coding genuinely same-domain

Let M be any model of T_n in the arithmetic language, with P the predicate given by the source's explicit definition over M. Within PA there is a uniform definable bijection sigma_M between M and the tagged vertex domain of G(P): if z<c, where c is the fixed finite number of markers, send it to the z-th marker. Otherwise divide z-c by q=k+2, so z=c+q u+j with unique 0<=j<q by Euclidean division in PA. Use j as the tag of the original, tuple or k slot types. For original vertices decode u as its sole coordinate; for tuple and slot types decode u by a fixed iterated pairing bijection M^k↔M, with total inverses proved in PA (for k=1 it is identity). The fixed pairing can be Cantor's standard total pairing, and the argument is internal to PA, even on nonstandard elements. This is independent of the P-truth of tuples, since all tuple and slot vertices exist.

Define a binary relation E_M on the *same domain* M by pulling back the edge relation of G(P) along sigma_M:
  E_M(z,w) iff G(P) has edge sigma_M(z)→sigma_M(w).
The relation is first-order definable in PA plus the fixed arithmetic definition of P. No new elements are added in this expansion, and the graph (M,E_M) is isomorphic to G(P).

We now recover the original arithmetic on the *same graph domain*, not only on its definable original-vertex subset. In (M,E_M), the preceding graph decoding recovers A_0 and P on A_0. By the source's definitional equivalence of P with T_n, it recovers arithmetic on A_0 by fixed FO definitions. For an arbitrary vertex z of the graph, its unique tag and coordinates in A_0 are FO definable as in §1. Perform the arithmetic inverse coding of sigma within this recovered arithmetic on A_0, using those coordinates (markers have only fixed numeric tags). This defines a map h from the whole graph domain onto A_0: h(z) is the original-sort point whose arithmetic value is the inverse code of the tag and coordinates of z. This map is FO definable, total and bijective. In the actual pulled-back graph, h(z) is **exactly** v_z (viewed via the graph isomorphism sigma_M): the tag and coordinates of z are by definition those of sigma_M(z), and the arithmetic inverse code returns z. Thus transporting the arithmetic from A_0 along h recovers the original arithmetic on M, identically on its actual domain. For example Add_E(x,y,z) is defined by Add on A_0 at h(x),h(y),h(z), and likewise multiplication, order, constants, and all other symbols. Functions and constants are defined by their graphs with totality and uniqueness. The relation P can likewise be recovered by applying its exact definition in the recovered arithmetic, or through h and the graph's tuple predicate on A_0.

This last definable rebasing via h ensures that the translations compose to the identity on the domain, not merely via an unspecified isomorphism. It also handles the concern that definitional equivalence is stronger than effective graph interpretability.

## 3. The theory and its computable nonstandard model

Let T_E consist of the translations of T_n via the displayed E-definitions of arithmetic, axioms making the defined operations/constant graphs total and unique, and the single reverse definition condition saying E is precisely its arithmetic definition when the arithmetic symbols are replaced by their E-definitions. For every M⊨T_n the definable expansion E_M satisfies T_E by §2; conversely every graph satisfying T_E decodes into a T_n model on exactly its own domain, and its prescribed E is the arithmetic-defined E of that model. The two definitional expansions are inverse, hence T_E and T_n are definitionally equivalent in the literal same-domain sense of the paper.

Take the computable nonstandard P-model supplied by the arity-dependent source theorem. Its external tagged-tuple graph G(P) is computable, since all tags, incidences and P-values are computable. It is isomorphic to E_M for the corresponding arithmetic model M (the isomorphism need not be computable). Therefore this computable graph satisfies T_E and its recovered arithmetic is nonstandard, as required. For ternary language use the definitional variant Q(x,y,z) iff E(x,y) and z=y, recovering E by Q(x,y,y), with no loss of computability or same-domain definition. The binary conclusion is stronger, so the original question is counted once.

## 4. Source audit

The earlier arXiv and current journal versions contain the same explicit arity question, numbered 5 and 3 respectively. The arity-dependent existence theorem is credited to Maia, as is Pakhomov's earlier n=0 result. Standard effective graph encoding and internal arithmetic pairing are credited as established methods, but the same-domain inverse coding is necessary for the particular definitional equivalence. WRS full actual papers/answers indices, TR full public open-problems list, and the current repository ledgers were checked for arXiv identifier, DOI, title and exact arity terms. Public exact queries found the source and related Pakhomov and Friedman–Visser papers, not a direct solution of the binary all-n question. Bounded audit, not a universal priority claim.
