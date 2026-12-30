# Single-relation ultrafilter-extension hardness

Van Benthem, ten Cate and Xi Yang ask in [§3.6](https://arxiv.org/html/2603.12171#S3.SS6) whether the ultrafilter-extension preservation hardness persists with a single binary relation. We give a computable reduction preserving both answers for every finite unary–binary signature. By [ten Cate, Theorem 2.3.17](https://eprints.illc.uva.nl/id/eprint/2043/1/DS-2005-01.text.pdf#page=25), preservation is Π¹₁-hard; its proof sends positive recurrent-tiling instances to **non**preservation, which is therefore Σ¹₁-hard. These are lower bounds, not completeness claims.

## Ultrafilter convention

For S⊆X×Y, write S⁻¹∃[V]={x : there is y∈V with xSy}. For ultrafilters p on X and q on Y the outgoing-diamond convention is p Sᵘᵉ q iff S⁻¹∃[V]∈p for every V∈q. Equivalently every rectangle U×V, U∈p and V∈q, meets S: a set belongs to an ultrafilter exactly when it meets each of its members. This rectangle characterization commutes with converse. If S is the graph of a total function f, it makes Sᵘᵉ the graph of ultrafilter pushforward f_*: the defining condition is q⊆f_*p and hence equality. Unary predicates P extend to {p:P∈p}.

## A definable code class closed under extension

Fix m binary symbols. In a one-relation graph, define B(x) by R(x,x), P_j(x) by exact outgoing walk height j, 0≤j<m (walks may repeat vertices), and E_i(x) by x not looped and having both a B-successor and a P_i-successor. Impose a first-order conjunction Code_m:

1. B, E_i and P_j partition the universe, with B nonempty.
2. Base points have only their own loops and outgoing edges to edge vertices.
3. Each e∈E_i has a unique incoming base vertex s_i(e), a unique outgoing base vertex t_i(e), and a unique outgoing marker in P_i, with no other outgoing edges.
4. P_0-points have no successors, and each P_j-point, j>0, has exactly one successor, in P_{j−1}.

Several edge vertices may have the same endpoints. Decode D(G) on B, with a R_i^D b iff some edge node e∈E_i has s_i(e)=a and t_i(e)=b. Every m-relation frame has a canonical such code: a looped base for each world, one edge node per labeled edge and a private length-i marker chain attached to each edge node of type i.

In ue(G), an ultrafilter concentrates on exactly one member of the finite partition and identifies with an ultrafilter on that member. Between any two such parts the edge relation is the UE of the original restricted relation, by the rectangle test. The identity on B stays an identity. The base-to-edge relations are converses of graphs of s_i; the edge-to-base, edge-to-marker, and positive-marker-to-lower-marker relations are function graphs. All of those stay of the same kind under UE. There are no new edge types. Therefore the parts are still precisely the *definable* tags: base points alone loop; markers have their exact heights by induction; edge nodes have infinite available walk lengths by their successor's loop, and are distinguished from one another by their single marker height. The base remains nonempty by principal ultrafilters. Hence ue(G) satisfies Code_m.

## Decoding commutes with extension

Between base ultrafilters p,q, a decoded type-i edge in D(ue(G)) exists iff some ultrafilter on E_i has pushforwards p,q under s_i,t_i. Such an ultrafilter exists iff the family of all s_i⁻¹[U] for U∈p and all t_i⁻¹[V] for V∈q has the finite intersection property. Indeed, necessity follows from the marginals; sufficiency follows by extending the generated proper filter to an ultrafilter, and both pushforwards then contain and equal their prescribed marginals. Finite intersections within p or q stay there, so the FIP is precisely that each U×V meets R_i^D. That is the test for the edge in ue(D(G)). Consequently the two decoded extensions are isomorphic.

## Reduction

Map φ to Code_m ∧ φ^D, where φ^D is the usual relational interpretation, with quantifiers restricted to B. A preservation proof for φ gives preservation for its translation by code closure and commutation. Conversely, any counterexample A to preservation of φ gives a counterexample G(A) to preservation of the translation, by commutation and D(G(A))≅A.

For unary P, add a relation T_P, require it to be a partial identity, and translate P(x) to T_P(x,x). Its guard is preserved, since the UE of the identity restricted to P is exactly the partial identity on {p:P∈p}. For distinct p,q choose disjoint members of p and q to rule out an edge, and for p=q the rectangle criterion holds exactly when P belongs to p. This encoding covers the unary predicates of the original hardness proof without extra predicates in the target language. The target still has just one binary relation.
