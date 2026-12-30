# Property XX need not hold on the top Green J-class

**Source and scope.** Serhii Bardyla and Luna Elliott, [Polish topologies on endomorphism monoids of linear orders, arXiv:2605.26906v1](https://arxiv.org/html/2605.26906v1#S6), Question 6.6. The question asks for a topological semigroup with property \(\mathbb{XX}\) relative to a nonempty subset, but not relative to its top \(\mathscr J\)-class. We answer affirmatively using a Polish monoid, the endomorphisms of the countable random graph, with its pointwise convergence topology.

For clarity, we use the usual right-to-left convention for function composition. The source's Definition 1.1 says that property \(\mathbb{XX}\) for \(A\subseteq S\) requires \(A\) to be dense \(G_\delta\), and for every \(a\in A,s\in S\) a continuous semigroup polynomial \(t\) with \(t(a)=s\) whose restriction \(A\to S\) is open. A map \(x\mapsto x\circ h\) for fixed \(h\in S\) is such a polynomial.

## 1. Generic fibers

Let \(R\) be the countable random (Rado) graph, enumerated by natural numbers, with its usual finite extension property. Write \(S=\operatorname{End}(R)\); this is a closed subspace of the Baire function space \(R^R\) and is a Polish topological monoid.

Define \(A\) to consist of those \(f\in S\) satisfying the following condition:
\[
 \tag{*}
 \begin{gathered}
 U,V\subseteq R\text{ finite and disjoint},\quad y\in R,\quad
 y\sim f(u)\text{ for every }u\in U\\
 \Longrightarrow\quad
 \exists z\notin U\cup V\;[z\sim U,\ z\not\sim V,\ f(z)=y].
 \end{gathered}
\]
Notation \(z\sim U\) means adjacency to every element of \(U\), and \(z\not\sim V\) means nonadjacency to each element of \(V\).

For each finite \(U,V,y\), the condition is open in the pointwise topology, as a disjunction of a finite failure of the antecedent and a union of finite witness conditions. It is dense: given a finite restriction of an endomorphism, enlarge its domain to contain \(U,V\) using that endomorphism. If the antecedent holds, use the Rado property to choose a fresh vertex \(z\), adjacent to \(U\) and nonadjacent to every other vertex of the finite domain. Assign \(f(z)=y\). This is a finite partial homomorphism. Any finite graph homomorphism into \(R\) extends to all of \(R\) by successively choosing common neighbors of the finitely many already mapped neighbors of the next vertex. Thus each requirement is dense open. The Baire category theorem gives that \(A\) is a nonempty dense \(G_\delta\).

## 2. A sparse copy with plentiful exterior witnesses

Fix \(a\in A\) and an arbitrary \(s\in S\). Construct an induced embedding \(h:R\to R\) such that \(a\circ h=s\), with image \(H\) satisfying:

(i) every point outside \(H\) has finitely many neighbors in \(H\);

(ii) for any finite disjoint \(U,V\subseteq R\), there are infinitely many points \(z\notin H\) with \(z\sim U,\ z\not\sim V\), and \(N_H(z)=U\cap H\), where \(N_H\) denotes the set of neighbors in \(H\).

Here is an explicit fair construction. At each finite stage maintain finitely many chosen distinct image points and a disjoint finite set \(P\) of protected exterior points. Choose \(h(v_n)\) for the next enumerated vertex using (*) for \(a\): require the exact prescribed edges and nonedges to all earlier image points, nonadjacency to \(P\), and the value \(a(h(v_n))=s(v_n)\). The antecedent of (*) holds because \(s\) is a homomorphism. The new point is distinct from the earlier image points and from \(P\). After this, protect every vertex among the first \(n\) ambient vertices not already chosen. For each pair of disjoint subsets \(U,V\) of those first \(n\) vertices, add a fresh exterior witness \(z\) adjacent to \(U\), nonadjacent to \(V\), to all current image points outside \(U\), and to all other protected points outside \(U\). Such a point exists by the finite extension property; add it to \(P\). Repeat at all stages.

Every ambient vertex eventually belongs to the image or is protected. Once a vertex is protected, all later image points are nonadjacent to it. Thus (i) holds. For a witness chosen for a pair \(U,V\), every member of \(U,V\) has already been decided as image or exterior. Its prescribed adjacency to the current image is exactly \(U\) intersected with the image, and it is protected from all future image neighbors. Each finite pair occurs at every sufficiently large stage, giving (ii).

## 3. Openness of the polynomial on the generic set

The polynomial \(t(x)=x\circ h\) is continuous and \(t(a)=s\). To prove \(t\restriction_A\) open, take \(b\in A\) and any finite local condition \(b'\restriction_E=b\restriction_E\), where \(E\) is a finite subset of the domain. Let
\[
 D=h^{-1}\left((E\cap H)\cup\bigcup_{e\in E\setminus H}N_H(e)\right),
\]
a finite set by (i). For any \(g\in S\) agreeing with \(b\circ h\) on \(D\), prescribe \(b'(h(v))=g(v)\) on \(H\) and \(b'(e)=b(e)\) on \(E\setminus H\). This is a partial homomorphism: it is one on \(H\) because \(h\) is induced; edges from \(E\setminus H\) into \(H\) have their values matched by the finite condition on \(D\); within \(E\setminus H\) it agrees with \(b\).

Extend it to all of \(R\) while arranging (*) for \(b'\). At each stage, first assign the least still unassigned exterior point to a common neighbor in \(R\) of the images of its assigned neighbors. These are finitely many from \(H\) by (i), and finitely many previously assigned outside \(H\). Then handle finitely many of a fair enumeration of the requirements \((U,V,y)\), whenever \(U,V\) are already assigned and \(y\sim b'(U)\). Use (ii) to select a new exterior witness adjacent to \(U\), nonadjacent to \(V\) and all previously assigned exterior points outside \(U\), with \(H\)-neighbors exactly \(U\cap H\). Infinitely many witnesses ensure we can avoid every already assigned exterior point. Assign it the value \(y\). No edge constraint is violated. Each requirement is revisited after all its finite arguments have been assigned, so the final map \(b'\) belongs to \(A\). It agrees with \(b\) on \(E\) and satisfies \(b'\circ h=g\).

Therefore the image of the indicated basic neighborhood of \(b\) in \(A\) contains a basic neighborhood of \(b\circ h\) in \(S\). This holds at each \(b\in A\), proving openness. The polynomial works for every \(a,s\), so \(S\) has property \(\mathbb{XX}\) relative to \(A\).

## 4. The top J-class is not \(G_\delta\)

In a monoid the top Green class is
\[
 J=\{f\in S:\exists g,h\in S,\quad g\circ f\circ h=\mathrm{id}_R\}.
\]
We give a continuous reduction of the set \(\mathrm{FIN}\subseteq2^{\mathbb N}\) of binary sequences with finitely many ones to \(J\).

For a binary sequence \(x\), partition \(\mathbb N\) into consecutive blocks, placing a cut between \(n\) and \(n+1\) iff \(x(n)=1\). Form a graph \(H_x\) on a fixed countable vertex set \(\{v_j:j\in\mathbb N\}\sqcup\{c_i:i\in\mathbb N\}\). Within each block of the \(v\)-vertices, use the induced graph of a fixed enumerated Rado graph on the relative indices starting at the block's first point. Put no edges between blocks. Make the \(c_i\) an infinite clique, with cross edges \(c_i\sim v_j\) iff \(j\le i\). Every finite set has a common neighbor by choosing a sufficiently large unused clique vertex. Each fixed edge bit is continuous in \(x\), since deciding the block and relative indices requires only finitely many cuts.

If \(x\in\mathrm{FIN}\), the final infinite block \(T_x\) is an induced Rado graph, and each vertex in \(H_x\setminus T_x\) has only finitely many neighbors in \(T_x\).

If \(x\notin\mathrm{FIN}\), all blocks are finite and \(H_x\) has no induced Rado subgraph. Indeed, in such a subgraph an infinite independent set has at most one clique vertex, so contains infinitely many \(v\)-vertices. Choose \(w=v_\ell\) and later \(u=v_j,v=v_k\) in distinct blocks from that independent set, with \(\ell<j,k\). In an induced Rado copy, there must be a vertex adjacent to \(u,v\) and nonadjacent to \(w\). No block vertex can be adjacent to both \(u,v\); a clique vertex adjacent to both is also adjacent to \(w\), contradiction.

We next continuously choose an induced embedding \(i_x:H_x\to R\) with sparse image and a homomorphism \(F_x:R\to H_x\) satisfying (*) with target \(H_x\). For \(i_x\), enumerate the fixed domain of \(H_x\) and choose each image point as the least vertex of \(R\) realizing the required edges and nonedges to earlier images, additionally nonadjacent to and distinct from every one of the first \(n\) ambient vertices not yet used as images at stage \(n\). The finite extension property provides it. Earlier images and protected vertices are disjoint. Every vertex outside the final image has finitely many image neighbors. Each image coordinate is determined after finitely many queries to \(x\), hence continuously.

To construct \(F_x\), start with the empty map and at each stage assign the least yet unassigned domain point to a sufficiently large clique vertex which is a common neighbor of the finitely many assigned neighbor images. Next handle the first \(n\) requirements in a fixed enumeration of \((U,V,y)\): if their finite arguments are assigned and \(y\sim F_x(U)\) in \(H_x\), choose a fresh domain vertex of \(R\) adjacent to \(U\) and nonadjacent to all other assigned vertices and to \(V\), and assign it the value \(y\). All choices can be made by least suitable labels, all tests inspect only finitely many coordinates of \(x\), and each domain point is assigned by a finite stage. Hence the homomorphism \(F_x\) is continuous coordinate by coordinate in \(x\), and satisfies (*) with the target \(H_x\).

Set \(f_x=i_x\circ F_x\in S\). This is a continuous function of \(x\). If \(x\in\mathrm{FIN}\), choose an isomorphism \(j:R\to T_x\). The generic-fiber property for \(F_x\) constructs an induced embedding \(h:R\to R\) by finite back-and-forth-free recursion so that \(F_x\circ h=j\) (prescribe the next value and the edges and nonedges to the previously chosen vertices). Every vertex of \(R\) outside \(i_x(T_x)\) has finitely many neighbors in \(i_x(T_x)\), using the sparse embedding for vertices outside \(i_x(H_x)\), and the final-block property for vertices in its complement within \(i_x(H_x)\). Thus the inverse of \(i_x\circ j\) on \(i_x(T_x)\) extends to a graph homomorphism \(g:R\to R\), by successively mapping exterior vertices to common neighbors of their finitely many assigned neighbor images. We obtain \(g\circ f_x\circ h=\mathrm{id}_R\), so \(f_x\in J\).

If \(x\notin\mathrm{FIN}\) and \(f_x\in J\), an identity factorization \(g\circ f_x\circ h=\mathrm{id}_R\) would force \(f_x\circ h\) to be an induced embedding. It is injective, and it reflects edges because \(g\) preserves edges. Its image is contained in \(i_x(H_x)\), contradicting the absence of induced Rado copies in \(H_x\).

We have proved
\[
 f_x\in J\quad\Longleftrightarrow\quad x\in\mathrm{FIN}.
\]
But \(\mathrm{FIN}\) is countable dense in Cantor space and is not \(G_\delta\), by the Baire category theorem. Its continuous reduction implies that \(J\) is not \(G_\delta\). Thus \(S\) does not have property \(\mathbb{XX}\) relative to \(J\), since the first requirement of the definition fails. Together with Sections 1–3 this proves the requested example. \(\square\)

## Provenance and priority

This is an affirmative answer to Question 6.6; it does not decide other questions in the paper. The previously known uniqueness of the Polish topology on the endomorphism monoid of the random graph is attributed to Elliott et al., [Polish topologies on endomorphism monoids of relational structures, arXiv:2203.11577](https://arxiv.org/abs/2203.11577); we do not claim that result as new. The new statement here is property \(\mathbb{XX}\) relative to a dense \(G_\delta\) of generic fibers together with a non-\(G_\delta\) top Green class. The actual WRS paper and answer indices, the complete TruReTuring catalog and direct searches by paper ID/title and Question 6.6 revealed no direct earlier answer in a bounded search. This is a candidate proof pending external review.
