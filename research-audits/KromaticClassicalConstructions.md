# Equal Kromatic pairs in both classical equal-CSF constructions

**Scope.** [Pierson–Samanta, introduction and §§3–4](https://arxiv.org/pdf/2508.17682) ask whether the Orellana–Scott and Aliste-Prieto–Crew–Spirkl–Zamora constructions of pairs with equal chromatic symmetric functions can also produce nonisomorphic pairs with equal Kromatic symmetric functions (KSFs). Their [published article](https://www.sciencedirect.com/science/article/pii/S0166218X26001186) reports finding no examples in either construction. Both answers are affirmative. This does not contradict their sufficient conditions for unequal KSFs.

## Orellana–Scott

Choose nonisomorphic graphs \(A,B\) of the same order \(d\) with equal KSF, for instance a pair from Pierson–Samanta, §2, or from the [one-step construction](KromaticOneStepConstruction.md). Start with the path \(u-z-w-v\). At \(u,z\) attach disjoint copies of \(A\), and at \(w,v\) attach disjoint copies of \(B\); an attachment consists of all edges from its core vertex to its copy and no other cross edges. Call the result \(G\). Deleting \(wz\) allows an automorphism interchanging \(u,z\) and simultaneously \(w,v\), and matching the identically attached copies. In particular it interchanges the unordered pairs \(uw\) and \(vz\). Thus \(G+uw\) and \(G+vz\) meet the hypotheses of the Orellana–Scott construction as stated in Pierson–Samanta, Theorem 3.1.

Their cores are isomorphic under \(u\leftrightarrow v,\ z\leftrightarrow w\). To compute KSF, fix any proper set coloring of the core. A copy attached at a vertex having color set \(C\) contributes its usual KSF specialized by setting the variables for colors in \(C\) to zero; the contributions multiply, because there are no edges between copies. For every fixed core coloring the core isomorphism preserves this product, since \(A,B\) have equal KSF under every such specialization. Summing over core colorings proves equality. Equivalently one can first sum using finitely many colors, where all these expressions are polynomials, and pass to all finite restrictions.

A core vertex has degree at least \(d+1\), but a vertex in a copy has degree at most \(d\). Thus any graph isomorphism must preserve the core. Its unique vertex of degree 3 **inside the core** is \(w\) in \(G+uw\) and \(z\) in \(G+vz\). The attached induced graphs at these vertices are \(B\) and \(A\), respectively, precluding an isomorphism.

## Aliste-Prieto–Crew–Spirkl–Zamora

For a simple graph \(F\), let \(\operatorname{sp}(F)\) have a clique representing the vertices of \(F\) and one independent vertex (a hat) per edge, adjacent to its two endpoints in the clique. Define
\[
D(F)=\sum_{T\subseteq E(F)}\;\prod_{v\in V(F)} X_{\deg_T(v)}
\]
in commuting variables \(X_0,X_1,\ldots\), using all vertices including those of degree zero. Then \(D(F)\) determines the KSF of \(\operatorname{sp}(F)\). Indeed, choosing an induced subgraph of \(\operatorname{sp}(F)\) amounts to choosing a subset \(S\) of the clique and a subset \(T\) of the hats. Its independence polynomial in \(q\) is
\[
(1+q)^{|T|} + q\sum_{v\in S}(1+q)^{|T|-\deg_T(v)}.
\]
An independent set either contains no core vertex, or contains exactly one vertex \(v\) and any selected hats not incident to \(v\). For fixed \(T\), the multiset of these polynomials over all \(S\) depends only on the multiset of \(\deg_T(v)\), which also determines \(|T|\) by the degree sum formula. Thus equality of \(D\) gives equality of the multiset of independence polynomials of all induced subgraphs; apply Pierson–Samanta, Theorem 1.3.

Now, with indices modulo 3, start with the 9-cycle \(r_0,a_0,b_0,r_1,a_1,b_1,r_2,a_2,b_2\) in cyclic order. Attach \(m\ge3\) leaves to each \(r_i\) and two leaves to each \(a_i\). In each of three external blocks introduce four vertices \(t_i,u_i,v_i,w_i\) and edges \(t_iu_i,t_iv_i,v_iw_i\). Connect the blocks to the cycle by \(r_it_i\). Call this base graph \(G\) and put \(F_j=G+u_0v_j\) for \(j=1,2\). In \(G\), rotation sends \(v_1\) to \(v_2\), and the identity fixes \(u_0\), so the split pair satisfies the hypotheses in Pierson–Samanta, Theorem 4.1.

Condition on which of the three bridge edges \(r_it_i\) are chosen in the sum defining \(D(F_j)\). Write \(\epsilon_i=1\) if that edge is chosen and 0 otherwise. Then \(D(F_j)=\sum_{\epsilon\in\{0,1\}^3}L(\epsilon)R_j(\epsilon)\), where \(L\) sums the monomials of the cycle side with \(\epsilon_i\) added to the degree of \(r_i\), and \(R_j\) does so for the external side with \(\epsilon_i\) added to the degree of \(t_i\). The \(L\) values are invariant under the cyclic rotation, hence under all permutations of the three coordinates: the cyclic orbits on three bits are exactly the Hamming-weight classes. Interchanging blocks 1 and 2 gives \(R_1(\epsilon)=R_2((12)\epsilon)\). Therefore \(D(F_1)=D(F_2)\), and their split graphs have equal KSF.

To see nonisomorphism, the roots \(r_i\) are the vertices of degree \(m+3\ge6\) and \(a_i\) have degree 4. The unique degree-4 neighbor of \(r_i\) is \(a_i\), the unique degree-2 neighbor of \(a_i\) is \(b_i\), and the unique root neighbor of \(b_i\) is \(r_{i+1}\). Thus any isomorphism must act on the roots by a rotation. Furthermore \(t_i\) is the unique degree-3 neighbor of \(r_i\); its two other neighbors have degree multiset \(\{2,2\}\) at \(i=0\), \(\{1,3\}\) at \(i=j\), and \(\{1,2\}\) otherwise. A possible rotation must fix \(0\) and hence cannot send \(j=1\) to \(j=2\). Thus the \(F_j\) are not isomorphic. The split graphs are also nonisomorphic: their clique vertices are recognizable by degree at least \(|V(F_j)|-1>2\), and their original edges are recovered as the pairs of clique neighbors of hats. Varying \(m\) gives infinitely many output orders. \(\square\)
