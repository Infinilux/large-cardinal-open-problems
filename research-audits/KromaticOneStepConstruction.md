# A one-step deletion–contraction construction of equal Kromatic functions

**Scope.** The construction branch of [Pierson–Samanta, Question 2.24, p. 17](https://arxiv.org/pdf/2508.17682#page=17) asks whether the deletion–contraction relation for the Kromatic symmetric function can produce more pairs of nonisomorphic graphs with equal Kromatic symmetric functions. Yes: the following infinite family uses one application per graph and does not presuppose any equal-Kromatic pair. It does not address the separate explanatory branch of that question concerning the authors' original examples.

Write \(\bar X_F\) for the Kromatic symmetric function, with unit weights unless otherwise indicated. Write \(J(F)\) for the graph obtained from \(F\) by adding a universal vertex of weight 2, with all old vertices of weight 1.

**Construction from a common vertex-deleted card.** Let \(x\ne y\) be vertices of an unweighted graph \(H\) such that \(H-x\cong H-y\). Take an isolated new vertex \(w\), put \(B=\overline{H\sqcup\{w\}}\), and define \(G_z=B-zw\) for \(z\in\{x,y\}\). Here the bar on a graph denotes complementation. We claim \(\bar X_{G_x}=\bar X_{G_y}\).

Apply [Crew–Pechenik–Spirkl, Proposition 3.6, equation (3.1)](https://arxiv.org/pdf/2301.02177#page=8) to the nonedge \(zw\) of \(G_z\). Adding \(zw\) yields \(B\). The contracted weight-2 vertex is universal, since \(w\) was already adjacent to every vertex other than \(z\) and itself, so the contraction term is \(J(B-\{z,w\})\). Keeping both old vertices while moving the common colors to a new weight-2 vertex yields \(J(B)\) for the same reason. Of the two intermediate terms, making \(z\) the weight-2 vertex adds all the neighbors of \(w\) to \(z\), giving \(J(B-z)\); making \(w\) the weight-2 vertex gives \(J(B-w)\) since \(w\) becomes universal upon adding \(zw\). Hence
\[
\bar X_{G_z}=\bar X_{B}+\bar X_{J(B)}+\bar X_{J(B-z)}+\bar X_{J(B-w)}+\bar X_{J(B-\{z,w\})}.
\]
For \(z=x,y\) all five summands agree: the only potentially varying terms match by \(H-x\cong H-y\), taking complements and keeping the universal vertex \(w\) when present. This proves the claim.

**Infinitely many nonisomorphic pairs.** Fix an integer \(m\ge3\). Form \(H_m\) from the cyclically ordered 9-cycle
\[
r_0,a_0,b_0,r_1,a_1,b_1,r_2,a_2,b_2
\]
by adding a leaf to each \(a_i\), and adding \(m+1,m+1,m\) leaves to \(r_0,r_1,r_2\), respectively. Choose a leaf \(x\) at \(r_0\) and a leaf \(y\) at \(r_1\). The root leaf counts in \(H_m-x\) and \(H_m-y\) are \((m,m+1,m)\) and \((m+1,m,m)\), so rotating the root cycle and matching the leaves gives an isomorphism between these cards.

In \(H_m\), the roots \(r_i\) are recognizable as the vertices of degree at least 5. Starting from a root, following its degree-3 cycle neighbor and then a degree-2 vertex determines the next root \(r_{i+1}\). Thus on roots every automorphism acts by a cyclic rotation, which must be the identity because \(r_2\) alone has fewer leaves. In particular no automorphism sends \(x\) to \(y\).

The complement of \(G_x\) is \(H_m\) with a new leaf \(w\) at \(x\). The vertex \(x\) is now the sole degree-2 vertex adjacent to a leaf: the other degree-2 vertices are the \(b_i\) and their neighbors have degree at least 3. The corresponding vertex in the complement of \(G_y\) is \(y\). Any isomorphism of these complements must send \(x\) to \(y\), and then send their unique leaf neighbors to one another. Removing these leaf neighbors would give an automorphism of \(H_m\) sending \(x\) to \(y\), a contradiction. Thus \(G_x,G_y\) are nonisomorphic, with equal Kromatic symmetric functions by the preceding construction. Their order is \(3m+15\), giving pairs of arbitrarily large distinct orders. \(\square\)
