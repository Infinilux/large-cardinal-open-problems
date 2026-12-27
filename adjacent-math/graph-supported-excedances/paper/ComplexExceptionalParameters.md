# The only exceptional complex parameters of the graph-supported excedance polynomial

**Source and prior result.** Yaqubi and Mirzavaziri, [*Excedances of graph-supported permutations and the order of the vertices*, Proposition 8.2 and Question 8.3](https://arxiv.org/pdf/2612.39302v1#page=12), ask about the exceptional **real** Eulerian roots. Tianyu He [already answered that question](https://hexagonmath.org/2612.07173v1) for every real parameter and noted in Remark 1.3(i) an extension that excludes certain complex roots of unity. We do not claim the real problem as open. We give a four-order proof that covers **every nonreal root of unity as well**, completing the parameter classification over the complex numbers.

For a finite simple graph $G$ on $n$ vertices, a supported permutation $\sigma$ fixes each vertex or sends it to a neighbour. For a linear order $<$ put
\[
E_{G,<}(x,1,t)=\sum_{\sigma} x^{\#\mathrm{cycles}(\sigma)}
t^{\#\{v:v<\sigma(v)\}},
\]
where one-cycles are included and the sum is over supported permutations.

**Theorem.** For $t\in\mathbb C\setminus\{0,1,-1\}$, the polynomial $E_{G,<}(x,1,t)$ is the same for every order if and only if every block of $G$ is complete. The variable $x$ remains free; the statement does not concern evaluating both parameters at prescribed scalars. For completeness, at $t=0,1$ all graphs give an order-independent polynomial, while at $t=-1$ the blocks must be complete graphs or odd cycles, by Yaqubi–Mirzavaziri, Theorem 7.3.

**Proof.** If every block is complete, every nontrivial supported cycle has its vertices in a clique (a transposition uses one edge). Grouping supported permutations by their partitions into cycles, the excedance distribution within each clique of a given size depends only on the size, not the labels, by order-preserving relabelling. Thus the conclusion holds for every $t$.

Conversely, let some block be noncomplete. Choose an induced path $a-b-c$ in it by taking the first three vertices on a shortest path between nonadjacent vertices. The block is 2-connected, so $a$ and $c$ remain connected in $G-b$. Put $h=\mathrm{dist}_{G-b}(c,a)\ge2$ and $L_i=\{v:\mathrm{dist}_{G-b}(c,v)=i\}$ in their component. Every shortest return path from $c$ to $a$ visits one vertex in each of $L_1,\dots,L_{h-1}$ in that order.

Use four orders, all putting the three vertices $a,b,c$ first, in the respective permutations $abc,bac,cab,cba$. Their remaining vertices have the same order in all four: among the internal layers $L_1,\dots,L_{h-1}$ put every even layer before every odd layer (break all remaining ties arbitrarily); put the unused vertices afterward. Write $E_w$ for the four polynomials.

The four-order identity (Yaqubi–Mirzavaziri, Lemma 4.1) is
\[
 E_{abc}-E_{bac}-E_{cab}+E_{cba}=(t-1)^2\sum_{\sigma\in\mathcal T}x^{\#\mathrm{cycles}(\sigma)}t^{e(\sigma)}.
\]
Here $\mathcal T$ consists of permutations using the directed segment $a\to b\to c$ or its reverse, and $e(\sigma)$ counts all ascents apart from those two arcs. Indeed the four orders independently reverse the comparisons on $ab$ and $bc$ while leaving every other edge comparison fixed. The mixed difference vanishes unless a single arc on each of those two edges occurs. The arcs must then form one of the two indicated paths through $b$; in either orientation the product of the two differences is $(t-1)^2$.

Any cycle carrying the specified segment consists of it and a simple return path in $G-b$. Its length is at least $h+2$, so the largest possible cycle count in this sum is $n-h-1$. A permutation attains this bound exactly when the return path is shortest and all vertices outside this cycle are fixed. Orient each shortest path from $c$ to $a$. Its first arc ascends and its last descends because the triple is first. Among its $h-2$ remaining arcs, a step from $L_i$ to $L_{i+1}$ ascends exactly when $i$ is even. Therefore its ascent count is $r=1+\lfloor(h-2)/2\rfloor=\lfloor h/2\rfloor$. The reverse path has $h-r$ ascents.

Let $p>0$ count the shortest $c$–$a$ paths. The coefficient of $x^{n-h-1}$ in the four-order difference is consequently
\[
p(t-1)^2(t^r+t^{h-r})
= p(t-1)^2
\begin{cases}
2t^r,&h\text{ even},\\
t^r(1+t),&h\text{ odd}.
\end{cases}
\]
It cannot vanish for any complex $t$ outside $\{0,1,-1\}$. Thus not all four polynomials are equal. For the two trivial exceptional values, at $1$ the order is absent from the definition, and at $0$ only the identity survives since every nontrivial cycle has an ascent. $\square$

**Dual specialization.** Fix any $x_0\in\mathbb C\setminus\{0\}$, keep $y$ free, and weight each supported permutation by $x_0^{\#\mathrm{cycles}(\sigma)}y^{\#\mathrm{fixed}(\sigma)}t^{\#\mathrm{ascents}(\sigma)}$. For $t\notin\{0,1,-1\}$ the same equivalence with complete blocks holds for $E_{G,<}(x_0,y,t)$. In the four-order difference the largest possible fixed-point count for a permutation in $\mathcal T$ is $n-h-2$. At equality one has one shortest cycle of length $h+2$ and all remaining vertices fixed. Thus the $y^{n-h-2}$ coefficient is exactly $x_0^{n-h-1}p(t-1)^2(t^r+t^{h-r})$, again nonzero. Sufficiency is the same clique argument. This dual result is also already noted for the real range by He, Remark 1.3(ii).

**Status.** Complete paper proof, not Lean-verified here. This is an extension of He's known real theorem and its stated non-root-of-unity extension, not a priority claim for Question 8.3.
