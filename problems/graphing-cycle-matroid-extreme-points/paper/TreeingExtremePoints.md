# Extreme cycle-matroid measures of treeings are integral

**Partial answer to Bérczi–Borbényi–Lovász–Tóth, Question 1.4: the entire treeing case.** We prove that all extreme points of the nonnegative minorizing-measure polytope, and hence of its base polytope, are exposed when the graphing is a treeing. There is no assumption of hyperfiniteness, amenability, or finite components on the input treeing. We do not resolve the remaining case of graphings containing cycles.

Source: Kristóf Bérczi, Márton Borbényi, László Lovász, and László Márton Tóth, *Cycle Matroids of Graphings: From Convergence to Duality*, [arXiv:2406.08945v3](https://arxiv.org/html/2406.08945v3), Question 1.4; J. Combin. Theory Ser. B **178** (2026), 118–144, [DOI 10.1016/j.jctb.2025.12.003](https://doi.org/10.1016/j.jctb.2025.12.003). This question asks whether the extreme basic minorizing measures of a graphing's cycle rank are all exposed. Its general case is also explicitly identified as open in Bérczi–Imolay–Schweitzer, *Measurable Matroids: Foundations and Min–Max Theorems*, [arXiv:2608.16464v1, §1.1](https://arxiv.org/html/2608.16464v1#S1.SS1).

## 1. Definitions and statement

Let \(G=(V,\mu,E)\) be a bounded-degree graphing over a standard Borel probability space, in the sense of the source paper, §2.2. Here \(E\) consists of unordered edges. Write \(\vec E\) for the Borel set of ordered versions of edges, and put

\[
\widetilde\eta(B)=\int_V\sum_{y:(x,y)\in B}1\,d\mu(x),\qquad
\eta(A)=\tfrac12\widetilde\eta(\{(x,y):\{x,y\}\in A\})
\]

for Borel sets \(B\subseteq\vec E\), \(A\subseteq E\). The graphing's measure-preserving property gives invariance of \(\widetilde\eta\) under the map \((x,y)\mapsto(y,x)\). This is the normalization of \(\eta=\eta_G\) in the source. We use the mass-transport identity on the graphing equivalence relation: integrating the sum sent by a vertex gives the same answer as integrating the sum received by a vertex. For completeness, if \(\mu(N)=0\), reversal invariance gives
\[
\int_V\#\{y\in N:\{x,y\}\in E\}\,d\mu(x)
=\int_N\deg_E(y)\,d\mu(y)=0.
\]
Thus the one-step neighborhood of \(N\) has measure zero, and so does its saturation under finite paths (a countable union).

For \(A\subseteq E\) Borel write \(C_A(x)\) for the connected component of \(x\) in \((V,A)\). The rank function of the cycle matroid is

\[
\rho(A)=\int_V\left(1-\frac1{|C_A(x)|}\right)\,d\mu(x),
\qquad 1/\infty=0.
\]

The source's nonnegative minorizing-measure polytope and base polytope are respectively

\[
\operatorname{mm}_{+}(\rho)=\{\alpha:0\le\alpha\le\rho\},
\qquad
\operatorname{bmm}_{+}(\rho)=
\{\alpha\in\operatorname{mm}_{+}(\rho):\alpha(E)=\rho(E)\},
\]

where \(\alpha\) is a measure on \(E\). Even if one starts with finitely additive charges, the standard inequality \(\rho(A)\le\eta(A)\) from the source implies \(0\le\alpha\le\eta\); hence \(\alpha\) is automatically countably additive. By Radon–Nikodym, \(\alpha=f\eta\) for a density \(0\le f\le1\), and we identify each measure with this density in \(L^\infty(E,\eta)\).

A treeing is a graphing whose components are trees almost everywhere; after deleting an invariant vertex null set, we can and do require every component to be a tree (possibly a singleton). Removal of such a null set does not change the rank or the measure polytopes.

**Theorem.** If \(G\) is a treeing, then every extreme point of \(\operatorname{mm}_{+}(\rho_G)\) is an indicator function almost everywhere. The same is true of \(\operatorname{bmm}_{+}(\rho_G)\). In particular all extreme points of the two polytopes are strongly exposed; in the first they correspond precisely to hyperfinite subforests, and in the second to hyperfinite essential spanning subforests.

The correspondence with hyperfinite forests, and their essential spanning versions, is the already-proved Lemma 4.1 or Theorem 1.2 of the source. What needs proving here is extremal integrality, including for nonhyperfinite treeings.

## 2. A fractional endpoint criterion

For either any graphing or a treeing let \(0\le f\le1\) be a Borel edge density. On an ordered edge \((x,y)\) write \(g(x,y)\) for the share of the mass of the edge assigned to the endpoint \(x\). A fractional endpoint allocation has the properties

\[
\begin{split}
&g(x,y)\ge0,\qquad
g(x,y)+g(y,x)=f(\{x,y\}),\\
&\sum_{y:\{x,y\}\in E}g(x,y)\le1.
\end{split}\tag{1}
\]

All these requirements are almost-everywhere assertions with respect to the appropriate incidence or vertex measure.

**Lemma 1.** For a treeing, \(f\eta\in\operatorname{mm}_{+}(\rho)\) if and only if there is a measurable fractional endpoint allocation (1). The only-if direction holds for every graphing.

**Proof of the only-if direction.** Let \(\widehat f(x,y)=f(\{x,y\})\), and consider the set

\[
\mathcal P=\{g\in L^\infty(\widetilde\eta):g\ge0,\ g+g^\tau=\widehat f\},
\qquad g^\tau(x,y)=g(y,x).
\]

It is nonempty (\(g=\widehat f/2\)), convex and weak-star compact. Indeed, all its functions satisfy \(0\le g\le1\), and its constraints are weak-star closed (the reversal is measure-preserving). For \(g\in\mathcal P\) let \(L(g)(x)=\sum_{y:\{x,y\}\in E}g(x,y)\). This operator is weak-star continuous into \(L^\infty(\mu)\): for \(a\in L^1(\mu)\),

\[
\int_V a(x)L(g)(x)\,d\mu(x)
=\int_{\vec E} a(x)g(x,y)\,d\widetilde\eta(x,y),
\]

and the pullback \(a(x)\) is integrable on \(\vec E\), by bounded degree. Consequently \(\mathcal K=L(\mathcal P)\) is weak-star compact and convex.

Suppose there is no allocation with \(L(g)\le1\). Then \(\mathcal K\) and the weak-star compact convex box \(\mathcal B=\{b:0\le b\le1\}\) are disjoint. Strict separation of disjoint compact convex sets gives a real \(a\in L^1(\mu)\), with sign chosen so that

\[
\inf_{g\in\mathcal P}\int a(x)L(g)(x)\,d\mu(x)
>\sup_{b\in\mathcal B}\int a(x)b(x)\,d\mu(x)
=\int a_+(x)\,d\mu(x).\tag{2}
\]

The infimum on the left is obtained by allocating each edge's full mass to an endpoint with smaller \(a\)-value, with equal shares in a tie. This is measurable after choosing a Borel version of \(a\); its value, using the invariance of the incidence measure, is

\[
\int_E f(\{x,y\})\min\{a(x),a(y)\}\,d\eta(\{x,y\}).
\]

For each \(t\ge0\), let \(U_t=\{x:a_+(x)>t\}\) and let \(E_t\) consist of edges both of whose endpoints belong to \(U_t\). For a minorizing \(f\),

\[
\int_{E_t} f\,d\eta\le\rho(E_t)\le\mu(U_t).
\]

The last bound holds because every vertex outside \(U_t\) is isolated in \((V,E_t)\). The nonnegative layer-cake identity now yields

\[
\begin{aligned}
\inf_{g\in\mathcal P}\int a L(g)\,d\mu
&\le\int_E f(\{x,y\})\min\{a_+(x),a_+(y)\}\,d\eta(\{x,y\})\\
&=\int_0^\infty \int_{E_t} f\,d\eta\,dt\\
&\le\int_0^\infty \mu(U_t)\,dt
=\int a_+\,d\mu.
\end{aligned}
\]

This contradicts (2), so the allocation exists.

**Proof of the if direction for treeings.** Choose Borel representatives of the functions and discard the saturation of the exceptional null sets where the conditions fail. Incidence-null sets have null endpoint projections, by the counting-fiber formula for \(\widetilde\eta\) and its invariance under reversal. Thus (1) holds at every remaining vertex and edge.

Let \(A\) be an arbitrary Borel edge set. The sets \(V_{\mathrm{fin}}\), \(V_\infty\) of vertices in respectively finite and infinite \(A\)-components are Borel; this follows from finite-radius reachability in a bounded-degree Borel graph. Let \(A_{\mathrm{fin}},A_\infty\) consist of the edges of \(A\) in those respective components. Since \(G\) is a treeing, a finite \(A\)-component \(C\) is a tree and

\[
\sum_{e\in E(C)}f(e)\le |C|-1.
\]

Mass transport within these finite components gives

\[
\int_{A_{\mathrm{fin}}}f\,d\eta
=\int_{V_{\mathrm{fin}}}
 \frac{\sum_{e\in E(C_A(x))}f(e)}{|C_A(x)|}\,d\mu(x)
\le\int_{V_{\mathrm{fin}}}\left(1-\frac1{|C_A(x)|}\right)d\mu(x).
\tag{3}
\]

The equality can be seen by having each vertex distribute half its incident \(A\)-edge mass equally to all vertices of its finite \(A\)-component. For the infinite components, the endpoint allocation and reversal symmetry give

\[
\int_{A_\infty}f\,d\eta
=\int_{V_\infty}\sum_{y:\{x,y\}\in A_\infty}g(x,y)\,d\mu(x)
\le\mu(V_\infty).\tag{4}
\]

Adding (3) and (4) proves \(\int_A f\,d\eta\le\rho(A)\), as desired. ∎

The criterion in Lemma 1 need not be sufficient when finite cyclic components are present. The distinction between finite trees and finite cycles in (3) is essential.

## 3. A local perturbation of any nonintegral density

Fix \(f\eta\in\operatorname{mm}_{+}(\rho)\) in a treeing and a fractional allocation \(g\) from Lemma 1. Write

\[
S=\{e:f(e)=1\},\qquad
T=\{e:0<f(e)<1\},\qquad
h(x)=1-L(g)(x)\ge0.
\]

Thus \(S\) is the saturated edge set, \(T\) is the strictly fractional edge set, and \(h\) is unused vertex capacity. All functions and sets may be made Borel and we again discard a saturated null exceptional set.

First consider \(W=\{x:|C_S(x)|=\infty\}\), and let \(S_\infty\) be the union of the edges in these infinite \(S\)-components. Since all these edges are saturated,

\[
\mu(W)=\rho(S_\infty)\le\eta(S_\infty)
=\int_{W}\sum_{y:\{x,y\}\in S}g(x,y)\,d\mu(x)
\le\mu(W).
\tag{5}
\]

Here \(\rho\le\eta\) is the standard inequality, and the last bound uses (1). Equality throughout forces the sum of internal \(S\)-edge shares at \(x\) to be exactly one for almost every \(x\in W\). In particular there is no positive share from a nonsaturated edge assigned to a vertex of an infinite \(S\)-component, and no unused capacity at such a vertex. We may discard the saturation of a null exceptional set here, too.

Now consider any finite connected component \(K\) of \((V,S)\), including singleton vertices. Its internal edges in the full graph \(G\) are exactly its \(S\)-edges: any other edge joining two of its vertices would form a cycle with the unique \(S\)-path. Thus \(K\) is a finite tree with \(|K|-1\) internal edges, all of whose total masses are one.

For each \(x\in K\) regard the number \(h(x)\) and the numbers \(g(x,y)\) for \(y\notin K\) adjacent to \(x\) as separate resources located at \(x\). These are finitely many nonnegative numbers. They include the unused capacity, and the shares of edges leaving \(K\) assigned to their endpoint in \(K\). Summing (1) over \(K\) gives

\[
\sum_{x\in K}\left(h(x)+\sum_{y\notin K:\{x,y\}\in E}g(x,y)\right)
=|K|-(|K|-1)=1.\tag{6}
\]

In particular, if \(K\) receives a positive share \(g(x,y)\) from an exterior fractional edge \(\{x,y\}\in T\), then that resource is strictly less than one. A second distinct positive resource exists by (6). The second one can be another real exterior-edge share or some unused capacity \(h(z)\).

Choose two such resources \(r_1,r_2>0\), with \(r_1\) definitely a real exterior share. Select a positive \(\epsilon\) not greater than either resource and not greater than any \(1-f(e)\) for the one or two real exterior edges involved. Make two opposite proposed changes

\[
(r_1,r_2)\mapsto(r_1+\epsilon,r_2-\epsilon)
\quad\text{and}\quad
(r_1,r_2)\mapsto(r_1-\epsilon,r_2+\epsilon).
\tag{7}
\]

All remaining resources stay as before. The lists in (7) are nonnegative and still sum to one.

We now show how to change internal allocations consistently. Let \(r(U)\) be the sum of all resources located at vertices of \(U\subseteq K\). If \(u,v\in K\) are joined by an internal edge, deleting this edge divides \(K\) into two subtrees \(A,B\), with \(u\in A,v\in B\). Summing the capacity equalities (with slack included) over \(A\) gives

\[
|A|=(|A|-1)+g(u,v)+r(A),\qquad
g(u,v)=1-r(A)=r(B).
\tag{8}
\]

Likewise \(g(v,u)=r(A)\). In particular their sum is one. Replace the two internal shares in (8) by the same expressions using the modified resource list from one of (7). Each newly assigned share is nonnegative and the edge remains saturated. For a fixed vertex \(x\), the components on the opposite sides of its incident internal edges partition \(K\setminus\{x\}\). Hence the sum of its newly assigned internal shares is \(1-r(\{x\})\), which proves that the full modified allocation including unused capacity still sums to one at \(x\). This works also for a singleton \(K\).

Equivalently, only the \(S\)-edges on the path between the selected resources' vertices can change their directed shares. For an edge on this path, the two directions before modification have positive shares at least \(\epsilon\), since the two sides contain the selected positive resources. If both resources lie at the same vertex the path is empty. Formula (8) handles all these cases uniformly.

The exterior shares at vertices outside \(K\) are untouched. For an exterior edge involved in (7), its total \(f(e)\) changes by at most \(\epsilon\); it remains between zero and one by the choice of resources and \(\epsilon\). If one resource is unused capacity rather than an exterior edge then only one real exterior edge's total changes. In either case at least one real fractional edge changes by a nonzero amount. The two allocations and each of their induced densities average to the original ones.

## 4. Simultaneous positive-measure Borel perturbations

The preceding local operation does not alone ensure nonextremality in a measure polytope, since one finite component could be null. We show that it can be performed measurably and simultaneously on an appropriate positive-measure family.

Suppose for contradiction that \(\eta(T)>0\). Then \(\int_T f\,d\eta>0\), and

\[
\int_V\sum_{y:\{x,y\}\in T}g(x,y)\,d\mu(x)=\int_T f\,d\eta>0.
\]

It follows that the set of vertices receiving a positive fractional share has positive \(\mu\)-measure. By (5) these belong to finite \(S\)-components almost everywhere. Every such edge share is exterior to its \(S\)-component, because no nonsaturated edge joins two vertices of the same \(S\)-tree.

Use a Borel injection of \(V\) into \(\mathbb R\) to order vertices and choose one root (the least vertex) of each finite \(S\)-component. These choices, the enumeration of the vertices and edge neighbors of finite components, and their resource lists are Borel. For example, bounded-degree reachability is Borel with finite balls; finite components can be recognized by stabilization of such balls, and finite-fiber Borel enumeration applies to the resulting relation. Choose the two resources in each eligible component by a fixed Borel ordering of these finite lists, first taking a positive share of a fractional edge and then taking the first other positive resource.

The root set of eligible components has positive measure. Otherwise its graphing saturation would be null, whereas the union of eligible components contains the positive-measure set of vertices receiving a positive fractional share. Each eligible component is finite and both selected resources and the gaps \(1-f(e)\) of their real exterior edges are positive. Consequently for some integer \(m\ge1\) a positive-measure Borel root subset \(R\) consists of eligible components of size at most \(m\), both resource values at least \(1/m\), and all their selected exterior gaps at least \(1/m\). This follows by a countable union over \(m\).

On \(R\) form a Borel conflict graph joining distinct roots at distance at most \(2m+2\) in the full graph \(G\). Bounded degree makes this conflict graph locally finite (in fact bounded degree). It has a countable Borel proper coloring: take a Borel injection of \(R\) into \(2^\mathbb N\); for every root choose a shortest finite prefix of its code different from the prefixes of the same length of all its conflict neighbors. This is a Borel choice by finiteness of the neighbor set, and the chosen length and prefix together give a proper coloring with countably many colors.

One of its color classes \(R'\) has positive measure. All vertices of a selected \(S\)-component and all neighbors on which its operation acts lie within distance \(m\) of its root. Thus these sets of affected vertices for distinct roots in \(R'\) are disjoint, and no edge is altered by two local operations.

Apply (7)–(8) in every selected component with the uniform choice \(\epsilon=1/(2m)\). The finite-component descriptions and bounded-size selection give Borel new allocations \(g_+\), \(g_-\). Their edge densities \(f_\pm(\{x,y\})=g_\pm(x,y)+g_\pm(y,x)\) both satisfy \(0\le f_\pm\le1\) and (1), hence both define minorizing measures by Lemma 1. Equation (7) and the linear formulas (8) give \(f=(f_++f_-)/2\) pointwise.

Moreover \(f_+\ne f_-\) in \(L^\infty(E,\eta)\). For every root in \(R'\) its first selected exterior edge is a real fractional edge whose total differs by \(2\epsilon\) between the operations. If the changed-edge set were \(\eta\)-null, its vertex endpoints would be \(\mu\)-null by the definition of \(\eta\); their graphing saturation would then be null. This would contain all of \(R'\), contradicting positive measure. We have therefore represented \(f\) as the midpoint of two distinct elements of the polytope, ruling out extremality.

This proves that every extreme point of \(\operatorname{mm}_{+}(\rho_G)\) has \(\eta(T)=0\) and is an indicator almost everywhere.

## 5. Base polytope and exposed points

The base polytope \(\operatorname{bmm}_{+}(\rho_G)\) is a face of \(\operatorname{mm}_{+}(\rho_G)\): it consists of maximizers of the continuous linear functional \(f\mapsto\int_E f\,d\eta\). In particular, if a base density is the midpoint of the two minorizing densities constructed above, each must also attain total mass \(\rho_G(E)\), since neither can exceed it. Thus the preceding nonextremality argument applies inside the base polytope.

Finally, if \(f=\mathbf1_F\) is a feasible indicator, the linear functional with bounded coefficient \(b=\mathbf1_F-\mathbf1_{E\setminus F}\) strongly exposes \(f\) in the feasible polytope. Indeed for every feasible \(f'\) between zero and one,

\[
\int_E b(f-f')\,d\eta
=\int_F(1-f')\,d\eta+\int_{E\setminus F}f'\,d\eta
=\|f-f'\|_{L^1(\eta)}.
\]

In particular the maximum is unique, and convergence of objective values to the maximum implies \(L^1\) convergence (also \(L^p\) convergence for every finite \(p\), because the densities are bounded by one). This is the strong exposure used in the source.

The known Lemma 4.1 identifies the feasible indicator functions of \(\operatorname{mm}_{+}(\rho_G)\) with hyperfinite forests, and the feasible indicators of \(\operatorname{bmm}_{+}(\rho_G)\) with hyperfinite essential spanning forests. Applying the preceding characterization proves the theorem. ∎

## Scope, references, and status

The proof applies to every bounded-degree probability-measure-preserving treeing, including nonhyperfinite examples such as free-group treeings. It also proves the independence-polytope version, which is stronger than just the base-polytope assertion in Question 1.4 **restricted to treeings**. There is also an immediate extension to an individual density on a general graphing: if the positive support \(P=\{f>0\}\) itself induces a treeing, then a non-indicator \(f\) is not extreme. Indeed, apply the construction to the graphing \((V,\mu,P)\), on which the rank of every subset of \(P\) is unchanged. Extend both perturbations by zero outside \(P\); for an arbitrary edge set \(A\subseteq E\), monotonicity of rank gives \(\int_A f_\pm\,d\eta=\int_{A\cap P} f_\pm\,d\eta\le\rho(A\cap P)\le\rho(A)\). The base face argument is unchanged. The general problem for graphings containing cycles in the positive support is deliberately left open. The endpoint condition is still necessary there, but Lemma 1's converse is no longer justified, and our local perturbation need not preserve the extra finite-cycle constraints.

We use the original paper's rank normalization, \(\rho\le\eta\), and its identification of feasible indicators with hyperfinite forests (Lemma 4.1 and Theorems 1.2–1.3). The fractional endpoint criterion and resource exchange are proved above using ordinary separation, Radon–Nikodym, mass transport, and finite-component Borel choices. Bérczi–Imolay–Schweitzer (2026) explicitly retain the general extreme-point question (§1.1) and prove weak-star density of measures induced by bases in §5.2; that density by itself does not prove extreme-point integrality. Our argument supplies integrality in the treeing case without inferring it from weak-star density.

Searches on 2026-12-27 included both arXiv identifiers, the authors and problem name, treeings combined with extreme minorizing measures, WRS paper/answer indexes, and public indexed Hexagon/Transoperability/aixiv results; no matching treeing-case proof was located. This is an independently developed candidate partial answer, not a certified priority claim or a reviewed publication.
