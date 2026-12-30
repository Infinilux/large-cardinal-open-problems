# Leibniz congruences on locally countable semilattices

**Source.** Josep Maria Font and Tommaso Moraschini, [*Logics of varieties, logics of semilattices, and the logic of classical conjunction*](https://moraschini.github.io/files/2014/LogicsSemilattices.pdf#page=14), Question 5, p. 14 in the author manuscript. The question asks whether every meet-semilattice \(A\) admits a subset \(F\subseteq A\) with Leibniz congruence \(\Omega^A F=\operatorname{Id}_A\). Their Question 4 is equivalent by the preceding results. It was also raised, including the weaker parafinite question, in Adam Přenosil's [response to MathOverflow 459576](https://mathoverflow.net/a/459578). The source establishes the result for semilattices of sectionally finite height, but asks for arbitrary semilattices.

**Result here (a complete subclass, not the entire original question).** In ZFC the assertion holds for every meet-semilattice all of whose principal downsets are countable, with no bound on its total cardinality. In particular, it holds for every countable meet-semilattice, without any well-foundedness or finite-height condition. Consequently every congruence on every such semilattice is a Leibniz congruence, and hence parafinite with a witnessing equivalence relation of at most two classes. The countable case is proved by a greatest-predecessor forest and an independent component-flip construction; a relative coloring-extension lemma then proves the locally countable case. We also give the larger-cardinal consequence under Martin's axiom. Arbitrary semilattices are not claimed to be settled.

## 1. The comparable-pair criterion

View a meet-semilattice \(S,\wedge\) as a poset with \(a\leq b\) iff \(a\wedge b=a\). For a two-coloring \(c:S\to2\), the largest congruence respecting the coloring is

\[
a\equiv_c b\quad\Longleftrightarrow\quad
\forall t\in S\quad c(a\wedge t)=c(b\wedge t).
\tag{1}
\]

Indeed this defines an equivalence relation stable under meeting with any \(u\in S\), since one may replace \(t\) by \(u\wedge t\) in the condition. Stability in both arguments follows. Taking \(t=a\) and \(t=b\) gives \(c(a)=c(a\wedge b)=c(b)\), so (1) respects the coloring. Conversely every congruence respecting the coloring must satisfy (1).

Thus it suffices to arrange

\[
\text{for every }a<b,\text{ there is }y\leq b
     \text{ such that }c(y)\ne c(a\wedge y).
\tag{2}
\]

This is the comparable-pair formulation in Font–Moraschini's Theorem 3.9; we include the short sufficiency argument. For different \(u,v\), after exchanging them if necessary there is a strict inequality \(u\wedge v<v\). Apply (2) to that pair. The resulting \(y\leq v\) has \(v\wedge y=y\) and \((u\wedge v)\wedge y=u\wedge y\), so it distinguishes \(u,v\) in (1). Call a coloring with (1) equal to equality *separating*.

## 2. A forest of forced adjacent distinctions

For any \(S\), form an undirected simple graph \(H\) on its elements as follows. Put an edge between \(y\) and \(p\) exactly when \(p\) is the greatest strict predecessor of \(y\) in the semilattice order. That is, \(p<y\) and every \(z<y\) satisfies \(z\leq p\). Such a predecessor, when it exists, is unique. Orient edges from greater to lesser element for this discussion, and say a vertex with no outgoing edge has no parent.

The following properties hold with no cardinality assumption:

* \(H\) is a forest. If there were a finite undirected cycle, take a maximal element (in the semilattice order) of its finite vertex set. The cycle's two distinct neighbors of that element are comparable with it and strictly below it, since it is maximal among the cycle vertices. Thus it would have two distinct greatest strict predecessors, a contradiction.
* A connected component has at most one vertex with no parent. Otherwise take a simple finite path between two such vertices. The first edge goes upward, since the initial vertex has no parent, and the last edge goes downward, since the terminal vertex has no parent. Somewhere an upward edge is followed by a downward one; their shared vertex then has two distinct lower neighbors, again impossible.
* If \(y\) has no parent, every other vertex of its connected component is strictly greater than \(y\). In fact a simple path starting at \(y\) starts upward and cannot turn downward, by exactly the same two-lower-neighbor argument.

Fix any proper two-coloring \(c_0\) of this forest: choose one basepoint per component and use parity of the length of the unique simple path from it. Let \(\mathcal C\) denote the set of components. Every map \(f:\mathcal C\to2\) gives another proper coloring

\[
c_f(y)=c_0(y)+f(C(y))\pmod 2,
\tag{3}
\]

where \(C(y)\) is the component of \(y\). We shall choose these independent component flips.

For a strict comparison \(a<b\), set

\[
D_{a,b}=\{y:y\leq b,\ y\nleq a\}.
\]

It is nonempty (it contains \(b\)). There are two types of comparisons.

**Type I:** some \(y\in D_{a,b}\) has a greatest strict predecessor \(p\). Since \(y\nleq a\), \(y\wedge a<y\), so \(y\wedge a\leq p\). It follows that \(y\wedge a=p\wedge a\): one inequality uses \(p\leq y\), while the other follows because \(y\wedge a\leq p,a\). If \(p\leq a\), this common value equals \(p\), and \(c_f(y)\ne c_f(y\wedge a)\) follows from the edge \(y,p\) of the properly colored forest. If instead \(p\nleq a\), then also \(p\in D_{a,b}\). The two elements \(y,p\) have opposite colors and the same meet with \(a\). Hence at least one is a witness to (2). In both cases (2) is satisfied for this comparison regardless of the component flips.

**Type II:** no \(y\in D_{a,b}\) has a greatest strict predecessor. Then \(D_{a,b}\) is infinite. If it were finite, let \(y\) be a minimal element of that finite nonempty poset. Every \(z<y\) is \(\leq b\) but is not in \(D_{a,b}\), by minimality, so \(z\leq a\). Since \(y\wedge a<y\) and every \(z<y\) satisfies \(z\leq y\wedge a\), this meet would be the greatest strict predecessor, a contradiction.

Every vertex in this infinite difference has no parent, so distinct vertices of \(D_{a,b}\) belong to distinct components by the forest properties above. For each such \(y\), the strict lower element \(a\wedge y<y\) cannot belong to the component of \(y\), since that component has \(y\) as a least vertex by the third property.

Therefore the requirement (2) for a Type II comparison defines a dense open set of flips in \(2^{\mathcal C}\) with its finite-coordinate topology. It is open since each individual potential witness inequality in (2), using (3), depends on at most two flip coordinates. To prove density, start with any finite partial specification of component flips. There are infinitely many pairwise distinct components of vertices \(y\in D_{a,b}\), so choose one whose component is not yet assigned. The partner \(a\wedge y\) is in another component. If necessary assign that other component an arbitrary flip; now assign the chosen free flip so that the two colors in (2) differ. This produces a finite extension meeting the requirement.

If \(S\) is countable, there are only countably many comparisons, hence at most countably many of these dense open requirements. Their intersection is nonempty in the compact metrizable space \(2^{\mathcal C}\) by the Baire category theorem. The chosen \(c_f\) satisfies all comparisons, both types I and II, so (2) and Section 1 show it is separating.

This proves the countable theorem. If a countable enumeration of \(S\) is given, even the use of countable choice in the proof can be avoided: enumerate comparisons and components, choose the least enumerated basepoint in each component, successively choose the least eligible witness in each Type II dense extension, and specify the next unassigned component at each step.

## 3. A relative extension lemma for downsets

The countable theorem has an extension property which yields the substantially larger locally countable class.

Suppose \(I\subseteq T\) is downward closed in a meet-semilattice \(T,\wedge\), and \(c_I:I\to2\) is separating in the subsemilattice \(I\). A nonempty downset is a subsemilattice because the meet is below either factor; the empty case is interpreted as having no coloring requirements.

If \(T\setminus I\) is countable, then \(c_I\) has a separating extension to \(T\).

To prove this, define a relation on \(T\) by

\[
x\ E_I\ y\quad\Longleftrightarrow\quad
\forall z\in I\quad c_I(x\wedge z)=c_I(y\wedge z).
\tag{4}
\]

These colors are defined because \(x\wedge z,y\wedge z\in I\) by downward closure. It is an equivalence relation. If \(x E_I y\) and \(w\in T\), then for any \(z\in I\) we have \(w\wedge z\in I\), and associativity gives

\[
c_I((x\wedge w)\wedge z)=c_I(x\wedge(w\wedge z))
=c_I(y\wedge(w\wedge z))=c_I((y\wedge w)\wedge z).
\]

Thus \(x\wedge w\ E_I\ y\wedge w\); compatibility with both arguments follows using commutativity and transitivity. In particular \(E_I\) is a congruence. Each of its equivalence classes is itself a meet-semilattice: if \(x E_I y\), then \(x\wedge y\ E_I\ y\wedge y=y\).

Since the existing coloring of \(I\) is separating, distinct elements of \(I\) cannot be equivalent in (4). Each \(E_I\)-class therefore contains at most one old element and at most countably many new elements. Apply the countable theorem separately to each class to choose a separating two-coloring of that class. If it contains an element of \(I\), flip its entire class coloring, if necessary, so it agrees with \(c_I\) at that single old element. These choices and flips are available in ZFC. Their union defines a coloring \(c_T:T\to2\) extending \(c_I\).

If two distinct elements of \(T\) lie in the same class, use the separating coloring within that class: its witness belongs to the class and both meets remain in the class. If they lie in different classes, by (4) some old \(z\in I\) already gives different colors on their meets, and both of these meets are old, so their colors are unchanged. Hence \(c_T\) separates all distinct pairs, proving the extension lemma.

## 4. Semilattices with countable principal downsets

Let every principal downset \(\downarrow s=\{t:t\leq s\}\) be countable, with no restriction on the total cardinality of \(S\). In ZFC choose a well-ordering \(\langle s_\xi:\xi<\kappa\rangle\) of its elements, and let

\[
I_\eta=\bigcup_{\xi<\eta}\downarrow s_\xi
\qquad(\eta\leq\kappa).
\]

This is an increasing continuous sequence of downsets, starting with the empty set and ending at \(S\). Every successor difference \(I_{\eta+1}\setminus I_\eta\) is contained in \(\downarrow s_\eta\), hence countable.

Construct coherent separating colorings of the \(I_\eta\)'s by transfinite recursion. At the start the empty coloring is trivial. At each successor apply Section 3 within the semilattice \(I_{\eta+1}\) with old downset \(I_\eta\). At a limit ordinal take the union of the previous colorings. This is well-defined by coherence and is separating: any two elements in a limit union occur together in some earlier stage, and their old witnessing meets and their different colors are retained. The same argument applies to the final union. The result is a separating two-coloring of \(S\). Its one-color class \(F=c^{-1}(1)\) has equality as its Leibniz congruence.

Finally, if \(\theta\) is any semilattice congruence on such an \(S\), the quotient \(S/\theta\) also has countable principal downsets. Indeed for any class \([s]\) and any \([t]\leq[s]\), we have \([s\wedge t]=[s]\wedge[t]=[t]\) and \(s\wedge t\leq s\). Thus mapping the countable \(\downarrow s\) to its classes surjects onto \(\downarrow[s]\). Choose a separating subset of this quotient by the theorem and pull it back along the quotient map. By (1), the largest congruence compatible with that pulled-back subset is exactly \(\theta\), as claimed.

## 5. A larger-cardinal consequence under Martin's axiom

The same forest argument also proves the following conditional result. If \(\kappa\geq\aleph_0\), Martin's axiom for at most \(\kappa\) dense sets of a ccc poset implies that every meet-semilattice \(S\) of cardinality at most \(\kappa\) has a separating binary coloring, and hence all its congruences are Leibniz.

Indeed, use the poset of finite partial flip assignments \(\operatorname{Fn}(\mathcal C,2,<\omega)\), ordered by extension. It has the countable chain condition by the finite-set Delta-system lemma: an uncountable family of finite domains has an uncountable Delta-system subfamily, and thinning further gives common values on its finite root, so any two surviving conditions are compatible. For each Type II comparison, Section 2 gives a dense subset of this poset consisting of finite assignments already guaranteeing some witness difference. Also require a flip assignment for every component, via one dense set per component. There are at most \(\kappa\) dense requirements, so the axiom gives a filter meeting all of them. The union of that filter is a well-defined total assignment satisfying (2). Quotients have no greater cardinality, giving the congruence statement in exactly the same way. In particular under the usual Martin's axiom the theorem holds for every semilattice of size strictly below the continuum.

## Status and scope

The source explicitly asks about all semilattices. Section 4 proves the entire locally countable subclass, which includes arbitrary countable examples of infinite and dense height, and uncountable semilattices with countable principal downsets. Section 5 is conditional, and does not settle general arbitrary-cardinality semilattices in ZFC.

Searches on December 27, 2026 UTC for the exact Font–Moraschini question, countable semilattices with Leibniz-reduced subsets, MO459576, and corresponding WRS, Aixiv, Hexagon, and repository entries found the authors' sectionally finite-height theorem and the related earlier discussion, but no matching proof covering the entire locally countable class. The comparable-pair criterion is explicitly credited to their Theorem 3.9; the new argument is the greatest-predecessor forest with free component flips and the use of (4) to obtain countable relative-extension fibers. This is a paper proof, not a Lean formalization; the search is not a definitive priority determination.

**Independent AI review (2026-12-27 UTC).** Verified Font–Moraschini Question 5 and the cited existing sectionally finite-height theorem plus the 2023 MO reformulation. For Type I the two adjacent colors and common meet give a witness; for Type II all vertices of the infinite difference are distinct component roots, so a new free flip can be chosen outside a finite assignment. The extension relation is a meet-congruence with at most one old element per class; each countable class is closed under meets, and the old witnesses survive at limit stages. Quotients preserve countability of principal downsets. Direct Hexagon searches for Leibniz semilattice, the author pair, 459576, semilattice congruence and locally countable semilattice found no matching work. This is a complete locally countable subclass, not a complete solution to unrestricted Question 5, and is neither Lean-formalized nor human-reviewed.
