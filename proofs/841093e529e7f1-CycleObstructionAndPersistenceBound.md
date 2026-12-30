# Vertex-sampled Dowker persistence: cycle obstruction and a cycle-basis bound

**Source.** José Frías, Ignacio Segovia-Dominguez, Yuzhou Chen and Yulia R. Gel, Section 1 of Aksoy et al., *Seven open problems in applied combinatorics*, Journal of Combinatorics 14 (2023), 559–601, [Open Problem 1.3(i),(ii), pp. 565–566](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2023/0014/0004/JOC-2023-0014-0004-a008.pdf#page=7), [preprint pp. 7–8](https://arxiv.org/pdf/2303.11464#page=7). We give a negative answer to the general existence premise in (i), and a uniform bound for (ii) without that premise. The metric space is the **finite vertex set**, as in the original Definitions 1.1, 1.4 and 1.5; it is not the geometric realization with all interior edge points. Persistent homology uses any fixed coefficient field. Candidate paper proof, awaiting independent external review.

Let \(G=(V,E,\omega)\) be a finite connected simple graph with positive real edge weights and shortest-path metric \(d\) on \(V\). Let \(R_r=\mathrm{VR}_r(V,d)\) be the Rips complex with threshold \(r\), and \(D_r=\mathrm{Dow}_r(V,L)\) the Dowker complex whose simplex vertices belong to \(L\subseteq V\) and share a witness \(w\in V\) at distance at most \(r\).

## 1. An obstruction for every choice of landmarks

Take \(G=C_4\) with each edge of length 1. Its graph genus (cycle rank) is 1. With all four vertices as possible witnesses, at \(r<1\) no two distinct landmarks have a common witness at distance at most \(r\). At \(1\le r<2\) each ball of radius \(r\) consists of three vertices; every triple of the four vertices occurs as such a ball. Therefore when \(L=V\) the Dowker complex is the boundary of a tetrahedron, and when \(L\) has at most three vertices it is the full simplex on those vertices. At \(r\ge2\) it is always the full simplex. Thus \(H_1(D_r)=0\) at every scale for every nonempty landmark set \(L\); its first persistence diagram has no positive-length bars. In particular no choice of \(\epsilon\) and \(\epsilon\)-net can achieve the requested count of one. The Rips complex of the same vertex metric has a nontrivial first bar from \(1\) to \(2\), since at threshold \(1\) it is precisely \(C_4\), and at threshold \(2\) it is a simplex. The obstruction is not an artefact of the Rips diagram also being empty.

The problem's reference to sufficiently large filtration scale does not change this counterexample; neither a truncated diagram nor the entire diagram can acquire a positive-length first bar. A metric-graph theorem about a continuous realization cannot supply that bar for these finite-vertex Dowker complexes.

## 2. A bound requiring only that the landmarks cover the vertex metric

Choose a basis \(C_1,\dots,C_g\) of the graph cycle space over the coefficient field, each \(C_j\) an oriented simple cycle. Write \(\ell(C_j)=\sum_{e\in C_j}\omega(e)\), and
\[
 M=\max_j\ell(C_j),
\]
with \(M=0\) for a tree. One can minimize \(M\) over simple cycle bases, or use a fundamental cycle basis of any spanning tree. Suppose \(L\) is an \(\epsilon\)-sample, i.e. every vertex is within \(\epsilon\) of a landmark; sparsity is unnecessary.

**Theorem.** In the paper's common threshold parameter \(r\),
\[
 \boxed{\quad d_B(\operatorname{PD}_1(R),\operatorname{PD}_1(D))
 \ \le\ M/4+\epsilon/2.\quad}
\]
The same bound holds for diagrams truncated at any common terminal scale (using that scale as a finite death time for remaining bars).

**Rips lifetime bound.** Every graph edge belonging to a basis cycle has metric length between its endpoints at most \(M/2\), because one of the two arcs joining those endpoints has length at most half the total cycle length. More generally all the vertices of any \(C_j\) are pairwise within \(M/2\), so they span a simplex of \(R_r\) for \(r\ge M/2\).

Let \(z\) be a simplicial 1-cycle of \(R_r\), \(r\ge M/2\). For each oriented edge \([u,v]\) of \(z\), choose an oriented shortest graph path between them. Every vertex on this path is at distance at most \(r\) from every other path vertex, since the entire path has length at most \(r\). Thus the path and the original edge are homologous inside that simplex of \(R_r\). Replacing each edge of \(z\) by its path produces a graph 1-cycle \(c\) with the same class in \(R_r\). As an oriented graph chain it is a linear combination of the \(C_j\). This chain identity remains true when its graph edges are interpreted as simplicial edges of \(R_r\): path edges have metric length at most \(r\) and basis-cycle edges have metric length at most \(M/2\le r\). Each basis cycle bounds inside its simplex. Consequently \(H_1(R_r)=0\) at \(r\ge M/2\), and every first bar of the Rips filtration has length at most \(M/2\).

**Dowker lifetime bound.** Fix a map \(p:V\to L\) with \(d(v,p(v))\le\epsilon\) for all \(v\), and \(p(l)=l\) for \(l\in L\). (For a finite sample simply select a nearest landmark.) We show that the inclusion
\[
 H_1(D_r)\ \longrightarrow\ H_1(D_s),\qquad s=\max\{r,M/2\}+\epsilon
\]
is zero for every \(r\ge0\).

Take a simplicial 1-cycle \(z\) in \(D_r\), and, for each of its oriented edges \([l,l']\), choose a common witness \(w\). Expand that edge into the concatenation of shortest graph paths \(l\to w\to l'\). Each path vertex \(v\) satisfies \(d(v,w)\le r\). Therefore all projected landmarks \(p(v)\) have distance at most \(r+\epsilon\) from the **same witness** \(w\). They lie in one simplex of \(D_s\). The projected path (with collapsed edges interpreted as zero chains) and the original edge have the same endpoints and are homologous relative to endpoints within that simplex.

As before, all expanded graph paths taken with the coefficients of \(z\) form a graph 1-cycle \(c\), a linear combination of basis cycles at the graph-chain level. Consider the subgraph formed by the expanded paths and all basis cycles. Every edge in this subgraph has its projected endpoints in a simplex of \(D_s\): for path edges use the preceding witness, and for basis-cycle edges use any vertex of that cycle as a witness, since all cycle vertices have distance at most \(M/2\) from it. Thus \(p\) induces a chain map on this subgraph into \(D_s\), and the projected chain identity is valid, including edges collapsed by \(p\). For each basis cycle, the same one witness works for all its projected vertices at scale \(M/2+\epsilon\), so its projected chain bounds inside a simplex of \(D_s\). Since \(z\) and the projected chain of \(c\) are homologous there, the class of \(z\) vanishes. This proves the indicated zero map.

A barcode interval born at \(b\ge0\) must die by \(\max\{b,M/2\}+\epsilon\); otherwise a class from its interval survives that inclusion, contradicting the zero-map theorem (equivalently take a scale just after \(b\) and pass to the finite filtration limit). All first bars of \(D\) therefore have lifetime at most \(M/2+\epsilon\). The argument also handles \(M=0\): no Rips first bars and every Dowker first bar of length at most \(\epsilon\).

Finally match every off-diagonal point of each diagram to a diagonal point. The maximum matching cost is no more than half the longest lifetime in the two diagrams, hence \(M/4+\epsilon/2\). Truncating both filtrations with finite terminal death cannot enlarge their lifetimes, so gives the same bound. For diagrams using actual infinite death for a class surviving an artificially truncated filtration, we do not assert that bound under that different convention. \(\square\)

No assumption about preservation of the genus was used, so the estimate answers (ii) even on examples for which (i) fails. Cycles of a small bottleneck-length cycle basis rather than the diameter or total graph length control the bound; long attached trees need not affect it.

## Source and priority audit

Both questions and finite shortest-path conventions were checked in the original preprint and journal version. The continuous metric-graph setting cited in the source is distinguished from its finite vertex metric. The standard homology of simplices, graph cycle-space bases and the diagonal cost of bottleneck matching are used, not claimed as new. Related results include Chowdhury–Mémoli's [functorial Dowker theorem and network stability](https://arxiv.org/abs/1608.05432), and the later [PL Dowker](https://arxiv.org/abs/2612.03919) work about stability under Hausdorff perturbation. Those statements concern changes within a Dowker filtration, rather than the cycle-basis Rips–Dowker comparison here.

As of 27 Dec 2026 UTC, title, arXiv identifier, precise question and conclusion searches found the source and related persistence work but no matching answer to these two questions. The public WRS research-paper and answer JSON indices (13,537 papers / 19,716 answers) were downloaded and searched for the source identifier and topic; TruReTuring's public detailed registry has a same-paper answer for its unrelated asynchronous-iteration section, not §1. Searches of other public research archives are bounded; no global priority or peer-review assertion is made.
