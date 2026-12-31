# A sharp definability consequence of the Kakeya realization

This is a supplement to the [hitting-family realization](PaperProof.md), not a second solution of Liang Yu's Problem 4.2.

**Theorem.** There is a fixed \(\Delta^0_3\) set
\[
 {\cal A}\subseteq \mathrm{Tr}\times\mathbb R^2
\]
where \(\mathrm{Tr}\) is the compact space of trees on \(\mathbb N\), such that every section \({\cal A}_T\) is a conull, comeager Borel Kakeya set and
\[
 \{T\in\mathrm{Tr}:{\cal A}_T\text{ contains a minimal Kakeya subset}\}
   =\mathrm{IF}.
\]
Here \(\mathrm{IF}\) is the set of trees with an infinite branch, which is \(\boldsymbol\Sigma^1_1\)-complete (Kechris, *Classical Descriptive Set Theory*, Theorem 27.1). Hence minimal-Kakeya-subset existence is already \(\boldsymbol\Sigma^1_1\)-complete on this explicitly described low-Borel-complexity parameter family. Moreover the space of marker codes of inclusion-minimal Kakeya subsets of each section is homeomorphic to \([T]\), the space of infinite branches of that tree. Thus every closed subset of Baire space occurs as such a minimal-subset space. The same construction works for the full-line convention including the vertical direction.

The reduction concerns **this explicit uniform family**, not a claimed classification of the complexity of all unrestricted Borel codes.

## 1. A countable hypergraph encoding

Use the fixed countable vertex set
\[
 W=\mathbb N^{<\mathbb N}\ \dot\cup\ \{e_i:i\in\mathbb N\},
\]
identified once and for all with \(\mathbb N\). For a tree \(T\subseteq\mathbb N^{<\mathbb N}\), put the following nonempty edges into a countable family:
\[
\begin{array}{ll}
 \{s\}&s\notin T,\\
 \{s,t\}&s,t\text{ incomparable under initial segment},\\
 \{s,e_j\}&s\in\mathbb N^{<\mathbb N},\ j\le |s|,\\
 E_k=\{e_i:i\ge k\}&k\in\mathbb N .
\end{array}
\]
The union of the edges is all of \(W\). Enumerate these edges as a fixed sequence of potential requirements: for the first line of the display use one entry for every \(s\), substituting the already present edge \(E_0\) if \(s\in T\). Thus, for each fixed pair of natural numbers \(k,n\), the statement \(n\in I_k(T)\) is clopen in the input tree \(T\), where \(I_k(T)\) is the \(k\)-th edge through the fixed identification.

A subset \(M\subseteq W\) is called independent if it includes no entire edge. By complementation, inclusion-maximal independent sets are exactly the complements of inclusion-minimal hitting sets.

If \(M\) were maximal and its node part \(M\cap\mathbb N^{<\mathbb N}\) finite, then the tail-edge requirements would give infinitely many dummy vertices \(e_i\notin M\). Only finitely many of these are blocked by the finitely many chosen nodes (each chosen node blocks the dummy indices through its length). Pick an omitted \(e_i\) not blocked and adjoin it to \(M\). This still avoids every tail edge (the omitted dummy indices remain unbounded), changes no singleton or incomparable-node relation, and completes none of the edges \(\{s,e_j\}\). It contradicts maximality. Thus every maximal independent set has infinitely many nodes. Its nodes must belong to \(T\) and are pairwise comparable; they have unbounded lengths, so their union is an infinite branch of \(T\).

An infinite chain of nodes blocks **every** dummy vertex, since its lengths are unbounded. So the maximal \(M\) contains no dummy vertices. If \(f\) is the branch determined by its nodes, every omitted prefix of \(f\) could be adjoined, because it is in \(T\), compatible with every chosen node, and no dummy is present. Maximality forces all such prefixes to be included. Conversely, if \(f\in[T]\), take \(M=\{f\upharpoonright i:i\in\mathbb N\}\) with no dummy vertices. It is independent. Any node outside \(M\) is incomparable with some member of this branch (or outside \(T\)), and each dummy \(e_i\) is blocked by \(f\upharpoonright i\). Hence \(M\) is maximal. This proves
\[
 T\in\mathrm{IF}\quad\Longleftrightarrow\quad (I_k(T))_{k\in\mathbb N}
   \text{ has an inclusion-minimal hitting set}.
\]
More precisely the correspondence \(f\mapsto W\setminus\{f\upharpoonright i:i\in\mathbb N\}\) is a homeomorphism between \([T]\) (as a closed subspace of \(\mathbb N^\mathbb N\)) and the space of minimal hitting sets (in \(2^W\)). Continuity follows because the membership of a single node depends on a finite prefix, and dummy membership is constant. Inverse continuity follows because knowing that a particular node of length \(i\) is in the independent complement determines the branch's prefix of length \(i\). Every closed subset of Baire space is the branch space of a tree. The hitting-set problem for general countable families is analytic in this representation: minimality of \(J\) is the Borel condition of hitting every edge and, for each \(n\in J\), having some edge \(I_k\) with \(J\cap I_k=\{n\}\). The reduction above supplies hardness as well.

## 2. Uniformizing the geometric countable construction

For clarity we verify that the realization of [PaperProof, Theorem 1](PaperProof.md) can be taken uniform at the asserted Borel level. Fix an infinite algebraically independent sequence \((\tau_i)_{i\in\mathbb N}\) of real numbers over \(\mathbb Q\). At every operation using a fresh transcendental choose the **next unused member** of this fixed sequence. At an operation requiring an additional fresh intercept use the next unused member once more. The current field is always exactly \(\mathbb Q(\tau_0,\ldots,\tau_{d-1})\) for some finite counter \(d\); all intermediate rational expressions and witness coordinates belong to it. Algebraic independence guarantees the required transcendence over this field. The field update adds only finitely many parameters at each finite stage.

For each such finite initial-segment field fix once and for all an enumeration by rational expressions in its generators with nonzero denominators. At snapshot \(j\), the field enumeration is thus determined by the counter \(d_j\). The finite list of currently selected forced slopes is given by the finite history. The countable set of excluded slopes at that snapshot is the fixed naturals together with that finite list.

Use fixed lists of all **potential** pairs \((k,n)\in\mathbb N^2\) when scheduling optional lines; at service time skip the pair if \(n\notin I_k(T)\). In particular, the listing itself never requires finding a next member of an input-dependent set. When testing whether \(L(a,b)\) is an allowed optional line in the forbidding operation, its possible natural indices \(a=k,b=n+1\) are fixed by the parameters of that operation; thereafter only the single membership condition \(n\in I_k(T)\) is needed. Whether it is among the already selected forced lines is a check of a finite list. All other comparisons (including whether an intersection is already covered) are comparisons of the fixed countably many real constants and rational expressions determined by that finite state. If the vertical variant is used, its additional requirements are listed via the same snapshot field enumeration.

The dovetailing stage described in PaperProof takes a predetermined finite number of initial entries from each earlier snapshot. The finite stage history, viewed as a value in a countable **discrete** set of possible histories, is consequently locally constant as a function of \(T\): follow the finitely many membership queries actually made in that history, and agree with their answers on a clopen neighborhood of \(T\). All non-input choices are fixed in advance. Induction on the finite stages proves the assertion.

Since \(\mathrm{Tr}\) is compact, each fixed finite stage takes only finitely many values. Equivalently, the finitely many clopen parameter pieces at that stage carry fixed finite lists of selected slopes, selected forced lines, and witnesses.

The construction and exact line classification in PaperProof apply to every input tree separately under these fixed choices. Denote by \(S_T\) the selected slopes and by \(B_{0,T}\subseteq A_T\) the resulting sets.

## 3. The joint descriptive complexity

In \(\mathrm{Tr}\times\mathbb R^2\), the relation of belonging to the vertical axis, a fixed natural-slope origin line, or any origin line whose slope has been selected during a finite stage is \(F_\sigma\). Indeed the first two collections are countable unions of closed sets, and at each finite stage the last collection is a finite union of products of clopen parameter pieces with closed lines. Taking the union over stages preserves \(F_\sigma\).

Therefore the relation of belonging to the default origin-line part \(D_T\) is \(G_\delta\): take the complement of this excluded-lines relation and adjoin the closed origin section \(\mathrm{Tr}\times\{(0,0)\}\). This is exactly the default part of the construction.

The corresponding relation for membership in some forced line is \(F_\sigma\), by the same finite-clopen-pieces argument, and membership in an optional line is also \(F_\sigma\), since it is the countable union
\[
 \bigcup_{k,n}
   \bigl(\{T:n\in I_k(T)\}\times L(k,n+1)\bigr).
\]
Each rectangle here is closed. Thus the union relation \({\cal A}\) defining \(A_T\), and the relation defining \(B_{0,T}\), are both \(\Delta^0_3\). For the vertical convention the common closed rectangle \(\mathrm{Tr}\times\{(1,y):y\in\mathbb R\}\) is simply added.

Every section satisfies the exact correspondence of PaperProof: its Kakeya subsets are \(B_{0,T}\cup\{p_n:n\in J\}\) with \(J\) hitting all the \(I_k(T)\). Minimality under arbitrary subset inclusion is equivalent to minimality of \(J\) because every Kakeya subset contains exactly the same mandatory base \(B_{0,T}\) and the marker points are pairwise distinct and outside the base. By Section 1 this existence condition holds exactly for \(T\in\mathrm{IF}\). The asserted analytic completeness follows, as does the homeomorphic description of the entire minimal-subset space when a subset is identified by its marker code.

In particular there is no Borel map on the relative standard Borel structure of \(\mathrm{IF}\) into \(2^{\mathbb N}\) selecting such a minimal marker code for every ill-founded input tree. Any Borel-measurable map from a subspace into Cantor space extends to a Borel map from the whole ambient space, by extending each coordinate's Borel inverse image. Applying such an extension to the Borel hitting-and-minimality test would decide membership in \(\mathrm{IF}\) by a Borel condition, contradiction. This statement is about relative Borel measurability on the analytic domain \(\mathrm{IF}\), not an assumption that this domain is itself Borel.

In fact all Kakeya subsets in these particular sections are themselves \(\Delta^0_3\): any collection of the countably many isolated-axis markers is an \(F_\sigma\) set of points, and is united with the fixed \(\Delta^0_3\) mandatory base. Hence the same completeness persists if only **Borel** minimal subsets are allowed.

This gives a non-Borel decision phenomenon in a uniform family of extremely regular full-line Kakeya sets, independent of the original counterexample to minimality. It is a consequence of the same realization argument, not an additional independently counted research question.