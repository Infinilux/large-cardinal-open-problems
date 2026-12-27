# The list reaping number equals the reaping number

**Source.** MathOverflow [question 380336](https://mathoverflow.net/questions/380336/the-list-reaping-number), “The list reaping number?”, posted 4 January 2021. For a family $E\subseteq[\omega]^\omega$, a proper coloring is a function that is nonconstant on every $e\in E$. The question defines $\mathfrak r$ as the least size of a family for which no proper coloring with two colors exists, and $\mathfrak l$ as the least size of a family for which some assignment $(L_n)_{n\in\omega}$ of two-element color lists admits no proper coloring $f$ with $f(n)\in L_n$. It asks whether $\mathfrak l<\mathfrak r$ is consistent with ZFC.

**Theorem.** In ZFC, $\mathfrak l=\mathfrak r$. More generally, for every finite integer $k\geq2$, the minimum cardinality of an infinite-edge hypergraph on $\omega$ which is not $k$-list-colorable is $\mathfrak r$.

## 1. Reaping conventions

The question uses “nonconstant”, not merely the usual asymptotic splitting definition of $\mathfrak r$. The resulting cardinal is nevertheless the standard reaping number. Indeed, write $r_s$ for the least size of a family of infinite subsets of $\omega$ admitting no simultaneous splitter, where $S$ splits $e$ if both $e\cap S$ and $e\setminus S$ are infinite.

A two-coloring nonconstant on every member of a family is weaker than a simultaneous splitter, so a family admitting no proper two-coloring also admits no simultaneous splitter. Conversely, if $R$ is an unsplittable family, the family
\[
R'=\{e\setminus\{0,\ldots,m-1\}:e\in R,\ m\in\omega\}
\]
admits no proper two-coloring: a coloring induces a set $S$; some $e\in R$ has $e\cap S$ or $e\setminus S$ finite, so one of its tails in $R'$ is constant. Both definitions give uncountable cardinals, since any countable family can be split by choosing two fresh distinct points from each of its infinitely many repeated occurrences and assigning them opposite colors. Thus $|R'|\leq|R|\aleph_0=|R|$ for a minimal unsplittable family, and the two cardinals coincide.

## 2. Lower bound

Let $E\subseteq[\omega]^\omega$ have size strictly less than $\mathfrak r$, and fix any assignment of two-element lists $L_n=\{a_n,b_n\}$ with $a_n\neq b_n$ for every $n$. For each $e\in E$, set
\[
C_e=\bigcap_{n\in e}L_n.
\]
Only colors in $C_e$ are even candidates for a constant value on $e$. In particular $|C_e|\leq2$. For each $c\in C_e$, define
\[
P_{e,c}=\{n\in e:a_n=c\},\qquad
Q_{e,c}=\{n\in e:b_n=c\}.
\]
Since $c$ belongs to every list on $e$, $P_{e,c}$ and $Q_{e,c}$ partition $e$, and at least one of these two sets is infinite.

Collect all infinite sets among the sets $P_{e,c},Q_{e,c}$ in a family $\mathcal F\subseteq[\omega]^\omega$. There are at most $4|E|$ of them. This is strictly less than $\mathfrak r$, including when $E$ is finite, because $\mathfrak r$ is uncountable. By the defining property of $\mathfrak r$, there exists $h:\omega\to\{0,1\}$ nonconstant on every member of $\mathcal F$ (one may even choose a simultaneous splitter in the standard convention).

Choose the list coloring
\[
f(n)=\begin{cases}
a_n,&h(n)=0,\\
b_n,&h(n)=1.
\end{cases}
\]
Suppose for contradiction that $f$ is constant with value $c$ on some $e\in E$. Then $c\in C_e$. At least one of $P_{e,c},Q_{e,c}$ is infinite. If $P_{e,c}$ is infinite, the nonconstancy of $h$ on it yields an $n\in P_{e,c}$ with $h(n)=1$, hence $f(n)=b_n\neq a_n=c$. If $Q_{e,c}$ is infinite, analogously take $n\in Q_{e,c}$ with $h(n)=0$, giving $f(n)=a_n\neq b_n=c$. Both cases contradict constancy.

Thus every family of fewer than $\mathfrak r$ infinite edges is 2-list-colorable, proving $\mathfrak l\geq\mathfrak r$. Conversely, take a non-2-colorable family of size $\mathfrak r$ (using the finite-tail conversion in §1 if starting from the asymptotic definition) and assign every vertex the same list $\{0,1\}$. This family is not 2-list-colorable. Therefore $\mathfrak l\leq\mathfrak r$, and equality follows. $\square$

## 3. All finite list sizes

The same lower bound holds for any list size at least two: truncate every list to two elements and apply §2.

For the upper bound when all lists are the same finite $k$-element set ($k\geq2$), let $m$ be a positive integer with $2^m\geq k$. Fix a family $R\subseteq[\omega]^\omega$ of cardinality $\mathfrak r$ admitting no proper two-coloring. For every infinite $A\subseteq\omega$, let $R(A)$ be the image of $R$ by the increasing bijection $\omega\to A$; thus $R(A)\subseteq[A]^\omega$ has cardinality $\mathfrak r$ and admits no proper two-coloring on $A$.

Start with $R_0=\{\omega\}$ and recursively set
\[
R_{j+1}=\bigcup_{A\in R_j}R(A),\qquad 0\leq j<m.
\]
For $1\leq j\leq m$, the cardinality of $R_j$ is at most $\mathfrak r$ (finite products of an infinite cardinal with itself equal that cardinal). Given any coloring of $\omega$ into $k$ colors, encode each color by a distinct word of length $m$ in $\{0,1\}^m$. First choose $A_1\in R_1$ on which the first bit is constant. Inductively choose $A_{j+1}\in R(A_j)\subseteq R_{j+1}$ on which bit $j+1$ is constant, preserving all previously constant bits because $A_{j+1}\subseteq A_j$. At stage $m$, all bits, and thus the full color, are constant on $A_m\in R_m$.

This proves that $R_m$ is not $k$-colorable, hence not $k$-list-colorable. Together with the lower bound it proves the additional assertion.

## 4. The list-assignment-specific cardinal from the comments

The source comments also ask about the minimum cardinality $\mathfrak l_{\vec L}$ of an infinite-edge family obstructed by a *fixed* list assignment $\vec L=(L_n)_{n\in\omega}$. There need not be any such family at all. In fact, whenever all lists have the same finite size $k\geq2$, there is a complete dichotomy:

- If some list occurs infinitely often, then $\mathfrak l_{\vec L}=\mathfrak r$.
- If every individual list occurs only finitely often, the assignment admits a finite-to-one list coloring, which is proper on **every** infinite subset of $\omega$. No obstructed family exists.

For the first assertion let $A=\{n:L_n=L\}$ be infinite for one fixed $k$-element list $L$. Transfer the non-$k$-colorable family of size $\mathfrak r$ from §3 to $A$ by its increasing enumeration; on those vertices every list is $L$, so the transferred family is obstructed. The lower bound from §2 holds for every assignment and gives equality.

For the second assertion, the set of all colors $\bigcup_n L_n$ is finite or countably infinite. Enumerate it without repetitions as $c_0,c_1,\ldots$ (stopping if finite). Define $f(n)$ to be the member of $L_n$ with greatest enumeration index. If $f(n)=c_j$, then $L_n\subseteq\{c_0,\ldots,c_j\}$, so there are only finitely many possible list values for these $n$. Each of those list values occurs only finitely often by hypothesis; hence $f^{-1}(\{c_j\})$ is finite. This proves the finite-to-one property and thus excludes monochromatic infinite edges.

In particular, the guess in the comments that a nonempty intersection of all lists suffices to force $\mathfrak l_{\vec L}=\mathfrak r$ is not correct: take $L_n=\{c,d_n\}$ with all $d_n$ distinct and different from $c$. Conversely the three-list cyclic assignment in those comments has a list repeating infinitely often and therefore gives $\mathfrak r$ even though its global list intersection is empty.

## Source audit

The source uses infinite hyperedges and actual nonconstancy. As of 27 December 2026, the original MathOverflow post has no answers. The comments include a partial finite-range-list argument and the fixed-assignment question answered in §4, as well as a suggested lower bound and the finite $K_{3,3}$ analogy; they do not provide the proof for arbitrary list assignments. The [Left to Solve record](https://lefttosolve.com/p/mo-380336) explicitly flags its earlier Lean submission as a proof of a **mis-stated version** about finite $K_{3,3}$, and says that it does not solve this problem. Searches for the source ID/title and list reaping/equality keywords in the project, WRS paper and answer catalogs, public Hexagon/aixiv/ProbXiv/IsItSolved indices and general literature did not find a correct solution to the stated problem. This limited search is not a guarantee of priority. This is a paper proof, not a claim of Lean formalization.

Independent onsite Hexagon searches on 2026-12-27 for `list reaping number`, `380336`, `reaping number`, `list reaping`, and `infinite hypergraph list coloring` returned no works. The original question's exact infinite-edge, nonconstancy definitions were checked directly. This is a complete candidate proof, pending independent human review.
