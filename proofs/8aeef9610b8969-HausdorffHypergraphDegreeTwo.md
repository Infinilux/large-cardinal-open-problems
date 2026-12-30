# The large-edge Hausdorff hypergraph exists on every infinite cardinal, with optimal degree two

## Source and precise result

Dominic van der Zypen, [Cardinality of fibers in a T_2-hypergraph with large edges, MathOverflow 501845](https://mathoverflow.net/questions/501845/cardinality-of-fibers-in-a-t-2-hypergraph-with-large-edges), 20 October 2025, asks for a hypergraph on an arbitrary infinite vertex set \(V\) satisfying:

- distinct vertices lie in a pair of disjoint hyperedges, one containing each vertex (the source's \(T_2\) property);
- every edge has cardinality \(|V|\);
- for every vertex \(v\), its incidence fiber \(E_v=\{e\in E:v\in e\}\) satisfies \(2^{|E_v|}<|V|\).

The posted answer of Jack Edward Tisdell (20 October 2025) establishes existence when \(|V|\) is a strong limit cardinal and leaves the arbitrary-cardinal case open. We give a construction on every infinite cardinal, even with all degrees equal to the least possible value, two.

**Theorem.** In ZFC, for every infinite vertex set of cardinality \(\kappa\), there is a linear \(T_2\) hypergraph with \(\kappa\) edges, each of size \(\kappa\), and every vertex in exactly two edges. In any \(T_2\) hypergraph all of whose edges have size \(\kappa>1\), every vertex must have degree at least two.

## Proof

Since \(\kappa\) is infinite, \(|\kappa\times\kappa|=\kappa\). Transfer the following hypergraph on \(\kappa\times\kappa\) to the prescribed vertex set by any bijection. For each \(a,b<\kappa\), take the row and column
\[
R_a=\{a\}\times\kappa,\qquad C_b=\kappa\times\{b\}.
\]
Let \(E=\{R_a:a<\kappa\}\cup\{C_b:b<\kappa\}\).

All these sets have size \(\kappa\). Distinct rows are disjoint, as are distinct columns; a row and a column intersect in exactly one vertex. Thus the hypergraph is linear (distinct edges meet in at most one point), and it has exactly \(\kappa+\kappa=\kappa\) distinct edges.

For two different vertices \((a,b)\ne(c,d)\), if \(a\ne c\), the disjoint rows \(R_a,R_c\) contain the respective vertices. Otherwise \(b\ne d\), and the disjoint columns \(C_b,C_d\) do so. This is precisely the requested \(T_2\) property.

The vertex \((a,b)\) belongs to exactly the row \(R_a\) and the column \(C_b\), so every incidence fiber has size two. Hence
\[
2^{|E_{(a,b)}|}=2^2=4<\kappa,
\]
regardless of any strong-limit assumption.

For optimality, every vertex is in at least one edge, since the \(T_2\) condition applied to it and a different vertex demands an edge containing it. If \(v\) belonged to only one edge \(e\), choose \(w\in e\setminus\{v\}\), possible because \(|e|=\kappa>1\). Any edge containing \(v\) is \(e\); any edge containing \(w\) intersects \(e\) at \(w\). The required disjoint pair therefore cannot exist. Thus degree at least two is necessary, and the construction attains that bound everywhere. \(\square\)

## Scope and priority

The source is a 2025 public question with a partial answer, not an assertion that the row-and-column construction itself is a novel incidence structure. This is the ordinary rectangular grid (equivalently, the incidence dual of the complete bipartite graph with two parts of size \(\kappa\)). Its use here answers the unrestricted-cardinal part left open by the posted strong-limit construction and also gives the optimal degree.

The source page was re-read on 2026-12-27; the only posted answer was the credited strong-limit result. Exact-number/title and mathematical-keyword public searches including Hexagon found no separate general solution; the direct LeftToSolve path returned 404, and the project main branch and WRS paper/answer indices had no matching result. These are limited checks of the source question rather than a claim of comprehensive novelty.

The direct Hexagon searches `501845`, `large edges hypergraph`, `T2 hypergraph`, and `Dominic van der Zypen` each returned zero matching works. This is an elementary application of a standard grid, not a claim of a new combinatorial structure.
