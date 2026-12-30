# Acyclic orientations with prescribed indegree parity on C₃ □ C_q

**Candidate resolution of the small-torus case explicitly asked by Gravier–Petiteau–Sivignon, [arXiv:2603.09475v1, §6, p.37](https://arxiv.org/pdf/2603.09475#page=37).** We give an exact classification for every q≥3, including the exceptional configurations on C₃□C₃. This does not address the general recognition-complexity problem or arbitrary Cartesian products.

Let T be the vertices required to have odd indegree and W=V\T. Write vertices ij with column i modulo q and row j modulo 3, each column inducing a triangle and corresponding rows joined along neighboring columns. 

**Theorem.** An acyclic orientation with these parities exists if and only if |T| is even, |W|≥2, and it is not the case that q=3 and W consists of a whole single row or column (six exceptional triples).

The first two conditions are exactly the source's parity-source-sink conditions for this 4-regular graph: total indegree 6q is even; an acyclic orientation requires a source and a distinct sink, both even-indegree vertices.

We use source Theorem 1.2 (attributed there to Király–Kisfaludi-Bak), the dual-critical characterization: if a graph has an ordering with even indegree at the first vertex and odd indegree at every subsequent vertex, it admits a prescribed-parity acyclic orientation for every target set with the correct total parity. Orders orient all edges from earlier to later vertices.

## Inserting two columns

Suppose A,B are neighboring full columns and every vertex of A precedes every vertex of B in an order. Insert full columns X,Y between these, replacing A_j B_j by A_j X_j Y_j B_j. Insert the six vertices in order X₀,Y₀,Y₁,X₁,X₂,Y₂ between all A and all B. Their earlier-neighbor counts are 1,1,1,3,3,3. Old earlier-neighbor counts are unchanged. A is fully earlier than X, and Y fully earlier than B, so insertion can be repeated. This preserves any prescribed odd/even pattern on old vertices and gives all new vertices odd. It also works in a graph with deleted vertices, provided the two columns used are complete.

## Even q

Delete any chosen w∈W; rename it 00 by symmetry. For q=4 the remaining graph has the dual-critical order

    01 02 11 10 12 20 31 21 22 32 30
    earlier-neighbor counts: 0 1 1 1 3 1 1 3 3 3 3.

Column 1 is fully earlier than column 2. The insertion lemma extends this to every even q≥4. Place the deleted vertex first; toggle the remaining parity requirements at each of its four neighbors to account for its outgoing edges. The required total parity of the remaining graph is correct because four edges were removed and four parities toggled. Apply the dual-critical theorem to the remaining graph and prepend w.

## Odd q: two nonadjacent even vertices

Here |W| is odd, hence at least three. If it contains nonadjacent vertices, place two of these first and apply the same deletion argument (now removing eight edges and toggling along them, including possible cancellation at common neighbors). It suffices to show the residual graph is dual-critical for every such pair.

Normalize the pair to 00 and La, with a=0 or 1 by row permutation; by reversing the cycle arrange L odd, R=q−L even. Thus L≥1 and R≥2; if L=1 nonadjacency forces a=1. Reduce L to 1 or 3, R to 2 or 4, according as they equal their minimal possible lengths or exceed them. The following six orders exhaust those base cases (the displayed earlier-neighbor counts also verify the dual-critical property directly):

    (L,R,a)=(1,2,1): 01 02 12 10 20 22 21
    counts: 0111133
    (1,4,1): 01 02 12 10 20 21 22 30 41 31 32 42 40
    counts: 0111113113333
    (3,2,0): 01 02 11 10 12 20 41 31 21 22 40 42 32
    counts: 0111311133133
    (3,2,1): 01 02 11 10 12 20 30 32 22 21 40 42 41
    counts: 0111311133133
    (3,4,0): 01 02 11 10 12 21 31 32 22 20 41 40 42 50 61 51 52 62 60
    counts: 0111311133113113333
    (3,4,1): 01 02 11 10 12 20 30 32 22 21 40 41 42 50 61 51 52 62 60
    counts: 0111311133113113333

When L≥3, columns 1 and 2 are full and the former is entirely earlier; when R≥4, columns L+1 and L+2 are full and the former entirely earlier. These two edges lie in their respective arcs. Repeated insertions extend either arc independently by any even number, preserving the order on the other. Thus all odd q and every nonadjacent pair are covered, and the dual-critical theorem completes the case.

## Odd q: W is a clique

A clique in a Cartesian product of two cycles is contained in one factor layer, so |W|=3. For q≥5, normalize to W={00,01,02}. The q=5 order

    00 10 11 01 20 22 12 21 30 41 31 32 40 42 02
    counts: 011211331133334

has exactly the three required even vertices. Columns 2,3 are complete and 2 entirely precedes 3; insertion extends it to all odd q≥5.

For q=3, by symmetry any row or column triple is equivalent to W={00,01,02}. A proposed order must begin with a vertex whose prescribed residual indegree parity is even; each removal flips the residual parity required at every neighboring unremoved vertex. By row and column permutations the first three choices can be normalized to 00,10,11: initial choices {00,01,02}, next {10,20}, then {11,12}. The remaining possibilities are exhausted by this short tree, in which END means no legal vertex remains although the order is incomplete:

    01 -> 02 -> 12 -> END
              -> 22 -> 20 -> END
                    -> 21 -> END
    21 -> 20 -> END
       -> 22 -> 12 -> END
             -> 02 -> 01 -> END

For clarity, the tree enumerates all legal next vertices by the rule above, not arbitrary orders. Every terminal branch is shorter than the nine vertices. Thus no such orientation exists. All other W satisfying the two necessary conditions were covered earlier, proving the exact classification.

## Verification and provenance

The finite orders and the small obstruction tree were independently replayed by the earlier-neighbor-count rule; the extension to arbitrarily large q is the explicit mathematical insertion lemma, not unbounded enumeration. The known dual-critical theorem is credited. The original arXiv version and authors' earlier related (different) partial orientation paper (DOI 10.1016/j.dam.2026.03.013) were compared; WRS public research and answer indexes, IIS, Hexagon, Transoperability, aiXiv and keyword literature searches found no matching classification. This remains a candidate paper proof, not a guarantee of priority.
