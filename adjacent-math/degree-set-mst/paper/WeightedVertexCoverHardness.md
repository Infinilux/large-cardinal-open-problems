# Weighted Set of Degrees MST is W[1]-hard for vertex cover number

**Source.** N. Bojikian, A. Firbas, R. Ganian, H. P. Hoang, K. Szilágyi, *Not All Degree Constraints Are Created Equal when Computing Spanning Trees*, IPEC 2026 [DOI 10.4230/LIPIcs.IPEC.2026.12](https://doi.org/10.4230/LIPIcs.IPEC.2026.12), [arXiv:2608.25530v1 §7](https://arxiv.org/html/2608.25530v1#S7). The authors ask whether their fixed-parameter algorithm for unweighted Set of Degrees MST parameterized by vertex cover extends to the weighted case. We give a parameter-preserving W[1]-hardness reduction, even with nonnegative polynomially bounded costs and with all vertices outside the cover constrained to degree one.

## 1. Labels and assignment gadget

Reduce from Multicolored Clique with k≥2 colors. Number its m vertices from 1 to m and give vertex v with index a the positive integer label x_v=B a+a², where B>2m², e.g. B=2m²+1. All unordered pair sums of labels uniquely determine their unordered pair: equality gives equality of index sums and index-square sums by comparing quotient and remainder on division by B, and these determine the unordered indices. Let N=max_v x_v (O(m³)), d=k−1 and M=dN+1.

Create centers V_i and Z_i for each color i, and E_{ij}=E_{ji} for each unordered color pair i<j. Every other vertex constructed initially will have two possible neighbors among the centers and must be assigned to exactly one neighbor.

For each ordered pair i→j (i≠j) add N fresh vertices adjacent to V_i and E_{ij}. Number them s=1,...,N. Assigning vertex s to E_{ij} has cost M(2s−1) and assigning it to V_i has cost zero. If t_{ij} vertices are assigned to E_{ij}, the minimum cost for that choice of number is M t_{ij}² (sum of the t_{ij} smallest odd integers), and it is attainable.

For each i add MN² further fresh vertices adjacent to V_i and Z_i. Assigning one to V_i costs d; assigning to Z_i costs zero. Let y_i be the number assigned to V_i.

The allowed assignment degrees at the centers are:
* Z_i: multiples of M from 0 to MN².
* V_i: values dN−d x_v+M(N²−x_v²) for vertices v in color i.
* E_{ij}: values x_u+x_v for every original edge uv between colors i and j.

If a color class is empty or a pair has no edge, the Multicolored Clique instance is immediately negative and can be mapped to a fixed negative instance.

## 2. Degree conditions and exact cost

The assignment degree of Z_i is MN²−y_i, so y_i is a multiple of M. The degree of V_i is dN−Σ_{j≠i}t_{ij}+y_i. The first term dN−Σ t_{ij} belongs to [0,dN], an interval of length M−1. By uniqueness of residue in this interval, the allowed degree fixes some x_v=x_i from color i, with
```
Σ_{j≠i} t_{ij}=d x_i,   y_i=M(N²−x_i²).
```
For that color's ordered-pair gadgets and its V_i/Z_i gadget together, the total cost is at least
```
M Σ_{j≠i} t_{ij}² + d y_i
= M [dN² + Σ_{j≠i}(t_{ij}−x_i)²],
```
using the sum equality. Over all k colors the lower bound is kMdN², and a cost no greater than this budget forces t_{ij}=x_i simultaneously for all ordered pairs. Consequently the degree of E_{ij} is t_{ij}+t_{ji}=x_i+x_j. Its allowed list and the unique unordered-pair sums property imply that the chosen vertices from colors i,j are adjacent. Thus the chosen vertices form a multicolored clique.

Conversely given a multicolored clique, set t_{ij}=x_i and choose the t_{ij} cheapest E_{ij}-assignments in each ordered group; set y_i=M(N²−x_i²), arbitrarily choosing that many of the V_i/Z_i vertices for V_i. All degrees are allowed, and the budget kMdN² is achieved exactly.

## 3. Turn the assignment into a spanning tree

Add a root r adjacent by zero-weight edges to every center, with exact required degree equal to the number of centers. At each center shift every earlier allowed assignment degree by +1 (the incident edge to r), and require all other vertices to have tree-degree exactly 1. The root's full degree forces all root-star edges. Every assignment of each remaining vertex to one of its two centers gives a spanning tree (the root star plus pendant vertices); conversely every permissible spanning tree has exactly this structure. Thus a tree of cost at most the stated budget exists iff the original graph has a multicolored clique. All degree constraints match the original Set of Degrees MST definition.

The centers and root form a vertex cover of size 1+2k+binom(k,2). The gadget sizes are polynomial in m,k (N=O(m³), M=O(km³), MN²=O(km⁹)); edge weights, budgets and explicit degree lists are polynomially bounded and constructible. Thus this is an FPT reduction, proving W[1]-hardness parameterized by vertex cover. If strictly positive weights are desired, add 1 to every edge weight and shift the budget by |V|−1, since every spanning tree has |V|−1 edges. The original permits integer weights already.

The unweighted FPT result (Theorem 3) and FPT for vertex cover plus maximum degree-list cardinality (Proposition 34) are unaffected: our construction really uses unequal costs and possibly many allowed degrees at a center. The assignment portion also establishes the corresponding costed generalized bipartite matching obstruction with all large-side degrees exactly one.

## Source and prior-work audit

The explicit §7 weighted question, original definitions, current arXiv/official IPEC versions and actual WRS (13,350 records), IIS, aiXiv, Hexagon, Transoperability, TruReTuring and ordinary author/topic searches were checked on 2026-12-27. No matching weighted vertex-cover reduction was found. Prior generalized factor papers with edge capacities/multiplicities are not identical to the cost-minimization formulation. We do not claim absolute priority or unconditional FPT≠W[1]; this is a candidate paper proof pending external review.