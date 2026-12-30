# Representative spanning trees of maps are strongly NP-hard

**Candidate answer to Question 6, CCCG 2025 Open Problems, p.375**, presented by Arash Rafiey, [*Spanning Trees of Maps*](https://cccg-wads-2025.eecs.yorku.ca/CCCG_2025_Open_Problems.pdf#page=5). The original permits arbitrary line-segment subdivisions of a rectangle into connected regions and defines adjacency by a shared boundary point. We give a polynomial reduction even when all nonempty regions share one boundary point and contain at most two special points. In the standard exact-real arithmetic formulation of geometric optimization the threshold version is NP-complete; for the bit model, the strong hardness result does not rely on deciding a sum of square roots membership in NP.

## 1. Points from a set-cover instance

Let S_1,...,S_m cover a universe {1,...,n} with n≥1, and consider the threshold 1≤k≤m. We can assume all elements belong to some set and m≥1. Take M=m+1, ε=1/(10mn). For each j construct a singleton group with sole point b_j=(Mj,0). For each element e, construct a group whose possible representatives are
p_{ej}=(Mj,1+εe),  j with e∈S_j.
Call coordinate Mj site j. All groups are distinct; their candidate points are distinct. The intended graph is complete between different groups, with Euclidean edge weights.

If a cover with at most k sets exists, choose each element's representative at a covering site. Build a tree by connecting the m backbone points in their horizontal order, total (m−1)M. At each occupied site join the chosen element points in increasing height starting from the backbone point at that site. Those vertical chains together cost at most k(1+εn)≤k+1/10. The tree weight is therefore below
T=(m−1)M+k+1/2.

Conversely take any representative spanning tree of weight ≤T. Partition its vertices by site (all sites are nonempty because of the backbone points). The tree uses at least m−1 cross-site edges, each of length at least M. If it uses at least m, its weight is at least mM>T since k≤m. Hence exactly m−1 cross-site edges occur. Tree edges within each site must then form a connected tree on the selected vertices of that site: the sum of within-site edges equals the vertex count minus m and in each site acyclicity bounds its edges by its own vertex count minus one. Therefore any occupied site with an element point must have an internal path from height 0 to height≥1, contributing at least 1 of within-site length. If q sites have chosen elements, total weight is at least (m−1)M+q. The bound T forces q≤k; those q sets form a cover.

Vertex Cover is already NP-hard in the special set-cover representation having each element (an input edge) in exactly two sets (its endpoints). Thus we may require at most two candidate points per group, plus singleton backbone groups.

## 2. Realize these groups as regions of one polygonal map

Let O=(-2M,-1). Define backbone region j as the closed triangle with vertices O, (Mj+1,0), and (Mj+1,1/(2M)). Its special point b_j lies strictly inside: the slope from O to b_j is 1/[M(j+2)], strictly between
1/[M(j+2)+1] and (1+1/(2M))/[M(j+2)+1].
The backbone triangle cones have pairwise disjoint interiors. For consecutive j, the upper slope of j+1 is strictly below the lower slope of j because
(M(j+2)+1)/(2M)<M for j≤m−1 and M=m+1. Consequently they meet only at O.

For element e write y_e=1+εe and η=ε/4. Take the rectangle [-M,Mm+1]×[y_e−η,y_e+η] together with the triangle with vertices O, (−M,y_e−η), (−M,y_e+η), attached along its left vertical edge. This union is a connected polygonal region. The points p_{ej} lie strictly inside its rectangle. The rectangles for different elements have disjoint interiors and so do their triangular fans (at x=−M the y-intervals are disjoint and angular order from O is strict). They meet the backbone triangles only at O: the latter lie at y≤1/(2M), and the element fans have slopes greater than 2/M compared with backbone slopes below 1/M.

All constructed polygons fit in the rectangle [-2M−1,Mm+2]×[−2,3]. Use their boundaries and the ambient rectangle as the collection of line segments. Subdivide the remaining complement, if needed, into its finitely many connected polygonal cells and place no special points there. This creates a map in the original sense. All nonempty regions share the boundary point O; hence every cross-group edge required by Section 1 exists, and no absence of an edge within a group matters because a representative tree selects only one point from it. All regions are connected and their special points lie in their interiors.

All coordinates have common denominator dividing a polynomially bounded integer (e.g. 40mnM), and absolute values polynomial in m,n. Scaling by this denominator gives integer-coordinate instances, with threshold scaled by the same factor. The strict gap remains. Thus the reduction is polynomial and proves strong NP-hardness, even with at most two special points per nonempty region.

## 3. Exact arithmetic and scope

A proposed solution is a list of one point per nonempty region and a tree on them. In the usual exact real-arithmetic model allowing Euclidean weight computation and comparison, verification is polynomial, giving NP-completeness of the decision version in that model. In the ordinary bit model a rational-coordinate tree weight is a sum of square roots, so the direct upper bound is NP with a square-root-sum comparison oracle (and PSPACE via real algebraic feasibility). We do not assert unproved general membership of the exact irrational threshold problem in classical NP. The lower bound avoids that difficulty by its rational strict gap, and settles the intended algorithmic hardness of the optimization problem. No claim is made for the paper's special unit-square case where a PTAS is known.

## Sources and priority

The official CCCG 2025 paper p.375 gives the map definition, including point-contact adjacency and possibly empty special-point sets. Earlier generalized minimum spanning tree results include unrestricted complete-graph or other neighborhood/region models, e.g. Feremans–Grigoriev–Sitters (2006); the 2025 Mirzanezhad–Rafiey grid result is a different restricted setting, cited by the problem itself. This proof gives the reduction under the actual map constraint. Actual WRS paper/answer indexes (same-session Q5 result only), IIS, TR, Luminary, Transoperability/Omega full-index and targeted author/title/phrase searches did not reveal a corresponding Q6 answer. External review and global priority remain unconfirmed.
