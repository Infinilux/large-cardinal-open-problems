# The one-dimensional Tverberg graph connectivity threshold

**Source.** Oliveros–Roldán–Soberón–Torres, *Tverberg Partition Graphs*, [arXiv:2310.08563v1, Conjecture 2](https://arxiv.org/html/2310.08563v1#S3), SIAM J. Discrete Math. 2025. The conjecture asks for a dimension-dependent additive constant k(d) guaranteeing connectivity above the Tverberg number, explicitly stating k(1)=1. We prove this one-dimensional assertion and its sharpness for r≥3. The d≥2 uniform question remains open here.

Let x_1<…<x_n be the points on the real line and r≥2. A Tverberg partition is a partition into r nonempty parts whose closed convex hull intervals share a point.

## 1. The case n≥2r+1

For each r≤s≤n−r let C_s be the set of partitions all of whose r parts meet both sides of the gap (x_s,x_{s+1}). Each C_s induces a connected subgraph.

Indeed consider colored versions of partitions. Surjective r-colorings of a set of m>r elements are connected by single-element changes which preserve surjectivity. To prove this, adjust the multiplicities to those of the target coloring by moving elements from colors in surplus to colors in deficit. Each such source retains at least one element. With fixed desired multiplicities, transpositions of elements suffice to reach the target. A transposition between colors A and B is performed by two moves if either color has multiplicity at least two. If both have multiplicity one, use a different color C with multiplicity at least two: temporarily send a C-element z to A, move the A-element to B, move the original B-element to A, send z back to C. All intermediate colorings are surjective. For r=2 with both colors singleton there would be m=2, excluded.

If both sides of the gap have >r elements we can therefore change both colorings independently while retaining a point of every color on both sides. If one side has exactly r elements, normalize the unnamed parts by its one point per color, and change the opposite side, which has >r elements. This proves connectivity of C_s for unlabeled partitions.

For successive gaps with indices s,s+1 in the range, C_s and C_{s+1} intersect: put one point of every color among the first s points, one of every color among the last n−s−1 points, and distribute the remaining points arbitrarily. Thus the union of the C_s is connected.

Now every Tverberg partition whose common intersection is a nondegenerate interval lies in some C_s, by choosing a gap contained in that intersection. A degenerate common intersection singleton {x_i} forces a singleton part {x_i}: the common left and right endpoints both equal x_i and must come from the unique part containing x_i. Every other part has points strictly to both sides of x_i. Since n−1>2(r−1), some other part has an extra point on one side. Move this extra point into the singleton, leaving both sides represented in the donor. The intersection now includes a positive-length interval extending from x_i toward the moved point. Hence every vertex connects to the above connected union.

## 2. The threshold n=2r

A nonsingleton Tverberg partition must consist of r pairs; each pair consists of one point among the first r and one among the last r (each pair straddles any gap contained in the common interval, so that gap must be the central gap).

All such matchings are connected. Fix the pair containing x_r as a pivot. Move its right partner b to any other pair {a',b'}, leaving singleton x_r and a triple. The resulting hulls all still contain x_r. Move b' from the triple into the singleton; this exchanges the two right partners and keeps a Tverberg partition. Pivot transpositions generate arbitrary matchings. 

For any singleton Tverberg partition the singleton must be x_r or x_{r+1}, since the other r−1 parts require one point on either side. They consist of r−2 pairs and a triple with an extra point on one side. Move that extra point into the singleton; this makes a nonsingleton matching as above. Thus the graph is connected for n=2r.

## 3. Sharpness

The one-dimensional Tverberg number is 2r−1. At n=2r−1 every Tverberg partition has a singleton at the median x_r, and all other parts pair the first r−1 points with the last r−1. For r≥3 there are (r−1)!>1 such partitions. No move is possible: moving the singleton empties its part; moving a point from any pair either destroys its hull's containment of the fixed median or, if the recipient is the singleton, creates two intervals lying strictly on opposite sides of the median. Hence all these vertices are isolated. For r=2 the unique minimum-size partition is trivially connected. This proves the sharp universal additive threshold one in dimension one for families allowing r≥3.

## Source and boundaries

The source explicitly includes k(1)=1 in Conjecture 2. The general higher-dimensional constant is not determined here. Searches of the source, author publications, exact one-dimensional Tverberg connectivity terminology, and public answer indexes for this paper found no direct earlier proof of this clause in the bounded audit; the source's existing general large-n and Radon (r=2) connectivity results are credited and not counted again. Candidate proof pending external review.
