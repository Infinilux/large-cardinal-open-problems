# Counterexamples to the proposed general Popoviciu upper bound for pentagons

**Candidate paper result.** Mabry–Nikonorov, [The Popoviciu problem for pentagons, Conjecture 1](https://arxiv.org/html/2612.31904v1#S3.SS2), propose an upper bound for every convex pentagon and every positive k. We disprove the inequality by an explicit strictly convex rational pentagon at k=10, and also show the failure for all sufficiently large k using a regular pentagon. This does not determine the true optimal constant C₂(k) or contradict the source's k=1 theorem.

## 1. Exact rational example

Take
     
    A=(3,−2), B=(2,0), C=(0,2), D=(−2,3), E=(0,0), k=10.

The five vertices are in strict counterclockwise convex position (the edge half-plane tests, or direct consecutive cross products for this simple pentagon, verify this), and the outer area has 2S=12 by the shoelace formula. Use the paper's points A₁=(A+10B)/11, B₁=(B+10C)/11, and cyclically. The five lines AB₁, BC₁, CD₁, DE₁, EA₁ have inward-oriented homogeneous linear forms L_i(x,y,z) with coefficients

    (−42,−31,64), (−16,−21,32), (19,−2,4), (53,52,−50), (2,23,0).

The consecutive line intersections as homogeneous triples, with positive denominators, are

    V₁=(176,160,193),
    V₂=(−20,672,431),
    V₃=(−54,581,547),
    V₄=(230,−20,223),
    V₅=(184,−16,113).

These can be verified by integer cross products. To check that they are the vertices of the intended inner pentagon, the matrix of evaluations L_i(V_j) is

    [   0  7592 19265 5232    0 ]
    [   0     0  6167 3876 1008 ]
    [3796     0     0 5302 3980 ]
    [7998 12334     0    0 3270 ]
    [4032 15416 13255    0    0 ].

The analogous homogeneous oriented determinants against the five outer edges (row i is the edge from the i-th to the (i+1)-st vertex) are

    [260 1092 1715 452 100]
    [100  420 1134 472 116]
    [276  400 1080 702 300]
    [848 1284 1000 650 520]
    [832 1976 1635 400 320].

All entries in the second matrix are positive, and the first matrix is nonnegative with exactly the consecutive line incidences zero. Thus the consecutive intersections form the strictly interior convex pentagon specified in the source. Applying the shoelace formula in the displayed order gives

    2s = 121472/83183 + 24668/235757 − 132550/121981
         + 0/25199 + 32256/21809
       = 2244216111658/1146582244099.
    
Consequently

    s/S = 1122108055829/6879493464594 > 4/25,

where the final inequality follows from cross multiplication (positive difference 534727537349).

The proposed upper bound M(10) is by source equation (7) the largest real root of
     
    P_10(x)=x³+(1147/121)x²−(21997/14641)x+1849/1771561.

Exact evaluation gives
     
    3025³ P_10(4/25)=205468829>0,
    3025² P_10'(4/25)=14712043>0.

For every x≥4/25 the second derivative 6x+2294/121 is strictly positive. Hence P_10 is positive and strictly increasing on that half-line and has no root there. In particular M(10)<4/25<s/S. This directly refutes Conjecture 1.

## 2. Regular pentagons disprove the proposed bound for all large k

For a unit-circumradius regular outer pentagon, as k→∞ each of the five inner lines tends to the corresponding diagonal (each division point tends to the next outer vertex). The consecutive diagonal intersections form the familiar central pentagon of the pentagram. The limiting intersections are transverse and their areas therefore vary continuously for sufficiently large k. By regular symmetry the limiting inner apothem is the distance of a diagonal from the center, cos(72°); the outer apothem is cos(36°). The limiting area ratio is

    (cos(72°)/cos(36°))² = (7−3√5)/2.

The paper's Lemma 3 gives lim_{k→∞} M(k)=(5√5−11)/2. The first limit exceeds the second by 9−4√5>0 (81>80). Consequently a fixed regular pentagon violates the proposed inequality for all sufficiently large finite k, independently of the exact rational example.

## Status

The rational calculation establishes the counterexample without any numerical estimate or reliance on the limiting argument. The source's arXiv record was checked (v1 only at the time of this investigation), along with actual WRS research/answer indexes, IIS, Transoperability and targeted public mathematical/AI-index searches: no matching pre-existing resolution was located. No claim of global priority or external review.
