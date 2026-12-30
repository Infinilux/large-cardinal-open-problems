# Sublinear defect in the triangular-lattice hexagon

**Earlier solution found in source-index audit:** Zixuan He, [WRS-P007615-v1, 12 December 2026](https://worldresearchstate.com/research/papers/WRS-P007615/v/1/), addresses the same Q10.3 with an O(n^{5/6}) bound. Accordingly we retain the independent proof below but exclude the original question from new-result counts.

**Affirmative answer to Question 10.3** of É. Roldán, [*The Sophie Taeuber-Arp Problem: Partitioning Hexagons into Non-Congruent Convex Polyiamonds*](https://arxiv.org/pdf/2612.12915#page=35).

Let \(S_\triangle(n)\) denote the minimum difference between the largest and smallest areas in a partition of the regular triangular-lattice hexagon of side \(n\) into at least two pairwise noncongruent geometrically convex polyiamonds; area is measured in unit triangles.

**Theorem.** For every sufficiently large positive integer \(n\),
\[
S_\triangle(n)\le 428 n^{5/6}.
\]
In particular \(S_\triangle(n)=O(n^{5/6})=o(n)\), settling Question 10.3. We do not settle the perfect-partition or universally bounded-defect questions.

The construction adapts the strip-partition idea of Garrison, Seiler and Semchankau, [*New Upper bounds on the Mondrian Art Problem*](https://arxiv.org/pdf/2609.01998), from a square to three rhombi. The key additional feature is to use globally disjoint ranges of widths, so the pieces remain noncongruent across the three different rhombi. We provide all the needed integer subset-sum details below.

## 1. Interval subset sums

For positive integers \(m>\ell\) and \(1\le j\le2\ell+1\), the sums of \(j\) distinct members of
\[
\{m-\ell,m-\ell+1,\ldots,m+\ell\}
\]
are all the integers between
\[
jm-j\ell+j(j-1)/2
\quad\text{and}\quad
jm+j\ell-j(j-1)/2.
\]
Indeed write the chosen members in increasing order as
\(m-\ell+(i-1)+b_i\) with
\(0\le b_1\le\cdots\le b_j\le2\ell+1-j\).
Every integer between zero and \(j(2\ell+1-j)\) is the sum of such \(b_i\): divide it by \(j\), take all \(b_i\) equal to the quotient except the last remainder-many, which are one larger. At the maximum the remainder is zero. This proves the interval claim.

Consequently, to express an integer \(N\) as a sum of distinct integers from the interval, it suffices to choose \(j\) to be a nearest integer to \(N/m\), with
\[
1\le j\le2\ell+1,\qquad
j\ell-j(j-1)/2\ge m/2 .
\tag{1}
\]
Indeed the distance of \(N\) from \(jm\) is at most \(m/2\).

## 2. Three disjoint width ranges

Split the regular hexagon along three alternate radii from its center to its vertices. The three resulting pieces are rhombi of side \(n\), each an \(n\times n\) lattice parallelogram with 60-degree acute angle. Work in the natural lattice coordinates of each rhombus, independently of its orientation in the plane.

Let \(C\in\{5/2,9/2,13/2\}\), one value for each rhombus. Choose
\[
m_C=\lfloor C\sqrt n\rfloor,\qquad
\ell_C=\lfloor0.49\sqrt n\rfloor .
\]
For large \(n\), \(m_C>\ell_C\). The corresponding integer intervals are respectively contained in the disjoint real intervals
\[
[2\sqrt n,3\sqrt n],\quad
[4\sqrt n,5\sqrt n],\quad
[6\sqrt n,7\sqrt n].
\]
They can each express \(n\) as a sum of distinct widths. To apply (1) with \(N=n\) and \(j_C\) nearest to \(n/m_C\), observe
\[
j_C=C^{-1}\sqrt n+O(1),\qquad
j_C\ell_C-\frac{j_C(j_C-1)}2
=\left(\frac{0.49}{C}-\frac1{2C^2}\right)n+O(\sqrt n).
\]
The coefficient is positive for all three values of \(C\), and \(C^{-1}<0.98\) gives \(j_C\le2\ell_C+1\) for sufficiently large \(n\). Hence (1) holds.

Divide each rhombus into strips of these widths, using lines parallel to a side of the rhombus. Each strip has dimensions \(w\times n\), where
\[
2\sqrt n\le w\le7\sqrt n.
\]
All widths used in the entire hexagon, not merely in an individual rhombus, are distinct.

## 3. Subdivision of the strips

Set \(T=n^{7/6}\). Given a strip of width \(w=\alpha\sqrt n\), with \(2\le\alpha\le7\), choose
\[
m=\left\lfloor T/w\right\rfloor,\qquad
\ell=\left\lfloor100n^{5/6}/w\right\rfloor,\qquad
j=\operatorname{round}(n/m).
\]
The following estimates are uniform in \(\alpha\in[2,7]\):
\[
m=\alpha^{-1}n^{2/3}+O(1),\qquad
\ell=100\alpha^{-1}n^{1/3}+O(1),\qquad
j=\alpha n^{1/3}+O(1).
\]
For sufficiently large \(n\), \(m>\ell\) and \(1\le j\le2\ell+1\), since \(\alpha^2\le49<200\). Moreover
\[
j\ell-j(j-1)/2
=(100-\alpha^2/2)n^{2/3}+O(n^{1/3})
\ge75.5n^{2/3}-O(n^{1/3})>m/2.
\]
By (1) we can therefore express \(n\) as a sum of distinct positive integers \(h\in[m-\ell,m+\ell]\). Cut the strip into successive \(w\times h\) parallelograms using these heights.

The dimensions are lattice integers and all boundaries use lattice directions; therefore each piece is a geometrically convex polyiamond and the pieces tile the original hexagon without overlapping interiors. The area of a \(w\times h\) parallelogram is \(2wh\) unit triangles.

## 4. Congruence and defect

All chosen heights satisfy, uniformly in the width,
\[
h\ge n^{2/3}/7-50n^{1/3}-1>7\sqrt n
\]
for sufficiently large \(n\). Thus every piece has a unique short-side length \(w\) and long-side length \(h\). Any Euclidean isometry preserving the parallelogram must preserve this ordered pair of side lengths. Different strips have distinct widths throughout the entire hexagon, whereas different pieces of the same strip have distinct heights. Thus no two pieces are congruent, even allowing reflections and rotations not specified in advance.

Finally,
\[
|wh-T|\le w|h-m|+|wm-T|
\le100n^{5/6}+7\sqrt n .
\]
Every area \(2wh\) is within \(200n^{5/6}+14\sqrt n\) of \(2T\). The difference between the largest and the smallest is at most
\[
400n^{5/6}+28\sqrt n\le428n^{5/6}.
\]
There are at least three nonempty pieces (one or more in each rhombus), so the resulting partition is admissible. This proves the claimed bound and settles the sublinear-defect question.

The method is constructive and uses no exhaustive search. It establishes a paper proof for all sufficiently large \(n\); finite small values are irrelevant to the asymptotic question. The result has been independently mathematically checked; external peer review and Lean formalization are pending.
