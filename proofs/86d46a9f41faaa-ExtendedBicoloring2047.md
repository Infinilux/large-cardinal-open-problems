# A recursively doubled Steiner triple system with two chromatic numbers

**Candidate answer to Problem 2 of Gionfriddo–Voloshin (2026), and the earlier Gionfriddo conjecture.** This is a negative answer, with an integer certificate and a self-contained paper proof. The counterexample uses the geometric system of order 1023 and a non-geometric last doubling. Its order is 2047; its lower and upper chromatic numbers are 10 and 11. An optional finite enumeration below verifies that 2047 is the least possible order in the original recursively doubled class.

Source: Mario Gionfriddo and Vitaly Voloshin, *On the Chromatic Spectrum and the Difference Between the Chromatic Numbers of Voloshin Triple Systems*, arXiv:2612.30869v1, §9, Problem 2. [Original question](https://arxiv.org/html/2612.30869v1#S9).

A Steiner triple system (STS) is a set of vertices with triples as blocks, every pair of distinct vertices in exactly one block. A strict \(r\)-bicoloring uses exactly \(r\) vertex colors and gives every block exactly two distinct colors. The feasible set \(\Omega\) consists of the possible \(r\); its minimum and maximum are denoted by \(\underline\chi\) and \(\overline\chi\). A Voloshin triple system is an STS admitting such a coloring, together with a specified coloring. Its chromatic invariants are those of the underlying STS, so we work throughout with the latter.

The doubling-plus-one operation starts with an STS on \(X\), of order \(v\), and a 1-factorization \((F_x:x\in X)\) of the complete graph on a disjoint set \(Y\) of order \(v+1\). It adds precisely the blocks \(\{x,y,z\}\) for \(\{y,z\}\in F_x\), keeping all the old blocks. The result is again an STS: old pairs have their old block, mixed pairs use the unique incident edge in the corresponding factor, and pairs from \(Y\) belong to exactly one factor.

A recursively doubled system is obtained by repeating this operation from the order-three system. Problem 2 asks whether every such system of order \(2^h-1\) has \(\underline\chi=\overline\chi=h\). This is precisely Conjecture 1.2 of Bujtás–Gionfriddo–Guardo–Milazzo–Tuza–Voloshin (2017), which they attribute to Gionfriddo (2003).

## 1. Exact detachment lemma

We use an elementary exact case of graph detachment. This is closely related to conditions (A2), (A3), (A5) of Bahmanian–Rodger, *Multiply Balanced Edge Colorings of Multigraphs*, Theorem 3.1. We give the special-case argument, so the counterexample does not require the general theorem.

**Lemma 1.** Suppose a finite multigraph \(H\) with loops has positive integer weights \(\eta(w)\) on its vertices, and each edge has one label in a finite set \(L\). Assume

\[
m_H(w,w')=\eta(w)\eta(w')\quad(w\ne w'),\qquad
\ell_H(w)=\binom{\eta(w)}2,
\]
\[
d_{H(\lambda)}(w)=\eta(w)\quad(\lambda\in L).
\]

Here \(m\) counts edges between distinct vertices, \(\ell\) counts loops, and a loop contributes two to the degree. Then \(H\) can be detached into a simple complete graph with \(\sum_w\eta(w)\) vertices, respecting all edge labels and original endpoint groups, every label giving a perfect matching.

**Proof.** It suffices to split one vertex \(w\) of weight \(k>1\) into a new vertex \(u\) of weight one and a residual \(w\) of weight \(k-1\), preserving all three identities. Form a bipartite incidence multigraph. On the left use the labels \(\lambda\). On the right use all other vertices \(w'\) and a separate category \(P\) for loops at \(w\). An edge of \(H\) of label \(\lambda\) joining \(w\) to \(w'\) contributes one incidence from \(\lambda\) to \(w'\); a loop of that label at \(w\) contributes two incidences from \(\lambda\) to \(P\), one for each end of the loop.

Every left vertex has degree \(k\); right vertex \(w'\) has degree \(k\eta(w')\) and \(P\) has degree \(k(k-1)\). We seek incidences giving left degree exactly one, right degree exactly \(\eta(w')\) for each \(w'\), and degree \(k-1\) at \(P\). This is a finite transport problem with integral capacities (the number of incidences on each pair) and integral demands. Assigning weight \(1/k\) to each incidence is a feasible fractional solution. Integral max-flow therefore supplies an integral solution, equivalently a choice of incidences with these exact degrees. Each label contributes just one incidence, so the two ends of any one loop cannot both be chosen.

Detach precisely the chosen ends to \(u\) without changing labels. A chosen end of a loop makes an edge \(u w\); there is no loop at \(u\). Thus \(m(u,w)=k-1\), \(m(u,w')=\eta(w')\), and the remaining multiplicity \(m(w,w')=(k-1)\eta(w')\). The residual loop count is

\[
\binom{k}{2}-(k-1)=\binom{k-1}{2}.
\]

Each label has degree one at \(u\) and degree \(k-1\) at the residual \(w\). All other multiplicities, loop counts, and degrees are unchanged. This is the required invariant. Repeating the split \(\sum_w(\eta(w)-1)\) times makes every weight one. In the resulting graph the multiplicities are one, there are no loops, and each label has degree one at every vertex. ∎

## 2. An integer criterion for some factorization with a prescribed color profile

Let \(X\) have a specified bicoloring of an STS of order \(v\) with \(h\) colors, of sizes \(n_1,\ldots,n_h>0\). Prescribe nonnegative increments \(c_i\) with \(\sum_i c_i=v+1\), all positive increments even. Write \(I=\{i:c_i>0\}\). The new vertices of color \(i\in I\) will form a group \(Y_i\) of size \(c_i\). No new vertex color is introduced.

**Lemma 2.** There is a choice of 1-factorization and assignment \(F_x\) to the old vertices giving an extension with the prescribed profile if and only if the following integer matrix \(D=(D_{ij}:i,j\in I)\) exists:
\[
\begin{aligned}
&D_{ii}=0,\quad D_{ij}\ge0,\quad D_{ij}\equiv0\pmod 2,\\
&\sum_{j\in I\setminus\{i\}}D_{ij}=n_i c_i, \\
&D_{ij}+D_{ji}=c_i c_j\quad(i\ne j),\\
&D_{ij}\le n_i c_j\quad(i\ne j).
\end{aligned}\tag{1}
\]

The claim is about existence of a suitable factorization, not about every given factorization.

**Necessity.** In a factor indexed by an old vertex of color \(i\), a same-color pair of new vertices is permitted exactly when its color is not \(i\). A pair with distinct new colors \(i',j'\) is permitted exactly when the old color is one of \(i',j'\). In particular, if \(i\in I\), every vertex of \(Y_i\) must be paired with a different group in each of its \(n_i\) old-color-\(i\) factors. Let \(D_{ij}\) be the total number of edges between \(Y_i\) and \(Y_j\) appearing in such factors. For any individual old-color-\(i\) factor, the number of its edges crossing from \(Y_i\) to \(Y_j\) is at most \(c_j\) and is even: all remaining vertices of \(Y_j\) must pair within \(Y_j\). This gives the first, second and fourth requirements. The third follows because every pair between \(Y_i,Y_j\) appears in exactly one factor and must be assigned old color \(i\) or \(j\).

**Sufficiency.** Regard each old vertex \(x\in X\) as a separate edge label. For each active color \(i\), distribute \(D_{ij}/2\) units for each \(j\ne i\) among the \(n_i\) labels of old color \(i\). The total number of units is \(n_i c_i/2\). In any fixed order of the columns \(j\), put their units consecutively into rows cyclically modulo \(n_i\), maintaining the cyclic counter between columns. Every row receives exactly \(c_i/2\) units. In column \(j\) any row receives at most \(\lceil D_{ij}/(2n_i)\rceil\le c_j/2\), since \(c_j\) is even. Doubling the entries gives, for each old label \(x\) of color \(i\), numbers \(d_{xj}\) satisfying
\[
d_{xj}\in2\mathbb N_0,\qquad d_{xi}=0,\qquad
0\le d_{xj}\le c_j,\qquad
\sum_{j\ne i}d_{xj}=c_i,\qquad
\sum_{x\text{ of old color }i}d_{xj}=D_{ij}.
\]

Make a multigraph on the active colors \(I\) with vertex weights \(\eta(j)=c_j\). For a label \(x\) of active old color \(i\), put \(d_{xj}\) labeled edges between \(i,j\) for each \(j\ne i\), and put \((c_j-d_{xj})/2\) labeled loops at \(j\ne i\). Put no labeled loop at \(i\). For a label \(x\) of an inactive old color \(i\notin I\), put \(c_j/2\) labeled loops at each active group \(j\), and no edges between groups. All these edge counts are nonnegative integers.

Every label has degree \(c_j\) at each active group \(j\). Each distinct pair of groups has total edge multiplicity \(D_{ij}+D_{ji}=c_ic_j\). Since the total degree at \(j\) is \(vc_j\), and the total degree contributed by edges to other groups is
\[
c_j\sum_{i\ne j}c_i=c_j(v+1-c_j),
\]
its total loop count is \(c_j(c_j-1)/2\), as required. Lemma 1 produces the complete graph on \(Y\), with a perfect matching for each label \(x\). The labels partition all its edges, so these matchings are a 1-factorization.

Each labeled edge has exactly one of the two allowed types: either its endpoints have one common new color different from the old color of its label, or its endpoints have distinct new colors one of which is the label's old color. Detachment does not alter endpoint groups. Consequently, giving the group \(Y_i\) color \(i\) and adding the doubled blocks yields an extended bicoloring. ∎

## 3. A small integer certificate for a system of order 2047

Take \(X=\mathbb F_2^{10}\setminus\{0\}\) with blocks \(\{x,y,x+y\}\) for distinct nonzero \(x,y\). The color of a nonzero vector is the position of its highest nonzero coordinate (numbered from 1 to 10). If \(x,y\) have different colors, \(x+y\) has their larger color; if they have the same color, \(x+y\) has a smaller color. Thus every block meets exactly two colors. The ten color-class sizes are \(n_i=2^{i-1}\).

This geometric system is recursively doubled from \(\mathrm{STS}(3)\): at each dimension \(d\), the nonzero vectors with last coordinate zero form the previous system, and on the complementary affine coset the pairs \(\{y,y+x\}\), for each nonzero vector \(x\) from the previous system, give the required 1-factorization. We retain all of these old doublings and modify only the final step.

Use a disjoint set of 1024 new points with color increments, in the original color order,

\[
(c_1,\ldots,c_{10})=(0,0,0,0,18,36,74,130,256,510).
\]

There are six active colors \(5,6,7,8,9,10\). Renumber them \(1,\ldots,6\) only for the matrix in Lemma 2. Their old and new sizes respectively are
\[
n=(16,32,64,128,256,512),\qquad
c=(18,36,74,130,256,510).
\]
The inactive old colors have altogether \(1+2+4+8=15\) old vertices.

Here is the full matrix:
\[
D=
\begin{pmatrix}
0&72&180&36&0&0\\
576&0&504&72&0&0\\
1152&2160&0&1424&0&0\\
2304&4608&8196&0&1532&0\\
4608&9216&18944&31748&0&1020\\
9180&18360&37740&66300&129540&0
\end{pmatrix}.
\]
All entries are even nonnegative integers. The row sums are
\[
(288,1152,4736,16640,65536,261120)
=(16\cdot18,32\cdot36,64\cdot74,128\cdot130,256\cdot256,512\cdot510).
\]

For every \(i\ne j\), direct multiplication gives \(D_{ij}+D_{ji}=c_ic_j\), and \(D_{ij}\le n_ic_j\). Thus every identity and inequality (1) holds. These are only six rows, fifteen unordered pairs, and thirty off-diagonal capacities; the accompanying integer checker verifies all of them and the cyclic row splitting. The loop totals are
\[
(153,630,2701,8385,32640,129795)
=(\tbinom{18}2,\tbinom{36}2,\tbinom{74}2,\tbinom{130}2,\tbinom{256}2,\tbinom{510}2).
\]
There are exactly 1023 factor labels and \(1023\cdot512=523776\) edges after detachment.

Apply Lemma 2 and the doubling operation. We obtain an STS \(S\) of order \(1023+1024=2047=2^{11}-1\), recursively doubled from the order-three system, admitting a strict ten-color bicoloring. Its restriction to \(X\) is the original geometric coloring. Its ten resulting class sizes are
\[
(1,2,4,8,34,68,138,258,512,1022).
\]

For an eleven-color bicoloring of the very same system, keep the original coloring of \(X\) and give every point of \(Y\) one common fresh color. Any block meeting \(Y\) then has its two new points in that color and its old point in another color. Thus \(\{10,11\}\subseteq\Omega(S)\).

In fact \(\Omega(S)=\{10,11\}\). The geometric subsystem \(X\) admits no bicoloring with fewer or more than ten colors: this is the particular case \(h=10\) of the explicit geometric-system result in Bujtás et al. (2017), Theorem 3.1, whose proof uses the same nonzero-vector system. It also follows from the projective-geometry classification in Buratti et al. (2001), §5. For every bicoloring of \(S\), its restriction to \(X\) therefore has exactly ten colors. At most one color on \(Y\) can be absent from \(X\), because two points of \(Y\) with different absent colors belong together to one block with a vertex of \(X\), producing three colors. So every bicoloring of \(S\) has ten or eleven colors.

**Theorem.** The answer to Gionfriddo–Voloshin (2026), Problem 2, is negative. A recursively doubled Voloshin triple system of order 2047 has \(\underline\chi=10<11=\overline\chi\). Its full feasible set is \(\{10,11\}\).

The construction is not the geometric system of order 2047: it uses a new 1-factorization at the last step. By the preceding argument that new system has two possible color counts, whereas the geometric system has exactly eleven. The proof gives an existence construction by explicit finite arithmetic and successive integral flows, not a SAT assertion or an unverified list of blocks.

Further ordinary doublings preserve this strict separation: at each one use one fresh color on all new points to obtain each of the two indicated color counts incremented by one; at most one fresh color can occur in any coloring, as above. Theorem 7 of Gionfriddo–Voloshin (2026), applied to the counterexample, more strongly supplies recursively doubled systems with arbitrarily large chromatic-number differences and entirely gap-free feasible sets. This latter amplification is their theorem, not a separate new result.

**Corollary (exact spectra of a product family).** Let \(S^{\star m}\) be the \(m\)-fold Steiner-loop product system of the specific system \(S\) above, in the sense of Gionfriddo–Voloshin (2026), §8. Then
\[
|V(S^{\star m})|=2^{11m}-1,\qquad
\Omega(S^{\star m})=\{10m,10m+1,\ldots,11m\}.
\]
Indeed the geometric subsystem \(X\) of \(S\), after adjoining the loop identity, is a subloop isomorphic to the additive group \(\mathbb F_2^{10}\): multiplication of distinct nonzero elements is their vector sum by the original geometric blocks, multiplication of a nonzero element with itself is the identity, and the loop identity has the usual action. Thus the loop of \(S^{\star m}\) contains \((\mathbb F_2^{10})^m\cong\mathbb F_2^{10m}\); after removing the identity, this gives its geometric Steiner subsystem of order \(2^{10m}-1\). Any strict bicoloring of the whole system restricts to a bicoloring of that subsystem, which has exactly \(10m\) colors by Bujtás et al. (2017), Theorem 3.1. Hence the lower chromatic number is at least \(10m\). Corollary 5 of the 2026 source gives every color count between \(10m\) and \(11m\) by taking products of the ten- and eleven-colorings of \(S\). Its Lemma 5 preserves the recursively doubled property under such products, and Theorem 4 gives upper chromatic number \(11m\). Therefore no other count is possible, proving the displayed equality. This determines the exact chromatic numbers and feasible sets in the particular product family (a special family of their Problem 5, not a solution to that problem in general), with exact gap \(m\).

## 4. Optional exact least-order verification

The main counterexample is independent of this finite enumeration. This section identifies the least order in the recursively doubled class. It is a computer-assisted finite proof, with complete small integer enumeration and a replayable checker; the existence theorem in §3 is a paper proof.

By the standard powers-of-two class-size theorem (Bujtás et al. 2017, Theorem 1.1, specifically its maximal-color equality case), in a strict \(h\)-bicoloring of an STS of order \(2^h-1\) whose upper chromatic number is \(h\), the sorted class sizes are \(2^0,2^1,\ldots,2^{h-1}\). The recursive class has upper chromatic number \(h\): one can always use a new common color at each doubling, and a coloring creates at most one color absent from the previous subsystem.

If a first failure of equality happens when doubling from order \(2^h-1\) to \(2^{h+1}-1\), the previous system has exactly \(h\) as its only feasible count. Its coloring in the failed system therefore restricts to a strict \(h\)-coloring on that previous system. Since the failed coloring uses fewer than \(h+1\) colors, it has exactly \(h\), so no new color is introduced. Relabel its colors by the old power-of-two sizes.

For such an extension, Bujtás et al. (2017), Theorem 1.5, states that some \(c_i\) must be zero and every positive \(c_i\) must be even. Their assumption is exactly an extended \(h\)-bicoloring of an STS of order \(2^{h+1}-1\) over a subsystem of order \(2^h-1\) with old class sizes \(n_i=2^{i-1}\). In particular this result applies here, not merely to the geometric STS. Their Theorem 1.4 gives the bounds \(c_i,c_j\le n_i+n_j\) whenever both increments are positive; their Lemma 2.1 gives
\[
c_i\ge1+\sum_{j:c_j=0}n_j
\quad(c_i>0).
\]
For clarity, the former bound holds because the \(c_j\) crossing pairs from a fixed point in \(Y_i\) must occupy distinct factors of old color \(i\) or \(j\), and conversely. The latter holds because each factor of an inactive old color must pair that point with a distinct other vertex in \(Y_i\). Also \(c_i\le2^{h-1}\) for every positive increment, because any old-color-\(i\) factor pairs every point of \(Y_i\) to a point of another group.

The counting equation (also Bujtás et al., Theorem 1.3) is
\[
\sum_i c_i=2^h,\qquad
\sum_i(c_i^2+2n_i c_i)=2^{2h}.
\]
The second equality follows already from the row and pair sums of (1).

For each old dimension \(h=2,\ldots,9\), the checker enumerates each nonempty proper active support with at least two elements. The one-element support is impossible because an old factor of its unique active color cannot pair any of its new points with another color. For each support, it examines every positive even increment in the bounds just proved. Bounds are tightened only by the sum equation (each entry must leave enough capacity and enough minimum size for the other entries). With a fixed prefix the recursion discards it if the remaining bounds cannot sum to the remaining total or if its nonnegative contribution to the square equation has already exceeded the required value. The final two variables \(x,y\), with remaining sum \(L\), are solved exactly: with old sizes \(A,B\) and earlier contribution \(E\), set \(y=L-x\) and solve
\[
2x^2+2(A-B-L)x+E+L^2+2BL-2^{2h}=0.
\]
The checker takes an integer square root of the discriminant after dividing by two, tests both roots, and tests all integral, parity and interval conditions. This is exhaustive without numerical root approximations.

For every surviving vector the feasibility condition (1) is an ordinary finite integer max-flow test. Divide the \(D\)-entries by two. Make a node for every unordered pair \(i,j\) of active colors, with supply \(c_ic_j/2\); send its units to endpoint \(i\) with capacity \(n_ic_j/2\), or to endpoint \(j\) with capacity \(n_jc_i/2\). The endpoint \(i\) must receive exactly \(n_ic_i/2\) units. The total supply equals the total demand by the counting equation. Therefore the existence of a full integral flow is equivalent to (1), and its absence certified by the terminating augmenting-path algorithm rules out every putative extension with that vector.

Replay from the repository root with `python problems/voloshin-recursive-doubling/check/check_doubling.py --least-order` (or follow the [checker link](../check/check_doubling.py)). The integer output is:

| old dimension \(h\) | recursive search calls | surviving arithmetic vectors | full integral flows |
|---:|---:|---:|---:|
| 2 | 0 | 0 | 0 |
| 3 | 2 | 0 | 0 |
| 4 | 9 | 0 | 0 |
| 5 | 32 | 0 | 0 |
| 6 | 136 | 0 | 0 |
| 7 | 775 | 0 | 0 |
| 8 | 6040 | 7 | 0 |
| 9 | 64208 | 49 | 0 |
| 10 | 958758 | 324 | 6 |

The optional last row is an extra consistency check at the dimension permitting our counterexample. These counts refer to vectors in the indexed old color order, not to isomorphism types of systems or colorings. The zero flows up through old dimension nine exclude any first failure in the recursively doubled class of resulting dimension at most ten. Starting with the order-three system, induction gives equality at all those dimensions. Combined with §3, the least order of a counterexample in the recursive class is exactly 2047.

The 2001 theorem of Buratti et al. (Theorem 8) reported equality for resulting dimension \(h<10\). The 2017 discussion sometimes uses the old dimension instead of the resulting dimension; the finite check above independently covers the borderline extension from old dimension nine to ten, rather than inferring that case from an ambiguous re-indexing of the earlier statement.

## References and status

- Gionfriddo and Voloshin, *On the Chromatic Spectrum and the Difference Between the Chromatic Numbers of Voloshin Triple Systems*, [arXiv:2612.30869v1](https://arxiv.org/abs/2612.30869), Definition 2, Theorems 4 and 7, §9 Problem 2.
- Bujtás, Gionfriddo, Guardo, Milazzo, Tuza, and Voloshin, *Extended Bicolorings of Steiner Triple Systems of Order \(2^h-1\)*, Taiwanese Journal of Mathematics **21** (2017), 1265–1276, [DOI 10.11650/tjm/8042](https://doi.org/10.11650/tjm/8042), Theorem 1.1, Conjecture 1.2, Theorems 1.3–1.5, Lemma 2.1, Theorem 3.1 and concluding remarks.
- Buratti, Gionfriddo, Milazzo, and Voloshin, *Lower and upper chromatic numbers for BSTSs(2^h−1)*, Computer Science Journal of Moldova **9** (2001), 259–272, [publication](https://www.math.md/en/publications/csjm/issues/v9-n2/8294/), Theorem 8 and §5.
- Bahmanian and Rodger, *Multiply Balanced Edge Colorings of Multigraphs*, Journal of Graph Theory **70** (2012), 297–317, [DOI 10.1002/jgt.20617](https://doi.org/10.1002/jgt.20617), [arXiv version](https://arxiv.org/abs/1710.03836), Theorem 3.1 and its incidence-splitting proof. Lemma 1 uses the exact degree-one complete-graph case.

This note addresses the equality conjecture for **recursively doubled** systems; it does not address the general gap conjecture for arbitrary Steiner triple systems. The order-39 Hexagon preprint noted in the December 2026 source concerns that different gap question and is not used. Searches dated 2026-12-27 for the earlier conjecture, its authors, extended bicolorings at order 2047, the source identifier, the use of detachment, and relevant public indexes (including WRS and Hexagon indexed material) did not locate this counterexample. This is a candidate independent new result, not a claim of certified priority or independent peer review. The main arithmetic checker and the optional least-order checker were actually run with exact integer arithmetic and returned all checks passed. No Lean formalization or enumeration of the final 2047-point design is asserted.
