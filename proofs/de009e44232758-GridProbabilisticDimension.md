# Closed forms for all three probabilistic metric dimensions of grids

**Question.** Jesse Geneson, Haojun Lu and Kyle Worley, [*Probabilistic metric dimension of graphs*, Question 8.3](https://arxiv.org/pdf/2612.35538v1#page=30) (arXiv:2612.35538v1, 20 December 2026), ask for closed forms on every rectangular grid, for all three resolution notions. They explain that the obstacle is counting resolving (or non-resolving) subsets. We give explicit binomial-coefficient formulas for the **whole size profiles**, not only expectations. In particular the ordinary and edge resolving families on each nondegenerate grid coincide. The calculation uses the geometry of equalizers and the unique direct-sum decomposition of binary matrices.

## Definitions and closed formulas

Let $a,b\ge2$, $G=P_a\square P_b$, and label its vertices by $[a]\times[b]$. Write $n=ab$. A landmark set is vertex resolving if it distinguishes by distance every pair of vertices; edge resolving if it distinguishes every pair of edges; mixed resolving if it distinguishes all pairs from the union of vertices and edges. The distance from a vertex to an edge is the minimum of the distances to its endpoints.

For each $r,s\ge1$ define the polynomial
\[
 E_{r,s}(z)=\sum_{u=0}^{r}\sum_{v=0}^{s}(-1)^{r-u+s-v}
 \binom ru\binom sv(1+z)^{uv}.
\]
Use the following finite sum (the inner indices are positive integers):
\[
 I_{r,s}(z)=
 \sum_{k=1}^{\min(r,s)}(-1)^{k-1}
 \sum_{\substack{r_1+\cdots+r_k=r\\s_1+\cdots+s_k=s\\r_i,s_i\ge1}}
 \prod_{i=1}^k E_{r_i,s_i}(z),
 \qquad H_{r,s}(z)=2I_{r,s}(z)-E_{r,s}(z).
\]
Put $B_a(r)=\binom ar$, $S_a(r)=\binom{a-2}{r-2}$ (out-of-range binomial coefficients are zero), and use the corresponding symbols $B_b,S_b$. Then the vertex- and edge-resolving polynomials, whose $z^j$ coefficient counts resolving sets of size $j$, are both
\[
\begin{split}
 R(z)={}&\sum_{r=1}^a\sum_{s=1}^b
 \left(S_a(r)B_b(s)+B_a(r)S_b(s)-S_a(r)S_b(s)\right)H_{r,s}(z)\\
 &-(a-2)z^2(1+z)^{b-2}-(b-2)z^2(1+z)^{a-2}.
\end{split}
\tag{1}
\]
The mixed resolving polynomial is
\[
 R_m(z)=\sum_{r=1}^a\sum_{s=1}^b S_a(r)S_b(s)H_{r,s}(z).
\tag{2}
\]
These expressions are finite products and sums of binomial powers with displayed bounds, not recurrences over resolving sets or enumeration of equalizers.

For either polynomial $P=R,R_m$ put
\[
 \mathcal L_n(P)=\sum_{j=0}^{n-1}
  \frac{n}{n-j}\left(1-\frac{[z^j]P(z)}{\binom nj}\right).
\tag{3}
\]
Then the three answers to Question 8.3 are
\[
 \operatorname{pdim}(G)=\operatorname{pdim}_e(G)=\mathcal L_n(R),
 \qquad \operatorname{pdim}_m(G)=\mathcal L_n(R_m).
\]
In (3) there is no implicit count to compute: taking the coefficients of the binomial powers in (1)–(2) reduces the expression to finite sums and products of integers and rational numbers.

## Proof I. The maximal geometric obstructions

For grid vertices the graph distance equals Manhattan distance. Regard an edge as its midpoint in the real rectangle. For any integer landmark $w$ and midpoint $u$ of an edge $e$,
\[
 d(w,e)=\|w-u\|_1-\tfrac12.
\]
Indeed along the one coordinate on which the endpoints differ, the distance to the closer integer endpoint is the distance to the midpoint minus $1/2$; the other coordinate contributes the same for both endpoints.

For two points $u,v$ (both vertices or both midpoints), their equalizer consists of integer points satisfying
\[
 f(x)+g(y)=0,\quad
 f(x)=|x-u_1|-|x-v_1|,\quad
 g(y)=|y-u_2|-|y-v_2|.
\]
If $u,v$ have a common coordinate, equality either has no integer solution or is confined to a single interior row or column, because the midpoint of their two different coordinates is strictly between the two board boundaries. Conversely, every interior vertical line is a vertex equalizer for its two horizontally adjacent opposing vertices; it is also an edge equalizer for the two horizontal edges incident to the same vertex on that line. The corresponding statement for interior horizontal lines follows by swapping coordinates.

Suppose the two coordinates both differ. By transposing axes and/or reflecting coordinates, suppose $u_1<v_1$, $u_2<v_2$, and $d_x=v_1-u_1\le d_y=v_2-u_2$. The function $f$ is nondecreasing with endpoint values $-d_x,d_x$, so there is an integer cut $c$ with $1\le c<a$ and $f(c)<f(c+1)$. Likewise $g$ is nondecreasing with endpoint values $-d_y,d_y$.

If an equalizer point lies on the left of this cut and another on the right, their $g(y)$ values satisfy a strict decreasing comparison. Consequently all left equalizer points lie *strictly higher* in their $y$ coordinate than all right equalizer points. Since the coordinates are integral, a horizontal cut $d$ with $1\le d<b$ separates the two groups. If there are only left equalizer points, then
\[
 g(y)=-f(x)\ge -f(c)>-d_x\ge-d_y
\]
and none is in row $1$; choose $d=1$. If there are only right equalizer points, then
\[
 g(y)=-f(x)\le-f(c+1)<d_x\le d_y
\]
and none is in row $b$; choose $d=b-1$. An empty equalizer can be ignored.

Thus in every case the equalizer is contained in the union of diagonally opposite rectangles
\[
 ([1,c]\times[d+1,b])\;\cup\;([c+1,a]\times[1,d]).
\tag{4}
\]
Undoing reflections or transposition also allows the other diagonal orientation. Conversely, for every interior cut $c,d$, the entire set (4) is exactly the equalizer of the two vertices $(c,d)$ and $(c+1,d+1)$. It is also the equalizer of the midpoints $(c+1/2,d)$ and $(c,d+1/2)$ of two meeting perpendicular edges, **with the other diagonal orientation**. Reflecting one coordinate exchanges the two orientations, so both types of resolving problem have both diagonal equalizer unions. (Direct substitution verifies these identities.)

It follows that vertex and edge non-resolving sets are precisely subsets of some interior vertical/horizontal line or of some union of diagonally opposite rectangles separated by two interior cuts. In particular the two resolving families are identical.

## Proof II. Four sides and matrix decompositions

Say a nonempty set *spans an axis* if its minimum and maximum coordinates on that axis are the two boundary coordinates. If it spans neither axis, it is contained in a proper corner rectangle: choose some vertical extreme it misses and some horizontal extreme it misses, and take interior cuts one unit from the respective extremes on the necessary side. The corner rectangle is contained in one of the diagonal unions. Thus any resolving set spans at least one axis.

Assume it spans at least one axis. If the set lies in a diagonal union, it must meet **both** of that union's two rectangles, since either one alone misses an extreme on each axis.

Delete all unoccupied columns and all unoccupied rows of the set, preserving the remaining order along each axis. This gives an $r\times s$ binary incidence matrix with no zero row or column; call its occupied cells the matrix entries equal to $1$. Containment in the two diagonal rectangles of the same-order orientation with both parts nonempty is now exactly the property that the compressed matrix is the ordinary block-diagonal direct sum of two smaller nonempty positive-size rectangles with no occupied entries in the off-diagonal rectangles. The possible cuts in the compressed supports lift to genuine cuts of the original integer grid. For the reverse-order orientation use the same test after reversing one axis.

A nonempty compressed matrix with no empty rows or columns cannot admit both types of such nontrivial decomposition: if it has a same-order cut, every occupied entry in the first column is lower in the other coordinate than every occupied entry in the last column. A reverse-order cut implies exactly the opposite strict comparison. Both first and last columns are occupied and the existence of either cut requires at least two columns. This proves disjointness of the two bad cases.

The polynomial $E_{r,s}(z)$ counts these compressed matrices by their number of ones, by ordinary inclusion–exclusion on missing rows and columns. Let a direct-sum indecomposable matrix be one that admits no same-order cut as above. Every matrix has a unique direct-sum decomposition into indecomposable factors, in order: write the boundary indices of a cut as $(i,j)$. Two distinct valid cuts cannot have the same first-coordinate index, because the columns of the second coordinate strictly between the two second-coordinate indices would all be empty. The converse holds symmetrically. If $i<i'$, then every entry in the first-coordinate rows between $i$ and $i'$ has second-coordinate index strictly greater than $j$ by the first cut and at most $j'$ by the second cut. Such rows are occupied, so $j<j'$. Thus all cuts can be ordered in the same way in both coordinates. Cutting at all such boundaries gives the factors. Conversely a direct sum of indecomposable matrices has exactly the boundaries between its factors as valid cuts. With formal marking variables $X,Y$, this gives
\[
 E=I+I^2+I^3+\cdots,\qquad I=E/(1+E),
\]
where $E=\sum_{r,s\ge1}E_{r,s}(z)X^rY^s$, and similarly for $I$. Expanding $I=\sum_{k\ge1}(-1)^{k-1} E^k$ gives exactly the finite formula stated for $I_{r,s}$. The exponent bounds on $k$ follow because every factor has positive dimensions. By the disjointness of the two bad cut types, exactly $H_{r,s}=E_{r,s}-2(E_{r,s}-I_{r,s})$ counts matrices having **neither** bad cut.

Choose the occupied columns and rows. The numbers of size-$r$ supports of the first coordinate, arbitrary or spanning, are $B_a(r)$ and $S_a(r)$; similarly for the second coordinate. Thus the number of choices spanning at least one axis is
\[
 S_a(r)B_b(s)+B_a(r)S_b(s)-S_a(r)S_b(s).
\]
Applying the compressed matrix count now excludes all diagonal obstructions. The only additional exclusions are the sets contained in an interior vertical/horizontal line. An interior vertical line can occur here only when $r=1$ and the row support spans the second axis. Every such set has no possible diagonal decomposition; choosing its interior first coordinate gives $a-2$ choices, and choosing its second-coordinate support gives generating function $z^2(1+z)^{b-2}$. The horizontal analogue gives the last subtraction in (1). The two exclusions are disjoint because a singleton cannot span either axis. This establishes (1).

## Proof III. Mixed resolution

For any interior division $c$ of the first axis, the vertex $(c,y)$ and the horizontal edge from that vertex to $(c+1,y)$ have equalizer exactly the slab $x\le c$; the opposite endpoint and the same edge give the opposite slab. Similarly for the second axis. Thus mixed resolving sets must touch all four extreme sides, i.e. span both axes.

Conversely, suppose a set spans both axes and is ordinary resolving; by Part I it is also edge resolving. For any vertex $u$ and edge midpoint $v$, define $f,g$ as in Part I. Equality of the vertex-distance and edge-distance codes would require
\[
 f(x)+g(y)=-\tfrac12
\]
at every landmark. Put $d_x=|u_1-v_1|$, $d_y=|u_2-v_2|$. At the two extreme first-coordinate values the values of $f$ are $d_x,-d_x$ in some order, and $|g|\le d_y$. Since both extremes are represented in the landmarks, equality would require $d_y\ge d_x+1/2$. Interchanging the coordinates gives also $d_x\ge d_y+1/2$, a contradiction. This establishes that mixed resolution is exactly ordinary resolution with all four sides touched. In Part II choose both supports spanning, giving $S_a(r)S_b(s)$; the line exclusions do not occur. This yields (2).

## Proof IV. Expectations and degenerate boards

For a resolving-set polynomial $P(z)$, the number of non-resolving $j$-subsets is $\binom nj-[z^j]P(z)$. Under independent uniform sampling of landmarks with replacement, the successive sets of distinct vertices are uniform at each cardinality $j$. At such a set, the mean waiting time to see a new vertex is $n/(n-j)$, and sampling has not ended exactly when the set is non-resolving. Resolution is preserved under adding landmarks. Summing the expected waiting contributions proves (3), in agreement with Geneson–Lu–Worley, Theorem 3.1.

If exactly one dimension is $1$, the grid is an ordinary path on $n$ vertices. The original paper's Proposition 4.2 gives vertex and edge expectations $(2n-3)/(n-1)$ for $n\ge3$. This follows directly because the empty set and the $n-2$ interior singletons are exactly the non-resolving sets in each of those two notions. Mixed resolution on the path requires both endpoints, giving $nH_2=3n/2$. At $n=2$, the standard expectation is $1$, the edge expectation is $0$ (only one edge to identify, so the empty set suffices), and the mixed expectation is $3$. The single-vertex grid is outside the paper's connected-graph convention $n\ge2$; with its convention allowing stopping at time zero, all three values are zero there.

**Checks and attribution.** Independent exhaustive comparison with all vertex-subset distance codes on the boards $2\times2$, $2\times3$, $2\times4$, $2\times5$, $3\times3$, $3\times4$, $3\times5$, $4\times4$ agrees with (1) and (2), coefficient by coefficient; see accompanying `GridProfilesCheck.py`. For instance on $2\times2$ the three expectations are $3,3,13/3$, and on $3\times3$ they are $1271/280,1271/280,1819/280$. These are sanity checks, not substitutes for the proofs. Huang's [earlier complete enumeration of inclusion-minimal ordinary resolving sets](https://arxiv.org/abs/2609.35896) is a related result; the present formulas count **all** resolving sets in all three notions and directly answer Question 8.3. Searches through the repository and World Research State found other answers to Questions 8.4 and 8.5 but not 8.3. No priority claim, Lean verification or independent expert review is made.
