# Adjacent levels of the Borel Hedetniemi spectrum

**Status:** Complete paper proof for the adjacent branch, pending independent review. This addresses the adjacent
branch \(n=m+1\) of [Jialiang He, arXiv:2612.03444v2,
Question 4.2](https://arxiv.org/html/2612.03444v2#S4), not the full spectrum.
The \(m=3\) case is already in He's Corollary. The parameter space, Borel
shift graph, and type of second factor used below are all from his paper.

**Theorem.** There is a single locally finite, acyclic Borel graph \(J\) of Borel
chromatic number \(\aleph_0\) such that for every finite \(m\ge3\) there is a
Borel graph \(L_m\) with
\[
  \chi_B(L_m)=m+1,\qquad \chi_B(J\times L_m)=m.
\]
Here the product is categorical: two pairs are adjacent precisely when both
coordinate pairs are adjacent. For every finite \(k\ge m\), the three values
\((k,m+1,m)\) can also be realized, with a locally finite bipartite first factor.

## 1. Coordinate test with \(m\) colors

For a countably infinite index set \(I\), let \(K_m^I\) be the graph on \(m^I\)
whose adjacency means different values at every coordinate. Given a Borel
proper \(m\)-coloring \(\gamma\) of this graph, normalize its palette so that
the constant sequence \(\bar i\) has color \(i\); the constants form a clique.
Write \(e_{n,i}\) for the sequence with value \(i\) at \(n\) and \(0\) elsewhere.

**Lemma.** There is exactly one \(n\in I\) such that the \(m\) outputs
\(\gamma(e_{n,i})\) are distinct, and then \(\gamma(e_{n,i})=i\) for each \(i<m\).

*Proof.* On \(\{1,2\}^I\), \(\gamma\) takes only values \(1\) and \(2\), since each
point is adjacent to every other constant. Some \(a,b\) in this subspace
differing in just one coordinate \(n\) have different colors. Otherwise both
color classes would be invariant under finite changes, hence by the Baire
category zero-one law one would be comeager; the coordinatewise \(1\)–\(2\) flip
is a homeomorphism always sending each vertex to its neighbor and exchanges the
classes, a contradiction. The zero-one assertion follows because any basic
cylinder on which an invariant BP set is comeager can be transported by finite
changes to all cylinders of the same length, after enumerating \(I\).

Let \(p(n)=0\) and \(p(j)=3-a(j)\) elsewhere. The vertex \(p\) is adjacent to
\(a,b\) and to every constant of value at least \(3\), so \(\gamma(p)=0\).
For every \(0<i<m\), \(e_{n,i}\) is adjacent to \(p\) and to all constants
other than \(0,i\), so \(\gamma(e_{n,i})=i\). Also \(e_{n,0}=\bar0\).
For \(j\ne n\), take \(i=3-a(j)\in\{1,2\}\). The vertex \(e_{j,i}\) is adjacent
to \(a,b\) and to every constant other than \(0,i\), so its color is \(0\).
Thus \(e_{j,i}\) has the same color as \(e_{j,0}=\bar0\), and \(j\) fails the
test. ∎

This is a statement about any Borel coloring at its actual vertices, not
merely an almost-everywhere assertion.

## 2. The parameter graph

Use He, Proposition 2.1. It gives a Borel set
\(B\subseteq\omega^\omega\times[\omega]^\omega\) and, writing
\(F=(\omega^\omega\times[\omega]^\omega)\setminus B\), a Borel assignment
\(\beta((t,y),z)\in 3\) for \((t,y)\in B\) and \((t,z)\in F\).
Each \(F_t\) is nonempty. Given \(t\) and \(z\in F_t\), \(\beta\) \(3\)-colors
the shift graph on \(B_t\). On \(B\) take the graph \(J\) of all these shift
graphs with no edges between distinct \(t\). Its Borel chromatic number is
\(\aleph_0\) by the same proposition. It is locally finite, with at most one
successor and finitely many predecessors for each increasing sequence.
It is acyclic, since a vertex of least first entry on a finite cycle would
have two different successors.

Let \(Z\) consist of sequences \(f=(f(i):i<\omega)\) of pairs in \(F\) whose
first-coordinate sequence \(f_0\) is injective. For \(x\in\omega^\omega\)
let \(\mathcal A_x\) be the antichain of shortest finite sequences which
disagree with \(x\). Their cylinders partition \(\omega^\omega\setminus\{x\}\).
For each \(m\), form a graph \(H_m\) with vertices \((f,c)\), where \(f\in Z\)
and \(c:\mathcal A_{f_0(0)}\to m\). Code \(c\) by extending it with \(0\) off
the antichain, so the vertex space is Borel in the usual product. Edges are
\[
 (f,c)\sim(f',c')\quad\Longleftrightarrow\quad
 \operatorname{ran}(f)=\operatorname{ran}(f')\
 \land\
 \forall u\in\mathcal A_{f_0(0)}\ \forall v\in\mathcal A_{f'_0(0)}
       \bigl(u,v\text{ compatible}\ \Rightarrow\ c(u)\ne c'(v)\bigr).
\]
All comparisons are Borel by countable quantification. The definition
is symmetric and loopless.

### No Borel \(m\)-coloring

Suppose \(d\) is such a coloring. For fixed \(f\), the fiber graph is
\(K_m^{\mathcal A_{f_0(0)}}\), since two antichain elements are compatible
exactly when equal. The lemma gives a Borel selected address \(\sigma(f)\)
by the unique coordinate test (enumerate the addresses and test distinctness
of finitely many actual \(d\)-values).

If \(f,g\) enumerate the same set of pairs, their chosen addresses are
compatible. Otherwise put \(c=0\) on \(\sigma(f)\), \(1\) elsewhere in its
antichain, and put \(c'=0\) on \(\sigma(g)\), \(2\) elsewhere in its antichain.
The functions share a value across two addresses only at the selected pair,
and this pair is incompatible. Thus \((f,c)\sim(g,c')\). In the \(f\)-fiber,
\(c\) is adjacent to \(e_{\sigma(f),i}\) for all \(0<i<m\), whose colors are all
except \(d(f,\bar0)\). So \(d(f,c)=d(f,\bar0)\), and similarly
\(d(g,c')=d(g,\bar0)\). But \(d(f,\bar0)=d(g,\bar0)\) since both constant-zero
vertices are adjacent to all the \(m-1\) vertices \((g,\bar i)\), \(0<i<m\),
of pairwise distinct colors. This contradicts properness.

For a pair-range \(A\) realized by some \(f\), all chosen addresses over
enumerations of \(A\) thus form a chain of prefixes. For each \(i\), exchange
entries \(0\) and \(i\) of \(f\), take its selected address, and let \(u_f\)
be the union of those countably many addresses. The union is incompatible
with every \(f_0(i)\), since the \(i\)-th swap picks an address incompatible
with \(f_0(i)\). It in fact contains every chosen address over enumerations
of \(A\): an address \(\sigma(g)\) not contained in \(u_f\) would have to
extend \(u_f\) strictly, by compatibility. Since \(\sigma(g)\) is the
shortest disagreement with \(g_0(0)\), the latter would then extend \(u_f\),
which is impossible. Completing \(u_f\) by zeros when finite gives a branch
determined only by \(A\), Borel coordinate by coordinate via the countable
sequence of swaps, and outside \(\operatorname{ran}(f_0)\).

He, Lemma 3.2 (Friedman's diagonalization for a Borel relation \(F\) with
nonempty sections), forbids exactly this invariant Borel selector. Thus
\(\chi_B(H_m)>m\).

### Upper bound for the product

At \(((t,y),(f,c))\) in \(J\times H_m\), if \(t=f_0(i)\) use
\(\beta((t,y),f_1(i))\) as the color, with \(i\) unique. Otherwise use \(c(u)\),
where \(u\) is the unique prefix of \(t\) in \(\mathcal A_{f_0(0)}\).
These are values in \(m\) since \(m\ge3\); everything is Borel by countable
search. Across a product edge the parameter \(t\) and the pair range stay
fixed, so the same case applies. In the first case the same witness
\(z\in F_t\) is used at both ends, and \(\beta\) separates the endpoints.
In the second case two prefixes of \(t\) are compatible, so the edge
definition in \(H_m\) separates them. Hence the product has an \(m\)-coloring.

## 3. Exact spectrum on the adjacent branch

For every Borel graph \(X\) and finite \(r\),
\(\chi_B(K_r\times X)=\min\{r,\chi_B(X)\}\), as in He's Corollary.
Indeed a Borel \(k\)-coloring of the product with \(k<r\) assigns some
repeated color to the \(r\) points over each \(x\). Assign to \(x\) the least
repeated color. It cannot occur anywhere over any neighbor of \(x\), since
each index differs from at least one of its two occurrences at \(x\).

Put \(L_m=(K_{m+1}\times H_m)\amalg K_m\), a Borel disjoint union.
The components have respective chromatic numbers \(m+1\) and \(m\).
The \(J\)-product of the first component maps to \(J\times H_m\) and has at
most \(m\) colors; the \(J\)-product of the second component has exactly
\(m\) by the finite-clique formula. This proves the theorem. For finite
\(k\ge m\) replace \(J\) by \(K_k\times J\). It has Borel chromatic number
\(k\), is locally finite and bipartite, and its product with \(L_m\) again
has \(m\) colors by projection for the upper bound and the \(K_m\) component
for the lower bound.

The result does not settle the off-adjacent pairs \(n\ge m+2\), including
\(n=\aleph_0\). The specific one-puncture graph \(H_m\) has a Borel
\(2m\)-coloring: fix distinct reals \(s,t\); use the first palette via
evaluation at \(s\) when the omitted point is not \(s\), and a disjoint
second palette via evaluation at \(t\) when it is. Thus this construction
does not give unbounded second-factor chromatic numbers at fixed \(m\).

## Source and priority

He, *A four-color counterexample to Hedetniemi's conjecture for Borel
graphs*, arXiv:2612.03444v2 (12 December 2026), Proposition 2.1,
Lemmas 3.2–3.3, Theorem 3.4, Corollary and Question 4.2. He gives \((4,3)\)
for \((n,m)\); the proof above extends the address selection to arbitrary
finite palettes and obtains all adjacent pairs. The primary arXiv listing
was checked on 29 December 2026 UTC and showed v2 as current. Targeted
literature searches and the direct repository main snapshot 1331c564
showed no duplicate; this is not a universal novelty claim.
