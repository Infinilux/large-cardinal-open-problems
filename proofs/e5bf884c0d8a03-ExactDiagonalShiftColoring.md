# The diagonal shift graph has Borel and continuous chromatic number three

## Question

In Scott Schneider, *Borel combinatorics of \(\mathbb N^\ell\)-shift actions and hypersmooth equivalence relations*, [arXiv:2611.20267v1](https://arxiv.org/pdf/2611.20267v1), §8, Definition 8.3 and Question 8.27 (pp. 44, 52), write \(J=\{0,\dots,J-1\}\) for a finite alphabet of cardinality \(J\ge2\), and put \(X_q=X_{\bar q}(J)\). The two coordinate shifts on \(J^{\omega^2}\) are
\[
 Ax(i,j)=x(i+1,j),\qquad Bx(i,j)=x(i,j+1).
\]
They commute. The graph \(G_{\bar q}\) for \(\bar q=(1,-1)\) has an undirected edge between \(x,y\) exactly when \(Ax=By\) or \(Ay=Bx\), the symmetrization of the directed relation \(Ax=By\).

For clarity, Definition 8.3 uses the following notation. An array is \(\bar q\)-periodic when there are \(\bar a,\bar b\in\mathbb N^2\) with \(\bar a-\bar b=(1,-1)\) and \(\bar a\cdot x=\bar b\cdot x\), as in Definition 6.1. On the non-\(\bar q\)-periodic arrays, \(r(x)\) is the least positive integer \(k\) such that
\[
 s_k^x=\bigl(x(i,k-1-i)\bigr)_{0\le i<k}
\]
is nonconstant. The source's set is
\[
 X_q=\{x:x\text{ is not }\bar q\text{-periodic},
                  \ \liminf_{n\to\infty}r((AB)^n x)<\infty\}.
\]
It is invariant under the shift-generated equivalence relation \(E_2^J\) (source Claim 8.4, with a proof of this invariance in Corollary 9.3.6), in particular under both \(A\) and \(B\).

The source's Proposition 8.26 proves a continuous proper colouring of \(G_{\bar q}\upharpoonright X_q\) with at most \(J^2+3J+19\) colours. Question 8.27 asks for the exact Borel chromatic number, including whether it depends on the alphabet. We use precisely that established finite continuous colouring as input, and determine the exact answer.

**Theorem.** For every finite alphabet \(J\ge2\),
\[
 \chi_{\mathrm B}(G_{\bar q}(J)\upharpoonright X_q(J))
 =\chi_{\mathrm C}(G_{\bar q}(J)\upharpoonright X_q(J))=3.
\]

## 1. Reducing a finite colouring to three colours

Let \(c:X_q\to\{0,\dots,K-1\}\) be any continuous proper colouring of the graph with \(K\ge4\). For each \(x\in X_q\) consider the length-three word
\[
 w_x=(c(B^2x),\,c(ABx),\,c(A^2x)).
\]
The three inputs all belong to \(X_q\) by its invariance under both shifts. Adjacent entries of the word are different, since
\[
 A(B^2x)=B(ABx),\qquad A(ABx)=B(A^2x),
\]
so the pairs of these shifted arrays are edges of \(G_{\bar q}\).

Moreover, if \(Ax=By\) for \(x,y\in X_q\), then
\[
 ABx=B(Ax)=B(By)=B^2y,\qquad
 A^2x=A(Ax)=A(By)=ABy.
\]
Thus the last two entries of \(w_x\) are exactly the first two entries of \(w_y\). Equivalently, for some \(a,b,d,e\) we have
\[
 w_x=(a,b,d),\qquad w_y=(b,d,e),\qquad
 a\ne b,\ b\ne d,\ d\ne e.
 \tag{1}
\]

On words \((a,b,d)\) with \(a\ne b\), \(b\ne d\), define the finite-word rule
\[
 R_K(a,b,d)=
 \begin{cases}
 b,&b<K-1,\\
 \min\bigl(\{0,\dots,K-2\}\setminus\{a,d\}\bigr),&b=K-1.
 \end{cases}
\]
The set in the second line is nonempty because \(K-1\ge3\), and at most two colours are forbidden.

The new colours lie in \(\{0,\dots,K-2\}\). Whenever (1) holds, their new colours \(R_K(a,b,d)\) and \(R_K(b,d,e)\) differ. Indeed:

* If neither \(b\) nor \(d\) is \(K-1\), they are unchanged and unequal.
* If \(b=K-1\), then \(d\ne K-1\). The first output explicitly avoids \(d\), while the second output is \(d\).
* If \(d=K-1\), then \(b\ne K-1\). The second output explicitly avoids \(b\), while the first output is \(b\).

There is no fourth case since adjacent original colours cannot both be \(K-1\).

Consequently
\[
 c'(x)=R_K(c(B^2x),c(ABx),c(A^2x))
\]
is a proper \(K-1\)-colouring on *all of the same domain* \(X_q\). The two orientations of the undirected edge are both covered: the calculation was for \(Ax=By\), and interchanging \(x,y\) gives the case \(Ay=Bx\). The colouring is continuous because the shifts and \(c\) are continuous and \(R_K\) is a map between finite discrete spaces.

Starting from the continuous finite colouring of Proposition 8.26 and iterating this reduction finitely many times gives a continuous proper three-colouring of the graph on \(X_q\). This proves both chromatic numbers are at most three.

## 2. A two-colouring is impossible even in the Borel sense

Take two symbols \(0,1\) of \(J\). Let \(\Omega=2^{\mathbb Z}\) have the product topology and the fair Bernoulli product probability measure \(\mu\). Write \(T\) for the bilateral shift \((Tz)(k)=z(k+1)\). Let
\[
 Z=\{z\in\Omega:T^2z\ne z\}.
\]
This is a Borel, shift-invariant, conull subspace: the excluded set consists of just the four sequences determined by a period-two word.

For \(z\in Z\), put
\[
 x_z(i,j)=z(i-j)\qquad(i,j\in\omega).
\]
This is a continuous map \(Z\to J^{\omega^2}\). We check its image lies in \(X_q\) with the source's actual notion of periodicity. If \(x_z\) were \(\bar q\)-periodic, choose \(\bar a,\bar b\in\mathbb N^2\) with \(\bar a-\bar b=(1,-1)\) and \(\bar a\cdot x_z=\bar b\cdot x_z\). The equality of arrays says
\[
 z(i-j+a_1-a_2)=z(i-j+b_1-b_2)\qquad(i,j\in\omega).
\]
Their arguments differ by \((a_1-b_1)-(a_2-b_2)=2\). Since the differences \(i-j\) take every integer value, this would force \(T^2z=z\), a contradiction.

Thus \(x_z\) is not \(\bar q\)-periodic. Also \(r(x_z)\) is finite: non-periodicity implies the existence of a nonconstant antidiagonal by Claim 8.2 of the source; directly, some consecutive pair \(z(k),z(k+2)\) differs, and taking \(i,j\ge0\) with \(i-j=k+1\) exhibits
\[
 x_z(i+1,j)=z(k+2)\ne z(k)=x_z(i,j+1),
\]
two adjacent entries of an antidiagonal. Finally \((AB)^n x_z=x_z\) for every \(n\), so \(r((AB)^n x_z)=r(x_z)\) is constant and finite. This verifies \(x_z\in X_q\).

For the shift by two of a bilateral sequence we have
\[
 (Ax_z)(i,j)=z(i-j+1)
          =(Bx_{T^2z})(i,j).
\]
Hence \(x_z\) and \(x_{T^2z}\) are adjacent in the graph on \(X_q\). They are distinct since \(T^2z\ne z\) and again \(i-j\) runs through all the integers.

If \(c_2:X_q\to\{0,1\}\) were a Borel proper two-colouring, composing with the map above would give a Borel function \(f:Z\to\{0,1\}\) with
\[
 f(T^2z)=1-f(z)\qquad(z\in Z).
\]
In particular \(f(T^4z)=f(z)\). Put \(U=\{z\in Z:f(z)=0\}\), regarded as a Borel subset of \(\Omega\). Since \(Z\) is shift-invariant and conull, and \(\mu\) is shift-invariant, the flip under \(T^2\) gives \(\mu(U)=1/2\), whereas invariance under \(T^4\) gives \(T^{-4}U=U\).

For completeness, the latter invariance is impossible for a set of measure \(1/2\) by an elementary Bernoulli argument. For each \(\varepsilon>0\), choose a cylinder set \(C\) depending on finitely many coordinates with \(\mu(C\triangle U)<\varepsilon\); finite-coordinate cylinders and their finite unions form an algebra dense in measure in the product Borel probability space. For sufficiently large \(n\), \(C\) and \(T^{-4n}C\) depend on disjoint coordinates and are independent. Thus
\[
 \mu(C\cap T^{-4n}C)=\mu(C)^2.
\]
Since \(U=T^{-4n}U\), the left side differs from \(\mu(U)\) by at most \(2\varepsilon\), while \(|\mu(C)^2-\mu(U)^2|\le2\varepsilon\). Letting \(\varepsilon\downarrow0\) yields \(\mu(U)=\mu(U)^2\), contrary to \(\mu(U)=1/2\). This proves that a Borel two-colouring is impossible.

Combining the upper and lower bounds yields the asserted two equalities, independently of \(J\). ∎

## Related strengthening of Question 7.4

The same finite-word reduction also applies to the horizontal graph from Question 7.4. If \(c\) is a continuous finite proper colouring of that graph on the shift-invariant \(X_{\bar e_1}\), use the word
\[
 (c(x),c(Ax),c(A^2x))
\]
instead of the antidiagonal word. Consecutive letters are different, and two words for \(x,Ax\) overlap in exactly the form (1). The identical rule \(R_K\) therefore reduces a continuous \(K\)-colouring to \(K-1\) colours. In particular the finite continuous colouring constructed separately for Question 7.4 in *Continuous finite colouring of the horizontal shift graph* can be reduced to three colours, which is optimal by the source's Borel lower bound in Proposition 7.3. This is a strengthening of that result, not a third independent question.

## Source and scope

The exact definitions and Proposition 8.26 were checked in [arXiv:2611.20267v1](https://arxiv.org/pdf/2611.20267v1#page=52) and the [author's manuscript](https://websites.umich.edu/~sschnei/N2hypersmooth.pdf). Both still contain Question 8.27. The construction uses the published finite continuous colouring as an input; it does not give an independent proof of Proposition 8.26 or solve the other questions about hypersmoothness. The lower bound requires only the two-symbol subalphabet and the elementary probability argument above.

Targeted web searches for Question 8.27, the author's name, the arXiv identifier, and the exact chromatic-number question, searches of the World Research State paper/answer index, and public Hexagon/aiXiv searches on 2026-12-27 found no previous answer to the exact question. This is a paper proof with known inputs, not a Lean verification, a guarantee of priority, or a human referee report.

The public Hexagon catalog searches for `2611.20267`, `continuous coloring shift`, and `hypersmooth` returned zero matches on 27 December 2026; `diagonal shift` matched one unrelated matrix-polynomial paper (2612.08285v1). No priority guarantee is implied.
