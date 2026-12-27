# Continuous finite colouring of the horizontal shift graph: Schneider's Question 7.4

## Question and conclusion

In Scott Schneider, *Borel combinatorics of \(\mathbb N^\ell\)-shift actions and hypersmooth equivalence relations*, [arXiv:2611.20267v1](https://arxiv.org/pdf/2611.20267v1), Section 7, Definition 7.2, Proposition 7.3 and Question 7.4 (pp. 38–39), let \(J\) be a finite alphabet of size \(J\ge2\), let \(x\in J^{\omega^2}\), and let \(S\) denote horizontal shift,
\[
 (Sx)(i,j)=x(i+1,j).
\]
The horizontal graph \(G_{\bar e_1}\) is the symmetrization of \(x\mapsto Sx\). The source proves that its restriction to \(X_{\bar e_1}(J)\), the set from Definition 7.2 of those arrays with infinitely many non-eventually-constant rows, has Borel chromatic number three. Question 7.4 asks whether this restriction has a continuous finite colouring.

**Theorem.** For every integer \(J\ge2\) there exists a continuous proper colouring with at most \(J+4\) colours of the horizontal shift graph on the shift-invariant space
\[
 Y=\bigl\{x\in J^{\omega^2}:
            \exists j\in\omega\ (x(i,j))_{i\in\omega}
                   \text{ is not eventually constant}\bigr\}.
\]
Continuity is relative to the product topology with discrete alphabet. In particular, since \(X_{\bar e_1}(J)\subseteq Y\), this gives an affirmative answer to Question 7.4 for every finite alphabet. We use a larger domain than the question requires. Section 4 further reduces the number of colours to the optimal value three.

## 1. A continuous diagonal search

For \(x\in Y\) write
\[
 D(x)=\{(i,j)\in\omega^2:x(i,j)\ne x(i+1,j)\}.
\]
At least one row has infinitely many changes, so \(D(x)\ne\varnothing\). Put
\[
 m(x)=\min\{i+j:(i,j)\in D(x)\},\qquad
 r(x)=\min\{j:(m(x)-j,j)\in D(x),\ j\le m(x)\}.
\]
Equivalently, among all changes of minimum diagonal weight \(i+j\), take the one having the least row coordinate (hence largest horizontal coordinate). Both \(m,r:Y\to\omega\) are continuous into the discrete naturals: if \(m(x)=m\) and \(r(x)=r\), these two values are determined by examining the finitely many pairs of coordinates \((i,j),(i+1,j)\) with \(i+j\le m\).

Define a relatively clopen boundary set
\[
 B=\{x\in Y:r(x)=m(x)\}.
\]
Its defining condition means that the selected change occurs at horizontal coordinate \(0\). The tie-break is important: if \(x\in B\), no change of minimum weight can have a positive horizontal coordinate, since such a change would have smaller row coordinate than \(m(x)\).

There are two consequences of these definitions.

* If \(x\notin B\), a change of minimum weight occurs at positive horizontal coordinate. Under \(S\) it survives and its weight decreases by one. Every surviving change has decreased its weight by exactly one, so
  \[
  m(Sx)=m(x)-1. \tag{1}
  \]
  In particular the right side is nonnegative, as \(x\notin B\) gives \(m(x)\ge1\).

* If \(x\in B\), every change at positive horizontal coordinate has weight at least \(m(x)+1\), since none has minimum weight \(m(x)\). Hence
  \[
  m(Sx)\ge m(x). \tag{2}
  \]
  The minimum for \(Sx\) always exists since a non-eventually-constant row remains so after a shift.

Equation (1) already gives a continuous two-colouring of the graph induced on \(Y\setminus B\) by the parity of \(m\).

## 2. Clopen markers on the boundary

Define
\[
 M=
 \{x\in B:Sx\notin B\}
 \ \cup\
 \{x\in B:Sx\in B,\ m(Sx)=m(x)\}.
\]
This is relatively clopen in \(Y\): the shift is continuous and the integer-valued maps \(m,r\) are continuous into discrete spaces. Each \(x\in B\setminus M\) therefore satisfies
\[
 Sx\in B,\qquad m(Sx)>m(x). \tag{3}
\]
The inequality is strict by (2) and by the exclusion of the equality case.

**Claim.** Every \(x\in B\setminus M\) has a first positive forward shift \(S^t x\in M\).

Otherwise (3) inductively implies that every \(S^k x\) belongs to \(B\setminus M\) and the sequence \(m(S^k x)\) is strictly increasing, hence unbounded. Fix an arbitrary row \(j\). For all sufficiently large \(k\) we have \(m(S^k x)>j\). Were \(x(k,j)\ne x(k+1,j)\) for any such \(k\), the change at \((0,j)\) of \(S^k x\) would have weight \(j\), contradicting the definition of that minimum. Thus each row has no changes past some index and is eventually constant. This contradicts \(x\in Y\). ∎

Consequently define for \(x\in B\setminus M\)
\[
 t(x)=\min\{k\ge1:S^k x\in M\}.
\]
The integer-valued map \(t\) is continuous on its domain: the condition \(t(x)=k\) is the finite conjunction that the first \(k-1\) positive shifts avoid the clopen set \(M\) and the \(k\)-th belongs to \(M\).

If \(x,Sx\in B\setminus M\), then \(t(x)\ge2\) and
\[
 t(Sx)=t(x)-1. \tag{4}
\]
Thus the parity of \(t\) gives a continuous two-colouring of the graph induced on \(B\setminus M\).

It remains to colour \(M\). If both \(x,Sx\in M\), then both are in \(B\). The case \(Sx\notin B\) in the marker definition is therefore impossible. It follows that \(m(Sx)=m(x)=m\), say. As \(x\in B\), there is a change at \((0,m)\); hence
\[
 x(0,m)\ne x(1,m)=(Sx)(0,m).
\]
Therefore \(x\mapsto x(0,m(x))\) is a proper \(J\)-colouring of the graph induced on \(M\). This map is continuous, as \(m(x)\) is locally constant and evaluation at any fixed coordinate in the product is continuous.

## 3. The full continuous finite colouring

Give the three disjoint relatively clopen sets \(Y\setminus B,\ B\setminus M,\ M\) disjoint colour palettes. Explicitly, identifying the alphabet with \(\{0,\dots,J-1\}\), put
\[
 c(x)=
 \begin{cases}
  m(x)\bmod2,&x\in Y\setminus B,\\
  2+(t(x)\bmod2),&x\in B\setminus M,\\
  4+x(0,m(x)),&x\in M.
 \end{cases}
\]
This map takes values in the finite discrete set \(\{0,\dots,J+3\}\), is continuous on each of the three relatively clopen pieces, and hence continuous on \(Y\).

For every \(x\in Y\), the shifted array \(Sx\) also belongs to \(Y\). If \(x,Sx\) lie in different pieces they have different colours by disjointness of the palettes. If they lie in the same piece, they receive different colours by (1), (4), or the marker-colouring argument, respectively. This proves that \(c(x)\ne c(Sx)\) for every \(x\in Y\). Since the undirected horizontal graph is exactly the symmetrization of this directed shift, it follows that \(c\) is a proper continuous colouring of that graph on \(Y\).

Restriction to the source's \(X_{\bar e_1}(J)\) is continuous and proper, giving the requested finite colouring. ∎

## 4. Optimality: reducing the finite colouring to exactly three colours

In fact the continuous colouring above can be reduced to three colours, independently of \(J\). The horizontal graph on \(Y\) is generated by the continuous map \(S:Y\to Y\).

Suppose \(c:Y\to\{0,\dots,K-1\}\) is any continuous proper colouring, with \(K\ge4\). Form the word
\[
 w_x=(c(x),c(Sx),c(S^2x)).
\]
All shifts are still in \(Y\), adjacent letters in the word differ, and the words for adjacent vertices \(x,Sx\) have the overlap
\[
 w_x=(a,b,d),\qquad w_{Sx}=(b,d,e),
 \qquad a\ne b,\quad b\ne d,\quad d\ne e.
\]
Define a reduction rule
\[
 R_K(a,b,d)=
 \begin{cases}
 b,&b<K-1,\\
 \min(\{0,\dots,K-2\}\setminus\{a,d\}),&b=K-1.
 \end{cases}
\]
The second case is defined because at least three colours remain and at most two are forbidden. For overlapping words with centres \(b,d\), if both centres are below \(K-1\), they remain distinct; if exactly one is \(K-1\), its replacement explicitly avoids the other centre's unchanged colour. Both centres cannot equal \(K-1\) since they are adjacent. Thus the outputs for the two words differ. It follows that \(c'(x)=R_K(w_x)\) is a proper \(K-1\)-colouring of the same horizontal shift graph. The map is continuous by continuity of the shifts and of \(c\), since \(R_K\) is a map of finite discrete sets.

Starting with the finite continuous colouring already proved and iterating the reduction \(K-3\) times gives a continuous three-colouring on \(Y\). Schneider's Proposition 7.3 gives the Borel lower bound of three on \(X_{\bar e_1}(J)\subseteq Y\); hence
\[
 \chi_{\mathrm C}(G_{\bar e_1}\upharpoonright X_{\bar e_1}(J))
 =\chi_{\mathrm B}(G_{\bar e_1}\upharpoonright X_{\bar e_1}(J))=3.
\]
Indeed the same equality holds on \(Y\). This proves the stronger optimal statement for Question 7.4. The reduction also applies to the antidiagonal word used in the separate proof of the exact answer to Question 8.27.


## Scope and source check

The construction does not use a choice of the first whole non-eventually-constant row, the noncontinuous step in the Borel colouring of Proposition 7.3. All diagonal searches and marker tests are finite at each input. Its only infinitary hypothesis is that at least one row is not eventually constant: this proves termination of the forward marker search. No claim is made for the complementary all-eventually-constant-row domain or for the other open conjectures in the paper.

This is a complete paper proof, not a Lean formalization. The original arXiv v1 PDF, Definition 7.2 and Question 7.4 were checked. Targeted source/title/author searches, World Research State paper and answer index, and public Hexagon/aiXiv searches on 2026-12-27 did not identify another answer to this particular question. This is not an absolute guarantee of priority or an expert referee report.


Direct public Hexagon catalog queries on 27 December 2026 for `2611.20267`, `continuous coloring shift` and `hypersmooth` all returned zero matching works. This additional check is not an exhaustive priority guarantee. The argument has been independently AI-reviewed against the source statement, not human-refereed.
