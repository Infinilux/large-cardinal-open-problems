# Appendix: all finite fields admit a choice-free basis

This extends the construction in `ChoiceFreeInfiniteTensorBasis.md` beyond the original three-element-field MathOverflow question. It is the same problem family, not an additional independent open problem.

**Theorem (ZF).** If F is any finite field, the algebraic tensor product of countably many copies of the one-dimensional F-vector space has a Hamel basis in ZF.

*Proof.* Let $m=|F^\times|$ and $X=(F^\times)^\omega$. With coordinatewise tensor relations as in the main note, write $V=\bigoplus_{q\in Q}L_q$, where $Q=X/E_0$ and each $L_q$ is one-dimensional with all of its nonzero elements represented by some $t_x$, $x\in q$. The proof in §1 of the main note works unchanged: ratios across finite sets of differing coordinates are nonzero elements of F, and ratios give the isolating linear functional on each line. In the case m=1 the claim is immediate. Assume m≥2.

### Disjoint companion injections with finite ancestry

Fix a bijection $\omega\times\omega\to\omega$, so that each input sequence can also be viewed as an infinite array of rows. For $q=[x]_{E_0}\in Q$ define $\nu(q)\in\omega$ to be the least row number of x which is not eventually constantly 1, if one exists, and zero otherwise. This definition is invariant under finite changes of the full sequence.

There are exactly m−1 nonidentity elements of $F^\times$. Fix a listing $c_2,\ldots,c_m$ of these elements (one finite listing, available in ZF). For each r=2,…,m define the sequence map $\delta_r:X\to X$ as follows, for input x with $n=\nu([x]_{E_0})$:

* row n+1 of the output is constantly $c_r\ne1$;
* row n+2 of the output is the original sequence x in its fixed coordinate order, with each coordinate repeated exactly r times;
* every other output row is constantly 1.

This uses only explicit coordinate placements. Finite changes in x do not change n, and they change exactly r copies of each changed coordinate of the output. Set
\[
d_r([x]_{E_0})=[\delta_r(x)]_{E_0}.
\]
Each $d_r$ is thus a well-defined injection on Q. If two images are equivalent, their first non-eventually-one row numbers are equal, so their input levels coincide; their constant marker rows must then have equal marker values, giving the same r. Equality modulo finite changes of their repeated-data rows gives equality modulo finite changes of their inputs. In particular the images of different $d_r$ are disjoint. Also
\[
\nu(d_r(q))=\nu(q)+1.
\]
Thus the directed graph whose edges are $q\to d_r(q)$ has a unique parent whenever there is a parent, and following parents terminates after finitely many steps (at most $\nu(q)$), since each parent step decreases the nonnegative integer level. Define the depth of q as the distance to its unique parentless ancestor. Every vertex has precisely m−1 distinct children, of depth one greater.

For every even-depth q form the block of indices
\[
E_q=\{q,d_2(q),\ldots,d_m(q)\}.
\]
The blocks partition Q: every even-depth index belongs to its own block and every odd-depth index to the block of its unique even-depth parent.

### A Vandermonde basis of each block

For one even-depth q, put $d_1(q)=q$ and $\delta_1(x)=x$. Given a nonzero $u\in L_q$ and r=1,…,m, define
\[
w_r(u)=t_{\delta_r(x)}\quad\text{for any }x\in q\text{ with }t_x=u.
\]
If x,y represent the same nonzero tensor in q, the finite product of their coordinate ratios is 1. Their repeated outputs have ratio product equal to the r-th power of this product, again 1, because the markers and the input level are the same. Thus w_r is well-defined without choosing a sequence representative. More generally,
\[
w_r(\lambda u)=\lambda^r w_r(u)\qquad(\lambda\in F^\times).
\]
Indeed a finite scalar change of input with ratio product λ is copied exactly r times, and every nonzero vector of the line is represented by such a change.

Define the unordered set of vectors
\[
B_q=\left\{\sum_{r=1}^m w_r(u):u\in L_q\setminus\{0\}\right\}.
\]
It is a basis of the block summand $\bigoplus_{r=1}^m L_{d_r(q)}\u0005. To check this for one q, fix temporarily a nonzero u. The vectors defining the set have coordinates $(\lambda^1,\ldots,\lambda^m)\u0005 as λ runs through the m distinct nonzero field elements, in the coordinate basis $w_1(u),\ldots,w_m(u)\u0005. The corresponding square matrix, after taking the nonzero scalar λ out of each row, is the Vandermonde matrix of the distinct field elements with columns of powers 0 through m−1. It is invertible over F. Therefore these m vectors are distinct, linearly independent and span the block. In particular the argument needs no choice of a generator of every line: the basis B_q is defined as the whole set of values over all nonzero u.

Finally $\bigcup_{q\text{ of even depth}}B_q$ is a set obtained by replacement and union. It is a basis of V by the direct-sum decomposition across the disjoint blocks and the finite-support argument in the main note. This proves the assertion in ZF for every finite field. $\square$

The Baire-category obstruction to simple-tensor bases can likewise be seen for every finite field with at least three elements: a simple-tensor basis would choose one scalar orientation per $E_0$ class. The set of sequence representatives of the chosen generators is invariant under finite coordinate changes of total ratio 1, and its m translates by multiplying one coordinate by each nonzero field element form a partition of the full product. The invariant set is meager or comeager whenever it has the Baire property: any basic prefix can be sent to any other of the same length by finite changes of total ratio 1, compensating in one coordinate beyond the prefix. Its m translates are homeomorphic images with the same category status. For m≥2 both the all-meager and all-comeager alternatives contradict the Baire theorem and disjointness. This is a conditional obstruction to *simple* bases only, not to the arbitrary basis constructed above.

## Independent AI audit

The row coding gives disjoint images and strictly increasing finite levels, including input sequences with every row eventually 1 (assigned level 0). Every index has at most one parent, so the even-depth blocks partition the quotient without selecting representatives. Repetition raises finite ratio products to the r-th power, ensuring the unordered Vandermonde basis definition is independent of the choice of representative. This is a stronger candidate paper theorem, not an additional independently counted question; no Lean or peer-review claim.
