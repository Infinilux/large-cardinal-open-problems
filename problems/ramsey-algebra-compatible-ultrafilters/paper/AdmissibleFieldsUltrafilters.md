# Two questions on admissible fields and compatible ultrafilters

**Status:** candidate solutions to the first two explicit questions in Section 7 of Wen Chean Teh, *Ramsey algebras and the existence of idempotent ultrafilters*, [arXiv:1501.07353v1](https://arxiv.org/abs/1501.07353), published in *Archive for Mathematical Logic* 55 (2016), 475–491. The answers are, respectively, **no** and **yes**, already with elementary countable Boolean algebras. A stronger construction also realizes an associative operation without an idempotent compatible ultrafilter. No solution to Carlson's general idempotent-ultrafilter problem for Ramsey algebras is claimed.

## 1. Definitions and the exact questions

Work in ZFC and write \(\omega=\{0,1,\ldots\}\). As in Teh, a field of sets on \(\omega^n\) is a Boolean subalgebra of its power set containing every singleton. A family \(\mathfrak A=(\mathcal A_n)_{n\ge1}\) is **admissible** if each \(\mathcal A_n\) is such a field and, for \(n\ge2\), the following preserve membership in the indicated fields:

* cyclic rotation of the coordinates preserves \(\mathcal A_n\);
* fixing the first coordinate to any \(c\in\omega\) sends a set in \(\mathcal A_n\) to its section in \(\mathcal A_{n-1}\).

These are Teh's Definition 4.5. In particular, fixing arbitrary coordinates is permitted by rotations and repeated sections.

For \(Y\in\mathcal A_{n+1}\) and \(\bar a\in\omega^n\), let
\[
 Y_{\bar a}=\{b\in\omega:(\bar a,b)\in Y\}.
\]
The preceding section property ensures \(Y_{\bar a}\in\mathcal A_1\). An ultrafilter \(U\) on \(\mathcal A_1\) is an **\(\mathfrak A\)-ultrafilter** if, for all such \(Y\) and \(n\ge1\),
\[
 D_U(Y):=\{\bar a\in\omega^n:Y_{\bar a}\in U\}\in\mathcal A_n. \tag{1}
\]
This is Teh's Definition 4.8. We use “compatible” as shorthand for this property.

The first paragraph of Teh's Section 7 asks whether the construction giving countable admissible extensions of prescribed countable families \(S_n\subseteq\mathcal P(\omega^n)\) can always be refined to make every ultrafilter on \(\mathcal A_1\) compatible. It next asks whether an admissible family exists for which only the principal ultrafilters are compatible.

The following two constructions answer exactly these questions. Countability in the first question is essential: without it the full power-set family trivially makes all ultrafilters compatible.

## 2. A prescribed countable family preventing compatibility of all ultrafilters

For \(i\in\omega\), let
\[
 E_i=\{j\in\omega:\text{the }i\text{-th binary digit of }j\text{ is }1\},
 \qquad
 Y=\{(i,j)\in\omega^2:j\in E_i\}.
\]
Take the prescribed family \(S_2=\{Y\}\) and \(S_n=\varnothing\) for \(n\ne2\). Equivalently one may include any other prescribed countable sets along with \(Y\).

Suppose \(\mathfrak A\) is admissible and extends these prescribed families. Fixing the first coordinate of \(Y\) gives \(E_i\in\mathcal A_1\) for every \(i\). We claim that if every ultrafilter on \(\mathcal A_1\) is compatible, then necessarily
\[
 \mathcal A_1=\mathcal P(\omega).                           \tag{2}
\]

Indeed, fix an arbitrary \(H\subseteq\omega\). The collection of sets
\[
 \{E_i:i\in H\}\ \cup\ \{\omega\setminus E_i:i\notin H\}
\]
has the finite intersection property: any finite specification of binary digits is realized by infinitely many nonnegative integers, for example by fixing their residue modulo \(2^k\) with \(k\) larger than every specified index. It still has the finite intersection property after adjoining all cofinite sets. Because \(\mathcal A_1\) contains singletons and is a field of sets, all these cofinite sets belong to it. By the Boolean ultrafilter extension theorem, the collection extends to a proper ultrafilter \(U_H\) on \(\mathcal A_1\), which is nonprincipal since it contains all cofinite sets.

By construction \(E_i\in U_H\) if and only if \(i\in H\). Therefore
\[
 D_{U_H}(Y)=\{i:E_i\in U_H\}=H.
\]
Compatibility of \(U_H\) would require \(H\in\mathcal A_1\). If all ultrafilters are compatible, this applies to every \(H\subseteq\omega\), proving (2). Thus \(\mathcal A_1\) cannot be countable. In fact, the same obstruction works even if compatibility is demanded only of **all nonprincipal** ultrafilters.

This is a negative answer to the first question. It does not deny Teh's result supplying some compatible nonprincipal ultrafilter in an appropriate countable extension. It shows that compatibility cannot simultaneously be guaranteed for every ultrafilter of the first field, for arbitrary prescribed countable data. No restrictions on a prescribed collection of operations are used; the obstruction applies already to the empty collection (and hence also to the identity operation alone).

## 3. A countable admissible family with precisely the principal compatible ultrafilters

Let \(\mathcal F\) be the field of finite and cofinite subsets of \(\omega\). Fix the relation
\[
 Z=\{(a,b)\in\omega^2:a\text{ is even and }a\leq b\}.
\]
Its rows and columns satisfy
\[
 Z_a=
 \begin{cases}
 \{b:b\ge a\},&a\text{ even},\\
 \varnothing,&a\text{ odd},
 \end{cases}
 \qquad
 Z^b=\{a:a\le b,\ a\text{ even}\}.
\]
All rows are in \(\mathcal F\) (cofinite or empty), and every column is finite.

Define \(\mathcal A_n\) to be the Boolean algebra of subsets of \(\omega^n\) generated by all the following sets:

1. unary cylinders \(\{\bar x:x_i\in F\}\), with \(1\leq i\leq n,\ F\in\mathcal F\);
2. relational cylinders \(\{\bar x:(x_i,x_j)\in Z\}\), with distinct indices \(1\leq i,j\leq n\) in either order.

Here \(\bar x=(x_1,\ldots,x_n)\). Since there are countably many generators, every \(\mathcal A_n\) is countable. Intersecting \(n\) singleton unary cylinders gives an arbitrary singleton in \(\omega^n\), so the fields satisfy Teh's singleton convention.

Permuting coordinates permutes the generators. Fixing any coordinate converts a generator into one of the following: a generator on the remaining coordinates, the full set, the empty set, or a unary cylinder from a row or column of \(Z\). The latter cylinders are allowed because rows and columns lie in \(\mathcal F\). Sections commute with Boolean operations, so all sections of members of \(\mathcal A_n\) belong to the appropriate lower field. This proves admissibility; in fact the family also permits arbitrary coordinate permutations and insertion of dummy coordinates.

There is no two-coordinate generator when \(n=1\), so \(\mathcal A_1=\mathcal F\) exactly. The unique nonprincipal ultrafilter on \(\mathcal F\) is \(U_\infty\), the family of cofinite sets. To see uniqueness, a proper ultrafilter containing no singleton contains no finite set and must therefore contain each cofinite set. But \(Z\in\mathcal A_2\) and
\[
 D_{U_\infty}(Z)=\{a:Z_a\in U_\infty\}
               =\{a:a\text{ even}\}\notin\mathcal A_1.
\]
Consequently \(U_\infty\) is not compatible.

Conversely, for any \(c\in\omega\), the principal ultrafilter \(U_c=\{F\in\mathcal A_1:c\in F\}\) satisfies
\[
 D_{U_c}(Y)=\{\bar a:(\bar a,c)\in Y\}\in\mathcal A_n
 \quad (Y\in\mathcal A_{n+1})
\]
by admissibility. This also verifies Teh's Proposition 4.10 directly for the construction. Thus the compatible ultrafilters are precisely the principal ones, answering the second question affirmatively.

## 4. Strengthening: all polynomial operations, and an associative operation with no compatible idempotent

The preceding counterexample can be made closed under substitutions for a substantial collection of actual operations, not merely coordinate permutations and fixed-coordinate sections.

Keep the same relation \(Z\) and finite-cofinite field \(\mathcal F\). For each \(n\), now let \(\mathcal B_n\) be the Boolean field generated by the sets of the following forms:
\[
 \{\bar x:P(\bar x)\in F\}, \quad F\in\mathcal F,
 \qquad
 \{\bar x:(P(\bar x),Q(\bar x))\in Z\},                    \tag{3}
\]
where \(P,Q\in\omega[x_1,\ldots,x_n]\) are polynomials with nonnegative integer coefficients. In the second type of generator require that the actual variable supports of \(P\) and \(Q\) be disjoint. Constant polynomials have empty support. Singletons, countability, coordinate-permutation closure and closure under dummy-coordinate insertion hold as above. Substituting a constant for a coordinate in a polynomial leaves a polynomial of the same kind, and cannot destroy disjointness of the supports. This proves closure under sections and hence admissibility of \(\mathfrak B=(\mathcal B_n)_{n\ge1}\).

We check explicitly that \(\mathcal B_1=\mathcal F\), not a larger field. A nonconstant unary polynomial over \(\omega\) with nonnegative coefficients tends to infinity on \(\omega\), and therefore has finite fibres and finite preimages of finite sets. The inverse image of a cofinite set is cofinite. A constant polynomial has only full or empty inverse images of a set. Thus a first-type generator in arity one is in \(\mathcal F\). For a second-type generator in one variable, disjointness of supports makes at least one of the two polynomials constant. Its truth set is then the inverse image under the other polynomial of a fixed row or column of \(Z\), again finite or cofinite (or full or empty). All unary generators lie in \(\mathcal F\), and the identity polynomial generates every member of \(\mathcal F\), proving equality.

Every polynomial \(f:\omega^m\to\omega\) with nonnegative integer coefficients is a \(\mathfrak B\)-operation in the sense of Teh's Definition 4.13. That definition requires, for every \(Y\in\mathcal B_n\), that
\[
 \{(a_1,\ldots,a_{n+m-1}):
       (a_1,\ldots,a_{n-1},f(a_n,\ldots,a_{n+m-1}))\in Y\}
 \in\mathcal B_{n+m-1}.
\]
In (3) this substitution simply composes nonnegative integer polynomials with the indicated polynomial in new coordinates. If \(x_n\) occurs in one of \(P,Q\), it does not occur in the other, and all the variables introduced in its place are fresh relative to the other old coordinates. Hence disjoint supports remain disjoint. The preimage property for Boolean combinations follows by preservation of Boolean operations under preimages. This proves the assertion about operations.

The basic relation \(Z\) is itself in \(\mathcal B_2\), using \(P=x_1,\ Q=x_2\). Therefore exactly the same obstruction as in Section 3 shows that only principal ultrafilters are \(\mathfrak B\)-ultrafilters, even in this larger family of fields.

For example, the binary operation \(f(a,b)=a+b+1\) is associative and is a \(\mathfrak B\)-operation. On principal ultrafilters its induced operation is
\[
 f_*^{\mathfrak B}(U_a,U_b)=U_{a+b+1},
\]
since the tensor product of the principal ultrafilters on a relation amounts to testing \((a,b)\) for membership, and pushing it forward tests the value \(a+b+1\). Distinct natural numbers induce distinct principal ultrafilters by the singleton property. As \(a+a+1\ne a\) for every \(a\in\omega\), no principal ultrafilter is idempotent for this induced operation. There are no other compatible ultrafilters. Hence an associative \(\mathfrak B\)-operation on this countable admissible family need not have any compatible idempotent ultrafilter.

This last observation illustrates the limitation of the semigroup-extension framework from Teh's Theorem 4.18 and its following discussion. Section 7 separately states that such a failure of idempotence can occur, so we give the example as a strengthening of the construction, not as a third independent open-question solution. It does not answer Carlson's question about idempotent ultrafilters on full power sets, nor the distinct issues later in Section 7.

## 5. Status and attribution

The two elementary constructions above answer the exact first-paragraph questions of Section 7 with a negative and an affirmative answer, respectively. The polynomial strengthening is an application of the second construction. The source article and the author's available indexed subsequent work, the repository, and publicly searchable mathematical research indexes (including the available WRS paper/answer catalogues, Hexagon public indexing, Aixiv, Transoperability and trureturing) were checked for previously reported matching answers. No matching prior answer was located in those checks. An exhaustive live Hexagon catalogue check was not available in this round. These are paper-proof candidates; no claim of peer-review or assured priority is made.

**Reference.** Wen Chean Teh, *Ramsey algebras and the existence of idempotent ultrafilters*, [arXiv:1501.07353v1](https://arxiv.org/abs/1501.07353), [PDF](https://arxiv.org/pdf/1501.07353v1), especially §2, Definitions 4.5, 4.8, 4.13, Proposition 4.10, and §7 (p. 14 of the preprint).
