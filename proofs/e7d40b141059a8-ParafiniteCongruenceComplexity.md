# The exact possible Borel complexity of parafinite congruences

**Source and scope.** [MathOverflow 459636, "Can the set of parafinite congruences be descriptive-set-theoretically complicated?"](https://mathoverflow.net/questions/459636/can-the-set-of-parafinite-congruences-be-descriptive-set-theoretically-complicat), asked December 2, 2023 by Noah Schweber. For a fixed algebra on a countable underlying set in a finite signature, a congruence is called *parafinite* if it is the largest congruence contained in an equivalence relation having finitely many classes. The two explicit questions are whether the set of such congruences can be non-Borel, and whether it can be non-\(\boldsymbol\Sigma^0_2\).

**Answers.** No to the first, yes to the second. More precisely, the set of parafinite congruences of *any* countable algebra in a countable finitary signature is \(\boldsymbol\Sigma^0_3\). This bound is optimal: it is \(\boldsymbol\Sigma^0_3\)-complete for a specific countable algebra with just one binary operation. The proof is self-contained.

## 1. The syntactic-kernel test

Let \(A\) be an algebra as above, and let \(\operatorname{Con}(A)\) be its space of congruences, represented as a closed subspace of \(2^{A\times A}\) with the product topology. The congruence axioms describe a closed set because every violation of equivalence-relation laws or compatibility with a finitary operation is witnessed by finitely many coordinates.

A *unary polynomial* of an algebra is a term operation with one variable \(z\) and any finitely many named constants from the algebra. Variables may occur repeatedly, and the term consisting of \(z\) alone is included. Such terms form a countable collection, denoted by \(\mathcal P\) for the algebra \(A\).

Given any equivalence relation \(E\) on an algebra \(B\), define

\[
R_E(u,v)\quad\Longleftrightarrow\quad
  (\forall p\text{ unary polynomial of }B)\ p(u)\,E\,p(v).
\]

This is the largest congruence contained in \(E\). It is an equivalence relation, and the identity polynomial shows it is contained in \(E\). To see it is compatible with a basic \(m\)-ary operation \(f\), suppose \(u_i R_E v_i\) for every argument. For any unary polynomial \(p\), replace the arguments of \(p\circ f\) one at a time. Each replacement evaluates a unary polynomial in its single replaced argument, with all other arguments held as parameters. Thus its two outputs are \(E\)-equivalent; transitivity of \(E\) gives \(p(f(\bar u)) E p(f(\bar v))\). This proves compatibility. Finally, any congruence contained in \(E\) is preserved by every unary polynomial and therefore contained in \(R_E\).

For a congruence \(\rho\) on \(A\), put \(B=A/\rho\). It follows that \(\rho\) is parafinite if and only if for some positive finite \(k\) there is a coloring \(c:B\to\{0,\ldots,k-1\}\) such that

\[
\forall u,v\in B\ (u\ne v\Longrightarrow
  \exists p\text{ unary polynomial of }B\ [c(p(u))\ne c(p(v))]).
\tag{1}
\]

Indeed if an equivalence relation witnesses parafiniteness, it contains \(\rho\), and hence descends to a finite-class equivalence relation on the quotient. Coloring its classes makes (1) equivalent to the quotient relation \(R_E\) being equality. Conversely pull the equivalence relation of any coloring in (1) back to \(A\). Every unary polynomial of the quotient is obtained by applying a term in \(\mathcal P\) using representatives of its finitely many constants. This justifies using the same fixed term collection for all quotients.

## 2. A compactness/category characterization

Fix \(\rho\in\operatorname{Con}(A)\), and write \([a]\) for the class of \(a\in A\) in \(B\). For any \(a,b\) with distinct classes define a graph edge family on the quotient by

\[
G^\rho_{a,b}
 =\bigl\{\{[p(a)],[p(b)]\}:p\in\mathcal P,\ [p(a)]\ne[p(b)]\bigr\}.
\tag{2}
\]

These are unordered pairs of distinct vertices. The edge family is nonempty since the identity polynomial is allowed. Condition (1) demands at least one bichromatic edge in every family (2). It does not demand proper graph-coloring of all edges.

Call \(\rho\) *good for \(k\)* if every finite subfamily of the constraints (2) whose edge families are finite can simultaneously be met with \(k\) colors; that is, a coloring of the quotient can give at least one bichromatic edge in each of the finitely many specified edge families. Only finitely many quotient vertices occur in such a partial problem, so the coloring can equally well be sought just on those vertices.

**Claim.** The congruence \(\rho\) is parafinite exactly when it is good for at least one positive finite \(k\).

Necessity is immediate from (1). For sufficiency, use the compact space \(\{0,\ldots,k-1\}^B\) of all \(k\)-colorings. Every condition of having a bichromatic edge in a finite nonempty edge family (2) is clopen. Goodness for \(k\) says precisely that these clopen subsets have the finite intersection property. Thus by compactness there is a coloring \(c_0\) satisfying all conditions whose edge families are finite.

Next use an independent coloring from the Baire space \(2^B\). The condition for an *infinite* edge family (2) to have a bichromatic edge is open and dense. Openness follows because an individual bichromatic edge is a finite-coordinate witness. Density follows because any finite partial coloring leaves an endpoint of some edge uncolored: only finitely many edges can have both endpoints inside a fixed finite domain. If necessary color both endpoints of such an edge, or color the uncolored endpoint opposite to its already colored partner. Thus every nonempty basic cylinder can be refined so as to meet the condition.

There are countably many pairs \(a,b\) and therefore countably many of these dense open requirements. The product \(2^B\) is compact metrizable, hence a Baire space, so there is one coloring \(c_1\) meeting all infinite-edge-family requirements. If there are no such requirements, any \(c_1\) works. The product coloring \(c(u)=(c_0(u),c_1(u))\) has at most \(2k\) colors and satisfies every requirement (1). This proves the claim. The use of a separate binary coloring is important: the infinite-family requirements need not be dense among the colorings that already satisfy the finite-family requirements.

## 3. The upper bound is \(\boldsymbol\Sigma^0_3\)

For fixed \(k>0\), we show that not being good for \(k\) is an \(F_\sigma\) subset of \(\operatorname{Con}(A)\).

An obstruction is witnessed by finitely many pairs of elements \((a_1,b_1),\ldots,(a_m,b_m)\) and, for each pair, a finite list of unary polynomials \(p_{i,1},\ldots,p_{i,l_i}\). We impose three requirements on the variable congruence \(\rho\).

1. The classes \([a_i]\) and \([b_i]\) are distinct for every \(i\).
2. Each displayed finite polynomial list exhausts the edge family (2) for its pair. Explicitly, for every \(p\in\mathcal P\), either \(p(a_i)\,\rho\,p(b_i)\), or for some listed \(p_{i,j}\) its two quotient images are equal to the listed two quotient images, in one of the two possible orders.
3. The finite problem of coloring the quotient images of all displayed \(p_{i,j}(a_i)\), \(p_{i,j}(b_i)\) with \(k\) colors, so that for every \(i\) some listed pair has different colors, is unsatisfiable.

For fixed data the first requirement is clopen. The second is closed: for each particular polynomial \(p\), the indicated disjunction is a condition on finitely many \(\rho\)-coordinates, hence clopen; then take the countable intersection over all polynomials. The third is clopen too. It depends only on the equivalence pattern of \(\rho\) on the finite set of all the displayed actual outputs in \(A\). For each such pattern there is a well-defined finite coloring problem; testing its unsatisfiability depends only on this finite pattern. Listed terms that give loops do not help to satisfy the different-color requirement and cause no difficulty.

Consequently a fixed tuple of obstruction data describes a closed set. There are only countably many possible tuples of elements and unary terms. Their union is exactly the set of congruences that are not good for \(k\): a listed obstruction certifies failure, and every failure has finite witnesses and finite exhausting lists by its definition. Thus the bad set is \(\boldsymbol\Sigma^0_2\) and goodness for \(k\) is \(\boldsymbol\Pi^0_2\). Using the claim from Section 2,

\[
P_A=\bigcup_{k=1}^{\infty}\{\rho:\rho\text{ is good for }k\}
\quad\in\quad\boldsymbol\Sigma^0_3.
\tag{3}
\]

This proves the negative answer to the source's non-Borel question, uniformly for all such algebras. The same upper bound holds in the ambient space \(2^{A\times A}\), since the congruence space is closed and each relative \(G_\delta\) is the intersection of that closed space with an ambient \(G_\delta\).

## 4. An explicit one-operation algebra attaining the bound

We construct one fixed countably infinite algebra \(A\) having a single binary operation \(*\). For every bit matrix \(x\in2^{\omega\times\omega}\) we define a congruence \(\rho_x\) continuously in \(x\), with the following equivalence:

\[
\rho_x\text{ is parafinite}\quad\Longleftrightarrow\quad
\{n: \{j:x(n,j)=1\}\text{ is finite}\}\text{ is finite}.
\tag{4}
\]

Let \(m_n=n+2\) and let the underlying set consist of the following disjoint named elements and groups:

* two distinguished elements \(\bot,\top\);
* root groups \(R_{n,s}=\{r_{n,s,i}:0\leq i<m_n\}\) for all \(n,s\in\omega\);
* terminal groups \(T_{n,j}=\{t_{n,j,i}:0\leq i<m_n\}\) for all \(n,j\in\omega\);
* a control set \(K\) consisting of a distinguished key \(h\), selector keys \(q_{n,j}\), shift keys \(p_k\), root-test keys \(d^R_{n,s}\), and terminal-test keys \(d^T_{n,j}\), with the indicated natural-number indices ranging independently over all naturals.

All names here represent ordinary pairwise distinct elements, not additional symbols in the algebraic signature. This is a countably infinite set and can be identified with \(\mathbb N\) by any fixed enumeration. Define the one binary operation on this set by the following complete table (unlisted products always equal \(\bot\)):

| First argument | Second argument | Output |
| --- | --- | --- |
| \(u\in K\) | \(v\in K\) with \(v=h\) or \(v=u\) | \(\top\) |
| \(r_{n,s,i}\) | \(q_{n,j}\) with \(j\geq s\) | \(t_{n,j,i}\) |
| \(r_{n,s,i}\) | \(d^R_{n,s}\) | \(\top\) |
| \(t_{n,j,i}\) | \(p_k\) | \(t_{n,j,(i+k)\bmod m_n}\) |
| \(t_{n,j,i}\) | \(d^T_{n,j}\) | \(\top\) |
| any other pair | | \(\bot\) |

In particular an argument outside \(K\) in the second position makes the output bottom, regardless of the first position. Both distinguished elements in the first position always give bottom. Roots in the first position only act nontrivially on a matching selector with sufficiently large index, or their own group-test key. Terminals in the first position only act nontrivially on shift keys or their own group-test key. Controls in the first position test equality with the second control (and all give top when the second argument is \(h\)); non-control first arguments give bottom for that key. Thus the table completely specifies both elementary translation directions, including root and terminal arguments in the second position.

For each \(x\), let \(\rho_x\) identify every element of a terminal group \(T_{n,j}\) into one class if \(x(n,j)=0\), and leave each element of that group in a separate singleton class if \(x(n,j)=1\). No elements in different groups are identified, and all roots, controls and distinguished elements remain distinct. This is an equivalence relation. To check compatibility, the only nontrivial argument substitution changes one terminal to another in the same inactive group. If this is the first argument, a shift key maps it within that same terminal group, a matching terminal-test key always gives top, and all other products give bottom. Thus the two outputs are identified. If this is the second argument, both products are bottom regardless of the first argument. Consecutively changing both arguments then verifies the congruence law. The map \(x\mapsto\rho_x\) is continuous, because whether any two named distinct elements are identified is either constantly false or the assertion of a single coordinate of \(x\) being zero; equality with oneself is constantly true.

We prove (4).

### 4.1 Infinitely many finite rows obstruct every finite coloring

Suppose the \(n\)-th row of \(x\) contains finitely many ones. Choose \(s\) greater than every column containing a one in that row (if there are none, any \(s\) works). In the quotient \(B_x=A/\rho_x\), the \(m_n\) roots in \(R_{n,s}\) are still pairwise distinct. But any two of them have the same output when used as the first argument against any fixed second argument: a matching selector with \(j\geq s\) necessarily maps both into a collapsed terminal group, their matching group test is independent of \(i\), and all other products are bottom. When used as a second argument, both give bottom.

For two roots \(u,v\) in this particular group, every unary polynomial whose term is not the bare variable therefore has equal values at \(u,v\). Here the statement includes polynomials with repeated variables: induct on their term expression. A constant has equal values; a variable has the two named root values. At the outer operation of a compound term, if both input subterms have equal values there is nothing to prove. If the second subterm is the variable, then both second inputs are roots, so both outputs are bottom. Otherwise the second inputs coincide; if the first subterm is the variable, the equal-output translation property for this root group applies. The remaining case is again equality of both inputs. This establishes the asserted induction for every unary polynomial.

Hence a coloring as in (1) must assign *distinct* colors to all \(m_n\) roots of \(R_{n,s}\), since the identity polynomial is the only possible exception to equality of their polynomial images. If infinitely many rows have finitely many ones, those rows have unbounded indices \(n\) and \(m_n=n+2\) is unbounded on them. No finite number of colors can then satisfy (1).

### 4.2 Finitely many finite rows admit a finite coloring

Now suppose only finitely many rows of \(x\) have finitely many ones. Choose an integer \(k\geq2\) at least \(m_n\) for each of those finitely many row indices. We describe one coloring of the actual quotient \(B_x\) with colors \(0,\ldots,k-1\):

* Color bottom by 0, top by 1, and all controls by 0.
* If the row \(n\) has only finitely many ones, give its root \(r_{n,s,i}\) color \(i\) for every \(s\). For every infinite-one row, color all its roots 0.
* In an active terminal group \(T_{n,j}\) with \(x(n,j)=1\), color index 0 by 1 and all other indices by 0. In an inactive group, color the single collapsed quotient class 0.

The last rule makes the definition well-defined on classes. We verify all distinct pairs of quotient elements satisfy (1), writing their names for the corresponding classes.

* Among roots in the same group of a finite-one row, different indices have different colors already.
* Among roots \(r_{n,s,i},r_{n,s,i'}\) of a group in an infinite-one row, choose an active column \(j\geq s\). With \(i\ne i'\), their images under the selector translation \(z\mapsto z*q_{n,j}\) are distinct terminal indices. Apply a shift \(z\mapsto z*p_\ell\) with \(\ell+i\equiv0\pmod{m_n}\). The first image then has terminal color 1, the second terminal color 0. Their composition is a unary polynomial as required.
* Two distinct elements of the same terminal group must be from an active group. The same shift translation distinguishes their colors.
* Two elements of different root/terminal groups are distinguished by the matching group-test key of either of them: its own group maps to top and the other group to bottom. The same test distinguishes any group element from either distinguished element \(\bot,\top\).
* Any control is distinguished from any non-control by the translation \(z\mapsto z*h\), which gives top for controls and bottom for non-controls.
* For two distinct controls, at least one is not \(h\). Use that control itself as the second argument: it maps to top and the other control to bottom.
* The two distinguished elements bottom and top have different colors without any translation.

These cases exhaust every distinct pair. Hence the coloring satisfies (1) and \(\rho_x\) is parafinite. Together with Section 4.1 this proves (4). In fact the least number of colors in (1) is exactly

\[
\max\left(\{2\}\cup\{m_n:\text{row }n\text{ has finitely many ones}\}\right)
\]

when the maximum is finite, and otherwise no finite coloring works: Section 4.1 proves the lower bound for each finite row, two colors are necessary since there are distinct quotient elements, and the construction realizes their maximum.

## 5. The continuous lower bound

Write

\[
S=\left\{x\in2^{\omega\times\omega}:
   \exists N\ \forall n\geq N\ \forall J\ \exists j\geq J\ x(n,j)=1\right\}.
\]

This is the standard \(\boldsymbol\Sigma^0_3\) set of matrices having infinitely many ones in all but finitely many rows. It is \(\boldsymbol\Sigma^0_3\)-complete, as the following elementary continuous reduction shows.

Let \(D\subseteq2^\omega\) be any \(\boldsymbol\Sigma^0_3\) set, and write it as \(D=\bigcup_n D_n\) with \(D_n\) increasing \(G_\delta\) sets (replace each by the finite union of its predecessors if needed). Write \(D_n=\bigcap_i U_{n,i}\), where \(U_{n,i}\) is open. For \(z\in2^\omega\) and \(j\geq0\) define

\[
\ell_{n,j}(z)=\max\{m\leq j: [z\upharpoonright j]\subseteq U_{n,i}
                                      \text{ for every }i<m\},
\]

and set \(\ell_{n,-1}=0\). Here \([z\upharpoonright j]\) denotes the cylinder of extensions of that finite prefix. For fixed \(n,z\) the sequence of these integers is nondecreasing. It is unbounded exactly if \(z\in D_n\): if all the open sets contain \(z\), every fixed finite collection contains some common prefix cylinder and is eventually counted; if one omits \(z\), its index bounds every count. Set

\[
x_z(n,j)=1\quad\Longleftrightarrow\quad \ell_{n,j}(z)>\ell_{n,j-1}(z).
\]

Each coordinate of \(x_z\) depends only on the first \(j\) digits of \(z\), so this map is continuous. Row \(n\) has infinitely many ones precisely when \(z\in D_n\). Consequently, since the sets \(D_n\) increase, \(z\in D\) exactly when \(x_z\in S\). This proves the asserted completeness on Cantor space.

For clarity, \(S\) is not \(F_\sigma\) even without invoking strictness of the Borel hierarchy: matrices with infinitely many ones in every row form a comeager set, so \(S\) is comeager. Its complement is dense, since any finite assignment of bits can be extended to a matrix having only finitely many ones in every row. Every closed subset of \(S\) thus has empty interior, so an \(F_\sigma\) representation of \(S\) would make it meager, contradicting the Baire category theorem.

By (4), \(x\mapsto\rho_x\) is a continuous reduction of \(S\) to \(P_A\). In combination with (3) this proves \(\boldsymbol\Sigma^0_3\)-completeness of \(P_A\) for the displayed single-operation algebra, and in particular proves it is not \(\boldsymbol\Sigma^0_2\). Both explicit source questions are therefore answered.

**Priority/status.** The related discussion in [MO 459576](https://mathoverflow.net/questions/459576/congruences-that-arent-finite-from-above) already identifies largest congruences in two-class equivalences with Leibniz/syntactic congruences and gives the finite-intersection relationship with parafinite congruences. We credit this terminology and the standard polynomial-kernel criterion, compactness, and Baire category methods. The present sharp complexity calculation and explicit one-operation example were not found there. Rechecked December 27, 2026 UTC: the original question lists zero answers; [Left to Solve mo-459636](https://lefttosolve.com/p/mo-459636) lists the binary-operation non-\(\Sigma^0_2\) version as open. Exact ID/title, parafinite/syntactic/Leibniz congruence and Borel-complexity keyword searches in public literature, WRS and Hexagon/Aixiv, and the repository's integrated main found no matching solution. This is a paper proof awaiting independent mathematical review, not a Lean verification or an assertion of definite priority.

**Independent AI review (2026-12-27 UTC).** The original two questions and the public Left to Solve entry were checked. The finite-edge-family obstruction is closed for each fixed finite polynomial list, and the independent Baire binary coloring handles all infinite families without imposing density on the compactness solution. The single-operation table was audited in both argument positions, including inactive terminal substitutions, control equality tests and repeated-variable compound terms; every distinct quotient pair is covered by the cases. The continuous increasing-Gδ row reduction proves the exact Σ⁰₃ lower bound. The actual Hexagon catalog searches for 459636, parafinite, Noah Schweber, syntactic congruence and Leibniz congruence Borel returned no matches. This is a candidate paper proof, not a Lean or human-reviewed verification.
