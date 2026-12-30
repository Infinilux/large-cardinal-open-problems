# Deciding two-variable logic on a partial order with unary predicates and incomparable witnesses

**Prior result (29 December 2026).** This note is a direct proof of a fragment already covered by Jakub Michaliszyn's [arXiv:2612.26503v2](https://arxiv.org/abs/2612.26503v2), first submitted 16 December 2026 and revised 27 December. His broader result decides satisfiability with one transitive relation; adding the two-variable sentence \(\forall x\,\neg P(x,x)\) restricts that result to strict partial orders. The question was open in the cited Marzec–Tendera article but is not a new open-problem solution here. The note is retained for its direct fragment argument, not counted as a new result.

**Paper proof for review. Scope.** Dariusz Marzec and Lidia Tendera, [*On two-variable first-order logic with a partial order*](https://doi.org/10.1093/logcom/exaf068), *Journal of Logic and Computation* 36(2), exaf068 (2026), leave an explicit satisfiability question in the last two paragraphs of their Discussion. It concerns one distinguished strict partial order, finitely many unary predicates, entanglement axioms (B5b), and incomparable-witness axioms (B8). The result below answers that question positively. In fact, it covers their entire **unary** incomparable-witness fragment: all basic-normal-form clauses of Definition 2 except (B6) and (B7). It does not cover arbitrary additional binary predicates or unrestricted satisfiability for two-variable logic with one transitive relation.

For a strict partial order \(P\), write \(x\parallel_P y\) when \(x\ne y\), \(\neg P(x,y)\), and \(\neg P(y,x)\).

**Theorem.** The satisfiability problem over nonempty strict partial orders is decidable for the following sentences:
\[
 \left(\forall x\forall y\;\psi(x,y)\right)\ \wedge\
 \bigwedge_{j=1}^{m}
    \forall x\,\left(A_j(x)\longrightarrow
           \exists y\, (x\parallel_P y\wedge \rho_j(x,y))\right).
 \tag{1}
\]
The signature is \(P\), equality, and a finite list of unary predicate symbols. Here \(\psi\) is quantifier-free, \(A_j\) is a Boolean combination of unary predicates at \(x\), and \(\rho_j\) is quantifier-free without \(P\) (it may use equality). Neither finiteness nor local finiteness is required of the desired model.

## 1. Which pairs must remain comparable

List all complete unary truth types \(C=\{0,1\}^{u}\), where \(u\) is the number of unary predicates. For \(\alpha,\beta\in C\), we can evaluate \(\psi(x,y)\land\psi(y,x)\) from \(\alpha,\beta\) and the stipulated configuration of two *distinct* points, namely \(P(x,y)\), \(P(y,x)\), or \(x\parallel_P y\). In particular, let
\[
 M(\alpha,\beta)\quad\Longleftrightarrow\quad
 \psi(x,y)\land\psi(y,x)
 \text{ is false when the types are }\alpha,\beta
 \text{ and the points are distinct and incomparable}.
 \tag{2}
\]
On a distinct incomparable pair the relevant atomic values are fixed: \(x=y\) is false, \(x=x\) and \(y=y\) are true, and \(P(x,x),P(y,y)\) are false. It uses the order atoms at false in both off-diagonal directions for this incomparable configuration. Thus \(M\) is an effectively known symmetric relation on the finite set \(C\), possibly with loops. Edges of \(M\) are compulsory comparisons; the permissible orientation(s), if any, remain imposed by \(\psi\).

Suppose \(A\) is any model of (1), with strict partial order \(P^A\). Choose a strict linear extension \(\prec\) of \(P^A\), keeping the domain and every unary predicate unchanged. Write \(c(x)\) for the unary type of \(x\). Define
\[
  E(x,y)\quad\Longleftrightarrow\quad
       x\prec y \ \land\ M(c(x),c(y)).
\]
If \(E(x,y)\), then \(x,y\) are distinct and the original \(A\) cannot have them incomparable, by (2). Their comparison in \(P^A\) has direction \(x\) to \(y\), since \(\prec\) is a linear extension. Consequently
\[
 E\subseteq P^A,\qquad E^+\subseteq P^A ,
 \tag{3}
\]
where \(E^+\) is positive finite-path reachability. Put \(Q=E^+\). This is a strict partial order because \(E\subseteq\prec\).

On the same domain and with the same unary predicates, replacing \(P^A\) by \(Q\) preserves (1):

* The diagonal is unchanged. For distinct points that stay comparable, the order orientation is unchanged by (3). Original incomparable pairs also stay incomparable.
* If a distinct pair becomes incomparable, its colors cannot lie in \(M\), since \(E\) compares every distinct pair of those colors. By (2), the new incomparable pair satisfies \(\psi\) in both argument orders.
* Every original incomparable witness is still incomparable by (3), and its unary and equality facts are unchanged.

All quantifier-free tests in the universal clause therefore hold after the replacement, and the old witnesses serve in all the existential clauses.

## 2. Bounded paths and the reduction

For **any** linearly ordered set colored by \(C\), still define \(E\) as above. If \(x=x_0\,E\,x_1\,E\,\cdots\,E\,x_\ell=y\) is a shortest positive \(E\)-path, the colors of \(x_0,\ldots,x_{\ell-1}\) are distinct. Otherwise take \(i<j<\ell\) with \(c(x_i)=c(x_j)\). Then \(x_i\prec x_{j+1}\) and \(M(c(x_i),c(x_{j+1}))\) because the edge \(x_j E x_{j+1}\) exists. The edge \(x_i E x_{j+1}\) would shorten the path, a contradiction. Thus
\[
 E^+=\bigcup_{k=1}^{|C|}E^k .
 \tag{4}
\]
A repeat involving only the final color causes no problem; the bound is on the number of edges, not on all the vertex colors.

Using unary type tests, \(E(x,y)\) is a finite explicit disjunction of order-and-color tests. Equation (4) defines \(Q\) by a first-order formula in the strict linear order and the unary predicates. For each \(E^k\) use \(k-1\) existentially quantified intermediate points. Translate (1) to a first-order sentence \(\Phi_\prec\) on linearly ordered structures by replacing \(P\) by this definition of \(Q\) and expanding incomparability in its definition. This translation need not stay two-variable. We have proved
\[
   (1)\text{ is satisfiable over strict partial orders}\quad\Longleftrightarrow\quad
   \Phi_\prec\text{ has a nonempty linearly ordered model}.
 \tag{5}
\]
The forward direction uses the preceding construction. For the reverse direction, every linear order with its unary interpretations defines a genuine strict partial order \(Q\), since positive reachability of increasing edges is transitive and irreflexive. The interpreted poset satisfies (1) by the meaning of the translation.

If the right side of (5) holds, it holds in a countable nonempty model by downward Löwenheim–Skolem applied to the translated **first-order** sentence together with the linear-order axioms. Conversely a countable model is a model. Writing the unary predicate symbols as monadic set variables \(U_1,\ldots,U_u\), test whether
\[
   \neg \exists U_1\cdots\exists U_u\,
          [(\exists x\, x=x)\land\Phi_\prec]
\]
belongs to the monadic second-order theory of countable linear orders. Rabin's theorem decides this test; a negative outcome means satisfiable. The required decidability is explicitly stated as Theorem 2.1 in [Rabin's 1968 announcement](https://doi.org/10.1090/S0002-9904-1968-12122-6); see also the full [1969 paper](https://doi.org/10.1090/S0002-9947-1969-0246760-1). Thus the procedure terminates, whether the formula has finite models, infinite models only, or no models.

## 3. Relation to the stated open question

* In the exact (B5b)+(B8) question, the initial universal clause in (1) is the conjunction of the (B5b) entanglements; the tests \(\rho_j\) just describe the permitted witness unary types. Any unary existence/universality clauses (B9)/(B10) can simply be conjoined and translated unchanged. If these clauses are absent, the requirement of a nonempty domain still applies.
* More generally, all order and equality clauses (B1a/b), (B2a/b), (B3), (B4), and (B5a/b) combine into a universal pair condition \(\psi\). The proof permits them simultaneously: (B3) and (B5a) are included automatically in the computation of compulsory comparability, while allowable orientations continue to be checked by the translated universal clause. The paper's Lemma 2 reduces the full unary incomparable-witness fragment to these clauses, (B8), and unary constraints, without producing (B6) or (B7). Singleton structures, if treated separately when using the paper's normalization for size at least two, can be checked by enumerating the finitely many unary types; the theorem itself allows them.
* The argument deliberately deletes some noncompulsory comparisons. Thus it does not preserve existential requirements for a larger or smaller comparable point, and it does not establish the still more general one-partial-order satisfiability claim. Additional arbitrary binary predicates are not encoded by this monadic translation.

The distinction from the paper's Theorem 16 is that its procedure permits comparable-witness clauses but excludes entanglement; the construction here permits entanglement without restriction (including all the unary universal clauses) but only incomparable witnesses. The proof also does not assume that the models are N-free, locally finite, or scattered.
