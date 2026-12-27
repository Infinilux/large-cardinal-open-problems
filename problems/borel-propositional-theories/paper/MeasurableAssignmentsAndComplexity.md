# Regularity separations and parameter complexity for real-indexed propositional theories

## Source, scope, and status

James E. Hanson's [MathOverflow question 425012](https://mathoverflow.net/questions/425012/when-do-borel-propositional-theories-have-topologically-tame-truth-assignments), posted June 19, 2022, asks for characterizations of consistent Borel propositional theories having Borel, Baire-measurable or Lebesgue-measurable truth assignments on their real-indexed variables.

This note gives rigorous **partial characterizations and complexity results** for these three notions, not a full structural classification. In particular:

* A regular assignment exists precisely when an appropriate Borel partial assignment off a Borel small exceptional set is consistent with the theory (for the Baire and Lebesgue versions). This makes each existence property \(\boldsymbol\Sigma^1_2\) in every jointly Borel family of theories.
* In the Borel version this bound is optimal, even in a jointly Borel family all of whose theories are classically consistent. The hardness result is a direct application of the established graph-coloring theorem of Todorčević and Vidnyánszky (2021); we explicitly attribute that theorem.
* Baire and Lebesgue measurability are incomparable, already for theories consisting of two-variable inequality constraints. Even a truth assignment having both regularities can exist when no Borel assignment exists.
* Each of the two weaker existence notions is \(\boldsymbol\Pi^1_1\)-hard in jointly Borel families of classically consistent theories. In particular it is impossible to recognize these notions by a universally applicable Borel or analytic parameter test.

All results are in ZFC. We use actual finite propositional formulas, as in the question, not an identification modulo logical equivalence. The last distinction is relevant to the hardness reduction in §5. The author of the question also discusses analytic-theory reflection and a comment gives the atomic-literal case by Lusin separation; we do not claim those observations as new. Public source and exact-topic searches, including the WRS local index, repository and Hexagon, found no answer establishing the collection of partial results below. This is not a guarantee of priority.

## 1. Setup and exact exceptional-set criteria

Let \(\mathcal L\) be the disjoint union of the Euclidean spaces of real labels of the leaves of each of the countably many finite formula shapes. A leaf labeled \(r\) denotes the variable \(P_r\). In particular, distinct occurrences of a variable are permitted. Truth assignments are maps \(f:\mathbb R\to\{0,1\}\). The truth of each finite formula depends on only its finitely many variables.

We write \(f\models T\) when every formula of \(T\subseteq\mathcal L\) evaluates to true under \(f\). The only substantive compactness fact required below is ordinary propositional compactness for arbitrarily many variables: if every finite subset of a set of formulas is satisfiable, the whole set is satisfiable. It follows, for example, from compactness of the product space \(\{0,1\}^{\mathbb R}\), since the sets defined by individual formulas are clopen cylinders.

A truth assignment is Baire-measurable if \(f^{-1}(1)\) has the Baire property. It is Lebesgue-measurable if that set is Lebesgue-measurable. Write \(\mathcal I\) for the ideal of meager subsets of \(\mathbb R\) in the first case, or Lebesgue-null subsets in the second. A set belongs to the corresponding completed regularity class precisely when it differs from a Borel set by a subset of a Borel member of \(\mathcal I\). For the Baire property the Borel set can even be open. These statements use the usual Baire property and completeness of Lebesgue measure.

**Theorem 1.** For either choice of \(\mathcal I\), the following are equivalent:

1. \(T\) has a satisfying truth assignment in the corresponding regularity class.
2. There are a Borel set \(B\subseteq\mathbb R\) and a Borel set \(N\in\mathcal I\) such that
   \[
   T\ \cup\ \{P_r:r\in B\setminus N\}\
   \cup\ \{\neg P_r:r\notin B\cup N\}
   \tag{1}
   \]
   is finitely satisfiable.

Furthermore, for the meager ideal \(N\) may be chosen a countable union of closed nowhere dense sets, and \(B\) may be chosen open. For the null ideal \(N\) may be chosen null \(G_\delta\).

**Proof.** Given a satisfying assignment with the stated regularity, choose Borel \(B,N\) so that its true set differs from \(B\) only within \(N\). That assignment satisfies the displayed extension. Every meager set is contained in a meager \(F_\sigma\), and every Lebesgue-null set is contained in a null \(G_\delta\).

Conversely, finite satisfiability of the displayed extension yields an assignment by compactness. Outside \(N\) its values are exactly the indicator of \(B\). Its true set, regardless of the arbitrary values chosen inside \(N\), consequently has the desired regularity. \(\square\)

Thus these two questions can be phrased entirely as the existence of a Borel partial choice off a small exceptional set; there is no need to produce or code the possibly highly non-Borel part of the final assignment.

## 2. Uniform upper complexity bounds

Let \(Z\) be any standard Borel parameter space and let \(\mathfrak T\subseteq Z\times\mathcal L\) be Borel. Write \(T_z=\{\varphi:(z,\varphi)\in\mathfrak T\}\).

**Theorem 2.** Each of the following parameter sets belongs to \(\boldsymbol\Sigma^1_2(Z)\):
\[
\begin{split}
S_{\mathrm{Bor}}&=\{z:T_z\text{ has a Borel satisfying assignment}\},\\
S_{\mathrm{BP}}&=\{z:T_z\text{ has a Baire-measurable satisfying assignment}\},\\
S_{\mathrm{LM}}&=\{z:T_z\text{ has a Lebesgue-measurable satisfying assignment}\}.
\end{split}
\]

**Proof.** Use real codes for Borel sets via countable well-founded complement/union trees whose terminal nodes carry codes for open sets. Being a legal well-founded Borel code is coanalytic. On legal codes both membership and nonmembership have analytic witnessing descriptions: for the given argument real, existentially specify a binary valuation on the countably many nodes, with each terminal value determined by the open-set test, each complement value obtained by negation and each union value true precisely when some child is true. This is a Borel consistency test on the countable valuation. On a well-founded code there is exactly one correct valuation by well-founded recursion.

For the Borel version, existentially choose one legal code \(b\) for a proposed true set \(B\). The combined condition on \((z,b)\) that the code be legal and its truth assignment satisfy \(T_z\) is coanalytic: failure of satisfaction for a legal code is witnessed by a single formula in \(T_z\), together with the finitely many valuations of its variable labels in the code. The finite truth table is a Borel test. Quantifying existentially over \(b\) now gives \(\boldsymbol\Sigma^1_2\).

For the other two versions, use Theorem 1. In the Baire case, a code for \(N\) consists of codes for the open complements of a countable family of closed nowhere dense sets. Denseness of each complement is a Borel requirement on its open code (it meets every member of a fixed countable base). The union of the closed sets gives the required Borel code for \(N\). In the Lebesgue case, code \(N\) as the intersection of countably many open sets, each of which is specified by countably many rational intervals of total length at most \(2^{-n}\) at stage \(n\). This cost bound is a Borel arithmetic condition. Such codes suffice because every null set admits these coverings. In both cases the auxiliary condition on the code of \(N\) is Borel, and membership/nonmembership in \(N\) is Borel jointly with the code.

Given legal \(B,N\) codes, failure of finite satisfiability in (1) is witnessed by finitely many formulas of \(T_z\) and finitely many forced literals, with each forced literal justified by the membership tests for \(B,N\), and with the combined finite set of sentences contradictory according to its finite truth table. Duplicate variable labels can be identified by their real equality; this is also Borel. The usual analytic witnessing description for the \(B\)-code from the preceding paragraph shows that failure is analytic on legal codes. Legality together with absence of such a witness is coanalytic. Existentially quantifying the two codes gives the claimed bound. \(\square\)

These are bounds for jointly Borel families, not a claim that the space of all Borel subsets of \(\mathcal L\) itself has a standard Borel parametrization with a Borel universal set.

## 3. The Borel bound is sharp, even with classical consistency everywhere

Let \(X=[\mathbb N]^{\mathbb N}\), the Polish space of infinite subsets of the natural numbers, and \(S(x)=x\setminus\{\min x\}\). Let \(G_S\) have an undirected edge between \(x\) and \(S(x)\) for each \(x\). For closed \(C\subseteq X\), write \(G_S|C\) for the graph whose edges are just those of \(G_S\) with both endpoints in \(C\).

The following existing result is the non-elementary input:

> S. Todorčević and Z. Vidnyánszky, *A complexity problem for Borel graphs*, [arXiv:1710.05079v3](https://arxiv.org/abs/1710.05079), Theorems 1.3, 4.8: the closed subsets \(C\) for which \(G_S|C\) is Borel 3-colorable form a \(\boldsymbol\Sigma^1_2\)-complete subset of the Effros Borel space of closed subsets of \(X\).

Completeness here uses Borel reductions between standard Borel spaces, as stipulated in that paper.

**Theorem 3.** There exists a jointly Borel family of classically consistent propositional theories for which \(S_{\mathrm{Bor}}\) is \(\boldsymbol\Sigma^1_2\)-complete.

**Proof.** Fix a Borel injection \(j:X\times\{0,1,2\}\to\mathbb R\). Since the domain and target are standard Borel spaces, its image is Borel and its inverse on the image is Borel. Use \(P_{j(x,i)}\) to mean that \(x\) has color \(i\).

For every \(x\in X\) put in the theory the clause
\[
P_{j(x,0)}\lor P_{j(x,1)}\lor P_{j(x,2)}
\]
and the clauses \(\neg(P_{j(x,i)}\land P_{j(x,k)})\) for all distinct \(i,k\). For every edge \((x,y)\) of \(G_S|C\) and every \(i\) put in the clause
\[
\neg(P_{j(x,i)}\land P_{j(y,i)}).
\]
The resulting \(T_C\) is a jointly Borel family as \(C\) ranges over the Effros Borel space. Indeed, each of the listed fixed formula shapes can be recognized, its variables decoded using \(j^{-1}\), and its parameter conditions checked Borelly. In particular the incidence relation \(x\in C\) is Borel in \((C,x)\): its complement is expressed by the existence of a basic open neighborhood of \(x\) which does not meet \(C\).

Every graph \(G_S|C\) is acyclic. To check this, orient each shift edge from \(x\) to \(S(x)\). There is at most one outward edge at each vertex. In a finite undirected cycle the number of its edges equals the number of its vertices; all its vertices would therefore have exactly one outgoing cycle edge, yielding a directed cycle. That is impossible because the minimum element strictly increases at every directed step. An acyclic graph is classically 2-colorable: choose one vertex per connected component and use the parity of length of the unique simple path from that vertex. Thus the clauses are always classically satisfiable (including those on isolated vertices outside \(C\)).

A satisfying Borel assignment gives a Borel color function on \(X\) by its unique true flag at each \(x\), hence a Borel 3-coloring on \(C\). Conversely, a Borel 3-coloring on \(C\) extends Borelly by color 0 to \(X\setminus C\), and the corresponding assignment on the Borel image of \(j\) extends by false to all other reals. It satisfies every clause. The attributed theorem supplies hardness, and Theorem 2 supplies the upper bound. \(\square\)

Theorem 3 does not give a new proof of the shift-graph theorem; it translates its established result to the question's exact propositional setting.

## 4. Baire and Lebesgue existence genuinely differ

Define the countable dense additive group
\[
G=\mathbb Z+\sqrt2\,\mathbb Z
\quad\text{and its index-two subgroup}\quad
K=2\mathbb Z+\sqrt2\,\mathbb Z.
\]
The integer coefficients are unique by irrationality of \(\sqrt2\). Both subgroups are dense: the additive subgroup generated by \(2,\sqrt2\) has arbitrarily small positive elements (e.g. by the pigeonhole principle for multiples of \(\sqrt2\) modulo 2), which implies density. Put \(O=G\setminus K=1+K\). This coset is symmetric under negation. For a \(G\)-invariant Borel set \(S\subseteq\mathbb R\), use the theory
\[
T_S=\{P_x\longleftrightarrow\neg P_y:
             x,y\in S,\ \ y-x\in O\}.
\tag{2}
\]
The biconditional here is one fixed finite formula shape, or its explicit expansion in the chosen elementary connectives. This is a Borel theory.

Each coset of \(G\) in \(S\) consists of two \(K\)-cosets, and the constraints say precisely that these two cosets have opposite colors. Choosing one of them per \(G\)-coset shows classical consistency. In every satisfying assignment, translating any point of \(S\) by an element of \(O\) flips its truth value; translating by an element of \(K\) preserves it, since every \(k\in K\) is the sum of the two elements \(1,k-1\) of \(O\).

Two elementary zero-one facts are useful.

* A \(K\)-invariant set with the Baire property is meager or comeager. Indeed, if not meager it is comeager on a nonempty open interval, hence on every \(K\)-translate of that interval. The countably many translates cover \(\mathbb R\) by density.
* A Lebesgue-measurable \(K\)-invariant set \(A\) is null or conull. For each \(L>0\) the map \(x\mapsto\lambda(A\cap[x,x+L])\) is continuous (a shift by \(h\) changes it by at most \(2|h|\)) and invariant under the dense group \(K\), thus constant. If \(A\) and its complement both had positive measure, the Lebesgue density theorem would give points of density 1 and 0 respectively. Averages on the corresponding centered intervals would then tend to different limits, contrary to their equality for every interval length.

There is a dense null \(G_\delta\) set \(D\) in \(\mathbb R\): for each natural \(n\), cover the rational numbers by open intervals whose total lengths sum to less than \(2^{-n}\), and intersect the resulting dense open sets. Define
\[
C=\bigcap_{g\in G}(D+g),\qquad M=\mathbb R\setminus C.
\]
Then \(C\) is a \(G\)-invariant null comeager \(G_\delta\), and \(M\) is a \(G\)-invariant conull meager Borel set.

**Theorem 4.** The following consistent Borel theories exist:

1. A Lebesgue-measurably satisfiable theory with no Baire-measurable satisfying assignment.
2. A Baire-measurably satisfiable theory with no Lebesgue-measurable satisfying assignment.
3. A theory with neither type of measurable satisfying assignment.

**Proof.** For (1), use \(T_C\). Choose a classical coloring on \(C\) and put false outside \(C\). This is Lebesgue-measurable since its true set is null. If instead a Baire-measurable satisfying assignment existed, its two color classes within \(C\) would both have the Baire property (intersect the assignment's fibers with the Borel set \(C\)), would both be \(K\)-invariant, and translation by 1 would interchange them. They therefore must have the same meagerness status. If both meager, they cannot cover the comeager set \(C\); if both comeager by the first zero-one fact, they cannot be disjoint. Contradiction.

For (2), use \(T_M\). A classical satisfying assignment on \(M\), extended by false outside \(M\), is Baire-measurable since it is supported on a meager set. If there were a Lebesgue-measurable satisfying assignment, the two color classes within \(M\) would be Lebesgue-measurable, \(K\)-invariant and translation by 1 would interchange them. They would both be null or both conull by the second zero-one fact. Neither option permits them to be disjoint sets covering \(M\).

For (3), use \(T_{\mathbb R}\). Both impossibility arguments apply directly on the whole line. \(\square\)

Since Borel assignments have both regularities, the two regularity predicates of Theorem 4 are each strictly weaker than Borel existence.

**Corollary 5.** There is a consistent Borel theory with a satisfying assignment that is simultaneously Baire-measurable and Lebesgue-measurable, but with no Borel satisfying assignment.

**Proof.** Fix a null nowhere dense Cantor set \(H\) and a Borel isomorphism \(j:\mathbb R\to H\). Transport \(T_{\mathbb R}\) from (2) to the variable labels \(j(x)\) in \(H\), leaving all variables outside \(H\) unconstrained. Borelness follows by decoding through \(j^{-1}\). Extend any classical assignment on \(H\) by false elsewhere. Its true set is a subset of the null meager set \(H\), so it has both regularities. A Borel assignment would pull back by \(j\) to a Borel satisfying assignment of \(T_{\mathbb R}\), impossible by Theorem 4(3). This is a Borel change of labels used *only* to test Borel assignments; no claim that an arbitrary Borel isomorphism preserves meagerness or Lebesgue-null sets is needed. \(\square\)

## 5. Coanalytic hardness for the two weaker regularity notions

The next argument uses the question's syntactic formula space to make a branch witness part of a clause's labeling without imposing any extra logical constraint.

Let \(\operatorname{Tr}\) be the standard closed space of trees on \(\omega\), viewed as downward closed subsets of \(\omega^{<\omega}\) with the product topology inherited from \(2^{\omega^{<\omega}}\). Let \(\mathrm{WF}\subseteq\operatorname{Tr}\) be the well-founded trees, i.e. those with no infinite branch. The classical well-founded-tree theorem says that \(\mathrm{WF}\) is \(\boldsymbol\Pi^1_1\)-complete under continuous reductions from zero-dimensional Polish spaces (or Borel reductions from arbitrary standard Borel spaces).

**Theorem 6.** There is a jointly Borel family \((T_t)_{t\in\operatorname{Tr}}\) of classically consistent theories such that
\[
S_{\mathrm{BP}}=S_{\mathrm{LM}}=S_{\mathrm{Bor}}=\mathrm{WF}
\]
for this family.

**Proof.** Fix the smooth diffeomorphism \(h:\mathbb R\to(0,1)\),
\[
h(x)=\tfrac12+\pi^{-1}\arctan(x).
\]
It and its inverse are locally Lipschitz; they carry Lebesgue-null sets to null sets, since each domain is a countable union of compact intervals on which the relevant derivative is bounded. The homeomorphism also preserves the Baire property in both directions. A Baire property or Lebesgue-measurable subset of \(\mathbb R\) restricts to one in the open interval \((0,1)\).

Choose a Borel injection \(d:\omega^\omega\to(2,3)\) with Borel image and Borel inverse on the image. This second map needs only Borel regularity. For \(t\in\operatorname{Tr}\), every actual infinite branch \(b\in[t]\), and every pair \(x,y\in\mathbb R\) with \(y-x\in O\), put into \(T_t\) exactly the formula
\[
(P_{h(x)}\longleftrightarrow\neg P_{h(y)})
\ \land\
(P_{d(b)}\lor\neg P_{d(b)}).
\tag{3}
\]
The dummy variable \(P_{d(b)}\) appears in a tautology. Hence (3) imposes only the displayed parity condition on the main variables in \((0,1)\). The two variable-label intervals are disjoint.

The family is jointly Borel even though ill-foundedness of a tree is not Borel. In fact each particular formula is checked by decoding its main labels using \(h^{-1}\), its dummy label using \(d^{-1}\), verifying the countable parity relation \(y-x\in O\), and checking that \(b|n\in t\) for all \(n\in\omega\). The last, joint branch relation is closed in \((t,b)\). The witness \(b\) is recoverable from the formula itself, so no projection over possible branches is needed to test membership in \(T_t\).

If \(t\in\mathrm{WF}\) then \(T_t\) is empty and has a constant satisfying assignment. If \(t\notin\mathrm{WF}\), fix any \(b\in[t]\). For every parity edge on the entire real line the formula (3) associated with this one branch is in \(T_t\). A satisfying assignment therefore pulls back along \(h\) to an assignment satisfying \(T_{\mathbb R}\). This rules out Baire-measurable or Lebesgue-measurable assignments by Theorem 4(3), using the indicated preservation properties of \(h\). Conversely, classical consistency still holds: take any classical satisfying assignment of \(T_{\mathbb R}\), transport it to \((0,1)\), and assign arbitrary truth values elsewhere. All dummy tautologies are automatically satisfied.

Thus precisely the well-founded trees have regular satisfying assignments, for each regularity in question. \(\square\)

In general we obtain the lower bound \(\boldsymbol\Pi^1_1\)-hard and upper bound \(\boldsymbol\Sigma^1_2\) for the Baire and Lebesgue existence problems. We do **not** conclude that either is generally \(\boldsymbol\Sigma^1_2\)-complete.

## 6. Conclusion and remaining questions

The exceptional-set test gives a necessary and sufficient condition involving Borel data and ordinary finite consistency, rather than requiring the entire possibly non-Borel solution to be coded. The examples show why the Baire and Lebesgue questions cannot be conflated. The complexity bounds demonstrate that any uniform parameter recognition criterion must account for substantial projective complexity, already when every input is classically consistent.

A more illuminating structural characterization as sought in the original open-ended question, and the optimal projective complexity bounds for Baire/Lebesgue existence, are not established here.

### References

* J. E. Hanson, MathOverflow 425012, June 19, 2022, [When do Borel propositional theories have topologically tame truth assignments?](https://mathoverflow.net/questions/425012/when-do-borel-propositional-theories-have-topologically-tame-truth-assignments).
* S. Todorčević and Z. Vidnyánszky, [A complexity problem for Borel graphs](https://arxiv.org/abs/1710.05079), v3 (May 26, 2021), Theorems 1.3 and 4.8.
* A. S. Kechris, *Classical Descriptive Set Theory*, Springer, 1995: standard Borel coding, well-founded trees, Baire-property and measurable-set regularity.
