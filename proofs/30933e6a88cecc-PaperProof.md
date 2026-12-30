# The recognizable hull can fail even bounded Collection and Power Set

**Status:** paper proof; a ZFC-relative strengthening of an earlier announced negative answer to the Collection part of an explicit question, with additional axiom information. No Lean claim.

**Source.** M. Carl, P. Schlicht and P. Welch, *Recognizable sets and Woodin cardinals: computation beyond the constructible universe*, Annals of Pure and Applied Logic 169 (2018), 312–332, [DOI 10.1016/j.apal.2017.12.007](https://doi.org/10.1016/j.apal.2017.12.007). In [the accepted manuscript, Question 5.2, p.19](https://research-information.bris.ac.uk/ws/portalfiles/portal/139035019/Recognizable_sets_and_Woodin_cardinals_20171203_.pdf#page=20), the authors ask which axioms hold in the recognizable hull \(\mathcal R\), in particular whether it always satisfies \(\Sigma_1\)-Collection. This was [arXiv:1512.06101v1, Question 5.7](https://arxiv.org/pdf/1512.06101v1#page=21). The accepted manuscript defines the ordinary recognizable hull as

\[
\mathcal R=\bigcup\{L[x]: x\text{ is an ordinarily recognizable set of ordinals}\}.
\tag{1}
\]

The 2018 paper mentioned a known failure of \(\Sigma_2\)-Replacement in a model with infinitely many measurable cardinals. **Subsequent prior answer:** P. Schlicht's 20 November 2020 New York Set Theory Seminar [*The recognisable universe in the presence of measurable cardinals*](https://philippschlicht.github.io/slides/2020_New_York.pdf), slides 17–20, announces a nonadmissible recognizable universe in the least fine-structural model with infinitely many measurable cardinals (joint work with P. Welch, in preparation at that time); the preceding slide explicitly asserts \(\Sigma_1\)-Collection and Replacement on domains in \(V_\kappa\), where \(\kappa\) is the supremum of the measurables. Thus the bare negative answer to the admissibility/Collection problem was already publicly announced. Our different forcing construction requires no large-cardinal hypothesis and gives a specific \(\Delta_0\)-Collection failure with domain \(\omega\), together with the exact description of the hull, Power Set and \(\Sigma_1\)-Separation failures.

## 1. Result

**Theorem.** In a suitable set-forcing extension \(M\) of \(L\), there are a ground-model countable indexed family \((T_i:i\in I)\) of normal Suslin trees, where \(I=\omega\times\omega\), an infinite subset \(A\subseteq I\) meeting every row \(\{n\}\times\omega\), and a branch \(b_i\) for each \(i\in A\), such that

* \(T_i\) has exactly one cofinal branch \(b_i\) in \(M\) if \(i\in A\), and has no cofinal branch in \(M\) if \(i\notin A\);
* the recognizable hull in \(M\) is exactly

\[
\mathcal R^M=
\bigcup\bigl\{L[\langle b_i:i\in F\rangle]: F\subseteq A,\ F\text{ finite}\bigr\},
\tag{2}
\]

where any fixed ground ordering of each finite \(F\) is used for the tuple;
* \(\mathcal R^M\) fails \(\Delta_0\)-Collection, Power Set, and even \(\Sigma_1\)-Separation.

In particular the construction gives a negative answer to the \(\Sigma_1\)-Collection question in relative consistency over ZFC alone, strengthening the earlier large-cardinal example. The theorem does not purport to classify every axiom holding in every recognizable hull.

## 2. Free Suslin trees and the lottery product

We use Jensen's classical consequence of diamond that there exists a normal *free* Suslin tree \(U\) of height \(\omega_1\). Here free means that for every finite list of distinct nodes \(u_0,\ldots,u_{m-1}\) of the same level, the derived tree formed by synchronized tuples in the upper cones above these nodes is Suslin. See K. J. Devlin and H. Johnsbråten, *The Souslin Problem* (1974), Chapter V, Theorem 1; the definition and Jensen's result are stated explicitly in J. Krueger, [*A rigid Kurepa tree from a free Suslin tree*](https://doi.org/10.1017/jsl.2025.4), J. Symbolic Logic 90 (2025), §2–3, and in [*Suslin tree preservation and club isomorphisms*, §2](https://johnkruegermath.com/paper40.pdf#page=3). We work in \(L\), where diamond holds.

A finite product of upper-cone forcings based at pairwise incomparable nodes of \(U\), even at differing heights, is ccc. For roots all at the same level, the synchronized product is dense in the forcing product by normality, and is Suslin by freeness. For roots at differing heights, choose a common level at least as high as every root. Extend each coordinate to at least this level. Each such tuple has an associated tuple of predecessors at that level, from countably many possibilities. For a fixed such tuple the predecessors are distinct by the assumed incomparability and their synchronized derived tree is Suslin. Hence a dense subset is a countable union of ccc pieces, so the product is ccc: an uncountable antichain in the product could be refined to the dense subset and would have an uncountable part in one piece. This last argument applies to any finite number of incomparable roots.

A normal tree splits at least twice above each node. Normality and this splitting imply that its level \(\omega\) contains infinitely many nodes (at least \(2^k\) for every finite \(k\)); it is countable because the tree is Suslin. Choose in \(L\) distinct nodes \(u_i\) of this level, one for each \(i\in I=\omega\times\omega\). Let

\[
T_i=\{t\in U:u_i\le_U t\}
\]

with the induced order, using the original \(U\)-levels at or above \(\omega\). All the \(T_i\) are normal splitting cones of height \(\omega_1\), and their roots are mutually incomparable.

Define in \(L\) the lottery-sum forcing \(P_i\) as follows. It has a top element \(1_i\), an atom \(o_i\) below the top, and a disjoint copy of \(T_i\) below the top (tree order reversed in forcing convention). The atom \(o_i\) is incompatible with every condition in the tree copy and has no proper stronger condition. We call this atom the off option and the tree copy the on option. Take

\[
\mathbb P=\prod_{i\in I}^{\mathrm{finite}} P_i.
\tag{3}
\]

A condition is a finite-support tuple, with omitted coordinates equal to their tops. The product is ordinary coordinatewise forcing.

The forcing is ccc. Indeed, for any fixed finite support, fix the finitely many possible on/off statuses there, leaving an ordinary finite product of cones at distinct roots for the on coordinates, ccc as above. Top coordinates can be extended to one of the two statuses. Thus every finite-coordinate product is ccc. Because \(I\) is countable, an uncountable antichain in (3) would have an uncountable subfamily with one fixed finite support, impossible.

Let \(G\) be \(\mathbb P\)-generic over \(L\), and set \(M=L[G]\). The projection to each coordinate chooses exactly one of off and on. This follows from the dense set choosing a status at that coordinate. Let \(A\subseteq I\) consist of those chosen on. For every \(n<\omega\) the set of conditions having an on coordinate in row \(\{n\}\times\omega\) is dense, since a condition mentions only finitely many coordinates. Consequently \(A\) meets every row and is infinite. For \(i\in A\), the generic projection in \(T_i\) gives a cofinal branch \(b_i\), in the sense of a chain containing exactly one node on each original level \(\beta\) with \(\omega\le\beta<\omega_1^L\).

## 3. Which cones have branches?

We verify that these are the only cofinal branches through the displayed cones, even after the entire product. We use two elementary facts. If \(Q\times S\) is ccc, then \(Q\) forces the ground poset \(S\) to be ccc. A normal splitting tree of height the preserved regular \(\omega_1\) cannot be ccc as a reverse-order poset and also have a cofinal branch: choose an immediate successor off the branch above each node on it, producing an uncountable antichain. Both of these facts apply below a specified condition as well.

**Absent coordinate.** Fix \(i\in I\). The forcing with the \(i\)-th coordinate off, times \(T_i\), is ccc. The first factor is isomorphic to the lottery product with coordinate \(i\) omitted. Each of its finite-support pieces, after choosing the other statuses, has on cones at distinct roots, all incomparable with \(u_i\). Adjoining \(T_i\) therefore still gives a ccc finite product. There are only countably many finite supports. It follows that if \(i\notin A\), \(T_i\) remains ccc in \(M\), hence has no cofinal branch.

**Uniqueness at a present coordinate.** Suppose \(i\in A\) and there were a second cofinal branch \(b'\) through \(T_i\). Find distinct nodes \(s\in b_i\), \(t\in b'\) at the same level. The actual generic contains the condition placing \(s\) in the \(i\)-th tree coordinate: the branch consists of the predecessors, at every level, of the generic nodes. Consider the product of \(\mathbb P\) restricted below the condition placing \(s\) there, with the upper cone \(T_t=\{v\in U:t\le_U v\}\). Again this product is ccc. On each of its countably many finite-support pieces, after fixing lottery statuses, there is the cone above \(s\), the cone above \(t\), and finitely many other cones at the \(u_j\) with \(j\ne i\). All these roots are pairwise incomparable. The earlier free-tree argument proves this finite product ccc. Thus the cone above \(t\) remains ccc after the actual forcing and has no cofinal branch, contradicting the tail of \(b'\). Hence \(b_i\) is unique.

Every selected \(b_i\) is an ordinary recognizable set of ordinals in \(M\). To be precise, choose a single ground ordinal indexing of the nodes of \(U\) by \(\delta=\omega_1^L\). Identify branches with the corresponding subsets of \(\delta\). The index of \(T_i\), its tree order and its level map can be included in a constructible set-of-ordinals code. By Carl–Schlicht–Welch, Lemma 2.1(2), this code is OTM-computable from an ordinal parameter. With this fixed code, deciding whether an input subset is a cofinal branch is a bounded test on that code, and the preceding paragraph proves that exactly one input is accepted in \(M\). Equivalently, the computation witnessing the constructible code together with the bounded branch predicate is a \(\Sigma_1\) predicate over \(L[e]\) as in their Lemma 2.3, with exactly one solution \(e\). Thus \(L[b_i]\subseteq\mathcal R^M\). The same test for any fixed finite list of selected coordinates recognizes their joined tuple code (its ordinal-coded domain can be taken as a finite ordinal sum of copies of \(\delta\)). Therefore every finite branch extension on the right of (2) is contained in the recognizable hull.

## 4. Every recognizable object is confined to finitely many coordinates

This is the step that prevents a set in the hull from collecting witnesses from arbitrarily many rows.

**Localization lemma.** If \(d\) is a recognizable subset of an ordinal \(\gamma\) in \(M\), there is a finite \(F\subseteq I\) such that \(d\in L[G\!\upharpoonright F]\).

By Definition 2.2 and Lemma 2.3 of the source, fix a \(\Sigma_1\) formula \(\varphi\) and a finite tuple of ordinal parameters \(\vec\eta\) such that \(d\) is the unique subset \(e\subseteq\gamma\) in \(M\) satisfying

\[
L[e]\models\varphi(e,\vec\eta).
\tag{4}
\]

The forward implication from machine recognition to this formula is enough. For any two of our transitive models with the same ordinals and common \(e\), the class \(L[e]\) is the same, and the fixed relativized assertion (4) is absolute. One can instead use the upwards-absolute accepting computation itself.

Take a ground forcing name \(\dot d\) for \(d\). By the truth lemma choose \(p\in G\) that forces \(\dot d\) is the unique such solution. Set \(F=\operatorname{supp}(p)\), and factor the product into the factors on \(F\) and on \(I\setminus F\). Write

\[
W=L[G\!\upharpoonright F],
\qquad
Q=\prod_{i\in I\setminus F}^{\mathrm{finite}}P_i .
\]

This is the standard product factorization. In \(W\), consider the fixed ground poset \(Q\); all its conditions are finite tuples of old elements, so it has exactly the same underlying set and order in \(W\) as in \(L\). The name \(\dot d\) becomes a \(Q\)-name \(\tau\) in \(W\) for the remaining coordinates. Since the \(F\)-generic contains the entire nontrivial part of \(p\), the top of \(Q\) in \(W\) forces that \(\tau\) is the unique subset of \(\gamma\) satisfying (4), with the same ordinal parameters.

If \(Q\) did not decide each bit of \(\tau\) below its top, choose \(\xi<\gamma\) and \(q_0,q_1\in Q\) respectively forcing \(\xi\in\tau\) and \(\xi\notin\tau\). Put \(J=\operatorname{supp}(q_0)\cup\operatorname{supp}(q_1)\), a finite subset of \(I\setminus F\).

First force over \(W\) with the lottery product on the remaining coordinates \((I\setminus F)\setminus J\), obtaining a generic \(H\) for that subproduct. Let \(W_0=W[H]\). On each coordinate of \(J\), the principal filter generated by the off atom is generic over \(W_0\): the atom is minimal and every dense subset includes it. Hence \(W_0\) is itself a full \(Q\)-generic extension of \(W\), with \(J\) entirely off. The forcing assertion established in \(W\) gives in \(W_0\) a unique solution \(d_0\) of (4).

Now, in a further generic extension, separately choose the generic filters \(K_0,K_1\) over \(W_0\) for the finite product on \(J\) with \(q_0\in K_0\) and \(q_1\in K_1\), respectively (regard each \(q_i\) as its restriction to \(J\)). This is possible by taking the product of the two forcings below the two conditions. Each

\[
W_j'=W_0[K_j]\quad(j=0,1)
\]

is also a full \(Q\)-generic extension of \(W\), now through \(q_j\), with exactly the same ordinals as \(W_0\). In each \(W_j'\) the set \(d_0\) still satisfies (4) because \(L[d_0]\) is unchanged. It must be the unique solution there, so the evaluation of \(\tau\) in \(W_j'\) is \(d_0\). But \(q_0\) and \(q_1\) force opposite \(\xi\)-bits of that evaluation. This contradiction proves that the top of \(Q\) decides every bit of \(\tau\).

By Separation in \(W\) and its set forcing relation, the decided set \(d^*=\{\xi<\gamma:1_Q\Vdash_Q\check\xi\in\tau\}\) belongs to \(W\). Evaluating in the actual quotient generic gives \(d=d^*\), proving the localization lemma.

For a finite \(F\), the extension \(L[G\!\upharpoonright F]\) is generated by the finitely many branches with indices in \(F\cap A\): off coordinates are trivial, and the coordinatewise branches determine the generic filter in the finite on product. Thus if \(a\in L[d]\) for a recognizable \(d\), the lemma places \(a\) in one of the finite branch extensions on the right of (2). The converse was proved in §3 by recognition of finite branch tuple codes. This establishes (2) exactly.

## 5. Bounded Collection fails

The hull in (2) is transitive, contains \(L\), and is a directed union of the displayed finite ZFC extensions. We exhibit a single bounded formula witnessing Collection failure in it.

Let \(S_i\subseteq\delta\) be the set of node indices of \(T_i\) for the ground indexing used above. Keep the entire indexed family \(S=(S_{(n,k)}:n,k<\omega)\), the indexed tree order \(\prec\) on \(\delta\), the height map \(h:\delta\to\omega_1^L\), and the ordinals \(\omega,\delta,\omega_1^L\) as ground set parameters. Let \(\psi(n,b)\) be the formula asserting that for some \(k\in\omega\), \(b\subseteq S_{(n,k)}\) is a chain meeting every level \(\beta\) with \(\omega\le\beta<\omega_1^L\). Explicitly the chain and level requirements are

\[
\forall x\in b\ \forall y\in b\
       (x=y\ \lor\ x\prec y\ \lor\ y\prec x),
\qquad
\forall\beta\in\omega_1^L\
(\omega\le\beta\ \Longrightarrow\ \exists x\in b\ (h(x)=\beta)).
\]

The subset requirement quantifies only over \(b\), the index quantifier is bounded by \(\omega\), and evaluations of the ground functions and relations are written using bounded quantifiers over their graphs and components. Consequently \(\psi\), in the language of pure set theory with the indicated ground set parameters, is \(\Delta_0\). Its truth about members of a transitive submodel containing the parameters is absolute.

For every \(n\in\omega\) some \(i=(n,k)\) belongs to \(A\). Its branch \(b_i\) is recognizable and belongs to \(\mathcal R^M\). We thus have

\[
\mathcal R^M\models\forall n\in\omega\ \exists b\ \psi(n,b).
\tag{5}
\]

Suppose, towards Collection, there were \(B\in\mathcal R^M\) with \(\mathcal R^M\models\forall n\in\omega\ \exists b\in B\ \psi(n,b)\). By (2), \(B\) belongs to \(W_F=L[\langle b_i:i\in F\rangle]\) for a finite \(F\subseteq A\). Choose a row \(n\) untouched by \(F\). For each \(k\), \(i=(n,k)\) is outside \(F\). The product of the on-tree forcings for \(F\), times \(T_i\), is ccc by freeness (the original roots are distinct). Therefore \(T_i\) remains ccc, hence branchless, in \(W_F\). Since \(W_F\) is transitive and \(B\in W_F\), all its elements belong to \(W_F\); none can witness \(\psi(n,b)\). Bounded absoluteness makes this a contradiction to the supposed Collection instance.

Hence \(\mathcal R^M\) fails \(\Delta_0\)-Collection already with the set of inputs \(\omega\) and with ground-model parameters. In particular it fails \(\Sigma_1\)-Collection, and is not always a model of Kripke–Platek set theory.

## 6. Two additional axiom failures

**Power Set.** Suppose that the hull had its own power set \(B\) of the ordinal \(\delta\). Again \(B\in W_F\) for a finite \(F\subseteq A\). Since \(A\) is infinite, take \(i\in A\setminus F\). The same finite-product argument makes \(T_i\) branchless in \(W_F\), so \(b_i\notin W_F\). However \(b_i\subseteq\delta\) and \(b_i\in\mathcal R^M\), requiring \(b_i\in B\subseteq W_F\), impossible.

**\(\Sigma_1\)-Separation.** Each \(W_F\) has the same reals as \(L\). Indeed, the finite on-tree product from distinct roots at a common level has the synchronized derived Suslin tree as a dense subposet. A normal Suslin tree is countably distributive: for a sequence of ordinal names, countably many maximal antichains deciding their values have a common height bound, and every sufficiently high node above the initial condition decides the entire sequence. Thus the finite product adds no reals. From (2),

\[
\mathcal R^M\cap\mathcal P(\omega)=L\cap\mathcal P(\omega).
\tag{6}
\]

The active pattern \(A\subseteq I\), regarded as a real using the ground pairing of natural numbers, does not belong to \(L\). For any ground subset \(a\subseteq I\), conditions deciding some as-yet-unmentioned coordinate in the opposite on/off status from \(a\) are dense. This is exactly the statement that \(A\ne a\). By (6), \(A\notin\mathcal R^M\).

But with the whole family of trees a ground parameter in the hull,

\[
A=\{i\in I:\mathcal R^M\models
       \exists b\ (b\text{ is a cofinal branch of }T_i)\}.
\]

The matrix is bounded by exactly the same branch verification as above; the displayed defining predicate is \(\Sigma_1\). It holds for every active index because its recognizable branch is in the hull, and for no other index because no branch exists even in \(M\). Hence the hull would contain \(A\) if \(\Sigma_1\)-Separation held. This establishes that axiom's failure.

The exact description (2) also shows, in agreement with the previously stated general basic-axiom results in Schlicht's 2020 talk (slide 11), that this hull satisfies Extensionality, Foundation, Empty Set, Pairing, Union, Infinity, \(\Delta_0\)-Separation, and that each of its sets admits a well-order in the hull. These follow from transitivity, the directedness of the finite-index extensions, bounded absoluteness and ZFC in each such extension. This is not a claim about the complete axiom theory of arbitrary recognizable hulls.

## 7. Comparison with the implicitly constructible universe

There is a further distinction between the recognizable hull and familiar inner models in this very example:

\[
\mathcal R^M\subsetneq \mathrm{Imp}^M=\mathrm{HOD}^M=M.
\tag{7}
\]

Here \(\mathrm{Imp}\) is the implicitly constructible universe of J. D. Hamkins and C. Leahy, *Algebraicity and implicit definability in set theory*, Notre Dame J. Formal Logic 57 (2016), 431–439, [arXiv:1305.5953, Theorem 6](https://arxiv.org/pdf/1305.5953#page=7). Their theorem gives that \(\mathrm{Imp}\) is an inner model of ZF with \(L\subseteq\mathrm{Imp}\subseteq\mathrm{HOD}\).

To see (7), choose a sufficiently large stage \(\mathrm{Imp}_\alpha^M\) containing the entire constructible indexed tree family, the level and order maps, and \(\delta=\omega_1^L\). Such a stage exists because these are finitely many sets from \(L\). For each \(i\in A\), its unique branch \(b_i\subseteq\delta\) is a subset of this transitive stage. The expanded-language formula requiring its predicate to be a subset of the indexed cone and to be a chain meeting every required level is a bounded condition using the indicated parameters. It has exactly one external solution because §3 proves uniqueness through that actual tree in \(M\). Thus \(b_i\) is implicitly definable over that stage and belongs to \(\mathrm{Imp}_{\alpha+1}^M\). This is precisely the implicit-branch mechanism of Hamkins–Leahy's Theorem 7.

Now, in the ZF model \(\mathrm{Imp}^M\), Separation applied to the ground set \(I\) and the formula stating existence of a cofinal branch of the indexed tree recovers the exact active set \(A\). The correctness follows from bounded absoluteness and the fact that every present branch is in \(\mathrm{Imp}^M\), whereas the absent trees have no branch even in \(M\). Replacement in \(\mathrm{Imp}^M\) then collects the unique branches as the sequence \((b_i:i\in A)\).

This sequence together with \(A\) reconstructs the original generic filter for the full finite-support product: a condition belongs to the generic exactly when every one of its finitely many non-top entries is either off at an absent coordinate or the node of a selected coordinate lies on its corresponding branch. For the reverse direction of this criterion, each such entry is in its coordinate generic projection, and finitely many witnessing conditions of the full filter have a common stronger member; hence the condition itself is in the filter. All this is a Separation definition on the ground set \(\mathbb P\). Therefore \(G\in\mathrm{Imp}^M\), and the ZF inner-model property yields \(M=L[G]\subseteq\mathrm{Imp}^M\). The reverse inclusion and \(\mathrm{Imp}^M\subseteq\mathrm{HOD}^M\) are automatic. Strictness on the left of (7) follows from the power set, Collection, or real-set witnesses above. This is an additional comparison in our specific model, not a claim of a first separation of \(\mathcal R\) from \(\mathrm{Imp}\): Schlicht's 2020 talk already states \(\mathcal R\subseteq\mathrm{Imp}\) in general (slide 9) and the strict inclusion with \(\mathrm{Imp}=V\) in the infinitely-measurable model (slide 18).

## 8. Scope and prior results

The construction uses only ZFC, by first passing to \(L\) and its free Suslin tree, and then taking the set forcing (3). The free-tree existence and the preservation arguments are classical. The added step is the finite-coordinate localization of any recognized code in a lottery product with the trivial alternatives, which yields the exact hull (2) and its small Collection and Separation failures.

The claim concerns a stronger ZFC-relative counterexample to the Collection part of Question 5.2 of the 2018 accepted manuscript (Question 5.7 in the earlier arXiv version), not a first negative answer: the nonadmissibility example announced by Schlicht in 2020 is acknowledged above. Unlike that example, the present construction has a failure of bounded Collection on the countable input domain \(\omega\); it also gives the exact finite-coordinate hull and a failure of \(\Sigma_1\)-Separation. It is separate from questions about generic recognizability. Public bibliographic searches, including the author's later seminar slides, WRS indexes and publicly indexed Hexagon/aiXiv entries, did not locate this stronger lottery-product construction. This is a candidate paper proof, not a guarantee of priority or peer review.
