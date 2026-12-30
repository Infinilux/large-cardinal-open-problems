# A ZF obstruction to the uncountable Blass partition relation

Complete candidate paper proof, independently cross-checked internally; not externally peer-reviewed.

## Exact source and statement

P. Lücke, P. Schlicht and T. Weinert, *Choiceless Ramsey Theory of Linear Orders*, Order 34 (2017), 369–418, DOI [10.1007/s11083-016-9405-0](https://doi.org/10.1007/s11083-016-9405-0). On Schlicht's official publication list the electronic author manuscript, dated April 23, 2016, is linked here:

- [Revised manuscript, Definition 1.3.2(5), p. 5](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=5)
- [Definition 1.3.6, p. 6](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=6)
- [Question 1.3.10(1), p. 7](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=7)
- [Question 5.0.2, p. 39](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=39)

The two question labels refer to the same open problem. The older 2014 author manuscript calls it Questions 1.18(1) and 5.2, respectively. The publisher confirms publication on September 6, 2016 (volume dated 2017); the revised author manuscript is the exact text used here. The publisher's full printed text was not independently accessible.

The question is whether it is consistent that \(\kappa=\kappa^{<\kappa}>\omega\) and
\[
 \langle{}^\kappa 2,<_{\rm lex}\rangle
 \longrightarrow_t
 (\langle{}^\kappa 2,<_{\rm lex}\rangle)^m_n
\]
for all finite \(m,n\). In Definition 1.3.2(5), for a lexicographically increasing tuple \((x_0,\dots,x_{m-1})\), the branching type is the rank-order normalization of
\[
(\delta(x_0,x_1),\ldots,\delta(x_{m-2},x_{m-1})),
\quad
\delta(x,y)=\min\{\xi<\kappa:x(\xi)\ne y(\xi)\}.
\]
Definition 1.3.6 asks for a suborder isomorphic to the entire displayed linear order, such that tuples of each one fixed branching type have the same color. Thus the question does **not** merely ask for a bound on the total number of colors on some suborder, nor for canonical colors indexed by finer types containing auxiliary level well-orders.

## Theorem

ZF proves that for every cardinal \(\kappa>\omega\) with \(\kappa^{<\kappa}=\kappa\),
\[
\langle{}^\kappa 2,<_{\rm lex}\rangle
\not\longrightarrow_t
(\langle{}^\kappa 2,<_{\rm lex}\rangle)^4_2.
\]
In fact a countercoloring can be continuous for the bounded topology (basic open sets are specified by initial segments of length less than \(\kappa\)). Every suborder isomorphic to the entire lexicographic order contains two differently colored quadruples of the same skew branching type \((1,0,2)\).

This gives a negative answer to Questions 1.3.10(1) and 5.0.2: no such model can exist. It is not a relative-consistency result and uses no choice, dependent choice, determinacy, or large cardinals.

## Proof

Set \(X={}^\kappa 2\), \(T={} ^{<\kappa}2\). Write \(N_s=\{x\in X:s\subseteq x\}\) for the cone above \(s\in T\). Each cone is convex in \(X\) for its lexicographic order. Since \(\kappa\) is an infinite initial ordinal, for each \(\alpha<\kappa\) the ordinal interval \([\alpha,\kappa)\) has order type \(\kappa\); concatenating a fixed initial segment of length \(\alpha\) with a branch along this interval gives an order-isomorphism \(X\cong N_s\) when \(\operatorname{lh}(s)=\alpha\).

Here, as in the usual generalized Baire-space convention, \(\kappa^{<\kappa}=\kappa\) means the set of all functions of ordinal length below \(\kappa\) into \(\kappa\) has cardinality \(\kappa\), not merely an uncoordinated family of pointwise cardinal equalities. In particular the hypothesis provides a well-order \(\prec\) on \(T\) and an injection \(T\to\kappa\). We only need this one fixed well-order (not a well-order of \(X\)).

### 1. Regularity needs no choice here

For clarity, the same cardinal arithmetic hypothesis implies that \(\kappa\) is regular in ZF. If \(\mu=\operatorname{cf}(\kappa)<\kappa\), choose an increasing cofinal sequence \((\alpha_i)_{i<\mu}\) of ordinals below \(\kappa\), which exists by the definition of cofinality. The hypothesis gives a surjection \(h:\kappa\to{}^\mu\kappa\). For \(i<\mu\), the set
\[
\{h(\xi)(i):\xi<\alpha_i\}
\]
does not exhaust \(\kappa\), since otherwise (by taking the least preimage of each ordinal) \(\kappa\) would inject into \(\alpha_i\), contrary to its initiality. Define \(g(i)\) to be the least ordinal below \(\kappa\) omitted by this set. This defines \(g\in{}^\mu\kappa\) by Replacement, without making any choice from non-well-ordered sets. For every \(\xi<\kappa\), some \(i<\mu\) satisfies \(\xi<\alpha_i\), and then \(g(i)\neq h(\xi)(i)\). This contradicts surjectivity. In particular, since \(\kappa>\omega\), every explicitly given countable sequence of ordinals below \(\kappa\) has supremum below \(\kappa\).

### 2. Two full-size suborders in sibling cones

Let \(H\subseteq X\) and \(e:X\to H\) be an order-isomorphism. We claim that some \(s\in T\) satisfies
\[
|H\cap N_{s^\frown 0}|\geq 3,\qquad
|H\cap N_{s^\frown 1}|\geq 3. \tag{A}
\]

If this fails, call a cone small when its intersection with \(H\) has at most two elements. There is at most one \(x\in H\) for which no \(N_{x\upharpoonright\alpha}\), \(\alpha<\kappa\), is small: two distinct such branches would first diverge at some \(s\), witnessing (A). Every other \(x\in H\) has a least \(\alpha<\kappa\) for which \(N_{x\upharpoonright\alpha}\) is small. Send \(x\) to the pair \((x\upharpoonright\alpha,j_x)\), where \(j_x\in 2\) is the rank of \(x\) in the finite lexicographically ordered set \(H\cap N_{x\upharpoonright\alpha}\). This map is injective. Adding a distinct extra code for the at most one exceptional branch gives an injection \(H\to (T\times 2)\sqcup 1\), hence \(H\to\kappa\). The last implication uses only the standard cardinal arithmetic of infinite well-orderable cardinals, provable in ZF. Composing with \(e\) contradicts Cantor's theorem: no injection \({}^\kappa 2\to\kappa\) exists, since an injection would also yield a surjection \(\kappa\to\mathcal P(\kappa)\) by inverting on its range and using the empty set outside. Thus (A) holds.

Each of the two intersections in (A) contains a suborder isomorphic to \(X\). Indeed, for either initial segment \(t=s^\frown 0\) or \(t=s^\frown 1\), choose three elements \(a<_{\rm lex}b<_{\rm lex}c\) in \(H\cap N_t\), and let \(u,v,w\) denote their respective preimages under \(e\). Put
\[
\gamma=\max\{\delta(u,v),\delta(v,w)\}+1
\]
Then \(\gamma<\kappa\). Every branch extending \(v\upharpoonright\gamma\) is strictly between \(u\) and \(w\), because both first differences were decided by that prefix. Convexity of \(H\cap N_t\) in \(H\) now gives \(e[N_{v\upharpoonright\gamma}]\subseteq H\cap N_t\). Since \(N_{v\upharpoonright\gamma}\cong X\), the assertion follows.

This argument uses only finitely many existential choices. It works for arbitrary order copies \(H\), with no assumption of topological closure, perfectness, continuity of \(e\), or availability of a subtree coding \(H\).

### 3. A two-coloring at one fixed branching type

Define a coloring \(d:[X]^4\to 2\) as follows. List each quadruple in strictly increasing lexicographic order \(x<_{\rm lex}y<_{\rm lex}z<_{\rm lex}w\). Write
\[
p=\delta(x,y),\qquad q=\delta(y,z),\qquad r=\delta(z,w).
\]
If \(q<p<r\), set
\[
d(x,y,z,w)=
\begin{cases}
0,&x\upharpoonright r\prec y\upharpoonright r,\\
1,&y\upharpoonright r\prec x\upharpoonright r.
\end{cases} \tag{B}
\]
The prefixes are distinct because \(p<r\), so (B) is well-defined. For all other quadruples set \(d=0\). The type \((1,0,2)\) is exactly the rank normalization of the displayed ordered triple \((p,q,r)\) when \(q<p<r\); it is skew since the three ordinals differ.

For any quadruple, choose a common initial length strictly above all three adjacent first differences. Restricting all four branches to these initial segments determines their lexicographic order, the adjacent first differences and, when needed, the two prefixes in (B). It therefore determines the color. This proves continuity on the space of distinct ordered quadruples, and equivalently on the finite-set domain identified with lexicographically increasing quadruples. No continuity property of the auxiliary well-order is needed.

### 4. Every full order copy exhibits both colors in type (1,0,2)

Take arbitrary \(H,e\) as in Step 2, and choose \(s\) satisfying (A). Put
\[
L=H\cap N_{s^\frown 0},\qquad R=H\cap N_{s^\frown 1}.
\]
All elements of \(L\) precede all elements of \(R\), and for any \(u\in L,v\in R\),
\(\delta(u,v)=\operatorname{lh}(s)\). By Step 2, both \(L\) and \(R\) contain a copy of \(X\).

Choose a strictly increasing infinite sequence \((a_i)_{i\in\omega}\) and a strictly decreasing infinite sequence \((b_i)_{i\in\omega}\) in \(L\). To see that no countable choice is being used here, one can take the images, under a single isomorphism of \(X\) into \(L\), of the explicit sequences of characteristic functions of the initial segments \(i\subseteq\kappa\) and of their complements. Define a single ordinal \(\beta<\kappa\) strictly above \(\operatorname{lh}(s)\) and all the adjacent splitting ordinals \(\delta(a_i,a_{i+1})\), \(\delta(b_i,b_{i+1})\), \(i\in\omega\). It exists by Step 1.

As \(R\) contains a copy of \(X\), the map \(u\mapsto u\upharpoonright\beta\) from \(R\) to \({}^\beta 2\) cannot be injective. If it were, composing with the copy of \(X\) into \(R\) and the injection \(T\to\kappa\) would contradict Cantor. Hence there are \(z<_{\rm lex}w\) in \(R\) with
\(z\upharpoonright\beta=w\upharpoonright\beta\). Set \(r=\delta(z,w)\); thus \(r\geq\beta\).

Now \(a_i\upharpoonright r<_{\rm lex}a_{i+1}\upharpoonright r\) for all \(i\). If there were no \(i\) with
\[
a_i\upharpoonright r\prec a_{i+1}\upharpoonright r,
\]
then all adjacent inequalities would be reversed in \(\prec\) and the sequence would be an infinite descending sequence in a well-order, impossible in ZF. Choose such an \(i\); for the increasing quadruple
\((a_i,a_{i+1},z,w)\) the three successive split ordinals are
\[
\bigl(\delta(a_i,a_{i+1}),\ \operatorname{lh}(s),\ r\bigr).
\]
The first ordinal exceeds \(\operatorname{lh}(s)\) since both branches share \(s^\frown 0\), and is less than \(\beta\leq r\). Thus its branching type is \((1,0,2)\), and its color is 0 by (B).

For the decreasing sequence, \(b_{j+1}\upharpoonright r<_{\rm lex}b_j\upharpoonright r\) for all \(j\). By the same well-foundedness argument some \(j\) satisfies
\[
b_j\upharpoonright r\prec b_{j+1}\upharpoonright r.
\]
Putting the pair in increasing lexicographic order yields the tuple
\((b_{j+1},b_j,z,w)\), with adjacent split ordinals
\[
\bigl(\delta(b_{j+1},b_j),\ \operatorname{lh}(s),\ r\bigr),
\]
again of type \((1,0,2)\), but with color 1.

We have exhibited two quadruples of one and the same branching type with different colors inside every \(H\cong X\). This disproves the required partition relation for \(m=4,n=2\). \(\square\)

## Scope and related literature

The proof is a finite-coordinate version of the Sierpiński comparison of a well-order and a lexicographic order, as already used in Lücke–Schlicht–Weinert's elementary ZFC pair-coloring argument. The new location of that comparison is on **truncated branches** at a split witnessed by a disjoint right-hand pair. In the choiceless setting full branches need not be well-orderable, but all proper prefixes are, by the exact hypothesis of the question. A fixed large branching type retains that comparison as an unavoidable extra parameter. The argument also explains why it cannot simply be reproduced at \(\kappa=\omega\): the common bound \(\beta<\kappa\) for the countably many splitting ordinals of the two infinite sequences cannot be obtained.

There is no contradiction with Shelah's higher-tree partition theorem in Džamonja–Larson–Mitchell, *A Partition Theorem for a Large Dense Linear Order*, Israel J. Math. 171 (2009), 237–284; [arXiv:math/0506123, Definitions 2.1–2.3 and Theorem 2.5](https://arxiv.org/pdf/math/0506123#page=10). Their similarity types retain the level well-orders on the collapsed finite trees. The truncated-prefix comparison used here is precisely a feature not determined by the Lücke–Schlicht–Weinert adjacent-split type. Those stronger canonical type partitions are not ruled out. This also does not answer Question 1.3.10(2), the measurability question for the exponent-three partition relation.

The importance estimate is 4.3/5: a definite impossibility result at a proposed uncountable analogue of the classical Blass theorem, and a clear obstruction dictating which data a higher-Ramsey canonical partition must retain. This is not a breakthrough on large-cardinal consistency or an optimal classification for all finite exponents.

### Bounded novelty search (not a certification of priority)

- The exact question and its unchanged statement were located in both the 2014 and the 2016 revised author manuscripts, and the publication metadata were confirmed directly at Springer.
- Web searches for the exact question number, *Choiceless Ramsey Theory of Linear Orders* with the uncountable analogue of Blass, higher-tree Ramsey theory, splitting types, and counterexamples located the original question, related classical results, Shelah/Džamonja–Larson–Mitchell canonization, and work on generalized Baire open dihypergraphs, but no exact resolution by a four-tuple Sierpiński prefix comparison.
- ArXiv-indexed and MathOverflow-indexed searches found [a 2025 question and Goldberg's comments about the *two*-point partition relation](https://mathoverflow.net/questions/498813/is-2-kappa-rightarrow-kappa2-2-possible-in-mathsfzf), not the result here. The question's 2016 revised source explicitly separates the pair-coloring results from the all-finite-exponents question.
- Exact-term web-index searches at hexagonmath.org, worldresearchstate.com, openmaths.org and we-solve.github.io, plus repository code searches at default-branch indexed commit f9517c6914f92fadfa50176cf748e3ea6eddbf37 for the three authors, paper-title terms and the author-manuscript identifier, found no matching result. The independent auditor also ran Hexagon’s own queries for the article title, Blass partition theorem, branching type, and author combination, with no matching results. A fresh project-tree check at 5eea98a found no matching proof. Such checks are not exhaustive. Direct publication pages that are paywalled and unindexed research may remain; do not claim globally first before independent expert review.

