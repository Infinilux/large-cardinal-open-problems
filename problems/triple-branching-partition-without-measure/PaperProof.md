# The three-branch partition relation need not imply measurability

Complete candidate paper proof, independently checked internally; no external peer review. This is a separate question from the obstruction at exponent four.

## 1. Exact source

P. Lücke, P. Schlicht and T. Weinert, *Choiceless Ramsey Theory of Linear Orders*, Order 34 (2017), 369–418, DOI [10.1007/s11083-016-9405-0](https://doi.org/10.1007/s11083-016-9405-0). In the [April 23, 2016 revised author manuscript, Question 1.3.10(2), p. 7](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=7), they ask whether the partition relation
\[
  \langle{}^\kappa 2,<_{\mathrm{lex}}\rangle
  \longrightarrow_t(\langle{}^\kappa 2,<_{\mathrm{lex}}\rangle)^3_2
\]
at a cardinal \(\kappa=\kappa^{<\kappa}>\omega\) implies measurability of \(\kappa\). In their 2014 manuscript this is Question 1.18(2).

Their Definition 1.3.2(5) normalizes the ordinal sequence of adjacent splitting heights of an increasing tuple to its rank order. Definition 1.3.6 requires a suborder isomorphic to the entire original order, separately monochromatic on each such type. For three branches \(x_0<_{\rm lex}x_1<_{\rm lex}x_2\), there are exactly two types, determined by whether \(\delta(x_0,x_1)<\delta(x_1,x_2)\) or the reverse, where \(\delta(x,y)\) is the first coordinate at which \(x,y\) differ. Equality is impossible for three lexicographically increasing binary branches.

## Theorem

Relative to the consistency of ZFC plus a supercompact cardinal, there is a model of ZF with an uncountable cardinal \(\kappa\) such that \(\kappa^{<\kappa}=\kappa\),
\[
\langle{}^\kappa 2,<_{\rm lex}\rangle
 \longrightarrow_t
(\langle{}^\kappa 2,<_{\rm lex}\rangle)^3_n
\quad\text{for every finite } n\geq 1,
\]
but \(\kappa\) has no uniform ultrafilter. In fact there is no ultrafilter on \(\kappa\) avoiding all bounded subsets of \(\kappa\). In particular it is not measurable. This gives a negative relative-consistency answer to Question 1.3.10(2), without claiming an optimal consistency strength.

The two essential ingredients are (i) a triple-specific normalization of the extra level-order data in Shelah's partition theorem, and (ii) the fact that a fresh Cohen coordinate can be flipped off a bounded set while preserving any prescribed subset-of-\(\kappa\) parameter.

## 2. Ambient forcing and the two external partition theorems

Start from ZFC with a supercompact \(\kappa\). First apply Laver's preparation: in the resulting ZFC universe \(V\), supercompactness of \(\kappa\) is indestructible under any \(<\kappa\)-directed closed forcing. (Laver, *Making the supercompactness of \(\kappa\) indestructible under \(\kappa\)-directed closed forcing*, Israel J. Math. 29 (1978), 385–388.)

Let \(\lambda>\kappa^+\) be a cardinal and let \(G\) be \(\operatorname{Add}(\kappa,\lambda)\)-generic over \(V\). This is the forcing of partial functions \(\lambda\times\kappa\to 2\) of size \(<\kappa\), ordered by reverse inclusion. It is \(<\kappa\)-directed closed: for a directed family of size \(<\kappa\), its union is a consistent partial function of size \(<\kappa\). Put \(W=V[G]\), and form the inner model \(N=L(\mathcal P(\kappa))^W\).

We use two known theorems, exactly in their existing hypotheses.

1. Lücke–Schlicht–Weinert [Lemma 2.3.1(2), revised manuscript p. 13](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=13) applies to this forcing. Any finite coloring of the \(m\)-element subsets of \({}^\kappa 2\) definable in \(W\) from ordinals and subsets of \(\kappa\) is continuous on some perfect subset. Their statement for output \({}^\kappa 2\) gives finite output by coding each color by a distinct constant finite pattern. Perfect means the branch set of a \(<\kappa\)-closed tree with cofinal splitting extensions, and the topology is the bounded topology.
2. Shelah's tree-canonization theorem in the form of M. Džamonja, J. A. Larson and W. J. Mitchell, *A Partition Theorem for a Large Dense Linear Order*, Israel J. Math. 171 (2009), 237–284; [arXiv:math/0506123, Theorem 2.5, manuscript pp. 11–12](https://arxiv.org/pdf/math/0506123#page=11). For a cardinal \(\kappa\) measurable after adding \(\mu\) Cohen subsets of \(\kappa\), with \(\mu\to(\kappa)^{2m}_{2^\kappa}\), any coloring \(d\) of the \(m\)-element antichains in \({}^{<\kappa}2\) into fewer than \(\kappa\) colors and any well-order \(\prec\) of the levels admit a strong embedding \(E:{}^{<\kappa}2\to{}^{<\kappa}2\) and some cone above \(w\) such that \(d(E[A])=d(E[B])\) whenever \(A,B\) are \(\prec\)-similar \(m\)-element antichains in that cone. Here \(\prec\)-similarity means the same collapsed ordered finite similarity tree, as in Definitions 2.1–2.3 of that article.

The second theorem applies in \(W\) for \(m=3\). Indeed, \(\kappa\) remains supercompact in \(W\). Choose \(\mu\) large enough by the Erdős–Rado theorem in \(W\). The two-step forcing \(\operatorname{Add}(\kappa,\lambda)*\operatorname{Add}(\kappa,\dot\mu)\) is \(<\kappa\)-directed closed in \(V\). To see this directly, given fewer than \(\kappa\) directed pairs, refine all first coordinates to one common lower bound; that lower bound forces their second coordinates to be a directed set of size \(<\kappa\), and choose a name for a common lower bound. Laver indestructibility therefore makes \(\kappa\) supercompact, hence measurable, after the second Cohen forcing as required. Džamonja–Larson–Mitchell explicitly note this sufficient assumption in their discussion after Question 8.4 of the same manuscript (p. 46).

In what follows all constructions of perfect trees and well-orders are in the outer model \(W\models\mathrm{ZFC}\), where \(\kappa\) is strongly inaccessible; we will later transfer the order-copy witness to \(N\).

## 3. A three-branch consequence of Shelah canonization

**Lemma.** Suppose \(W\models\mathrm{ZFC}\), \(\kappa\) is strongly inaccessible, and the conclusion of Shelah's Theorem 2.5 for \(m=3\) holds for each finite coloring and each level well-order. Then every continuous finite coloring \(c:[{}^\kappa 2]^3\to n\) has a suborder \(Y\cong{}^\kappa 2\) separately monochromatic on the two branching types. Moreover the embedding of branches onto \(Y\) can be described by maps on \({}^{<\kappa}2\) and a set-sized table of ordinals, each of cardinality at most \(\kappa\).

**Proof.** Write \(T={}^{<\kappa}2\). As \(\kappa\) is strongly inaccessible, \(T\) has cardinality \(\kappa\), and can be enumerated \((u_\xi)_{\xi<\kappa}\) in increasing order of lengths, breaking ties by arbitrary well-orders. Each proper initial block has size \(<\kappa\), so the entire enumeration has order type exactly \(\kappa\), and every strict predecessor of a node precedes it.

We first choose the auxiliary level well-order \(\prec\), *before* applying Shelah's theorem. This is essential: the cone delivered by the theorem is not known in advance.

Partition \(\kappa\) into disjoint sets of size \(\kappa\) indexed by the following \(\kappa\)-sized collection:
- a set \(A_w\) for each node \(w\in T\);
- a set \(B_P\) for each lexicographically increasing triple \(P=(p_0,p_1,p_2)\) of pairwise incomparable nodes of \(T\).

Such a partition follows from \(\kappa\cdot\kappa=\kappa\), and all parts are cofinal in \(\kappa\).

For each \(w\in T\), using regularity of \(\kappa\), choose an increasing sequence \((\alpha_{w,u_\xi})_{\xi<\kappa}\) from \(A_w\), all strictly above \(|w|\). Define \(J_w:{}^\kappa 2\to{}^\kappa 2\) by setting \(J_w(x)\upharpoonright|w|=w\), and for \(\eta\geq |w|\) set
\[
 J_w(x)(\eta)=
 \begin{cases}
 x(|u|),& \eta=\alpha_{w,u}\text{ for some }u\subset x,\\
 0,&\text{otherwise}.
 \end{cases} \tag{1}
\]
For each \(x\), this defines a branch extending \(w\). If \(x,y\) first differ at \(\delta\) and \(u=x\upharpoonright\delta=y\upharpoonright\delta\), their image branches first differ exactly at \(\alpha_{w,u}\): for every earlier assigned coordinate, associated nodes have length at most \(\delta\), and those of equal length other than \(u\) are on neither branch; the coordinates for shorter nodes are common or padded zero. Thus \(J_w\) is a lexicographic order embedding. At \(\alpha_{w,u}\), all branches in this image extending \(u\) in the source share a single prefix \(s_{w,u}\) of length \(\alpha_{w,u}\), while all other image branches take the bit 0 at coordinate \(\alpha_{w,u}\). Every distinct source branch outside the cone of \(u\) diverges earlier from \(s_{w,u}\). In particular the image is skew: it has one splitting node at each of its designated splitting levels, and all branches not above that node take bit 0 at that level.

Choose \(\prec\) by ordering shorter levels before longer levels and using the following well-orders within individual levels:
- At \(\alpha_{w,u}\) put \(s_{w,u}\) first, and order all remaining nodes arbitrarily in a well-order.
- At a level \(\beta\in B_P\) strictly above the lengths of \(p_0,p_1,p_2\), first put the block of extensions of \(p_0\), then the block of extensions of \(p_1\), then the block of extensions of \(p_2\), and then all other nodes. Well-order each block.
- At remaining levels choose any well-order.

All these requirements are compatible: the \(\alpha_{w,u}\) are pairwise distinct across all \(w,u\), each lies in the appropriate \(A_w\), and the \(A_w,B_P\) are disjoint. Therefore no one level receives conflicting instructions. We impose no requirement that a whole infinite level be lexicographically well-ordered.

Define a coloring \(d\) of three-element antichains in \(T\) into \(n+1\) colors. For an antichain \(a=\{t_0,t_1,t_2\}\), let \(d(a)=i<n\) if \(c\) is constantly \(i\) on triples formed by taking one branch extending each \(t_j\); otherwise let \(d(a)=n\). Such choices of branches always exist and are distinct because the nodes are incomparable, so a decided color is unique. Apply Shelah's theorem to this \(d\) and \(\prec\), obtaining \(E:T\to T\) and a node \(w\) with the stated homogeneity for \(\prec\)-similar antichains in \(\operatorname{Cone}(w)\).

As a strong embedding, \(E\) preserves extension and lexicographic directions, and sends all nodes of source length \(\gamma\) to nodes of a common length \(\ell(\gamma)\), where \(\ell:\kappa\to\kappa\) is strictly increasing. Define the induced branch embedding
\[
 \bar E(x)=\bigcup_{\gamma<\kappa}E(x\upharpoonright\gamma).
\]
Strict increase gives cofinal lengths, so this is a branch in \({}^\kappa 2\). At the first difference of any two source branches, the two directions after their common prefix are respected by a strong embedding. Thus their image first difference is at \(\ell(\delta(x,y))\). In particular \(\bar E\) preserves lex order and both triple types.

Set \(Y=\bar E[J_w[{}^\kappa 2]]\). The maps \(\bar E,J_w\) are order embeddings, so \(Y\cong{}^\kappa 2\). We claim that the color of a triple in \(Y\) depends only on its branching type.

Take an increasing triple \(v_0<v_1<v_2\) from the image of \(J_w\). Its two distinct splitting heights \(a_0<a_1\) are in \(A_w\); the first is the split of all three into two clusters, and the second separates the closer pair. At source level \(a_0\) there is only one prefix among the three; at level \(a_1\) exactly two distinct prefixes are present. One is the unique splitting node for that level, and we placed it first in \(\prec\). The other is the off-split branch and takes bit 0 at that splitting coordinate, by (1).

Choose a sufficiently long common prefix length \(\gamma>a_1\) so that the three nodes \(P=(v_0\upharpoonright\gamma,v_1\upharpoonright\gamma,v_2\upharpoonright\gamma)\) are distinct and lie in lex order. Continuity of \(c\) gives a neighborhood of the actual image triple \((\bar E(v_0),\bar E(v_1),\bar E(v_2))\) where \(c\) is constant. Since \(\ell:\kappa\to\kappa\) is cofinal, choose a level \(\beta\in B_P\), larger than \(\gamma\), with \(\ell(\beta)\) sufficiently large that each \(E(v_j\upharpoonright\beta)\) extends the corresponding prefix specifying this constant neighborhood. Define
\[
 a(v)=\{v_0\upharpoonright\beta,
         v_1\upharpoonright\beta,
         v_2\upharpoonright\beta\}.
\]
It is an antichain inside \(\operatorname{Cone}(w)\), with equal terminal height \(\beta\) and the two meet heights \(a_0<a_1<\beta\). By choice of \(\beta\), all terminal nodes occur in lex order under \(\prec\), and
\[
d(E[a(v)]) =
c(\bar E(v_0),\bar E(v_1),\bar E(v_2)). \tag{2}
\]

We verify explicitly the ordered similarity types of these antichains. The collapsed finite similarity tree has its three critical levels \(a_0,a_1,\beta\) compressed to levels \(0,1,2\); bits used when passing each nonterminal critical level are the bits at \(a_0,a_1\). Including all intermediate projections onto these critical levels, there are two cases:
- If \(v_0,v_1\) are the closer pair, the two nodes on collapsed level 1 are \(0,1\), with \(0\prec 1\); the leaves at level 2 are \(00,01,10\), in that order under \(\prec\). The left node splits, and the right branch takes padded bit 0.
- If \(v_1,v_2\) are the closer pair, the two nodes on collapsed level 1 are \(0,1\), with \(1\prec 0\); the leaves at level 2 are \(00,10,11\), in that order under \(\prec\). The right node splits, and the left branch takes padded bit 0.

The collapsed level 0 has a single root. These lists exhaust all nodes and orderings of the collapsed trees. Thus any two antichains constructed from triples of the same branching type are \(\prec\)-similar, even if their actual critical ordinals and the chosen dummy terminal levels differ. Here it matters that there is *only one* off-split branch at the deeper split, unlike the possible two off-split branches for quadruples. We did not attempt to force the full level well-orders to agree with lexicographic order.

Apply Shelah's theorem to two arbitrary such antichains and then (2); the desired two-type homogeneity follows. Finally \(E\) is a map on \(T\), and \(J_w\) is given by the table \(w\) and the map \(u\mapsto\alpha_{w,u}\), all of size at most \(\kappa\). This proves the lemma. \(\square\)

## 4. Applying the lemma to an arbitrary coloring in the choiceless inner model

Every element of \(N=L(\mathcal P(\kappa))^W\) is definable in \(N\) from ordinal parameters and a subset of \(\kappa\). This is the standard relative constructibility coding, explicitly noted by Lücke–Schlicht–Weinert in the proof of Corollary 2.3.4, revised manuscript p. 15. As \(N\) itself is a definable class in \(W\) using the ordinal \(\kappa\), relativizing such a definition to \(N\) gives a definition in \(W\) from the same ordinal parameters and subset of \(\kappa\).

Let \(f:[{}^\kappa 2]^3\to n\) belong to \(N\). All subsets of \(\kappa\) in \(W\) belong to \(N\) by definition; both models have the same \({}^\kappa 2\) and the same finite subsets of it. Thus \(f\) is an actual coloring of the whole domain also in \(W\) and is definable there in the parameter class required by Lemma 2.3.1(2).

That lemma supplies a perfect \(C=[S]\subseteq{}^\kappa 2\) on which \(f\) is continuous. In \(W\), recursively build a splitting map \(b:T\to S\). Choose a splitting node as \(b(\varnothing)\); if \(b(u)\) is chosen, choose splitting extensions of \(b(u)^\frown i\) for \(b(u^\frown i)\) for \(i=0,1\); and at a limit length \(<\kappa\), use \(<\kappa\)-closure of \(S\) to extend the chain of earlier nodes to a node, then choose a splitting extension. All choices are in the ZFC model \(W\). The map
\[
 \bar b(x)=\bigcup_{\gamma<\kappa} b(x\upharpoonright\gamma)
\]
is a continuous lexicographic order embedding into \(C\). The continuity follows because a sufficiently long prefix of \(x\) determines an arbitrarily long initial segment of \(\bar b(x)\), and the range consists of cofinal branches through \(S\). If \(x,y\) first differ at \(u=x\upharpoonright\delta(x,y)\), their images first differ exactly at \(b(u)\).

Although \(b\) does not need to preserve the order of the heights of arbitrary incomparable splitting nodes, it preserves both triple types: for three binary branches the two meet nodes are comparable by strict initial segment, and the construction preserves their ancestry and order of branches. The earlier meet remains earlier in height and the closer pair remains the same pair.

Pull \(f\upharpoonright[C]^3\) back along \(\bar b\), giving a continuous coloring \(c\) on the whole generalized Cantor space. Apply the lemma in Section 3. Then
\[
 H=\bar b[\bar E[J_w[{}^\kappa 2]]]
\]
is an order copy of the whole generalized Cantor space in \(W\) on which \(f\) depends only on the two branching types, since \(\bar b\) preserves those types.

This witness, including an order isomorphism, belongs to \(N\). More explicitly, \(T\) and the maps \(E,b:T\to T\), the node \(w\), and the table \(u\mapsto\alpha_{w,u}\) can all be coded by subsets of \(\kappa\) in \(W\). To see this without a hidden well-order of \(\mathcal P(\kappa)\), take in \(W\) a bijective enumeration \(t:\kappa\to T\), and encode the lengths and individual bits of \(t(i)\) as a subset of a finite power of \(\kappa\). Encode each map by its graph on the enumerated indices, and encode the table of splitting heights directly. An ordinal pairing of finite powers of \(\kappa\) with \(\kappa\) can be taken in \(L\), since \(\kappa\) is still an infinite cardinal in \(L\); all these codes are therefore subsets of \(\kappa\). The codes belong to \(N\); their decoding formulas are absolute and reconstruct the same \(T,E,b,w\) and table in \(N\). Equation (1), taking unions along branches, and the final composition then define an order embedding in \(N\) with range \(H\), by Replacement and Separation. All source branches belong to \(N\), so the range agrees exactly with that computed in \(W\).

As the branching-type computation and the partition statement on this witness concern only the members of \(H\), the actual coloring \(f\), and finite tuples and ordinals, they are absolute between \(N\) and \(W\). This establishes the full required relation in \(N\) for every finite \(n\).

The same coding argument gives \(\kappa^{<\kappa}=\kappa\) in \(N\): all \(<\kappa\)-length functions into \(\kappa\) in \(W\), and an enumeration of them of length \(\kappa\) (available since \(\kappa\) is strongly inaccessible in \(W\)), can be coded by subsets of \(\kappa\). The enumeration itself is a table of lengths and ordinal entries in a finite power of \(\kappa\), so it belongs to \(N\) and enumerates all its functions. The cardinal \(\kappa>\omega\) remains a cardinal in the inner model, since a bijection with a smaller ordinal there would also be such a bijection in \(W\).

## 5. Why \(\kappa\) has no measure in \(N\)

The following proof adapts the standard fresh-coordinate bit-flip obstruction from Hayut–Karagila, [*Spectra of uniformity*, Theorem 3.1, 2019](https://cmuc.karlin.mff.cuni.cz/pdf/cmuc1902/haykara.pdf#page=5), in a definable-parameter L(P(κ)) setting instead of a hereditarily symmetric support argument. We prove more: there is no ultrafilter \(U\) in \(N\) on \(\kappa\) that contains no bounded subset of \(\kappa\). Suppose otherwise. It is also an actual ultrafilter on all subsets of \(\kappa\) in \(W\), because the power set agrees; the finite operations and boundedness agree too. We do not assume that \(U\) has any external completeness.

The definability fact in Section 4 gives a formula with an ordinal parameter (or finitely many) and a parameter \(a\subseteq\kappa\) that defines \(U\) uniquely in \(W\). A nice forcing name \(\dot a\) for \(a\) can be chosen with support in at most \(\kappa\) coordinates of \(\lambda\): \(\operatorname{Add}(\kappa,\lambda)\) has the \(\kappa^+\)-chain condition since \(\kappa^{<\kappa}=\kappa\) in \(V\) (apply the generalized Delta-system lemma to domains of size \(<\kappa\), and refine so the values on the common root agree; there are at most \(\kappa\) root assignments). For each \(\xi<\kappa\), a nice name uses an antichain of at most \(\kappa\) conditions, each with \(<\kappa\) coordinates, so altogether at most \(\kappa\) coordinates are used. Denote their projection to \(\lambda\) by \(I\).

Choose \(i\in\lambda\setminus I\) and let \(\dot A\) be the \(i\)-th Cohen subset of \(\kappa\). By the forcing theorem, a condition \(p\in G\) forces that the formula defines a unique ultrafilter with no bounded members, and decides whether \(\dot A\) or its complement lies in it (choose a stronger condition if necessary). Write \(\dot U\) for the uniquely defined object below \(p\).

Let \(S=\{\xi<\kappa:(i,\xi)\in\operatorname{dom}(p)\}\). This set is bounded in \(\kappa\) since \(|S|<\kappa\) and \(\kappa\) is regular in \(V\). Define the involutive forcing automorphism \(\sigma\) that flips every bit at \((i,\xi)\) for \(\xi\notin S\), leaving all other coordinate-bit values unchanged. Then \(\sigma(p)=p\) and \(\sigma(\dot a)=\dot a\); the latter holds because no condition in the nice parameter name uses the \(i\)-th coordinate. Ordinal parameters have their canonical fixed names as well. Hence the uniqueness and forcing automorphism principles give
\[
 p\Vdash \sigma(\dot U)=\dot U.
\]
Also \(p\Vdash\sigma(\dot A)=\dot A\triangle(\kappa\setminus S)\), because exactly those bits have been flipped. If \(p\) forces \(\dot A\in\dot U\), applying the automorphism gives that the same \(p\) forces \(\dot A\triangle(\kappa\setminus S)\in\dot U\). The intersection of these two subsets is contained in \(S\). If \(p\) instead forces \(\kappa\setminus\dot A\in\dot U\), the same reasoning with the complement gives two members of \(\dot U\) whose intersection is contained in \(S\). Both cases contradict the assertion forced by \(p\) that the ultrafilter contains no bounded set.

Any nonprincipal \(\kappa\)-complete ultrafilter within \(N\) would avoid all bounded subsets: for \(\alpha<\kappa\), the canonical sequence \((\kappa\setminus\{\xi\})_{\xi<\alpha}\) is in \(N\), all entries belong to the ultrafilter by nonprincipality, and their intersection \(\kappa\setminus\alpha\) does by the assumed internal \(\kappa\)-completeness. It cannot then contain a subset of \(\alpha\). We have shown there is no such ultrafilter, and hence \(\kappa\) is not measurable in \(N\).

Combining Sections 2–5 proves the theorem. \(\square\)

## 6. Scope, importance and novelty caveat

The source's Theorem 1.3.9 already gives a weak-compactness consequence at triples, so we do not claim that consequence. The result distinguishes the source's triple branching-type principle from the existence even of a uniform ultrafilter in the choiceless model. It does not claim separations at optimal lower consistency strengths. The four-branch theorem in the companion paper shows that the all-finite-arity relation fails irrespective of large cardinals; the triple-specific normalization here does not extend to arbitrary arity, since several branches off a split can impose unavoidable extra level-order comparisons.

Sources used: [LSW revised manuscript Definitions 1.3.2, 1.3.6, Question 1.3.10(2)](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=5), [Lemma 2.3.1(2)](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=13), [Corollary 2.3.4](https://www.math.uni-bonn.de/people/schlicht/20160423revCRToLO11.pdf#page=15); [Džamonja–Larson–Mitchell Definitions 2.1–2.3 and Shelah Theorem 2.5](https://arxiv.org/pdf/math/0506123#page=10), and [their Question 8.4 discussion of Laver preparation](https://arxiv.org/pdf/math/0506123#page=46). The primary classical theorem citations are not claimed as new; the new mathematical steps are the uniform preselected level-order normalization for triple **branch** colorings and its transfer to the choiceless inner model, combined with the adapted Hayut–Karagila bit-flip argument.

Importance estimate 4.4/5; internally independently reviewed. This is an exact yes/no model-theoretic question about the strength of a generalized partition principle, not a claim near inconsistency.

Bounded novelty search: exact title, question numbers, uncountable Blass analogue, measurability and triples, and auxiliary level orders with Cohen models searched in the general web, arXiv and MathOverflow indexes. Prior results for two-branch colorings and known strong-tree versions were found, but no exact solution to Question 1.3.10(2) matching the theorem. Index queries for World Research State, Hexagon, OpenMaths and we-solve found no matching solution; direct query URLs were not accessible through web search. Repo code searches at indexed current default branch f9517c6914f92fadfa50176cf748e3ea6eddbf37 for author names, source paper title, and revised-manuscript identifier returned no matching problem. These checks do not certify priority or cover inaccessible or unindexed work.

