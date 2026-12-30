# Hajnal's finite/infinite product theorem without the ultrafilter lemma in ZFA

**Candidate answer to a published question from 2021, reiterated in 2023.** This is a paper proof in a permutation model with atoms (ZFA). The original question expressly permits such a model. No claim of transfer of the countermodel to pure ZF is made.

## 1. Questions and statements

Banerjee and Gyenis, *Chromatic number of the product of graphs, graph homomorphism, antichains and cofinal subsets of posets without AC*, Comment. Math. Univ. Carolin. **62** (2021), 361–382, [DOI 10.14712/1213-7243.2021.028](https://doi.org/10.14712/1213-7243.2021.028), [published full text](https://dml.cz/handle/10338.dmlcz/149150), [arXiv:1911.00434](https://arxiv.org/abs/1911.00434), define the principle \(P_k\) in their introduction: if \(\chi(G)=k<\omega\) and \(\chi(H)\geq\omega\), then \(\chi(G\times H)=k\). The product is the categorical (direct/tensor) product: its vertices are pairs, and \((x,y)\) is adjacent to \((x',y')\) precisely when both \(xEx'\) and \(yFy'\) hold.

Their Question 5.2, in the published version as well as the preprint, asks whether for \(k>3\) the ultrafilter lemma follows from \(P_k\), or whether a ZF or ZFA model can separate them.

Banerjee, *Maximal independent sets, variants of chain/antichain principle and cofinal subsets without AC*, Comment. Math. Univ. Carolin. **64** (2023), [published full text](https://dml.cz/bitstream/handle/10338.dmlcz/151857/CommentatMathUnivCarolRetro_64-2023-2_1.pdf), [arXiv:2009.05368](https://arxiv.org/abs/2009.05368), rephrases the same problem as Question 6.1, using \(Q_k\) for the same product assertion and BPI for the equivalent Boolean prime ideal theorem. Its independent Question 6.2 asks about equivalence of \(AC_2\) and \(Q_3\), in particular whether a ZF or ZFA model can satisfy \(AC_2\) but violate \(Q_3\).

We prove:

**Theorem A (ZFA relative consistency).** The basic Fraenkel permutation model satisfies \(P_k\) simultaneously for every positive finite integer \(k\), and fails \(AC_2\), hence fails the ultrafilter lemma. In fact in this model no product of two graphs that are not finitely colorable is finitely colorable.

**Theorem B (ZF, also ZFA).** Choice for pairs \(AC_2\) implies \(P_3\).

In particular Theorem A supplies the model requested in 2021 Question 5.2 and its 2023 rephrasing, for all \(k>3\) together. Theorems A and B give the direction of the strict separation in ZFA for 2023 Question 6.2: \(AC_2\) implies \(Q_3\) but not conversely there. A model as suggested in that question with \(AC_2\) true and \(Q_3\) false cannot exist even in pure ZF. The construction below does not settle whether the reverse implication \(Q_3\Rightarrow AC_2\) is provable in pure ZF.

We use the stronger and unambiguous reading of “\(\chi(H)\geq\omega\)” as “\(H\) has no proper coloring by any finite ordinal.” This in particular covers every \(H\) whose ordinal-valued chromatic number exists and is infinite. We do not assume an axiom establishing the existence of chromatic numbers for all graphs without choice.

## 2. The basic Fraenkel model and finite-support maps

Work externally in a universe of \(\mathrm{ZFA}+\mathrm{AC}\) with an externally countably infinite set \(A\) of atoms. Let \(\mathcal G=\operatorname{Sym}(A)\) be the group of all permutations of \(A\), acting recursively on the universe. For finite \(S\subseteq A\), write
\[
   \operatorname{fix}(S)=\{\pi\in\mathcal G:\pi(a)=a\text{ for every }a\in S\}.
\]
An object is symmetric if it is fixed by \(\operatorname{fix}(S)\) for some finite \(S\); the latter is called a support. Let \(M\) be the standard basic Fraenkel model of all hereditarily symmetric objects. The finite pointwise-stabilizer filter is normal, so the standard Fraenkel–Mostowski construction makes \(M\) a model of ZFA. All pure sets are fixed by every permutation. All choices made explicitly in the external universe below are legitimate by its AC; every coloring claimed to belong to \(M\) will instead be given a finite support.

Fix a finite \(S\). Consider an **external** injection \(j:A\longrightarrow A\) fixing \(S\) pointwise. It need not be onto and need not belong to \(M\). We define an operation on hereditarily symmetric objects as follows. If \(x\in M\) and \(E\) is a finite support of \(x\), choose a permutation \(\pi\) of \(A\) agreeing with \(j\) on \(E\), and put
\[
    j_*(x)=\pi(x).
\]
The required permutation exists: an injection on a finite subset of \(A\) extends to a permutation (even one supported on its domain union its image, extended by the identity). If \(\pi,\pi'\) agree on \(E\), then \((\pi')^{-1}\pi\) fixes \(E\), so \(\pi(x)=\pi'(x)\). For two different finite supports \(E,E'\), use a permutation agreeing with \(j\) on \(E\cup E'\) to see that both definitions coincide. Thus the value is unambiguous. We may freely enlarge \(E\) to include \(S\), in which case \(\pi\) fixes \(S\).

The value \(j_*(x)\) is again hereditarily symmetric, because the HS class is invariant under every permutation; \(j[E]\) is a support for it by conjugation of stabilizers. The operation \(j_*\) is an externally definable class on the HS universe, and its restrictions to any set of HS objects are external sets by Replacement. It is injective: given \(x,x'\), use one permutation extending \(j\) on the union of their finite supports to compute both values, and apply injectivity of that permutation's action.

If a graph \(G=(X,R)\in M\) is supported by \(S\), with symmetric adjacency relation \(R\), then for every \(x,x'\in X\) we have
\[
    j_*(x),j_*(x')\in X,\qquad
    R(x,x')\ \Longleftrightarrow\ R(j_*(x),j_*(x')).
\]
Indeed choose one permutation agreeing with \(j\) on the union of \(S\) and finite supports for \(x,x'\). It fixes \(S\), hence preserves both \(X\) and \(R\), and simultaneously computes their two images. This is an external embedding of \(G\) into itself. It does not assert that \(j_*\) is an element of \(M\).

We shall also use an equivariance identity. For \(\gamma\in\operatorname{fix}(S)\), define a genuine permutation \(\widehat\gamma_j\) of \(A\) by conjugation on the image of \(j\),
\[
   \widehat\gamma_j(j(a))=j(\gamma(a))\quad(a\in A),
   \qquad \widehat\gamma_j(b)=b\quad(b\notin j[A]).
\]
This is a bijection because \(\gamma\) is one, and fixes \(S\) because \(j,\gamma\) both do. For every \(x\in M\),
\[
   j_*(\gamma x)=\widehat\gamma_j\bigl(j_*(x)\bigr).                 \tag{1}
\]
To check (1), pick a finite support \(E\) of \(x\). Then \(\gamma E\) supports \(\gamma x\). If \(\pi\) agrees with \(j\) on \(E\) and \(\pi'\) agrees with \(j\) on \(\gamma E\), then \(\pi'\gamma\) and \(\widehat\gamma_j\pi\) agree on \(E\); apply the independence calculation above. No global permutation extending the non-surjective map \(j\) is involved.

## 3. Orbit quotients and finite colorings

For a graph \(G=(X,R)\in M\) supported by \(S\), let \(G/S\) be the following external graph with loops permitted. Its vertices are the \(\operatorname{fix}(S)\)-orbits in \(X\); two orbits \(O,O'\) (possibly equal) are adjacent iff \(R(x,x')\) for at least one \(x\in O\), \(x'\in O'\). Let \([x]_S\) denote the orbit of \(x\).

A coloring \(c:X\to m\), where \(m<\omega\), that is fixed by \(\operatorname{fix}(S)\) is constant on the orbits: its values are pure natural numbers fixed by all permutations. If it properly colors \(G\), it therefore induces a proper \(m\)-coloring of \(G/S\). In particular, \(G/S\) then has no loop.

Conversely, **any external** proper \(m\)-coloring \(d\) of \(G/S\) gives the pullback
\[
       x\longmapsto d([x]_S).
\]
This function belongs to \(M\). Its graph is invariant under \(\operatorname{fix}(S)\), and each of its elements is an ordered pair of a hereditarily symmetric vertex and a pure natural number, hence hereditarily symmetric. These conditions are exactly what is required for hereditary symmetry of the whole function. Its properness follows from the definition of the quotient edges, and is absolute since the graph and its vertices are the same sets. We need not assume the external coloring \(d\) or the quotient map belong to \(M\).

Consequently, if \(M\) sees a graph \(G\) as not finitely colorable, then for every finite support \(S\) of \(G\), its orbit quotient is not finitely colorable externally (it may have a loop). If \(M\) sees \(\chi(G)=k\), and \(S\) is chosen also to support a proper \(k\)-coloring that exists in \(M\), then \(G/S\) has external chromatic number exactly \(k\).

## 4. Compressing a product coloring to two independent orbit quotients

Suppose \(G=(X,R)\), \(H=(Y,T)\) and a proper finite coloring
\[
       c:X\times Y\to m
\]
of the categorical product belong to \(M\). Choose one finite set \(S\) supporting all three (and any other finite-coloring witnesses we will use). In the external universe, partition the infinite set \(A\setminus S\) into two infinite sets \(A_0,A_1\). Since \(A\) was countable externally, choose injections \(j_0,j_1:A\to A\) each fixing \(S\) and mapping \(A\setminus S\) into \(A_0,A_1\), respectively. In particular their images have intersection exactly \(S\).

Define an external color of a pair of original vertices by
\[
       h(x,y)=c((j_0)_*(x),(j_1)_*(y)).
\]
Each of the images is a vertex of its respective graph by the embedding property of §2.

We check that \(h\) is **independently** invariant under both orbit actions, not merely under simultaneous permutations. Given \(\gamma\in\operatorname{fix}(S)\), the permutation \(\widehat\gamma_{j_0}\) of (1) fixes the image of \(j_1\) pointwise: it acts trivially off the image of \(j_0\), and it fixes \(S\). A finite support of \((j_1)_*(y)\) is contained in the image of \(j_1\), namely \(j_1[E]\) for a finite support \(E\) of \(y\). Thus \(\widehat\gamma_{j_0}\) fixes \((j_1)_*(y)\). It also fixes \(c\) because it fixes \(S\). Identity (1) yields
\[
 \begin{split}
 h(\gamma x,y)
 &=c\bigl(\widehat\gamma_{j_0}(j_0)_*(x),(j_1)_*(y)\bigr)\\
 &=c\bigl((j_0)_*(x),(j_1)_*(y)\bigr)=h(x,y).
 \end{split}
\]
Interchanging the two images shows \(h(x,\gamma y)=h(x,y)\). Hence the function descends to a well-defined external coloring
\[
       \bar h:(G/S)\times(H/S)\to m.
\]

It is proper for the quotient product, including the loop convention. If \(O,O'\) are adjacent in \(G/S\) and \(P,P'\) are adjacent in \(H/S\), choose the edges \(xRx'\) and \(yTy'\) witnessing them. The finite-support embedding property gives an edge between \(((j_0)_*(x),(j_1)_*(y))\) and \(((j_0)_*(x'),(j_1)_*(y'))\) in the **original** product. The values of \(c\) there are distinct, so \(\bar h(O,P)\ne\bar h(O',P')\). This proves properness. The witnesses for two quotient edges need not arise from a common permutation; using the two embeddings separately is precisely why this construction works.

## 5. Applying the external finite-coloring argument

We record the required elementary form of Hajnal's 1985 argument in the ambient choice universe. Let \(K,L\) be arbitrary undirected graphs, with loops allowed, with \(L\) not finitely colorable. Suppose \(K\times L\) has a proper \(m\)-coloring \(b\), \(1\le m<\omega\). If \(L\) has a loop at \(\ell\), then \(u\mapsto b(u,\ell)\) is visibly a proper \(m\)-coloring of \(K\). If \(L\) has no loop, consider any finite set \(D\) of vertices of \(K\). Partition the vertices \(\ell\) of \(L\) by their finite color vectors \((b(u,\ell))_{u\in D}\). If each class were independent, these finitely many classes would color \(L\), a contradiction. Thus some adjacent pair \(\ell,\ell'\) has the same vector. For every edge \(u\sim u'\) of \(K\) with endpoints in \(D\), the product edge gives \(b(u,\ell)\ne b(u',\ell')=b(u',\ell)\); this holds even if \(u=u'\), in which case a loop would be impossible. Therefore the common vector properly \(m\)-colors \(K\upharpoonright D\). Every finite subgraph of \(K\) is \(m\)-colorable. The ordinary propositional compactness theorem, used only in the external universe with AC, makes \(K\) itself \(m\)-colorable: introduce one of \(m\) colors at each vertex and forbid equal colors across an edge. Every finite subsystem is satisfied by the preceding finite coloring.

Return to our permutation model. Suppose \(M\) sees \(\chi(G)=k\) and \(H\) is not finitely colorable. The \(k\)-coloring of \(G\) provides a \(k\)-coloring of \(G\times H\) by projection, in \(M\), without any choice. If \(G\times H\) had a proper coloring with \(m<k\) colors in \(M\), choose \(S\) supporting the graphs, this product coloring, and a witnessing \(k\)-coloring of \(G\). For nonempty \(G,H\), a proper coloring into zero colors is impossible; the empty case of \(P_k\) for positive \(k\) does not occur. By §3, \(G/S\) has external chromatic number \(k\) and \(H/S\) is not finitely colorable. By §4 their product has an external \(m\)-coloring. By the external argument just proved, \(G/S\) has an external \(m\)-coloring, contradiction. This establishes all \(P_k\) in \(M\), for the same \(M\) independently of \(k\). The case \(k=1\) follows also from the nonempty edgeless condition on \(G\).

In fact the proof does not need any finite upper bound for \(G\) if one is only ruling out a finite product coloring. If both \(G,H\in M\) are not finitely colorable but their product were, the quotient-color construction with a common finite support would make \(G/S\) finitely colorable externally; §3 would lift that coloring to \(G\) in \(M\). This proves the extra assertion in Theorem A.

Finally \(AC_2\) fails in \(M\). The family \([A]^2\) of all unordered two-element subsets of \(A\) belongs to \(M\), supported by the empty set. If a choice function \(f\) on it belonged to \(M\), take a finite support \(S\) of \(f\) and distinct \(a,b\notin S\). The transposition of \(a,b\) fixes \(S\) and \(\{a,b\}\) as a set, while moving either possible chosen element. Invariance of \(f\) contradicts \(f(\{a,b\})\in\{a,b\}\). The ultrafilter lemma (equivalently BPI, or propositional compactness) implies \(AC_2\) in ZFA, just as in ZF: put a propositional variable on every candidate member of each two-element set, require exactly one true at each pair (use variables indexed by both the pair and candidate), and note that every finite collection of constraints has a solution by finite choice. Compactness produces a choice function for the given family. Hence the ultrafilter lemma fails in \(M\), completing Theorem A.

## 6. Choice for pairs implies the three-color case

Here the argument takes place in ZF itself, rather than in an external choice universe. It works without modification in ZFA.

Under \(AC_2\), every undirected graph without an odd closed walk is 2-colorable. Indeed, each nontrivial connected component has a canonical unordered pair of complementary bipartition sides. One may define these without choosing a vertex: the relation “there exists an even finite walk joining the two vertices” partitions a connected component containing an edge into exactly two classes, since all closed walks are even. This is proved inside each component by taking a single vertex and using parity of walks from it, whose parity is unambiguous. The two classes are independent. The family of all such unordered pairs of sides is a set by Replacement and Separation. Apply \(AC_2\) to choose one side for every nontrivial component and assign it color zero, assign the other side color one, and assign color zero to isolated vertices. This constructs one global proper 2-coloring.

Suppose \(\chi(G)=3\) and \(H\) is not finitely colorable. Neither admits a proper 2-coloring, so by the preceding assertion each contains an odd closed walk. Choose one finite closed walk of odd length \(p\) in \(G\) and one of odd length \(q\) in \(H\); this involves only finite choice. Repeat each walk to the common length \(pq\), traversing the first \(q\) times and the second \(p\) times. Moving synchronously at each step gives a closed walk of length \(pq\) in the categorical product. This length is odd. A proper 2-coloring cannot exist because the colors would have to alternate around this closed walk. Projection of a proper 3-coloring of \(G\) onto the product gives a proper 3-coloring of the product, so its chromatic number is exactly three. This is Theorem B.

The equivalence of \(AC_2\) with the compactness theorem for 2-coloring was already discussed by Banerjee (2023, Proposition 3.6) and earlier by Mycielski. The present deduction uses that standard parity/component fact to answer the direction explicitly asked in Question 6.2. We do not claim novelty for the component-bipartition fact itself.

## 7. Related literature and status

The 2021 paper established the sufficient conditions \(F_{k-1}\Rightarrow P_k\) (Theorem 5.1) and a \(k=3\) separation from choice for triples and countable choice for finite sets in Howard's model. It did not obtain the higher-\(k\) separation or separate \(AC_2\) by its stated result. The 2023 follow-up explicitly reiterates Question 5.2 as Question 6.1 and asks the new Question 6.2. The argument here instead uses two disjoint compressed copies of the atom universe and the resulting independent orbit quotients; it does not rely on an internal finite-coloring compactness principle, which would risk reintroducing BPI.

The old results being used are the existence and elementary finite-support description of the basic Fraenkel model, the external finite-coloring compactness theorem, and the known parity argument for bipartition. The new candidate step is §4, which is what allows the external Hajnal argument to return an internal coloring. Hajnal's classical source is A. Hajnal, *The chromatic number of the product of two \(\aleph_1\)-chromatic graphs can be countable*, Combinatorica **5** (1985), Theorem 2, as cited in the two source papers.

The exact published 2021 and 2023 questions, corresponding arXiv versions, the accessible literature on Hajnal's theorem without choice (including searches for later Banerjee/Gyenis/Tachtsis articles), and the WRS answer and paper indexes were checked for a prior exact answer. The exact-source and title searches did not identify an earlier proof of these answers. Publicly indexed Hexagon and aiXiv searches also did not surface one. This is a candidate for further independent mathematical and priority review, not an assertion of exhaustive bibliographic novelty.

The countermodel is ZFA, as expressly permitted by the original questions; no atom-elimination theorem, transfer of the all-graphs statement to pure ZF, or pure-ZF non-implication result is asserted.

**Independent AI review (2026-12-27 UTC).** Checked the published 2021 question and 2023 Q6.1/Q6.2, including the explicit permission to use ZFA. Reviewed the support-independent definition of the atom injection action, its conjugation identity, the independent orbit actions after splitting the image supports, and preservation of proper coloring even for quotient loops. All applications of compactness are external to the Fraenkel model, with the final coloring hereditary-symmetric by its fixed support. The AC2 parity argument uses only choice for pairs of component sides. The public Hexagon catalog was checked for both arXiv IDs and the Hajnal/Banerjee–Gyenis/Fraenkel/ultrafilter graph keywords, with no matching prior work found. This remains a written candidate proof without Lean formalization or human peer review; no pure-ZF countermodel is claimed.
