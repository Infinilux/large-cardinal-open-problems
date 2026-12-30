# No Baire-measurable Borel-valued selector for the K-sigma ideal

**Candidate paper proof, ZFC.** We give a negative answer to Question 8.2 of S. Müller, P. Schlicht, D. Schrittesser, and T. Weinert, *Lebesgue's density theorem and definable selectors for ideals*, Israel J. Math. **249** (2022), 501–551, [DOI: 10.1007/s11856-022-2312-8](https://doi.org/10.1007/s11856-022-2312-8), in [arXiv:1811.06489v5, p. 27](https://arxiv.org/pdf/1811.06489v5#page=27). The authors ask for a Baire-measurable selector with Borel values for the ideal of subsets of countable unions of compact sets in Baire space. We use precisely the F-sigma-code definition of such a selector in their Definition 5.4, on the naturally analogous tree-code space for Baire space. Their proof of Theorem 5.5 treats the countable-set ideal by rearranging a generic sequence of binary trees to add a single prescribed real. Here we give a different rearrangement tailored to infinitely splitting trees, and use only Baire category and elementary Polish-space topology. The important distinction is that the set of forced erroneous inclusions below is not merely uncountable: it is not covered by any countable union of compact sets.

## 1. Code spaces and the intended theorem

Let \(X=\omega^\omega\). Let \(I=K_\sigma\) denote the sigma-ideal
\[
 I=\{A\subseteq X:(\exists K_n\subseteq X\text{ compact},\ n<\omega)\ 
                                  A\subseteq\bigcup_n K_n\}.
\]
For \(a,b\in X\), write \(a\leq^* b\) when \(a(n)\leq b(n)\) for all sufficiently large \(n\). The sets in \(I\) are exactly the eventually bounded subsets of \(X\). Indeed, if \(K_n\) are compact, their projections to each discrete coordinate are finite. Taking \(b(k)\) to be the maximum of \(0\) and of those coordinate values at \(k\) appearing in \(K_0,\ldots,K_k\) bounds their union eventually. In the reverse direction, for every \(b\in X\), the set \(\{a:a\leq^* b\}\) is covered by the countable family of compact products obtained by fixing a finite initial segment and bounding each subsequent coordinate by \(b\). Such a set is also meager in \(X\), since each compact subset of \(X\) is closed with empty interior.

Denote the compact Polish space of downward-closed trees in \(\omega^{<\omega}\), including the empty tree, by \(\operatorname{Tr}\), coded by characteristic functions. Put \(\mathcal C=\operatorname{Tr}^{\omega}\), with the product Polish topology. For \(\mathbf T=(T_i)_{i<\omega}\in\mathcal C\), let
\[
 B_{\mathbf T}=\bigcup_{i<\omega}[T_i],\qquad
 [T_i]=\{a\in X:(\forall n)\ a\upharpoonright n\in T_i\}.
\]
Thus \(\mathcal C\) is the usual space of codes for F-sigma subsets of \(X\), just as the source uses sequences of trees in §5.2 for its binary-space proof.

Fix a standard coanalytic set of Borel codes \(\mathcal B\) with analytic predicates for membership and nonmembership on valid codes (the coding stipulated at the beginning of the source). Write \(D_b\) for the Borel set decoded by \(b\in\mathcal B\). The theorem we prove is:

**Theorem.** There is no Baire-measurable map \(F:\mathcal C\to\mathcal B\) such that for every \(\mathbf T,\mathbf S\in\mathcal C\),
\[
 D_{F(\mathbf T)}\triangle B_{\mathbf T}\in I,\qquad
 B_{\mathbf T}\triangle B_{\mathbf S}\in I
       \ \Longrightarrow\ D_{F(\mathbf T)}=D_{F(\mathbf S)}.       \tag{1}
\]
The Baire measurability is measurability for the Baire property in the Polish domain of F-sigma codes, and the output codes have the topology inherited from their real-code space.

This is the source's Definition 5.4 of a selector, with \(I=K_\sigma\) on Baire space. Notice that (1) only requires equality of decoded Borel sets, not equality of the output codes. In particular the theorem also rules out universally Baire-measurable selectors on the full Borel codes whose restriction to the canonical F-sigma coding is Baire measurable.

## 2. A fixed branch name accepted on a comeager set

Let \(\mathcal U\subseteq\mathcal C\) consist of the forests \(\mathbf T\) with the following three properties:

* The empty sequence belongs to \(T_0\).
* Every node in any \(T_i\) has infinitely many immediate successors in \(T_i\).
* Every finite sequence \(s\in\omega^{<\omega}\) belongs to infinitely many of the \(T_i\).

This is a dense G-delta subspace of the clopen root-present subspace \(\mathcal C_0=\{\mathbf T:\varnothing\in T_0\}\), hence is Polish and Baire. For the second condition, for each \(i,s,m\) the requirement that either \(s\) be absent or \(s\) have at least \(m\) successors is open dense: extend any finite tree-code constraints by making a fresh child present if \(s\) is present. For the third condition, for every \(s,m\) one can make \(s\) present in a fresh index \(i\ge m\), since finitely many coordinate constraints cannot constrain all indices. These are countably many dense open requirements.

For an \(x\in X\) and a nonempty tree \(T\) every node of which has infinitely many successors, define \(\sigma_x(T)\in[T]\) by taking at stage \(n\) the \(x(n)\)-th immediate successor in increasing order (numbered from zero). The map \((\mathbf T,x)\mapsto\sigma_x(T_0)\) on \(\mathcal U\times X\) is continuous: each chosen successor is determined by membership bits for a finite set of children, together with the earlier choices and finitely many digits of \(x\). In particular
\[
 \sigma_x(T_0)(n)\ge x(n)\quad\text{for every }n.                 \tag{2}
\]

Suppose (1) holds. Baire measurability gives a dense G-delta \(G\subseteq\mathcal U\) on which \(F\), viewed as a real-code-valued map, is continuous. This follows from the usual countable-base characterization of continuity on a comeager set; equivalently first restrict the Baire-measurable map on the clopen \(\mathcal C_0\) to a comeager continuity domain, then intersect with \(\mathcal U\). For each fixed \(\mathbf T\in G\), the omitted set \([T_0]\setminus D_{F(\mathbf T)}\) is in \(I\), by (1). Let \(h\) eventually bound this omitted set. By (2), every \(x\) whose branch is omitted satisfies \(x\leq^* h\). Thus
\[
 \{x:\sigma_x(T_0)\in D_{F(\mathbf T)}\}\text{ is comeager in }X.    \tag{3}
\]

The joint acceptance relation
\[
 R=\{(\mathbf T,x)\in G\times X:\sigma_x(T_0)\in D_{F(\mathbf T)}\}
\]
is Borel. Indeed the Borel-code membership and nonmembership predicates are analytic, and their pullbacks by the continuous map \((\mathbf T,x)\mapsto(F(\mathbf T),\sigma_x(T_0))\) are complementary analytic sets on the Polish space \(G\times X\), because all output codes are valid. The Suslin theorem therefore gives Borelness. In particular \(R\) has the Baire property.

By (3) and two applications of Kuratowski–Ulam (or the symmetric form of that theorem), there is a fixed \(x\in X\) such that
\[
 \mathcal A=\{\mathbf S\in G:\sigma_x(S_0)\in D_{F(\mathbf S)}\}
\]
is comeager in \(G\), hence comeager in \(\mathcal U\). We fix this \(x\) for the rest of the proof. We will find a single \(\mathbf T\) for which \(D_{F(\mathbf T)}\setminus B_{\mathbf T}\) contains a non-\(K_\sigma\) set, contradicting (1).

## 3. Source and target skeletons

Define the closed Polish space
\[
 X_x=\{c\in X:(\forall n)\ c(n)\ge x(n)\}.
\]
It is a product of infinite discrete sets. Every eventually bounded subset of \(X\) is meager relative to \(X_x\): its intersection with \(X_x\) is covered by countably many compact products without relative interior, because each still-unfixed coordinate can exceed the specified bound. In particular no comeager subset of \(X_x\) is in \(I\).

For a forest \(\mathbf T\) and a real \(c\in X_x\), its skeleton along \(c\) consists of the bits
\[
 a_{i,n}=\boldsymbol 1_{\{c\upharpoonright n\in T_i\}},\qquad
 b_{i,n,k}=\boldsymbol 1_{\{(c\upharpoonright n)^\frown k\in T_i\}}
 \quad(i,n,k<\omega).                                           \tag{4}
\]
In the abstract, call \(K=(a,b)\) a permissible skeleton at \(c\) if
\[
 \begin{split}
 &a_{0,0}=1,\qquad a_{i,n+1}=b_{i,n,c(n)},\qquad
                    b_{i,n,k}\leq a_{i,n},\\
 &a_{i,n}=1\ \Longrightarrow\
                          \{k:b_{i,n,k}=1\}\text{ is infinite},\\
 &\text{for every }n,k,\quad
                          \{i:b_{i,n,k}=1\}\text{ is infinite}.
 \end{split}                                                     \tag{5}
\]
Every skeleton taken from a forest in \(\mathcal U\) is permissible. The final requirement is the essential infinite-pool requirement and is not inferred from any cardinal number alone; it follows from the third property defining \(\mathcal U\).

There are two kinds of skeletons:

* \(K\) is a **source skeleton** if it satisfies (5) and
  \[
   (\forall i)(\exists n)\quad a_{i,n}=0.                         \tag{6}
  \]
  This excludes \(c\) as a branch of every source tree.
* \(K'\) is a **target skeleton** if it satisfies (5) and
  \[
   (\forall n)\quad a_{0,n}=1,\qquad
        |\{k<c(n): b_{0,n,k}=1\}|=x(n).                           \tag{7}
  \]
  This forces \(c=\sigma_x(S_0)\) for the target forest assembled with that skeleton: \(c(n)\) is present since \(b_{0,n,c(n)}=a_{0,n+1}=1\), and it has precisely \(x(n)\) permitted smaller successors.

Write \(\mathcal K_{\mathrm s}\) and \(\mathcal K_{\mathrm t}\) for the spaces of pairs \((c,K)\) and \((c,K')\) with \(c\in X_x\) and the respective requirements. These are Polish subspaces of \(X_x\times 2^{\omega^2}\times 2^{\omega^3}\). Indeed, the compatibility equalities and inequalities in (5), the initial root requirement, and the rank and membership requirements of (7) are countably many closed (coordinatewise clopen) conditions. Each infinite-pool or infinite-successor requirement is G-delta, as is (6). The tests involving the variable coordinate \(c(n)\) are clopen at each fixed \(n\), since that digit is discrete, so they cause no topological difficulty.

**Lemma 1.** Each of the two coordinate projections \(\mathcal K_{\mathrm s}\to X_x\) and \(\mathcal K_{\mathrm t}\to X_x\) is continuous, open and onto.

**Proof.** For surjectivity on the source side, let tree index \(i\) exit \(c\) at level \(e_i=i+1\). Put \(a_{i,n}=1\) iff \(n<e_i\). At a present prefix before the exit step allow all children; at the exit step \(n=e_i-1\) allow all \(k\ne c(n)\); after exit allow none. This satisfies (5), including the infinite pools, and (6). In particular \(a_{0,0}=1\). For a target skeleton use the same construction at indices \(i>0\). At index \(0\), put \(a_{0,n}=1\) for every \(n\), and allow successors
\[
 \{0,\ldots,x(n)-1\}\ \cup\ \{c(n)\}\ \cup\ \{k:k>c(n)\}.         \tag{8}
\]
The first set is empty if \(x(n)=0\). The inclusion \(c(n)\ge x(n)\) makes the rank in (7) correct, and allowing infinitely many larger \(k\) ensures infinite splitting. Modifying a single index does not affect any infinite pool. So this is a valid target.

Continuity of the projections is immediate. To see openness, take a basic neighborhood of \((c,K)\) in either skeleton space. It fixes only finitely many digits of \(c\) and finitely many skeleton bits. Extend the fixed initial segment length \(N\) so that all depths \(n\) mentioned in these finite constraints satisfy \(n<N\). We show that every \(\tilde c\in X_x\) agreeing with \(c\) through length \(N\) has a skeleton in the same neighborhood.

Keep the old \(a\)-bits. For each \(n\), choose a permutation \(\pi_n\) of \(\omega\) sending \(c(n)\) to \(\tilde c(n)\), using the identity when \(n<N\). Replace \(b_{i,n,k}\) by \(b_{i,n,\pi_n^{-1}(k)}\). This preserves compatibility of all \(a\)-bits, retains infinite splitting and the infinite pools, and changes none of the fixed bits. On the source side it also preserves (6), so we are done. On the target side, for \(i=0\) at depths \(n\geq N\), replace the successor set by (8) with \(c\) replaced by \(\tilde c\). Again this preserves all conditions in (5), since only a single index is changed, and enforces the rank condition (7). The depths below \(N\) were unchanged. We have produced the required neighborhood witness in every case. Hence the projection of each open neighborhood contains a neighborhood of each point in its image. \(\square\)

## 4. Regrouping the actual off-branch subtrees

Let
\[
 Y=\{(\mathbf T,c)\in\mathcal U\times X_x:c\notin B_{\mathbf T}\}.
\]
This is a dense G-delta subspace of \(\mathcal U\times X_x\). For each \(i\), the condition \(c\notin[T_i]\) is open in the product topology (some finite prefix is not in \(T_i\)). To see density, start with basic finite restrictions on the forest code and on \(c\). Extend the prefix of \(c\) in \(X_x\) and choose a next digit large enough that the resulting prefix has not been constrained for tree \(i\). Requiring that prefix to be absent in \(T_i\) gives a nonempty finite-code neighborhood within the original one: none of the finitely many required-present nodes of the chosen tree extends the new prefix, if the prefix length was chosen sufficiently long. Since \(\mathcal U\) is dense in the root-present forest space \(\mathcal C_0\), that neighborhood has a member of \(\mathcal U\). Equivalently, the closed relation \(c\in[T_i]\) has empty interior in the product. Take the countable intersection.

Form two Polish spaces by fiber products:
\[
 \begin{split}
 Z&=\{(\mathbf T,c,K'):(\mathbf T,c)\in Y,\ 
                                    (c,K')\in\mathcal K_{\mathrm t}\},\\
 Z'&=\{(\mathbf S,c,K):\mathbf S\in\mathcal U,\ c=\sigma_x(S_0),
                                    (c,K)\in\mathcal K_{\mathrm s}\}.
 \end{split}                                                      \tag{9}
\]
They are Polish because the indicated equality of continuous \(c\)-coordinates is a closed diagonal constraint on the corresponding Polish products, and the branch map \(\sigma_x(S_0)\) is continuous. By Lemma 1 the maps
\[
 p:Z\to Y,\quad p(\mathbf T,c,K')=(\mathbf T,c),\qquad
 p':Z'\to\mathcal U,\quad p'(\mathbf S,c,K)=\mathbf S                \tag{10}
\]
are continuous open surjections. This can also be checked directly: a basic rectangle in a fiber product projects to the intersection of an open set in the retained factor with the inverse image of an open set in \(X_x\) under its \(c\)-coordinate map, precisely because the omitted skeleton factor projects openly onto \(X_x\). Ontoness follows from the skeleton surjectivity. In particular imposing finite conditions on the retained actual forest below an off-branch root does not constrain future choices of the other skeleton.

We next prove the key point.

**Lemma 2.** There is a homeomorphism \(H:Z\to Z'\) such that if
\[
 H(\mathbf T,c,K')=(\mathbf S,c,K),
\]
then \(B_{\mathbf S}=B_{\mathbf T}\cup\{c\}\). 

**Proof.** Given \((\mathbf T,c,K')\in Z\), take \(K\) to be the actual source skeleton of \(\mathbf T\) from (4). Since \(c\notin B_{\mathbf T}\), it satisfies (6) as well as (5). We construct the target forest \(\mathbf S\) with skeleton \(K'\) and the following actual off-branch subtrees.

The off-branch roots are the pairwise incomparable finite sequences
\[
 s=s_{n,k}=(c\upharpoonright n)^\frown k,\qquad k\ne c(n).
\]
Each infinite branch other than \(c\) has exactly one of these roots as a prefix, at its first digit of disagreement with \(c\). The same statement holds for every finite node not an initial segment of \(c\). For such \(s=s_{n,k}\), the source and target index pools are, respectively,
\[
 P_s=\{i:b_{i,n,k}=1\},\qquad P'_s=\{j:b'_{j,n,k}=1\}.
\]
Both are infinite subsets of \(\omega\) by (5). Pair them in increasing order, giving a bijection \(\lambda_s:P'_s\to P_s\) which sends the zeroth target index to the zeroth source index, the first to the first, and so forth.

For each target index \(j\), include path prefixes \(c\upharpoonright n\) exactly when \(a'_{j,n}=1\). At each off-branch root \(s\), if \(j\notin P'_s\) include no nodes extending \(s\). If \(j\in P'_s\), put
\[
 \{t\in S_j:s\subseteq t\}=\{t\in T_{\lambda_s(j)}:s\subseteq t\}.
                                                                    \tag{11}
\]
Thus the whole original subtree is transferred intact. There is no discarded or approximate tail of any such subtree.

These prescriptions give downward-closed trees: below an off-branch root the necessary path prefixes are present by \(b'_{j,n,k}\le a'_{j,n}\) and the compatibility equalities in (5); inside a transferred section downward closure is inherited from its source tree. The immediate successors of each existing path node are exactly those dictated by its \(b'\)-bits, and consistency along the path is ensured by \(a'_{j,n+1}=b'_{j,n,c(n)}\). Every present path node has infinitely many successors by (5); every other present node does by (11) and the corresponding source property. The first target tree has its root present.

Every finite node \(t\) lies in infinitely many target trees. If it is on the path, say \(t=c\upharpoonright n\), the infinitely many indices with any given \(b'_{j,n,k}=1\) also have \(a'_{j,n}=1\). Otherwise \(t\) extends the unique off-branch root \(s\) found by its first digit of disagreement. Since infinitely many source trees contain \(t\), and all their indices belong to \(P_s\), the bijection \(\lambda_s\) carries infinitely many target trees to those source trees; (11) puts \(t\) in all these target trees. This verifies all properties of \(\mathcal U\). The actual target skeleton is precisely \(K'\), by construction, so (7) gives \(c=\sigma_x(S_0)\).

For each real \(r\ne c\), find its unique first-disagreement root \(s\). Formula (11) and surjectivity of \(\lambda_s\) give
\[
 r\in\bigcup_i[T_i]\quad\Longleftrightarrow\quad
 r\in\bigcup_j[S_j].
\]
The real \(c\) is absent from every source tree by (6), and belongs to \([S_0]\) by (7). Hence \(B_{\mathbf S}=B_{\mathbf T}\cup\{c\}\).

Define \(H(\mathbf T,c,K')=(\mathbf S,c,K)\). The inverse construction uses the same procedure starting from \((\mathbf S,c,K)\) and uses its actual target skeleton \(K'\), now pairing off-branch pools in the reverse direction. It recovers all source-path bits and all source subtrees, hence recovers exactly \(\mathbf T\). For an arbitrary point of \(Z'\), conditions (5)–(6) and the same checks show the reconstructed forest belongs to \(\mathcal U\), with no branch \(c\), so it yields a point of \(Z\). These two constructions are mutually inverse.

We verify continuity in the tree-code topologies. The actual skeleton map is continuous because each bit in (4) is computed from finitely many digits of \(c\) and one membership bit of the forest. For any fixed \(j,t\), membership \(t\in S_j\) is computed as follows. Compare finitely many digits of \(c\) with \(t\). If \(t\) is a path prefix, read one \(a'\)-bit. Otherwise find its first-disagreement root \(s=s_{n,k}\); test the single target bit \(b'_{j,n,k}\). If zero, the answer is no. If one, the zero-based rank of \(j\) in \(P'_s\) is known after reading the finitely many bits \(b'_{j',n,k}\) with \(j'\leq j\). The corresponding member of \(P_s\) is found by searching the source bits for that rank; the search terminates at a finite index because \(P_s\) is infinite. Its result is locally constant, using only those finitely many examined bits. Read the single membership bit for \(t\) in the corresponding source tree. This evaluates \(t\in S_j\) by (11) with only finite data. Thus the output forest code is continuous. The reverse construction has exactly the same finite-data property. Consequently \(H\) is a homeomorphism. \(\square\)

## 5. Applying Baire category and finishing the proof

We will use the following elementary fact, stated with its proof to make the use of open projections explicit.

**Lemma 3.** If \(q:Z_0\to Y_0\) is a continuous open surjection between Polish spaces and \(A\subseteq Z_0\) is comeager, then \(q[A]\) contains a comeager subset of \(Y_0\).

**Proof.** It suffices to replace \(A\) by a dense G-delta set \(\bigcap_n O_n\subseteq A\), with every \(O_n\) open dense. Let \(\{V_m:m<\omega\}\) be a countable base of \(Z_0\). For every \(n,m\), \(q[V_m\cap O_n]\) is open dense relative to \(q[V_m]\): for a nonempty relatively open subset of \(q[V_m]\), take its inverse image intersected with \(V_m\) and use density of \(O_n\). Thus \(q[V_m]\setminus q[V_m\cap O_n]\) is nowhere dense in \(Y_0\) (nowhere dense relative to the open set \(q[V_m]\), with closure adding at most its boundary). Outside the union of these countably many exceptional sets, any point \(y\) has the property that every nonempty relatively basic open set in the fiber \(q^{-1}(\{y\})\) meets each \(O_n\). This fiber is a nonempty closed Polish subspace, hence Baire. Therefore it meets \(\bigcap_n O_n\), giving \(y\in q[A]\). \(\square\)

Use the comeager set \(\mathcal A\subseteq\mathcal U\) obtained in §2. By (10), \( (p')^{-1}[\mathcal A]\) is comeager in \(Z'\); a continuous open surjection pulls back dense open sets to dense open sets. The homeomorphism of Lemma 2 makes
\[
 W=H^{-1}[(p')^{-1}[\mathcal A]]
\]
comeager in \(Z\). By Lemma 3 applied to \(p:Z\to Y\), \(p[W]\) contains a comeager set in \(Y\). Since \(Y\) is itself dense G-delta in \(\mathcal U\times X_x\), \(p[W]\) contains a comeager set in that product. Applying Kuratowski–Ulam to a Borel comeager subset of this image, there is a fixed forest \(\mathbf T\in\mathcal U\) such that for a comeager set of \(c\in X_x\), \((\mathbf T,c)\in p[W]\).

For each such \(c\), take a witness \((\mathbf T,c,K')\in W\), and let \(H(\mathbf T,c,K')=(\mathbf S,c,K)\). By definition of \(W\), \(\mathbf S\in\mathcal A\). Lemma 2 and membership in \(\mathcal A\) yield
\[
 B_{\mathbf S}=B_{\mathbf T}\cup\{c\},\qquad
 c=\sigma_x(S_0)\in D_{F(\mathbf S)}.
\]
The first equality has symmetric difference a singleton, which belongs to \(K_\sigma\); consequently \(D_{F(\mathbf S)}=D_{F(\mathbf T)}\) by (1). Also \(c\notin B_{\mathbf T}\) because \((\mathbf T,c)\in Y\). Hence the comeager subset of \(X_x\) just obtained is contained in
\[
 D_{F(\mathbf T)}\setminus B_{\mathbf T}.
\]
But no comeager subset of \(X_x\) is eventually bounded, as explained in §3. Thus this difference is not in \(K_\sigma\), contradicting (1). This proves the theorem. \(\square\)

## 6. Scope and priority

The central inputs are the usual Polish-space Baire category theorem, Kuratowski–Ulam, and the standard Borel-code membership/nonmembership coding used in the source. Lemmas 1 and 2 give a concrete forest regrouping specifically for Baire-space infinitely branching trees. They retain all the original branches except for the deliberately added singleton and preserve the finite-coordinate generic topology. The original countable-set argument is credited for the overall idea of modifying a code by a singleton to contradict representative independence, but its countable-set conclusion alone would not dispose of \(K_\sigma\).

The [author publication page](https://dmg.tuwien.ac.at/sandramueller/publication/published/2022/05/02/PaperLebesgueDensity.html) records the published article and links the arXiv v5 manuscript. The publisher's full final text was not independently accessible, so the numbering cited above is that of this author version. Exact-title, source-identifier, author/follow-up, K-sigma-selector and Baire-measurable-selector searches, both WRS indexes, indexed Hexagon/aiXiv/Transoperability results, and the current xiaoti-kuangzuo repository did not identify an existing answer to Q8.2. The distinct Q8.1 counterexample is already recorded in this problem folder. These searches are provisional, not an exhaustive certification of priority.

This is a ZFC candidate paper proof of the exact Baire-measurable Borel-valued selector question in the source's F-sigma-code formulation, not a result about arbitrary discontinuous selectors, arbitrary coding conventions with no required F-sigma-code measurability, projective-valued selectors under additional determinacy hypotheses, Q8.3 or Q8.4. In particular it does not claim Lean verification or human peer review.
