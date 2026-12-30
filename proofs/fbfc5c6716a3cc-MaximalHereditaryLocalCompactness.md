# A finite-obstruction tree for maximal members of closed hereditary families

**Source question.** Jeison Leonardo Amorocho, “Set of maximals of a closed and hereditary set as a tree over N,” MathOverflow **504005**, posted 17 November 2025:
https://mathoverflow.net/questions/504005/set-of-maximals-of-a-closed-and-hereditary-set-as-a-tree-over-n .

The question concerns a hereditary closed family \(G\subseteq2^\mathbb N\), the space \(G^{\max}\) of its inclusion-maximal members, and how to construct a tree representing that space in a way that reveals its structure, particularly local compactness. The answer below is explicit: tree membership uses only finite sets in \(G\) and a finite blocking test. We also prove that local compactness of the maximal-member space is a **\(\Pi^1_1\)-complete property** of the finite-set code of \(G\), not merely a property without an immediately visible finite test.

**Status and scope.** ZFC paper proof of the question and the stated additional complexity result. Uses the standard \(\Pi^1_1\)-completeness of the set of well-founded trees on \(\omega\) (e.g. A. S. Kechris, *Classical Descriptive Set Theory*, §27). No formalization is claimed. On 27 December 2026 the MathOverflow API showed `answer_count=0` and `is_answered=false` for this exact question. Searches by source identifier and title in the repository, WRS problem/answer data, and publicly indexed Hexagon, Aixiv, and Left to Solve results did not locate a matching solution. The direct Left to Solve problem URL returned HTTP 404. General facts about closed subsets of Baire space and well-founded-tree completeness are classical; the construction below is a direct proof, not a claim that those facts are novel. Priority of the particular criterion and complexity result remains subject to independent literature review.

## 1. Finite membership and maximal extensions

Write \(\omega=\{0,1,2,\ldots\}\), identify an integer \(m\) with \(\{0,\ldots,m-1\}\), and identify subsets of \(\omega\) with their infinite binary characteristic functions.

Put

\[
W=G\cap[\omega]^{<\omega}.
\]

Heredity and closedness give the equivalence

\[
X\in G \quad\Longleftrightarrow\quad
(\forall F\in[X]^{<\omega})\ F\in W. \tag{1}
\]

Indeed, the forward implication is heredity. In the reverse direction every \(X\cap m\) lies in \(G\), and these sets converge to \(X\) in the Cantor topology. Conversely any hereditary \(W\subseteq[\omega]^{<\omega}\) determines a closed hereditary family \(G_W\) by the right side of (1), and \(G_W\cap[\omega]^{<\omega}=W\). A forbidden finite subset gives an open neighbourhood of each point outside \(G_W\).

Every \(H\in G\) extends to a maximal member: beginning with \(H\), consider \(0,1,2,\ldots\) in turn, add each number if the enlarged set belongs to \(G\), and take the increasing union. Every finite subset of that union belongs to \(W\), so (1) puts the union in \(G\). If a number was never added, it was rejected at its turn; heredity prevents adding it to the final union. Hence the union is maximal.

There is a finite certificate for when a prescribed finite prefix can occur among maximal members.

**Lemma 1.** Given \(d\in\omega\) and \(F\subseteq d\), some \(M\in G^{\max}\) has \(M\cap d=F\) if and only if there exists a finite \(H\in W\) such that

\[
H\cap d=F,\qquad
H\cup\{e\}\notin W\quad(e\in d\setminus F). \tag{2}
\]

*Proof.* If \(M\) is such a maximal member, each \(e\in d\setminus F\) satisfies \(M\cup\{e\}\notin G\). By (1), there exists a finite \(H_e\subseteq M\) with \(H_e\cup\{e\}\notin W\). Take \(H=F\cup\bigcup_{e\in d\setminus F}H_e\). This finite subset of \(M\) belongs to \(W\). It satisfies (2), since an allowed finite superset of a forbidden finite set would contradict heredity. Conversely, extend \(H\) to a maximal member \(M\) as above. The exclusion tests in (2) prevent every \(e\in d\setminus F\) from entering \(M\), whereas \(F\subseteq H\subseteq M\). ∎

The lemma makes finite-prefix extendability expressible using only \(W\), without quantifying over maximal infinite sets.

## 2. A specific tree on the natural numbers

For \(M\in G^{\max}\), define a sequence \(c_M\in\omega^\omega\) by

\[
c_M(n)=
\begin{cases}
0,& n\in M,\\
1+\min\{m\in\omega:(M\cap m)\cup\{n\}\notin W\},
    &n\notin M .
\end{cases} \tag{3}
\]

The minimum in the second line exists by maximality and (1). It is allowed to equal zero; for instance \(\{n\}\notin W\) makes the positive code equal to 1. The extra 1 ensures that zero always means membership in \(M\).

Here is an explicit definition of the tree using \(W\) alone. For \(p\in\omega^k\), set

\[
d(p)=\max\bigl(\{k\}\cup\{p(n)-1:n<k,\ p(n)>0\}\bigr).
\]

Declare \(p\in T_W\) precisely when there exist \(F\subseteq d(p)\) and a finite \(H\in W\) satisfying the following tests:

* \(H\cap d(p)=F\) and \(H\cup\{e\}\notin W\) for every \(e\in d(p)\setminus F\).
* For each \(n<k\), \(p(n)=0\) holds exactly when \(n\in F\).
* For each \(n<k\) with \(p(n)=m+1>0\), one has \((F\cap m)\cup\{n\}\notin W\). If \(m>0\), additionally require \((F\cap(m-1))\cup\{n\}\in W\).

All membership and nonmembership tests in this definition concern finite sets. Testing the immediately preceding length \(m-1\) suffices for minimality, by heredity. If \(m=0\) there is no preceding-length check.

**Theorem 2.** The defining finite tests give

\[
T_W=\{c_M\restriction k : M\in G^{\max},\ k<\omega\}, \tag{4}
\]

and \(M\mapsto c_M\) is a homeomorphism of \(G^{\max}\) onto \([T_W]\).

*Proof.* For a prefix of \(c_M\), take \(F=M\cap d(p)\); Lemma 1 supplies \(H\), and the other tests follow from (3). Conversely the finite tests, by Lemma 1, give a maximal member whose prefix of length \(d(p)\) is \(F\). Since \(d(p)\ge k\) and includes all finite witness lengths used by \(p\), its code agrees with \(p\) on the first \(k\) coordinates. This proves (4). Consequently \(T_W\) is a tree closed under initial segments and is pruned in the sense that every node lies on an infinite branch. If \(G\) is empty, \(T_W\) is empty, including no root.

For an arbitrary branch \(c\in[T_W]\), put

\[
M=\{n:c(n)=0\}.
\]

For every finite subset of \(M\), take a sufficiently long prefix of \(c\). By (4) it is realised by a maximal member of \(G\), which contains that finite subset. Equation (1) thus implies \(M\in G\).

If \(c(n)=m+1>0\), take a prefix of \(c\) of length greater than both \(n\) and \(m\). A realising maximal member has the same membership bits as \(M\) on these coordinates; consequently

\[
(M\cap m)\cup\{n\}\notin W,
\]

and, when \(m>0\), \((M\cap(m-1))\cup\{n\}\in W\). Thus no number outside \(M\) can be added to it in \(G\). It is maximal, and the displayed conditions give exactly its least obstruction code: \(c=c_M\).

Finally, on \(G^{\max}\) each single code coordinate \(c_M(n)\) is locally constant. For its value 0, only the \(n\)-th membership bit matters; for its value \(m+1\), only the first \(m\) membership bits and the \(n\)-th bit matter. The map \(M\mapsto c_M\) is continuous into the product of discrete natural numbers. Conversely, reading zeros in the code is a continuous map to \(2^\omega\). These inverse maps give the homeomorphism. ∎

This tree remembers both the membership decisions and their least finite witnesses of maximality. In particular it is not obtained by an arbitrary application of a Polish-space representation theorem.

## 3. Local compactness in the tree and directly in \(G\)

For a finite sequence \(p\), write \(N_p=\{x\in\omega^\omega:p\subseteq x\}\).

**Lemma 3.** For any pruned tree \(T\subseteq\omega^{<\omega}\) and \(p\in T\), the clopen subspace \([T]\cap N_p\) is compact exactly when every node \(q\in T\) extending \(p\) has finitely many immediate successors.

*Proof.* Compactness implies that the projection to each discrete natural-number coordinate has finite image. Because \(T\) is pruned, every successor \(q^\frown j\) is realised by a branch through \(p\). Hence each such set of successor indices is finite.

Conversely, if all nodes above \(p\) have finitely many immediate successors, every level above \(p\) contains finitely many extending nodes, inductively from the single node \(p\). Thus all possible values at each coordinate belong to a finite set. The branch set through \(p\) is a closed subset of the corresponding product of finite discrete sets (any violation of being a branch is detected by a finite prefix); that product is compact. ∎

Since these cylinders form a clopen base, a point of \([T_W]\) has a compact neighbourhood if and only if some cylinder containing it is compact. Indeed a cylinder inside a compact neighbourhood is a closed subset of that neighbourhood. Together with Theorem 2 and Lemma 3 this gives the exact tree criterion anticipated by the question:

\[
G^{\max}\text{ is locally compact}\quad\Longleftrightarrow\quad
\forall c\in[T_W]\ \exists k\in\omega\ 
\bigl(\text{every node of }T_W\text{ extending }c\restriction k
\text{ has finitely many successors}\bigr). \tag{5}
\]

There is also the following membership-prefix version that makes no reference to \(T_W\).

**Theorem 4.** The space \(G^{\max}\) is locally compact if and only if for every \(A\in G^{\max}\) there exists \(d\in\omega\) such that, for every \(n\in\omega\), some \(m\in\omega\) satisfies

\[
\forall M\in G^{\max}\quad
\Bigl(
M\cap d=A\cap d\ \wedge\ n\notin M
\ \Longrightarrow\ 
(M\cap m)\cup\{n\}\notin W
\Bigr). \tag{6}
\]

In words, in a suitable finite membership neighbourhood of each maximal set, each omitted number has a uniformly bounded finite witness of its exclusion. The bound may depend on \(n\) and on the neighbourhood.

*Proof.* Define the clopen neighbourhood

\[
C_{A,d}=\{M\in G^{\max}:M\cap d=A\cap d\}.
\]

If it is compact, every coordinate of its continuous code image has finite range. For fixed \(n\), the positive values in that range bound the least obstruction length in (3), yielding (6); if there are no positive values the implication is vacuous.

Conversely assume (6). In the image of \(C_{A,d}\) under the homeomorphism of Theorem 2 every code coordinate has finite range: it is zero, or its positive value is at most \(m+1\). The image is closed in \([T_W]\) because the neighbourhood is clopen, and \([T_W]\) itself is closed in \(\omega^\omega\). Therefore the image is a closed subset of a product of finite discrete sets, hence compact. The neighbourhoods \(C_{A,d}\) form a clopen base, so existence of one compact such neighbourhood for each \(A\) is precisely local compactness. ∎

The test in (6) can itself be written using finite-set data for a fixed \(A\cap d,n,m\). Let \(D=\max(d,n+1,m)\). It is equivalent to the following statement:

> For every \(F\subseteq D\) with \(F\cap d=A\cap d\) and \(n\notin F\), if there is a finite \(H\in W\) satisfying \(H\cap D=F\) and \(H\cup\{e\}\notin W\) for every \(e\in D\setminus F\), then \((F\cap m)\cup\{n\}\notin W\).

The equivalence follows from Lemma 1, and from the fact that all coordinates used by the obstruction test lie in \(D\). This gives a direct criterion in the original hereditary family.

## 4. Sharp descriptive complexity of the property

Let \(\mathsf{Her}\) be the space of hereditary families of finite subsets of \(\omega\), coded as the closed subspace

\[
\mathsf{Her}=\{W\in2^{[\omega]^{<\omega}}:
(\forall E\subseteq F\in W)\ E\in W\}.
\]

It is Polish with the product topology. The empty code is permitted; it corresponds to the empty closed family. Define

\[
\mathsf{LCMax}=\{W\in\mathsf{Her}:G_W^{\max}\text{ is locally compact}\}.
\]

**Theorem 5.** \(\mathsf{LCMax}\) is \(\Pi^1_1\)-complete under continuous reductions, even if the codes are required to contain the empty set and to have nonempty maximal-member space.

### Upper bound

For each fixed finite \(p\), the assertion \(p\in T_W\) is open in \(W\): it is an existential disjunction over the countably many possible finite witness sets \(H\) and finitely many patterns \(F\), with only clopen finite-coordinate membership tests for each candidate.

For any pruned tree \(T\), define a tree of bad prefixes

\[
B(T)=\{p\in T:
\exists q\in T\ (p\subseteq q\ \wedge\
\{j:q^\frown j\in T\}\text{ is infinite})\}.
\]

It is closed under prefixes. By (5),

\[
W\notin\mathsf{LCMax}\quad\Longleftrightarrow\quad
[B(T_W)]\ne\varnothing. \tag{7}
\]

In fact, a branch on the right has no compact cylinder about it in \([T_W]\); conversely a non-locally-compact point produces a branch all of whose prefixes have such a bad descendant.

For fixed \(p\), the condition \(p\in B(T_W)\) is Borel in \(W\), since it can be written

\[
\exists q\succeq p\quad\forall b\in\omega\quad
\exists j\ge b\quad q^\frown j\in T_W
\]

using countable unions and intersections of the preceding open membership conditions. The relation \(c\in[B(T_W)]\) is accordingly Borel on \(\mathsf{Her}\times\omega^\omega\), by checking each finite prefix. By (7) the complement of \(\mathsf{LCMax}\) is analytic. This proves the coanalytic upper bound.

### Continuous reduction from well-foundedness

Let \(S\subseteq\omega^{<\omega}\) be an arbitrary tree, possibly empty. Put \(\widehat S=S\cup\{\varnothing\}\); this does not change its branches. For a finite sequence \(s\), let \(e(s)\) denote the sequence obtained by doubling every coordinate, so its entries are all even. Form the following tree:

\[
T(S)=\{e(s):s\in\widehat S\}\ \cup\
\{e(s)^\frown(2j+1)^\frown0^k:
s\in\widehat S,\ j,k\in\omega\}.
\tag{8}
\]

Here \(0^k\) is a finite sequence of \(k\) zeros. This is downward closed and pruned: every even-coded node admits an odd exit followed forever by zeros, and every node already containing an odd exit admits its zero-tail continuation. Importantly, no test of well-foundedness or pruning of an input tree is needed to construct it. Membership of a finite node in \(T(S)\) is decided by the membership in \(S\) of a single finite sequence, or the root convention: before the first odd entry it must be a doubled node, and after that entry only zeros are allowed. Thus \(S\mapsto T(S)\) is continuous in the usual tree-code topologies.

If \(S\) is well-founded, every branch of \(T(S)\) contains an odd exit and is uniquely determined by the prefix ending with that odd entry. Therefore each branch is isolated and \([T(S)]\) is discrete, hence locally compact.

If \(S\) is ill-founded, double the coordinates of an infinite branch of \(S\) to obtain a branch of \(T(S)\). Every prefix of that branch is an even-coded node and has infinitely many odd successors. Each successor lies on an infinite branch by construction. Lemma 3 shows that no basic cylinder at that branch is compact, proving non-local-compactness.

We turn this pruned tree into a hereditary family without changing its branch space. Work on the fixed countable set \(\Omega=\omega^{<\omega}\), identified with \(\omega\) by any fixed bijection. For any nonempty pruned tree \(T\) let

\[
W_T=\{F\in[\Omega]^{<\omega}:
F\subseteq T\text{ and the elements of }F
\text{ are pairwise comparable by extension}\}.
\]

This is hereditary and includes the empty set. The resulting closed family \(G_{W_T}\) consists of all subsets of \(T\) that are chains in the initial-segment ordering. Its maximal chains correspond exactly to infinite branches: a maximal chain must contain all prefixes of each of its nodes (they can be inserted without destroying comparability), and it cannot have a longest node because \(T\) is pruned and that node would have a proper extension. It therefore has nodes of arbitrarily large lengths, and their union determines a unique infinite branch. Conversely all finite prefixes of a branch form a maximal chain, since a comparable node of any given length must be that branch's prefix at the same length.

The map

\[
x\in[T]\quad\longmapsto\quad\{x\restriction n:n\in\omega\}\in G_{W_T}^{\max}
\]

is a homeomorphism. Indeed, membership of any fixed finite node in the chain corresponds to one basic prefix cylinder in \([T]\), giving continuity of the map to the Cantor product. Conversely the prefix cylinder of a branch is specified by membership of that prefix node in its chain, so the inverse is continuous as well.

For each finite \(F\), the test \(F\in W_T\) asks only whether its finitely many nodes are in \(T\) and pairwise comparable. Consequently \(T\mapsto W_T\) is continuous. Composing with (8) gives the continuous reduction

\[
S\longmapsto W_{T(S)},\qquad
S\text{ well-founded}\quad\Longleftrightarrow\quad
W_{T(S)}\in\mathsf{LCMax}.
\]

The domain is the usual space of trees on \(\omega\), and its well-founded trees form a \(\Pi^1_1\)-complete set. The output code contains the empty set and has nonempty maximal-member space, due to the root and the odd exits in (8). This proves the required lower bound and Theorem 5. ∎

## 5. Further consequence

Every nonempty zero-dimensional Polish space occurs, up to homeomorphism, as the space of maximal members of a nonempty closed hereditary family on a countable set. Indeed it is homeomorphic to the branch set of a nonempty pruned tree on \(\omega\) (the usual construction by refining clopen partitions of decreasing diameters in a compatible complete metric). The chain-family construction in Section 4 realises that branch space exactly. The empty Polish space is realised by the empty hereditary family.

Thus the maximal spaces in the source question have the full topological variety of zero-dimensional Polish spaces. The explicit witness tree and local-compactness criterion above retain the original finite-set structure and also explain why deciding local compactness uniformly over such families can have genuine coanalytic complexity.

**Independent AI review (2026-12-27 UTC).** Verified the original MO504005 question and its unanswered state. The finite prefix completion lemma is bidirectional; the tree uses precisely the least obstruction lengths, ensuring both continuity and all branches represent genuine maximal sets. The descending finite-branching characterization uses the explicitly pruned tree; the corrected even/odd exit reduction is continuous without any noncontinuous pruning step. The chain embedding and inverse are continuous by cylinder membership. Direct Hexagon searches for 504005, Amorocho, closed hereditary family, maximal members local compactness and hereditary maximal tree found no matches. The criterion and Π¹₁-completeness are complete candidate paper proofs pending independent human review, not Lean verification.
