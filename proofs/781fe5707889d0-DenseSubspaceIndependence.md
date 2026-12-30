# Independence of the dense-Menger/dense-Scheepers separation

**Status.** Candidate paper proof answering the existence question by a ZFC equivalence and a relative-independence result. The positive direction under CH is proved explicitly below; the negative direction uses a published theorem. This does not assert existence in every model of ZFC.

## 1. The source problem

Vipin Malhan, [*Is there any space with a dense Menger subspace but no dense Scheepers subspace?*](https://mathoverflow.net/questions/516064/is-there-any-space-with-a-dense-menger-subspace-but-no-dense-scheepers-subspace), MathOverflow question 516064 (15 October 2026), asks for a space with a dense Menger subspace and no dense Scheepers subspace.

We use exactly the source's definitions. A topological space \(X\) is **Menger** if for each sequence \((\mathcal U_n)_{n\in\omega}\) of open covers, there are finite \(\mathcal V_n\subseteq\mathcal U_n\) such that
\[
 X=\bigcup_{n\in\omega}\bigcup\mathcal V_n.
\]
It is **Scheepers** if the finite selections can be made such that for each finite \(K\subseteq X\), some \(n\) satisfies \(K\subseteq\bigcup\mathcal V_n\). In particular, the Scheepers property implies the Menger property. No separation axiom is assumed in the source.

Emil Jeřábek's comment on the source observes that a dense Menger subspace of a counterexample is itself Menger and cannot have a dense Scheepers subspace. The following construction establishes a converse from any ordinary Menger/non-Scheepers separation. It also identifies the dependence of the source question on the ambient set-theoretic universe.

**Theorem.**

1. In ZFC, the following are equivalent:
   * some space has a dense Menger subspace but has no dense Scheepers subspace;
   * some Menger space is not Scheepers;
   * some Menger space has no dense Scheepers subspace.
2. Under CH the answer to the source question is yes, even for a zero-dimensional, first-countable Tychonoff Menger space.
3. Under \(\mathfrak u<\mathfrak g\) the answer is no, even with no separation assumption on the spaces. In particular there is no unconditional ZFC existence theorem, assuming the consistency of ZFC. The source existence statement is independent of ZFC in the usual relative-consistency sense.

## 2. A duplicate with a forced surjective dense subspace

For an arbitrary topological space \(X\), set
\[
 D(X)=X\times\{0,1\},\qquad p(x,i)=x.
\]
Make all points of \(X\times\{1\}\) isolated. Take as other basic open sets
\[
 B(U,F)=(U\times\{0,1\})\setminus F,
 \qquad U\subseteq X\text{ open},\quad F\subseteq X\times\{1\}\text{ finite}.
\]
These sets and the upper isolated singletons form a base: the intersection of two sets \(B(U,F)\), \(B(U',F')\) is \(B(U\cap U',F\cup F')\), and intersecting a singleton gives either that singleton or the empty set. The map \(p:D(X)\to X\) is continuous because \(p^{-1}[U]=B(U,\varnothing)\).

When \(X\) is \(T_1\), this topology agrees with the usual Alexandroff duplicate. In fact, every \(B(U,F)\) containing a lower point \((x,0)\) contains a standard basic neighbourhood
\[
 \bigl((U\setminus\{y:(y,1)\in F,\ y\ne x\})\times\{0,1\}\bigr)\setminus\{(x,1)\}.
\]
The punctured open set of \(X\) is open by \(T_1\), and conversely standard neighbourhoods are among the displayed basic opens. The slightly more general definition works also for non-\(T_1\) spaces, without needing a perfect-map assertion there.

**Lemma 1.** If \(X\) is Menger, so is \(D(X)\).

*Proof.* Given a sequence \((\mathcal W_n)\) of open covers of \(D(X)\), first use only \(\mathcal W_{2n}\). For each \(n\) and each \(x\in X\), choose \(W_{n,x}\in\mathcal W_{2n}\) and an open \(U_{n,x}\ni x\), finite \(F_{n,x}\subseteq X\times\{1\}\), with
\[
 p^{-1}[U_{n,x}]\setminus F_{n,x}\subseteq W_{n,x}.
\]
Such a basic neighbourhood exists at \((x,0)\). For each \(n\), the indexed collection of \(U_{n,x}\) covers \(X\). The Menger property gives finite choices of these open sets, represented by finitely many indices \(x\), such that all of \(X\) is covered over all \(n\).

Select the corresponding finitely many \(W_{n,x}\) from \(\mathcal W_{2n}\). Every lower point is covered. Moreover any upper point not covered must belong to the union of the finitely many \(F_{n,x}\) involved in these selections over all \(n\); indeed its projection was covered by at least one selected \(U_{n,x}\). This union is countable.

Use the odd-indexed covers to cover the remaining countably many upper points, with at most one cover member for each index, enumerating the missed points (or using only finitely many odd indices if the remainder is finite). Together the even and odd choices witness the Menger property. \(\square\)

**Lemma 2.** If \(X\) is not Scheepers, then \(D(X)\) has no dense Scheepers subspace.

*Proof.* Every dense \(Y\subseteq D(X)\) contains the entirety of \(X\times\{1\}\), because each of those points is open by itself. Consequently \(p[Y]=X\). The restricted projection \(p|_Y\) is continuous. The Scheepers property is preserved by continuous surjections: pull back a sequence of open covers along the surjection, apply the Scheepers selections, and push the finite families back to the original covers. More explicitly, any finite \(K\) in the codomain has a finite set of antecedents in the domain, and a finite selected union covering those antecedents covers \(K\) after projecting. Therefore \(Y\) Scheepers would imply \(X\) Scheepers, a contradiction. \(\square\)

The two lemmas prove that an ordinary Menger non-Scheepers space gives a Menger space with no dense Scheepers subspace. In the opposite direction, if \(M\) is a dense Menger subspace of a source example, it cannot be Scheepers; otherwise \(M\) itself is a prohibited dense Scheepers subspace. A Menger space is always a dense subspace of itself. This proves the three-way equivalence in part 1 of the theorem.

## 3. A completely explicit CH input

Write \(\omega^\omega\) for Baire space with the product of the discrete topologies. Assume CH. Enumerate all functions in \(\omega^\omega\) as \((h_\alpha)_{\alpha<\omega_1}\) and all Borel meager subsets of \(\omega^\omega\) as \((M_\alpha)_{\alpha<\omega_1}\), permitting repetitions. This is possible since there are at most continuum many Borel codes. Every meager subset is contained in a Borel meager set: take the union of the closures in Baire space of a sequence of nowhere dense sets witnessing meagerness.

For \(h\in\omega^\omega\) define
\[
 P_h=\prod_{n\in\omega}
       \{(a,b)\in\omega^2:\max(a,b)\geq h(n)\}.
\]
Each factor is a nonempty countable discrete space, so \(P_h\) is a nonempty completely metrizable space. View it as the pairs \((f,g)\in(\omega^\omega)^2\) satisfying the pointwise bound \(\max(f(n),g(n))\ge h(n)\). Both projections \(\pi_0,\pi_1:P_h\to\omega^\omega\) are continuous open surjections. For surjectivity, given one coordinate sequence, the other can be chosen to dominate \(h\) everywhere. For openness, every basic cylinder of \(P_h\) fixes finitely many pairs and leaves all other pairs completely unconstrained within their factors. Its projection fixes exactly the corresponding finitely many entries of the selected sequence. On every unfixed coordinate any value is possible, by using a sufficiently large value in the other coordinate. Thus the image of the cylinder is a nonempty open cylinder.

For a continuous open surjection, the preimage of a meager set is meager: the preimage of a closed nowhere dense set is closed and has empty interior, since any nonempty open set in this preimage would have a nonempty open image contained in the nowhere dense set; take countable unions and subsets.

At stage \(\alpha<\omega_1\), \(\bigcup_{\beta\le\alpha}M_\beta\) is meager. Its preimages along both projections from \(P_{h_\alpha}\) have meager union. By the Baire category theorem choose \((f_\alpha,g_\alpha)\) outside that union. Then
\[
 f_\alpha,g_\alpha\notin\bigcup_{\beta\leq\alpha}M_\beta,\qquad
 \max(f_\alpha(n),g_\alpha(n))\geq h_\alpha(n)\quad(n\in\omega).
\]
Take a fixed countable dense subset \(Q\subseteq\omega^\omega\), for instance the eventually zero sequences. Put
\[
 F=Q\cup\{f_\alpha:\alpha<\omega_1\},
 \quad G=Q\cup\{g_\alpha:\alpha<\omega_1\},
 \quad Z=F\cup G.
\]
For any meager set \(A\) in Baire space choose \(\beta\) with \(A\subseteq M_\beta\). Its intersection with \(\{f_\alpha\}_{\alpha<\omega_1}\) is contained in \(\{f_\alpha:\alpha<\beta\}\), a countable set, and the same holds for the \(g_\alpha\)'s. Adding \(Q\) still gives countable intersections. In particular \(Z\) meets every ambient meager set countably.

**Lemma 3.** \(Z\) is Menger.

*Proof.* For any relative open \(V\subseteq Z\) containing \(Q\), write \(V=Z\cap O\) for an ambient open \(O\). Since \(Q\) is ambient dense, \(O\) is dense; consequently \(Z\setminus V\subseteq \omega^\omega\setminus O\) is countable. Now given a sequence of relative open covers of \(Z\), dedicate the even-indexed covers to the countable set \(Q\), choosing finitely (indeed at most one per index) to cover every point of \(Q\). The union of their selected members is a relative open set \(V\) containing \(Q\), leaving only countably many points of \(Z\). Cover those using the odd-indexed covers. \(\square\)

**Lemma 4.** \(Z\) is not Scheepers.

*Proof.* For each \(n\), let
\[
 \mathcal U_n=\{U_{n,m}:m\in\omega\},\qquad
 U_{n,m}=\{z\in Z:z(n)\leq m\}.
\]
They are relative clopen covers of \(Z\). Suppose arbitrary finite selections \(\mathcal V_n\subseteq\mathcal U_n\) have been made. Choose \(m_n\in\omega\) with \(\bigcup\mathcal V_n\subseteq U_{n,m_n}\), using \(m_n=0\) if the selection is empty. For the function \(h(n)=m_n+1\), choose \(\alpha\) with \(h=h_\alpha\). At every coordinate \(n\), at least one of \(f_\alpha(n),g_\alpha(n)\) is at least \(m_n+1\). The finite set \(\{f_\alpha,g_\alpha\}\subseteq Z\) therefore is not contained in \(\bigcup\mathcal V_n\) for any \(n\). This is exactly the failure of the Scheepers selection property as defined in the question. \(\square\)

By Lemmas 1–4, \(D(Z)\) is the required CH example. It is a zero-dimensional first-countable Tychonoff space: \(Z\) is a zero-dimensional metrizable subspace of Baire space; in its Alexandroff duplicate, upper points are isolated and lower points \((z,0)\) have a countable base \((U\times\{0,1\})\setminus\{(z,1)\}\), where \(U\) runs through a countable clopen base at \(z\). Such neighbourhoods are clopen: their complement is \(p^{-1}[Z\setminus U]\cup\{(z,1)\}\). Upper singletons are also closed, since one can exclude a given upper point from each lower neighbourhood by a finite puncture. The duplicate is Hausdorff: points with different projections are separated by the pullbacks of disjoint open sets in \(Z\), and the two points with the same projection are separated by the upper singleton and a punctured lower neighbourhood. Having a clopen base and being Hausdorff entails complete regularity.

## 4. The opposite consistency direction

Here two standard published set-theoretic results are used, not reproved.

* Lyubomyr Zdomskyy (published as Lubomyr Zdomsky), [*A semifilter approach to selection principles*](https://www.dmg.tuwien.ac.at/zdomskyy/sasp_zhurnal.pdf), *Commentationes Mathematicae Universitatis Carolinae* **46**(3) (2005), 525–539, Corollary 2 (p. 536), proves that under \(\mathfrak u<\mathfrak g\), every Menger space is Scheepers. The definitions and proof in that paper are for arbitrary topological spaces, not merely metrizable spaces. Here \(\mathfrak u\) is the least size of a base of a nonprincipal ultrafilter on \(\omega\), and \(\mathfrak g\) is the groupwise-density number.
* The strict inequality \(\mathfrak u<\mathfrak g\) is consistent relative to ZFC. It holds with \(\mathfrak u=\aleph_1\), \(\mathfrak g=\aleph_2\) in the Miller model. See, for the recorded values and references to their consistency proof, L. Zdomskyy, [*Products of Menger spaces in the Miller model*](https://arxiv.org/abs/1806.10385), *Advances in Mathematics* **335** (2018), 170–179, Section 2.

In such a model every dense Menger subspace is already Scheepers. Thus no space as in the question exists, by the ZFC equivalence or directly. CH is itself relatively consistent with ZFC, and Section 3 gives a counterexample there. Therefore the source existence statement is independent of ZFC (relative to consistency of ZFC).

## 5. Scope and priority

The source's question 516064 asks simply whether the space exists, not specifically whether it exists in ZFC alone. The result thus distinguishes the consistency question (yes) from the ZFC provability question (no, relatively). The ZFC equivalence of Section 2, including arbitrary non-\(T_1\) spaces, is the structural answer. The separation of Menger and Scheepers under suitable additional axioms and their equality under \(\mathfrak u<\mathfrak g\) are known; the CH construction above is a self-contained proof of the input separation, not a claim that the input separation itself is new. The Alexandroff duplicate's preservation of Menger is also a known fact (for example the discussion [MO435831](https://mathoverflow.net/questions/435831/on-the-menger-property-and-the-alexandroff-duplicate)); the proof above supplies the needed more general version directly. The new contribution asserted by this note is the dense-subspace reduction; it does not claim to be the first Menger/Scheepers separation result.

Prior-answer search: the Stack Exchange API returned zero answers to question 516064, and the comment acknowledges the reduction to Menger spaces. The distinct earlier [MO442991](https://mathoverflow.net/questions/442991/a-zfc-example-of-a-menger-space-which-is-not-scheepers) asks about the ordinary Menger/Scheepers separation and contains a related known negative consistency answer by Boaz Tsaban; credit for that conclusion belongs to the cited work, not this note. Searches of the current repository for the exact source ID and the public World Research State research/answer indices for the ID and title variants disclosed no entry for this dense-subspace question. Left to Solve's API had no entry for the exact ID. Public keyword searches on other research platforms, including site-restricted Hexagon searches, found no exact matching answer; live internal Hexagon catalogue coverage has not been independently established in this check. These searches establish limited observed status, not global priority. This is an AI-assisted paper-proof candidate, not a formally checked theorem or a peer-reviewed publication.
