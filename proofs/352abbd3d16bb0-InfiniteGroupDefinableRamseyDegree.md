# All infinite discrete groups fail separately finite definable Ramsey degree on their Stone–Čech ambits

**Source.** Krzysztof Krupiński, Junguk Lee and Slavko Moconja, *Ramsey theory and topological dynamics of 0-dimensional flows*, [arXiv:2609.25132v1](https://arxiv.org/abs/2609.25132v1), 20 September 2026, [Question 3.37](https://arxiv.org/html/2609.25132v1). It asks whether for every infinite group \(G\), the ambit \((G,\beta G,p_e)\) fails separately finite definable Ramsey degree (sep. fin. DRdeg). The authors prove the assertion for infinite abelian groups in Proposition 3.36 and ask whether commutativity and amenability can be dropped. **Yes, both can be dropped**, including for uncountable groups. We give a binary coloring lemma via the finite asymmetric Lovász local lemma and compactness, then prove the exact Ramsey-degree consequence. The source's Lemma 3.33 is the same final implication; our proof includes it for clarity.

The latest arXiv version checked is v1; searches for the original paper, precise question, and source terminology in available literature/problem indexes found no prior answer. The method uses the classical local lemma, in the spirit of aperiodic group coloring constructions, but we will need a particular *left-translate/right-test* condition and establish it explicitly. This is a paper proof for independent review, not a claim about priority over unpublished work.

## 1. Binary coloring lemma

**Lemma.** Let \(G\) be any infinite group and let \(D\) be a countable subset of \(G\setminus\{e\}\). There exist \(U\subseteq G\) and finite nonempty sets \(F_d\subseteq G\) for \(d\in D\), with
\[
 \forall d\in D\ \forall g\in G\ \exists f\in F_d:
 \qquad gf\in U\quad\text{and}\quad dgf\notin U.\tag{1}
\]
In particular one may prescribe *any* countably many nonidentity left multipliers, independent of their order or conjugacy classes. The order of the three multipliers in (1) is important and does not use commutativity.

**Proof.** The case \(D=\varnothing\) is vacuous. Index the distinct elements of nonempty \(D\) by a finite initial segment of \(\mathbb N\) or all of \(\mathbb N\), writing \(d_i\). Put
\[
 c=\tfrac13\log(4/3)>0.
\]
Choose a positive integer \(N_i\) sufficiently large that
\[
 x_i:=\exp(-cN_i/2)\le \tfrac12,
 \qquad N_i x_i\le c\,2^{-(i+5)}.
\]
Such choices are possible since \(N\exp(-cN/2)\to0\). They give
\[
 \sum_i N_i x_i\le c/16.\tag{2}
\]
For each \(i\), take an arbitrary \(N_i\)-element subset \(F_{d_i}\) of \(G\), which exists by infinitude. We need assign zeroes and ones to points of \(G\) so every pair \((i,g)\) has a witness as in (1). It is enough to solve every finite family of the requirements: their good events are clopen subsets of the compact product \(\{0,1\}^G\), so the finite intersection property gives a global assignment. This also avoids any assumption of countability of \(G\) itself.

Fix a finite family of requirements indexed by distinct pairs \((i,g)\). Give the finitely many group elements occurring in their supports independent fair binary labels \(Z(v)\). Let \(A_{i,g}\) be the bad event that no \(f\in F_{d_i}\) satisfies \(Z(gf)=1\) and \(Z(d_i gf)=0\). Its support is contained in
\[
 S_{i,g}=g F_{d_i}\ \cup\ d_i g F_{d_i},
\]
of size at most \(2N_i\).

**Bad-event probability.** Consider the \(N_i\) directed edges \(gf\to d_i gf\), \(f\in F_{d_i}\). No edge is a loop, since \(d_i\ne e\). Distinct \(f\)'s give distinct starting vertices and distinct terminal vertices. The directed graph thus has both in-degree and out-degree at most one. Greedily selecting an edge and deleting all edges meeting either endpoint removes at most three directed edges at each selection (the selected edge, the possible edge entering its start, and the possible edge leaving its end). This remains true for directed two-cycles. Therefore at least \(N_i/3\) edges can be selected with pairwise disjoint endpoints. Each selected edge independently gets the ordered label pair \((1,0)\) with probability \(1/4\), so
\[
 \Pr(A_{i,g})\le (3/4)^{N_i/3}=\exp(-cN_i).\tag{3}
\]

**Dependency bound.** Connect distinct bad events whenever their indicated supports intersect. Every event is independent of the joint family of all its nonneighbors, since the underlying labels are independent and the sets of coordinates are disjoint. For a fixed vertex \(v\) and fixed family index \(j\), the equations
\[
 v=h f\quad\text{or}\quad v=d_j h f,\qquad f\in F_{d_j},
\]
have altogether at most \(2N_j\) possible values for \(h\): respectively \(h=v f^{-1}\) and \(h=d_j^{-1}v f^{-1}\). Because \(S_{i,g}\) has size at most \(2N_i\), an event \(A_{i,g}\) has at most \(4N_i N_j\) neighbors in family \(j\) (this may overcount or count itself, which only weakens the bound).

**Local lemma.** Give every event in family \(i\) weight \(x_i\). For \(0\le x\le1/2\) we have \(\log(1-x)\ge -2x\). It follows from the dependency estimate and (2) that, taking the product over all neighbors in the fixed finite family,
\[
\begin{aligned}
 x_i\prod_{A_{j,h}\sim A_{i,g}}(1-x_j)
 &\ge x_i\exp\left(-8N_i\sum_j N_j x_j\right)\\
 &\ge \exp(-cN_i/2)\exp(-cN_i/2)\\
 &=\exp(-cN_i)\ \ge\ \Pr(A_{i,g}).
\end{aligned}\tag{4}
\]
The finite asymmetric Lovász local lemma now gives a labeling avoiding every bad event in the finite family. Explicitly, the elementary local-lemma criterion used here says that for events \(A_v\) with a dependency graph and weights \(z_v\in(0,1)\), the inequalities \(\Pr(A_v)\le z_v\prod_{w\sim v}(1-z_w)\) imply \(\Pr(\bigcap_v A_v^c)>0\). Recall its proof: induction on the size of a conditioning family shows \(\Pr(A_v\mid\bigcap_{w\in J}A_w^c)\le z_v\) for \(v\notin J\). Split \(J\) into neighbors and nonneighbors; conditional on the latter, the numerator for the additional neighbor conditions is at most \(\Pr(A_v)\) by dependency independence, while the probability of the neighbor conditions is at least the product of their \(1-z_w\)'s by the induction hypothesis and the chain rule. Their ratio is at most \(z_v\). Positivity of the preceding conditional denominators and ultimately of the probability of avoiding all events follows inductively from these same bounds. This proves the criterion in the finite case needed here.

We have thus obtained a good labeling for each finite family of requirements. Extend each finite labeling arbitrarily to \(G\), and invoke the finite intersection property in \(\{0,1\}^G\). Let \(Z\) be a resulting global labeling, and put \(U=\{v\in G:Z(v)=1\}\). Every requirement holds, proving (1). ∎

## 2. Uniformly right-syndetic differences

Choose a sequence \((a_i)_{i<\omega}\) of pairwise distinct elements of the arbitrary infinite group \(G\), in ordinary ZFC, and take
\[
 D=\{a_j^{-1}a_i:i\ne j\}.
\]
This is countable and avoids the identity, so apply the lemma. For any \(i\ne j\) and \(h\in G\), apply (1) with \(d=a_j^{-1}a_i\) and \(g=a_i^{-1}h\). Some \(f\in F_d\) satisfies
\[
 a_i^{-1}h f\in U,qquad a_j^{-1}h f\notin U.
\]
Equivalently, \(h f\in a_iU\setminus a_jU\). Hence
\[
 (a_iU\setminus a_jU)F_{a_j^{-1}a_i}^{-1}=G.\tag{5}
\]
This is exactly the right-syndetic convention needed in the source's Lemma 3.33 (the finite multipliers are on the right of the difference set). We have proved its hypothesis simultaneously for a single \(U\) and arbitrarily long finite prefixes of the fixed sequence \((a_i)\). The stronger lemma proves this without a left/right interchange, amenability, or commutativity.

## 3. Failure of separately finite definable Ramsey degree

For explicitness we now implement Definitions 3.1, 3.15 and 3.16 of the source. In the Stone–Čech ambit of the discrete group, every subset \(U\subseteq G\) determines a clopen \(\widehat U\subseteq\beta G\); the principal point \(p_f=f p_e\) belongs to \(g\widehat U\) exactly when \(f\in gU\). Set the fixed single-clopen family \(\Sigma=\{\widehat U\}\).

Let \(l\ge1\) be an arbitrary candidate for the bound associated with \(\Sigma\) in separately finite definable Ramsey degree. Take \(A=\{a_0,\ldots,a_l\}\). Let
\[
 F=\bigcup_{0\le i<j\le l}F_{a_j^{-1}a_i},
\]
a finite nonempty set. With its elements used as coordinates, define the finite coloring
\[
 c:G\to2^F,\qquad c(g)(f)=\mathbf1_{f\in gU}\quad(f\in F).
\]
This is a definable \(\Sigma\)-coloring in the exact source sense: each coordinate uses the *same* clopen \(\widehat U\), with the parameter \(p_f\) in the principal orbit \(G p_e\). Thus it is not merely externally definable. For any \(h\in G\) and any \(i<j\le l\), equation (5) applied to \(h^{-1}\) gives some \(f\in F_{a_j^{-1}a_i}\subseteq F\) such that
\[
 h^{-1}f\in a_iU\setminus a_jU.
\]
It follows that \(f\in h a_iU\) and \(f\notin h a_jU\), so \(c(h a_i)\ne c(h a_j)\). All \(l+1\) elements of the left translate \(hA\) therefore have distinct colors for *every* \(h\in G\):
\[
 |c[hA]|=l+1>l.
\]
This violates the defining bound associated with the fixed \(\Sigma\), for every possible finite \(l\). Thus \((G,\beta G,p_e)\) fails sep. fin. DRdeg.

This completes the affirmative answer to Question 3.37 for all infinite groups. The argument actually proves the stronger binary right-syndetic separation lemma for arbitrary countably many nonidentity multipliers. It uses only the elementary finite asymmetric local lemma and compactness in addition to the source's definitions. It does not address the separate question 3.38. No Lean verification is claimed.
