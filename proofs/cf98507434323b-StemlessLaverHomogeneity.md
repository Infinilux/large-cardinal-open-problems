# Homogeneous stemless Laver trees: a computable functional with no hyperarithmetic homogeneous tree

## Status and original question

This note answers the effective-complexity question of Peter Gerdes, [MathOverflow 490635](https://mathoverflow.net/questions/490635/determinacy-and-omega-branching-subtrees-on-which-a-functional-is-either-part), posted 7 April 2025 and edited 9 April 2025. It also supplies a direct non-determinacy proof of the ordinary existence assertion, with explicit attribution of the stronger classical theorem covering that assertion.

The question concerns prefix-closed trees on $\omega^{<\omega}$ containing the empty string, with infinitely many immediate successors at **every** node. In particular, the tree has no nonempty stem before splitting: all its nodes, including the root, split infinitely often. The immediate successor set is permitted to be an arbitrary infinite subset of $\omega$; it need not equal $\omega$. Gerdes asks whether, for a computable oracle functional $\Phi$, there is an elementary proof of existence of such a tree all of whose branches make $\Phi$ total, or all of whose branches make it partial, and whether the tree can always be arithmetical (in particular, $\Delta^0_4$).

**Answer.** There is an elementary ordinal-rank proof of the existence statement. No arithmetical complexity bound is possible: a single computable functional has no hyperarithmetic homogeneous tree of the stated form. In the example, the totality set is even effectively open. Its complementary class contains a tree splitting cofinitely at every node, but it has no hyperarithmetic point.

No Lean verification is claimed; this is a paper proof. The ordinary existence theorem is not new: Arnold W. Miller's stronger analytic-set dichotomy predates the MO question. The specific effective-complexity obstruction below answers the remaining arithmetic question; priority has not been independently certified.

## 1. Notation

For $s\in\omega^{<\omega}$, write $s^\frown m$ for its immediate successor and $N_s=\{f\in\omega^\omega:s\subseteq f\}$ for its basic open cylinder. The body of a rooted tree is the set of all its infinite branches. It is convenient to use local rooted trees: a tree rooted at $s$ consists of extensions of $s$, contains $s$, and is closed under intermediate initial segments above $s$. Its branches are regarded as elements of $N_s$. When needed, adjoining the proper initial segments of $s$ makes it an ordinary tree with stem $s$.

Call such a local tree **Laver** if every node in it has infinitely many immediate successors in it, and **Hechler** if every node has cofinitely many immediate successors in it. Rooting at the empty string gives exactly the stemless convention of the question. In particular, every stemless Hechler tree is a stemless Laver tree.

For a computable functional $\Phi$, put

\[
U_n=\{f\in\omega^\omega:\Phi^f(n)\downarrow\},\qquad
A=\bigcap_{n<\omega}U_n.
\]

Each $U_n$ is open (indeed uniformly effectively open), since a halting computation reads only finitely much of its oracle. Thus $A$ is precisely the $G_\delta$ class on which $\Phi$ is total, and its complement consists precisely of the oracles on which $\Phi$ is partial.

## 2. Direct proof for $G_\delta$ sets, without determinacy

**Theorem 1.** Let $A=\bigcap_{n<\omega}U_n\subseteq\omega^\omega$ with each $U_n$ open. Either there is a stemless Hechler tree $H$ with $[H]\cap A=\varnothing$, or there is a stemless Laver tree $L$ with $[L]\subseteq A$.

**Proof.** This argument uses only countable constructions, the elementary stabilization of an increasing sequence of subsets of a countable set, and the well-foundedness of the ordinals. It does not use determinacy or forcing.

Let

\[
G=\{s:\text{every Hechler tree rooted at }s\text{ has a branch in }A\}.
\]

For each $s\notin G$, fix one Hechler tree $H_s$ rooted at $s$ with $[H_s]\cap A=\varnothing$. The set of potential roots is countable. If the empty string is not in $G$, the corresponding $H_s$ proves the first alternative. Assume henceforth the empty string is in $G$.

First, for each $s\in G$, the set $\{m:s^\frown m\in G\}$ is infinite. Otherwise, for cofinitely many $m$ there would be a chosen avoiding tree $H_{s^\frown m}$. Gluing all these trees under $s$ would yield a Hechler tree rooted at $s$ avoiding $A$, contradicting $s\in G$.

Fix $n<\omega$. Define an increasing family of subsets of $G$ by transfinite recursion:

\[
\begin{aligned}
R_{n,0}&=\{s\in G:N_s\subseteq U_n\},\\
R_{n,\alpha+1}&=R_{n,\alpha}\cup
\{s\in G:\text{infinitely many }m\text{ satisfy }s^\frown m\in R_{n,\alpha}\},\\
R_{n,\lambda}&=\bigcup_{\alpha<\lambda}R_{n,\alpha}\qquad(\lambda\text{ limit}).
\end{aligned}
\]

The recursion stabilizes at a countable stage: if every successor stage below $\omega_1$ added a node, the disjoint nonempty differences would inject $\omega_1$ into $\omega^{<\omega}$. Let $R_n$ be its stabilized value. For $s\in R_n$ let $r_n(s)$ be the first stage at which $s$ belongs to the recursion. If $r_n(s)>0$, the first stage is a successor stage, and infinitely many children in $R_n$ have smaller rank.

We claim that **$R_n=G$**. Suppose $s\in G\setminus R_n$. At any $t\in G\setminus R_n$, the fixed-point property says that at most finitely many immediate successors of $t$ lie in $R_n$. Keep every other successor. If a kept successor $v$ is not in $G$, attach the fixed avoiding Hechler tree $H_v$ and use it for all further descendants of $v$. If $v\in G\setminus R_n$, continue the same rule. This constructs a Hechler tree rooted at $s$: the new rule leaves cofinitely many successors, and every attached $H_v$ already has that property. A branch entering an attached tree misses $A$. Any branch never entering such a tree has all its prefixes above $s$ in $G\setminus R_n$. None of those prefixes can have its cylinder contained in $U_n$, as that would put it in $R_{n,0}$. Openness of $U_n$ then forces the branch to lie outside $U_n$: a prefix witnessing membership in $U_n$ could be extended to one at or above $s$. Such a branch also misses $A$. Hence the constructed Hechler tree avoids $A$, a contradiction to $s\in G$. This proves the claim for every $n$.

We now construct a stemless Laver tree $L$, labeling each of its nodes by a current task $k(s)\in\omega$. Give the empty string task 0. Every included node belongs to $G$. At an included node $s$ with task $k=k(s)$:

* If $r_k(s)>0$, keep the infinitely many children $t\in G$ with $r_k(t)<r_k(s)$ and give each task $k$.
* If $r_k(s)=0$, keep all children of $s$ in $G$ (infinitely many by the first observation) and give each task $k+1$.

Thus every node has infinitely many children and all ranks used are defined. Along any branch, the task number never decreases and increases by one whenever its current rank reaches zero. If the task number were eventually constant at $k$, the ranks $r_k$ would form an infinite strictly decreasing ordinal sequence. This is impossible. The branch therefore completes every task $k$, at a prefix whose cylinder is contained in $U_k$. It belongs to every $U_k$, hence to $A$. This proves the second alternative. $\square$

Applying Theorem 1 to the totality class of $\Phi$ proves the ordinary assertion in the question. It also gives the stronger cofinite-splitting alternative on the partiality side.

### Relation to known work

Theorem 1 is a special case of Miller, [*Hechler and Laver Trees*, Theorem 3, arXiv:1204.5198v1](https://arxiv.org/abs/1204.5198), 2012, which gives this dichotomy for **all analytic sets**, not just $G_\delta$ sets. Miller's Definitions 1–2 use exactly the no-stem infinite/cofinite splitting convention at the empty string. His proof already proceeds by an ordinal rank and tree assembly rather than Borel determinacy. The proof above specializes the mechanism directly to countably many open requirements and includes the full branchwise fusion, with no appeal to the more general theorem. Accordingly ordinary existence is explicitly treated as prior mathematics. The MO comments suggest Bartoszyński–Judah, *Set Theory: On the Structure of the Real Line*, Lemma 7.3.32, as another route; they do not establish the requested effective bound.

For the more general tree convention in Gerdes's note, delete all unary segments of a fully pruned tree in which each splitting node has countably infinitely many successors, and enumerate the splitting choices. When the stated representation by a length/meet-preserving copy of $\omega^{<\omega}$ exists, pull back the totality class and apply the argument there. This is a topological existence transfer only; an effective transfer would require the representation itself to have appropriate effective complexity. The negative result below already uses the original full ambient tree $\omega^{<\omega}$.

## 3. The effective-complexity question has a negative answer

**Theorem 2.** There is a computable functional $\Psi$ such that:

1. Its totality set $O=\{f:\Psi^f\text{ is total}\}$ is effectively open.
2. Its partiality set $P=\omega^\omega\setminus O$ contains a stemless Hechler tree, and contains no hyperarithmetic real.
3. No stemless Laver tree lies entirely in $O$.
4. Consequently, every stemless Laver tree homogeneous for totality of $\Psi$ lies on the partiality side and is non-hyperarithmetic as a set of finite strings.

**Proof.** Use the classical Kleene-tree theorem: there is a recursive prefix-closed tree $K\subseteq\omega^{<\omega}$ with an infinite branch but no hyperarithmetic branch. This is the countably branching Kleene tree, not the binary recursive tree with no computable branch. For instance the theorem in this form is Proposition 2.5.2 of C. T. Chong and Liang Yu, *Recursion Theory: Computational Aspects of Definability*, De Gruyter, 2015 (the proposition gives even uncountably many branches).

Define a second tree by taking the coordinatewise upward closure separately on each finite level:

\[
T=\{s\in\omega^{<\omega}:\exists u\in K\ (|u|=|s|\ \&\ \forall i<|s|\ u(i)\le s(i))\}.
\]

This is a recursive predicate on the finite string $s$: there are at most $\prod_{i<|s|}(s(i)+1)$ candidate $u$'s, each of which can be tested in the recursive tree $K$. The empty string belongs to $T$, and an initial segment of a witness $u$ witnesses the corresponding initial segment of $s$, so $T$ is a tree. Set $P=[T]$, an effectively closed class. We claim the precise identity

\[
\tag{1}P=\{f\in\omega^\omega:\exists b\in[K]\ \forall i\ b(i)\le f(i)\}.
\]

The right side is contained in $P$ by taking initial segments of $b$. Conversely, if $f\in P$, then the tree

\[
K_f=\{u\in K:\forall i<|u|\ u(i)\le f(i)\}
\]

has at least one node at every finite length, by the defining condition for $T$. At each level there are only finitely many possible nodes, with their coordinate bounds specified by $f$. Thus $K_f$ is an infinite finitely branching tree, and König's lemma yields $b\in[K_f]$, proving (1).

**Effectiveness of the bounded-tree argument.** If $f$ were hyperarithmetic, $K_f$ would be recursive relative to $f$, with an explicit $f$-computable finite list of all candidates at any level. For $u\in K_f$, having extensions in $K_f$ of every length is a $\Pi^0_1(f)$ property: for each proposed length it is decidable in $f$ by the finite bounded search. The oracle $f'$ therefore decides this property. Starting with the empty string, which has extensions at every length, at each step choose the least immediate successor with the property. Such a successor exists by finite branching; the resulting sequence is an infinite branch of $K_f$ and is recursive in $f'$. Since the hyperarithmetic reals are closed under Turing jump and Turing reducibility, this would be a hyperarithmetic branch of $K$, contrary to its choice. Hence $P$ contains no hyperarithmetic real.

Fix any one actual branch $b\in[K]$. The tree

\[
H_b=\{s:\forall i<|s|\ s(i)\ge b(i)\}
\]

has a cofinite successor set $\{m:m\ge b(|s|)\}$ at every node, including the root. By (1), $[H_b]\subseteq P$. Furthermore, **every** stemless Laver tree $L$ has a branch in $[H_b]$: recursively choose a successor $m\ge b(|s|)$ from the infinite successor set of the current node $s$ in $L$. It follows that $[L]\cap P\ne\varnothing$, so no stemless Laver tree can have all branches in $O=\omega^\omega\setminus P$.

For the desired oracle functional, on every input $n$ perform the same search, inspecting longer and longer finite initial segments of the oracle $f$. Halt and output 0 at the first length $j$ for which $f\upharpoonright j\notin T$. Because membership in $T$ is recursive, this is a computable functional $\Psi$. If $f\in O$, some such prefix exists and the computation halts on every input. If $f\in P$, no such prefix exists and the computation never halts on any input. Thus totality is exactly $O$, as claimed; $O$ is effectively open because it is the union of cylinders of the recursive complement of $T$.

Now let $L$ be any homogeneous stemless Laver tree for $\Psi$. The previous construction rules out the total side, so $[L]\subseteq P$. If $L$ were hyperarithmetic, choose recursively its least immediate successor at each step using the characteristic function of $L$ as oracle. This gives an infinite branch Turing reducible to $L$, hence hyperarithmetic. This contradicts $P\cap\mathrm{HYP}=\varnothing$. Therefore every homogeneous tree is non-hyperarithmetic. In particular, none is arithmetical or $\Delta^0_4$. $\square$

### Scope and suggested citation wording

The theorem proves that there is no universal hyperarithmetic solution guarantee, much less any fixed finite arithmetical level. It does not assert that every computable functional requires such complexity. It also does not classify the optimal non-hyperarithmetic complexity in general. The usual existence question is already covered by Miller's analytic dichotomy; the contribution here is the explicit Kleene-tree counterexample to the effective question and a transparent direct proof in the special totality case.

The insistence on a stemless tree is essential for the statement of the question and for the counterexample. A general Laver tree may have a nonempty stem in the open set $O$, in which case all its branches lie in $O$ and can be computable. The proof neither uses nor permits that change.

## Bibliographic and prior-answer audit

* Peter Gerdes, [original question](https://mathoverflow.net/questions/490635/determinacy-and-omega-branching-subtrees-on-which-a-functional-is-either-part), MO490635 (7 Apr 2025). Public StackExchange API returned zero answers; the five comments between Gerdes and Dan Turetsky debate the use of Bartoszyński–Judah, Lemma 7.3.32, and the difference between forcing eventual convergence and guaranteeing convergence on every branch. No arithmetic-complexity answer appears there as of the check on 27 Dec 2026 UTC.
* Arnold W. Miller, [*Hechler and Laver Trees*](https://arxiv.org/abs/1204.5198), arXiv:1204.5198v1 (23 Apr 2012), Definitions 1–2 and Theorem 3, pp. 1–4. This is the earlier full analytic dichotomy; the PDF was checked directly.
* C. T. Chong and Liang Yu, *Recursion Theory: Computational Aspects of Definability*, De Gruyter, 2015, Proposition 2.5.2, is a standard source for a recursive tree with nonempty body and no hyperarithmetic branch. The construction here uses this classical theorem, not a new Kleene-tree theorem.
* The explicit Laver rank in Calvert–Franklin–Turetsky, *Structural Highness Notions*, Lemmas 4.27 onward, is related prior technique. Our use of the simpler rank for open requirements does not claim new rank machinery.
* Checked the exact MO title/number, Laver/Hechler homogeneity and Kleene-tree bounded closure search terms against accessible online literature, WRS index and answer exports, Hexagon/aixiv public web indexing, and [Left to Solve](https://lefttosolve.com/p/mo-490635), which displayed the problem as open and not yet formalized. No earlier explicit answer to the effective question was located. This is not an exhaustive determination of priority, especially for unindexed manuscripts. Ordinary existence has the explicit prior attribution above.


Independent audit: verified the MO definition requires an infinite immediate successor set at every node including the root. The G-dichotomy argument uses a fixed avoiding tree for each root outside G, stabilization, and an ordinal rank that decreases strictly while each open task is active. For the effectiveness obstruction, bounded candidate enumeration makes T recursive and each bounded K_f finitely branching; f′ decides arbitrarily long extension, so a hyperarithmetic f would yield a hyperarithmetic branch of the original Kleene tree. A pointwise majorant of a fixed actual branch meets every infinitely branching tree by recursion. Direct Hexagon queries `490635`, `Peter Gerdes`, `Laver tree hyperarithmetic`, `Kleene tree` gave no matching works. Classical existence is attributed to Miller, and only the explicit effective obstruction is a candidate new answer; no priority guarantee.
