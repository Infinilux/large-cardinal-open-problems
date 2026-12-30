# The recursive members of an effectively closed class can be MAD

**Affirmative answer to Andre Nies's Problem 2.3** from the [2026 Tianyuan Workshop, *Open Problems in Mathematical Logic*](https://arxiv.org/pdf/2608.26628v2#page=4).

We construct a \(\Pi^0_1\) class \(C\subseteq 2^\omega\) such that \(C\subseteq[\omega]^\omega\), \(C\cap\mathrm{Rec}\) is infinite, and \(C\cap\mathrm{Rec}\) is maximally almost disjoint among the recursive infinite subsets of \(\omega\). Here a family of infinite sets is almost disjoint if different members have finite intersection, and maximal among recursive sets means that every infinite recursive set has infinite intersection with a member. No uniform recursive enumeration of the family is asserted.

The key device converts a \(\Pi^0_2\) truth condition into the presence of exactly one recursive path in a uniformly \(\Pi^0_1\) class, while allowing nonrecursive paths when that condition is false.

## 1. A waiting-block coding lemma

Fix a decidable binary tree \(T\subseteq2^{<\omega}\) with nonempty levels of every length and no recursive infinite path, for instance
\[
T=\{\sigma:\ \text{if }p<|\sigma|\text{ and }\varphi_p(p)\downarrow\in\{0,1\}
\text{ within }|\sigma|\text{ steps, then }
\sigma(p)\ne\varphi_p(p)\}.
\]
This is prefix-closed and decidable. Each level is nonempty by choosing bits opposite to the finitely many prescribed outputs. A total recursive binary path would have an index \(p\) and disagree with its own \(p\)-th bit, impossible.

Let \(P_e=\forall n\exists s\,Q(e,n,s)\) be any uniformly \(\Pi^0_2\) family, where \(Q\) is decidable. For each \(e\), partition the code coordinates into successive waiting blocks, in a computable way. At time \(t\) append one coordinate to the current block, which is waiting for the current requirement \(n\). If some \(s\le t\) satisfies \(Q(e,n,s)\), close that block and start the next block (requirement \(n+1\)) at time \(t+1\). Thus each block has positive length, and the schedule depends only on \(e\).

Define the class \(D_e\) of codes by two requirements:

* every prefix of the bits accumulated in a block belongs to \(T\);
* when a finite block closes at length \(L\), the entire block is the lexicographically first element of \(T\cap2^L\).

These are uniformly effectively closed requirements: a violation can be detected at a finite time and from finitely many bits. In particular, all finite block words exist and satisfy the prefix condition. If \(P_e\) holds, every block eventually closes, and \(D_e\) has exactly one path, which is recursive: to determine coordinate \(t\), wait until the computably scheduled block containing it closes, and compute its first permitted word. If \(P_e\) fails, the least failed requirement gives an infinite final block, whose bits must form a path in \(T\). No recursive code belongs to \(D_e\). Nonempty paths exist in either case.

We will also use canonical certificates of the failure of \(P_e\). A finite certificate consists of a number \(n\) and a tuple \(s_0,\ldots,s_{n-1}\) such that each \(s_m\) is the first witness to \(Q(e,m,s_m)\), and there is no \(s\) satisfying \(Q(e,n,s)\). Certificate validity is uniformly \(\Pi^0_1\): the minimal positive witnesses are verified by finite tests and the nonexistence statement is universal computable. Exactly one such finite certificate is valid if \(P_e\) fails, and none is valid if \(P_e\) holds.

## 2. Disjoint recursive columns and transversal programs

Let \(E\) be the even numbers. Uniformly recursively partition the odd numbers into infinitely many infinite columns \(B_e\) for \(e\in\omega\); fix uniformly recursive enumerations of pairs
\[
B_e=\bigsqcup_{t\in\omega}\{b(e,t,0),b(e,t,1)\}.
\]
Here each odd number determines its column, pair index and bit position effectively. These partitions do not depend on the construction.

A transversal is a subset of the odd numbers meeting each \(B_e\) in at most one point. List the partial computable binary characteristic programs on the odd numbers as \(\varphi_i\). Let \(V_i\) hold if this program is total binary-valued and its 1-set \(R_i\) is a transversal (the transversal is not required to be infinite). This is uniformly \(\Pi^0_2\): for each \(n\) require that the first \(n\) odd inputs converge within some finite stage to 0 or 1, and that among those inputs no column receives two outputs 1. Write the corresponding decidable bounded computation test \(W(i,n,s)\).

Enumerate effectively by integers \(e\) all finite history descriptions of the following form. A description specifies an index \(i=i(e)\), declares for each \(j\le i\) whether \(V_j\) holds, and requires that it declares \(V_i\) true. For every declared-false \(V_j\), it supplies its canonical failure certificate (as in Section 1, using \(W\)). There is no certificate attached to a declared-true entry. Use a fixed one-to-one effective coding of these syntactically well-formed descriptions, so that every integer \(e\) in this enumeration describes one history.

Let \(P_e\) mean that the history is correct. For declared-true entries impose \(V_j\); for declared-false entries impose the certificate's \(\Pi^0_1\) validity. This is a uniformly \(\Pi^0_2\) predicate, and can be put in the form of Section 1 by a fixed effective transformation. For each actual true \(V_i\) there is exactly one index \(e=e(i)\) having \(i(e)=i\) and \(P_e\) true: every declaration is forced by the truth of \(V_j\) and each failure certificate is unique. No history with a false \(V_i\) satisfies \(P_e\).

For a true \(e\) define
\[
A_e=\left(R_{i(e)}\setminus
   \bigcup_{\substack{j<i(e)\\V_j\text{ true}}}R_j\right)
   \setminus B_e.
\tag{2}
\]
Each \(A_e\) is recursive, though no uniform recursion in true \(e\) is needed beyond its history, and is a transversal. The \(A_e\) for true \(e\) are pairwise disjoint: their elements have different least valid program indices. Removing \(B_e\) loses at most one element from the parenthesized transversal.

For arbitrary \(e\), formula (2) is interpreted in effective constraints using only the finitely many indices declared true. On odd coordinates outside \(B_e\), require a bit to have the value specified by (2) whenever all those finitely many programs converge on the coordinate to binary values. A contradictory bit is a finitely detectable violation. For true \(e\) all these matching constraints uniquely specify \(A_e\). For false \(e\), no claim is needed about their possible consistent realizations.

## 3. The odd-coordinate families

For \(z\in D_e\) define
\[
H_e(z)=\{b(e,t,z(t)):t\in\omega\}.
\]
It selects one element from each pair in column \(B_e\); both \(H_e(z)\) and \(B_e\setminus H_e(z)\) are infinite. Either one by itself computes \(z\).

Use the following classes of odd-coordinate binary sets, uniformly effectively closed once their associated tag is fixed.

* **Main tag \(e\):** on \(B_e\) require the set to equal \(H_e(z)\) for a code \(z\in D_e\); outside \(B_e\) require the finitely-declared-program computation constraints from Section 2.
* **Companion tag \(e\):** on \(B_e\) require the set to equal \(B_e\setminus H_e(z)\) for a code \(z\in D_e\), and zero on other odd coordinates.
* **Failure tag \((e,\kappa)\):** use the finite failure certificate \(\kappa\) for \(P_e\) from Section 1. Require \(\kappa\) valid and the odd set to equal \(B_e\) exactly.

Effective closedness of the first two types follows by checking the pair constraints and reading off the code bits from the pairs, so violations of membership in \(D_e\) are detectable from finitely many odd bits. The computation constraints can be monitored for each coordinate by dovetailing. For the third tag, invalidity of a \(\Pi^0_1\) certificate is semidecidable, so one can enumerate a violation if invalidity is discovered.

For true \(P_e\) the main and companion tags each have one recursive odd set, respectively \(A_e\cup H_e(z_e)\) and \(B_e\setminus H_e(z_e)\), where \(z_e\) is the unique recursive code. No failure tag for this \(e\) has a path. For false \(P_e\) the main and companion tags have no recursive odd set (the set on its own column computes a nonrecursive code), and precisely one failure tag has a path, the recursive set \(B_e\). All paths through these odd-coordinate classes, recursive or not, are infinite.

## 4. Combining the tags into one effectively closed Cantor class

It remains to combine countably many classes without introducing unintended recursive limit sets. We place tags on even coordinates, using another decidable binary tree \(K\) with nonempty levels and no recursive infinite path (the tree \(T\) above suffices).

The minimal exits of \(K\) are the finite binary words \(\tau\notin K\) whose proper prefixes lie in \(K\). They are uniformly decidable, prefix-free, and there are infinitely many: otherwise the complement of \([K]\) would be a finite union of cylinders and nonempty \([K]\) itself would be clopen, giving it a recursive member. Enumerate these exit words effectively in length-lexicographic order. Assign one different exit word to each of the main, companion, and failure tags above, using an effective bijection of the syntactically possible tags with this sequence of words.

Define \(C\) as follows, reading the characteristic bits on even numbers in their natural order.

* If the first even bit is 1, require the entire set to be \(E\), i.e. all even bits 1 and all odd bits 0.
* If the first even bit is 0, read the remaining even bits as a binary sequence. If the sequence has a minimal exit \(\tau\) from \(K\), use its associated tag, require all bits after \(\tau\) on the even coordinates to be zero, and require the odd-coordinate set to belong to the class of that tag. If there is no exit, impose no restriction on the odd bits.

Every rejection can be enumerated from finitely many bits: in the first case check the fixed set requirement; in the tagged case the exit is finitely detected, the later even bits are checked, and the corresponding uniformly effectively closed constraints on odd bits are run. If no exit occurs the even tail is a path in \(K\). Thus \(C\) is uniformly effectively closed, i.e. a \(\Pi^0_1\) class. The no-exit points are nonrecursive because their even tail would otherwise be a recursive path of \(K\); they are also infinite, since a binary sequence of finite support is recursive. A tagged path has a finite even set, and it is recursive precisely when its odd-coordinate set is recursive.

The recursive family \(\mathcal A=C\cap\mathrm{Rec}\) is therefore exactly \(E\) together with the following sets, each augmented by its finite even tag:
\[
\begin{cases}
A_e\cup H_e(z_e),\quad B_e\setminus H_e(z_e) &\text{if }P_e\text{ holds},\\
B_e &\text{if }P_e\text{ fails}.
\end{cases}
\tag{3}
\]
Each column contributes at least one infinite recursive member, so the family is infinite.

## 5. Almost disjointness and maximality

The finite even tags do not affect almost disjointness between tagged members, and they intersect the distinguished member \(E\) only finitely. Within a true column the two column halves are disjoint, and the main member's additional \(A_e\) lies outside its own column. For distinct columns the column parts are disjoint. Their extra \(A_e\)'s, when present, are pairwise disjoint and each meets any column at most once. Thus any two distinct members in (3) have finite intersection. Every member is infinite.

Let \(R\) be any infinite recursive subset of \(\omega\). If \(R\cap E\) is infinite then the distinguished member witnesses maximality. Otherwise \(R\) meets the odd numbers infinitely. If \(R\cap B_e\) is infinite for some \(e\), the column or its two halves in (3) cover \(B_e\), so a member has infinite intersection with \(R\).

In the remaining case \(R\) has finite intersection with every column and meets infinitely many columns. It then contains an infinite recursive odd transversal \(S\): repeatedly choose the least member of \(R\) greater than the last chosen one whose column is not among the finitely many already chosen columns. The search always terminates, and the increasing unbounded sequence defines a recursive set by searching for a chosen point at least as large as the queried integer.

Take a total binary program \(i\) for the characteristic function of \(S\) on the odds. This index satisfies \(V_i\). Each point of \(S\) belongs to at least one \(R_j\) with \(j\le i\), \(V_j\) true, namely \(R_i=S\). Assign the point to the least such \(j\); the parenthesized differences in (2) for these finitely many true indices partition \(S\) after restriction to \(S\). Each removed own column loses at most one point, since the differences are transversals. Hence
\[
S\setminus\bigcup_{\substack{j\le i\\V_j\text{ true}}}A_{e(j)}
\]
is finite. At least one of these finitely many \(A_{e(j)}\) has infinite intersection with \(S\), and consequently with \(R\). Its main member belongs to \(\mathcal A\).

This proves maximality among infinite recursive sets, completing the affirmative answer to Problem 2.3. The full closed class itself need not be almost disjoint; the problem concerns only its recursive members.

The construction is a paper proof and uses no enumeration of a uniformly recursive MAD sequence. The finite histories are coded as effectively closed branch conditions, not decided by a computation. External peer review and Lean formalization are pending.
