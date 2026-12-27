# Strict switching does not change the unbounded-component language classes

**Source and scope.** A. Ramanujan, *Blackboards on Trees: Cooperating Distributed Bottom-up Tree Automata and the Synchronising Power of Block Modes*, [arXiv:2612.32231v1, Problem 6.4](https://arxiv.org/html/2612.32231v1#S6), submitted 19 December 2026. We answer the explicit strict-switch question in the CDTA of Definition 3.1: common states, one node consumed in every step, and the additional requirement that consecutive blocks use different component indices. This is not a claim about all other features (in particular, non-consuming state-to-state steps) of the 2013 model discussed in §1.1. Candidate paper proof, awaiting external review.

## 1. The general simulation

Write \(S_M(n)\) and \(L_M(n)\) for the strict-switch and original language classes with at most \(n\) components. Write \(S_M\) and \(L_M\) for their respective unions over finite \(n\).

**Theorem.** For every positive integer \(n\) and each of the five modes \(M\),
\[
 S_M(n)\subseteq L_M(n)\subseteq S_M(2n).
\]
In particular \(S_M=L_M\) for every mode. For \(t\) the first inclusion is equality even with \(n\) fixed.

**Proof.** A strict computation is an original computation, so the first inclusion is immediate. For the other direction, replace each original component \(\Delta_i\) by two indexed copies \((i,0),(i,1)\), both having exactly the same rules. This is permitted by Definition 3.1, which specifies an indexed list of rule sets. Do not change the state set, alphabet or accepting states. For a computation with original blocks indexed \(j=0,\dots,s-1\), assign the whole \(j\)-th block to the copy \((i_j,j\bmod2)\). The rules, resulting configurations and lengths are unchanged; consecutive copy indices differ. In the \(t\)-mode, an applicability test for either copy is precisely the applicability test for its original rule set. Conversely, project a strict computation of the copied machine to the original component indices, retaining the given block decomposition. It remains valid, even if some adjacent projected blocks share an index. This proves equality for the copied machine. For \(t\), maximality at each nonfinal block boundary already forbids the same component in the next block: the first rule of that next block would contradict stuckness. \(\square\)

Thus the unrestricted class identities \(S_*=S_{\le k}=S_{=1}=S_{\ge1}=\mathrm{REC}\) follow from Proposition 4.1. All class inclusions and non-inclusions in Proposition 5.7(a)–(d) follow without any need to split a block into consecutive blocks of the same strict component. For each single fixed automaton the identity need not hold: take a one-component machine accepting a unary chain of length \(k+1\) nodes. In strict \(=1\) or \(\le k\) no computation can accept that tree, since it can use only one block. The strict \(*\) and \(\ge1\) modes nevertheless accept it, and indeed agree for every fixed machine because the maximal runs form a strict decomposition. This distinction is essential.

## 2. Two components still suffice

We give a two-component construction so that the bounded-component part of the original theorem is not lost by duplication. Fix \(k\ge2\). Use the same alphabet as Theorem 5.3: distinct nullary letters \(b_i\), unary letters \(g_i\), \(1\le i\le k\), a \(k\)-ary letter \(f\), and \(k-1\) unary wrappers \(r_j\). Let
\[
 T_k=\{r_1(\cdots r_{k-1}(f(g_1^m(b_1),\dots,g_k^m(b_k)))\cdots):m\ge0\}.
\]
The chain states are \(s^i_0,s^i_1\); the wrapper states are \(v_{k-1},\dots,v_0\), with only \(v_0\) final. Component A contains all \(b_i\to s^i_0\) and \(g_i(s^i_1)\to s^i_0\). Component B contains all \(g_i(s^i_0)\to s^i_1\). Both contain every \(r_j(v_j)\to v_{j-1}\) for \(1\le j<k\).

Change only the component assignment of the two \(f\)-rules relative to the author's \(D_k\): put \(f(s^1_0,\dots,s^k_0)\to v_{k-1}\) in B, and \(f(s^1_1,\dots,s^k_1)\to v_{k-1}\) in A. Call the resulting machine \(D'_k\).

The underlying accepting runs force precisely the displayed tree shape, with individual chain lengths \(m_i\) of the same parity (use the superscripts and parity states). The chain nodes at levels \(0,1,\dots,m_i\) alternate between A and B from the bottom. Two nodes on the same chain cannot occur in one homogeneous contiguous block, since adjacent levels alternate and all intermediate nodes must be processed between them.

In either strict \(=k\) or strict \(\ge k\), the block containing \(f\) must be last: after \(f\), only the \(k-1\) wrapper nodes can still be processed, too few to support another block. Any chain node processed in that last block would necessarily be its chain's top (otherwise the immediately succeeding chain node with the other component would intervene before \(f\)). But every chain top has the component opposite to the component of \(f\), by the modified rule assignment and the common parity condition. Consequently the last block consists exactly of \(f\) and all wrappers. Every earlier block contains at most one node from each of the \(k\) chains and has at least \(k\) nodes. It therefore contains exactly one node from each chain. Counting these blocks yields equality of all chain lengths.

Conversely, on any tree of \(T_k\), process levels \(0,\dots,m\), using one horizontal block of size \(k\) per level. Then process \(f\) and all wrappers in one block of size \(k\). Consecutive levels alternate components, and the final block is in the component opposite to level \(m\). This is a strict schedule and works in both size modes. We have proved
\[
 L^{\rm strict}_{=k}(D'_k)=L^{\rm strict}_{\ge k}(D'_k)=T_k.
\]

For nonregularity, assume a finite bottom-up tree automaton recognizes \(T_k\), choose \(m\) exceeding its number of states and an accepting run of the tree with all chains of length \(m\). Along one of the unary chains two repeated states allow deletion of a nonempty segment while preserving an accepting run, leaving the other chains unchanged. This yields unequal lengths, a contradiction.

For one strict component there is only one block in a nonempty computation, so the size modes accept exactly the underlying regular language intersected with, respectively, trees of size exactly \(k\) or at least \(k\). Those classes are regular. Adding an unused component preserves strictness. Therefore Proposition 5.7(e) remains true with strict switching and two components are exactly enough to reach nonregularity in either size mode.

The literal unmodified machine \(D_k\) from the paper does **not** satisfy the strict \(=k\) conclusion: its last block must have exactly the \(k\) spine nodes and its forced component equals that of the preceding full horizontal block. The existence assertion of Theorem 5.3 is instead restored by the two-rule reassignment above. The unmodified machine still works in strict \(\ge k\) by merging the last horizontal block and the spine into one block, in agreement with the original soundness proof. This also explains precisely where the old schedule had to change.

## 3. Conclusion and literature check

This resolves the comparison of the modes, the two-component nonregularity assertion, and the class inclusions in the explicitly stated strict-switch variant of Problem 6.4. It does not assert that \(S_M(n)=L_M(n)\) for every fixed \(n\), or answer questions concerning the extra mechanisms of the preliminary 2013 model. It does not settle Problem 6.3 or 6.5.

The source's Definition 3.1, Proposition 4.1, Theorem 5.3, Proposition 5.7 and Section 6 were checked directly. The synchronizing language and all chain/spine rules prior to the reassignment are credited to Ramanujan. Searches of the paper identifier and title, paired with "strict-switch", "Problem 6.4", "proof" and solution-index and public-repository terms, located the original question and mirrors but no matching public answer at the time of the search (27 December 2026 UTC). The search is bounded, not a global priority claim.
