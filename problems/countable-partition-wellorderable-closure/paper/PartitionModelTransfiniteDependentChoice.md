# Transfinite dependent choice for block-stabilizer partition models

**Status:** Candidate paper proof, not Lean-checked or peer-reviewed. This addresses the second, independently stated clause of Brinda Venkataramani, [*Choice principles in countable partition models*, arXiv:2610.29752v1, Question 10.3](https://arxiv.org/html/2610.29752v1#S10). It is not another proof of the first clause concerning choice for well-orderable families.

## Statement and scope

Work in an ambient universe of ZFA with Choice, with a set \(A\) of \(\kappa\) atoms. Fix an infinite well-ordered cardinal \(\theta<\kappa\). Let \(M\) be the usual Fraenkel–Mostowski model for \(G=\operatorname{Sym}(A)\) with supports the partitions \(P\) of \(A\) into at most \(\theta\) nonempty blocks. Write \(G_P=\{\pi\in G:\forall p\in P\ \pi[p]=p\}\). A support fixes **each block setwise**, not just the unordered partition. Cardinal and cofinality calculations below are external; pure sets and therefore well-ordered cardinals are unchanged. We use only the basic permutation-model facts in [§2, Fact 2.1 and Definition 2.3](https://arxiv.org/html/2610.29752v1#S2): permutations preserve hereditary symmetry, and a supported set of hereditarily symmetric elements is hereditarily symmetric.

**Theorem.** For every infinite well-ordered cardinal \(\lambda\), \(M\models\mathsf{DC}_\lambda\) if and only if \(\lambda\leq\theta\). In particular, the answer to Q10.3(ii) for regular \(\theta\) is affirmative. The proof requires neither regularity of \(\theta\) nor \(\theta^{<\theta}=\theta\).

The countable endpoint is already [Theorem 9.4](https://arxiv.org/html/2610.29752v1#S9); §10 also gives ordinary DC for any infinite support bound, and the negative result at \(\theta^+\). The positive assertion at uncountable indices, including the endpoint, is the point here. The idea of replacing a refinement forest by selected weighted branches is due to §9, Lemma 9.3. Here we first normalize cell sizes and then transport *chosen internal histories* at all limit stages. The construction does not assert closure of \(M\) under external sequences, or transfinite shift completeness for arbitrary prescribed lists of subgroups.

## 1. Normalized cells

Call a nonzero cardinal admissible if it is \(1\) or has cofinality \(>\theta\). Every nonempty cell can be split into at most \(\theta\) cells of admissible sizes. For size at most \(\theta\) take singletons; for admissible size keep it intact. The remaining case is a cardinal \(\mu>\theta\) of cofinality at most \(\theta\). In ambient Choice, \(\mu\) is then a singular limit cardinal. There is a cofinal family of at most \(\theta\) successor cardinals strictly between \(\theta\) and \(\mu\). Each is regular in the ambient universe, and their cardinal sum is \(\mu\). Transport such a disjoint union onto the cell. Normalizing at most \(\theta\) cells thus leaves at most \(\theta\) cells. If a normalized cell of size \(\mu\) is partitioned into at most \(\theta\) cells, some child has size \(\mu\). For a singleton it is the only child; otherwise the assertion follows by cofinality and cardinal multiplication.

## 2. Histories with persistent cell labels

Fix an infinite \(\lambda\leq\theta\), and take \(B,R\in M\) as in the source's definition of DC in [§2](https://arxiv.org/html/2610.29752v1#S2). Thus \(B\ne\varnothing\) and each **internal** \(s:\xi\to B\), \(\xi<\lambda\), has a \(y\in B\) with \(s\,R\,y\). Commonly refine supports of \(B,R\), then normalize, obtaining the root partition \(P_0\). All realizations below coarsen back to exactly those root cells, so all matching permutations fix \(B,R\).

Work by recursion in the ambient universe with Choice. For each \(i\leq\lambda\) keep a labeled partition \(P_i=(P_i(k):k\in I_i)\) of \(A\) of width \(\leq\theta\), an internal history \(h_i:i\to B\) supported by \(P_i\), and coherent ancestry maps \(p_{ji}:I_j\to I_i\) for \(i\le j\). Labels are external bookkeeping (one may use pure ordinal tags). A label, once present, stays present with the same admissible weight \(w(k)=|P_i(k)|\). Each \(p_{ji}\) is the identity on \(I_i\), never increases weight when one passes from parent to child, and a singleton parent has a singleton fiber. The maps compose and \(p_{ii}\) is the identity. The actual unions
\[
 P_{j\to i}(k)=\bigcup_{p_{ji}(\ell)=k}P_j(\ell)
\]
have size \(w(k)\); at \(i=0\) they equal \(P_0(k)\) as actual sets. A possibly relocated earlier level need not be its original partition.

A permutation \(g\) matching \(P_i(k)\) to \(P_{j\to i}(k)\) for every \(k\) exists by blockwise bijections. Two matches differ on the right by an element of \(G_{P_i}\), hence give the same \(g h_i\). Both preserve the root cells since the ancestry maps compose and the root cells are literally fixed. The history invariant is \(h_j\restriction i=g h_i\) for each such match. A history is legal if, at each earlier step \(t\), its value at \(t\) is \(R\)-related to its restriction to \(t\) in the prescribed order.

**Zero and successor.** Begin with the empty history and label the normalized root. Given \(h_i\in M\) legal and \(i<\lambda\), choose in the ambient universe an actual \(y\in B\) with \(h_i\,R\,y\); this uses seriality only at an internal argument. Choose a supporting partition for \(y\), refine with \(P_i\) by intersections, and normalize. For each old cell choose one child of full size (Section 1); give that child the old label and give all others fresh, distinct labels. Use the evident parent map and its composites with the old ancestry maps. This is an actual refinement, so the successor coarse realization of each old level agrees with that previously used. Concatenate \(y\) to \(h_i\): its graph consists of hereditarily symmetric elements and is fixed by the new partition stabilizer. The successor is an internal legal history with the asserted invariants.

**Limit.** Let \(0<\gamma\leq\lambda\) be a limit. Take \(I_\gamma=\bigcup_{j<\gamma}I_j\), of size at most \(\theta\) since \(|\gamma|\le\theta\) and this computation uses ambient Choice. For a label \(\ell\in I_\gamma\), set \(p_{\gamma i}(\ell)=p_{ji}(\ell)\) at any earlier stage \(j\ge i\) in which \(\ell\) already existed. This is independent of \(j\) by coherence and persistence. In particular, for each earlier \(i\) and \(k\in I_i\),
\[
 \sum_{\substack{\ell\in I_\gamma\\p_{\gamma i}(\ell)=k}}w(\ell)=w(k).
\]
Indeed \(k\) itself is in the fiber. If \(w(k)>1\), it is \(>\theta\); there are at most \(\theta\) summands, each at most \(w(k)\), giving the upper bound. If \(w(k)=1\), any member of the fiber is already present at some earlier \(j\ge i\) and must equal \(k\), by the singleton invariant there. This gives equality in both cases.

Using the equality first over each **fixed actual root cell**, partition that cell into pieces of the indicated weights indexed by its \(I_\gamma\)-descendants. Together these pieces give the required actual \(P_\gamma\). For each \(i<\gamma\), choose a match \(g_i:P_i\to P_{\gamma\to i}\). The transported histories \(g_i h_i\) form an increasing system: if \(i<j<\gamma\), match \(P_i\) to \(P_{j\to i}\) by \(u\); then \(g_j u\) and \(g_i\) both match \(P_i\) to \(P_{\gamma\to i}\), hence agree on \(h_i\). Now
\[
 (g_j h_j)\restriction i=g_j(u h_i)=g_i h_i.
\]
Set \(h_\gamma=\bigcup_{i<\gamma}g_i h_i\). Each permutation in \(G_{P_\gamma}\) preserves every \(P_{\gamma\to i}(k)\) and consequently fixes \(g_i h_i\). The union is therefore supported by \(P_\gamma\). Each of its graph elements occurs in an already hereditarily symmetric transported prefix, so the union itself belongs to \(M\). Its domain is \(\gamma\); each step \(t<\gamma\) occurs in a transported legal prefix of length \(>t\), since \(g_i\) fixes \(B,R\). Thus \(h_\gamma\) is legal, completing the recursion. No assertion is made that the *unmoved* histories from earlier stages form an internal sequence.

All auxiliary choices can be made by a single ambient well-order of a set: partitions and permutations of the set \(A\), alternatives in \(B\), histories of length \(\leq\lambda\), and pure tags in \((\lambda+1)\times\theta\) all lie within a set-sized bound. At the final stage \(h_\lambda\in M\) proves \(\mathsf{DC}_\lambda\).

## 3. Sharpness

For completeness, the observation of [§10 before Q10.3](https://arxiv.org/html/2610.29752v1#S10) also works for singular \(\theta\). If \(u:\xi\to A\) is internal, a supporting partition fixes each value individually since ordinals are pure. A block stabilizer can fix an atom individually only if its block is a singleton (otherwise transpose two elements of its block). Hence \(|\operatorname{ran}(u)|\leq\theta<\kappa\) externally. On the internal histories of length \(<\theta^+\) use the internal relation that demands an atom outside the history's range; it is serial. A \(\theta^+\)-branch would be an internal injection into \(A\), contradicting the same support bound. For larger well-ordered \(\lambda\) the same serial relation still gives no branch. This is the complementary upper bound, not a second new question.

Only this FM model of ZFA is being analyzed; no transfer of the conclusion to an atom-free symmetric model is claimed.

## 4. Priority and verification

On 2026-12-29 the exact source was checked at §2 and §10. The repository's earlier Q10.3(i) treatment expressly excluded Q10.3(ii); searches for the source title, question number, shift completeness and transfinite dependent choice in public literature indexes (including Hexagon and WRS indexed results) did not identify an exact prior answer. Direct Hexagon searches could not be completed via the web tool. These searches are not an exhaustive priority check. This is an AI-assisted, internally reviewed paper proof, not an assertion of certified novelty, peer review, or Lean verification.
