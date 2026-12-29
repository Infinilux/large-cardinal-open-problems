# An ambient weakly compact cardinal under bounded powerset arithmetic

**Optional further supplement to Feller–Holy, Question 29(4)** and the preceding manuscript [WeakCompactInL.md](WeakCompactInL.md). This is a strengthening under an explicitly stated extra arithmetic assumption, not a new original question.

## Theorem

Suppose \(\kappa\) is \((\omega_1,\kappa)\)-compact in the source's Definition 1 and

\[
2^{<\kappa}\leq\kappa.
\]

Then there is a weakly compact cardinal \(\gamma\leq\kappa\) **in the ambient universe itself**.

In particular, if GCH holds below \(\kappa\), then the existence of such a local compactness cardinal implies an ambient weakly compact cardinal at most \(\kappa\). Under global GCH the least \((\omega_1,\kappa)\)-compact cardinal, if any, is exactly the least weakly compact cardinal. This does not assume or imply that an arbitrary local compactness cardinal is itself weakly compact.

## Proof

Use the local elementary embedding construction from [InaccessibleInL.md](InaccessibleInL.md), and the tree-selection method from [WeakCompactInL.md](WeakCompactInL.md). Suppose contrary to the theorem there is no weakly compact cardinal at most \(\kappa\).

For every strongly inaccessible cardinal \(\xi\leq\kappa\) in the ambient universe, choose an ambient \(\xi\)-Aronszajn tree coded by a node set \(A_\xi\subseteq\xi\), tree relation \(R_\xi\subseteq A_\xi^2\), and height function \(h_\xi:A_\xi\to\xi\). This is possible by the standard tree characterization at strongly inaccessible cardinals.

Choose the elementary submodel \(M\prec H(\theta)\) of size \(\kappa\) for that local embedding construction, containing the original parameters and all these selected tree-code sets individually. In addition require

\[
\bigcup_{\beta<\kappa}\mathcal P(\beta)\subseteq M.
\tag{1}
\]

This is possible: by the arithmetic assumption, \(|\mathcal P(\beta)|\leq\kappa\) for all \(\beta<\kappa\), so the union has cardinality at most \(\kappa\), and hence so does the complete set of required parameters. Here \(\theta\) is chosen sufficiently large regular, as in the earlier manuscript, so that all these sets and the requisite surjections belong to \(H(\theta)\).

The fine M-ultrafilter then gives the actual elementary embedding \(j:W\to N\) of transitive set models exactly as before; its critical point \(\gamma\) is uncountable, regular in the ambient universe, and at most \(\kappa\). We improve the earlier strong-limit conclusion from constructible to actual power sets. For \(\beta<\gamma\), elementarity of \(M\prec H(\theta)\) gives \(\mathcal P(\beta)\in M\) as a set, and (1) ensures it and each of its elements are fixed by the collapse to \(W\), since all ordinals below \(\kappa\) are present and fixed. Consequently \(W\)'s collection of all subsets of \(\beta\) is exactly the actual collection of subsets \(S=\mathcal P(\beta)\). In \(N\), \(j(S)\) is its collection of all subsets of \(j(\beta)=\beta\). Its transitivity gives \(j(S)\subseteq S\). Conversely all \(s\in S\) are fixed by \(j\), because they are sets of ordinals below \(\gamma\); thus \(S\subseteq j(S)\), giving equality.

If \(2^\beta\geq\gamma\), there is a surjection \(f:S\to\gamma\) in the ambient universe. Its hereditary size is at most \(\kappa\) and it is in \(H(\theta)\); by elementarity a witness may be chosen in \(M\) and passed to \(W\). In \(N\), \(j(f)\) surjects \(j(S)=S\) onto \(j(\gamma)>\gamma\). But every member \(s\in S\) is fixed and \(j(f)(s)=j(f(s))=f(s)<\gamma\), contradiction. Hence \(\gamma\) is a strong limit in the ambient universe, and therefore strongly inaccessible there.

We now use the selected tree for \(\xi=\gamma\). Its code belongs to \(W\) and is unchanged by the collapse, as before, since all elements are ordinal tuples below \(\kappa\). Write it as \((A,R,h)\). By elementarity \(N\) sees \((j(A),j(R),j(h))\) as a tree of height \(j(\gamma)>\gamma\). For each \(\alpha<\gamma\), enumerate the original level by some ordinal less than \(\gamma\) in \(W\), using elementarity and the level size bound. The indices and values of this enumeration are fixed by \(j\), so the image tree's \(\alpha\)-level equals the original. Also the tree relations on those levels agree, because their nodes are ordinals below \(\gamma\), hence fixed. A node of the image tree on level \(\gamma\) exists in the transitive target, and its actual predecessors at lower levels form a cofinal branch through the original \(\gamma\)-Aronszajn tree in the ambient universe. (Here there is no need to prove the branch belongs to \(L\), because our contradiction concerns an ambient Aronszajn tree.)

This contradicts the selected tree and proves that there is an ambient weakly compact \(\gamma\leq\kappa\), as required. The final statements follow since GCH below \(\kappa\) implies \(2^\beta=\beta^+\leq\kappa\) for every infinite \(\beta<\kappa\) and every weakly compact \(\gamma\) is itself \((\omega_1,\gamma)\)-compact by the standard infinitary-logic compactness characterization. \(\square\)
