# Literature audit: P-free comparison in integer-free universes (Open Problem 4.1)

Source: Huntemann–Maciosowski–Milley, [Recursive Comparison and Canonical Forms for Invertible Subgroups of Blocking Universes](https://arxiv.org/pdf/2612.41240#page=21), Open Problem 4.1. With the paper's explicitly literal definition of \(\mathscr P\)-free, the answer is affirmative for a simple structural reason: every universe without integers has precisely one literally \(\mathscr P\)-free game form. However, this is **not a new solution**: Davies–Miller–Milley (2025), [arXiv:2506.05257, §5, p. 30](https://arxiv.org/pdf/2506.05257#page=30), already explicitly state that the sole literal P-free dicot form is zero and that the literal P-free subgroup is trivial precisely in universes without 1. The 2026 paper cites that work. The note below independently checks the observation and the resulting algorithm, without claiming novelty or addressing the different convention involving equivalence classes.

We use finite short partizan games under misère convention (a player with no available move wins). Denote the zero form by \(0=\{\mid\}\), \(1=\{0\mid\}\), \(\overline1=\{\mid0\}\), and \(*=\{0\mid0\}\). Repeated identical options are identified, as in the usual game forms. The outcome of \(0\) is \(\mathscr N\), of \(1\) or \(\overline1\) is respectively \(\mathscr R\) or \(\mathscr L\), and of \(*\) is \(\mathscr P\): the first player must move to zero, where the second player wins for having no move.

**Lemma.** Every nonzero short game form \(G\) has at least one of \(1,\overline1,*\) as a subposition.

Indeed, among all nonzero subpositions of \(G\) (including \(G\) itself) choose one \(H\) with smallest birthday. It has an option because it is nonzero, but every option has strictly smaller birthday and so must be the zero form. The only three possibilities for nonempty options on at least one side are exactly the three listed. This uses finiteness, not a heuristic enumeration of large positions.

**Corollary.** In any hereditary set \(A\) of games containing no literal \(1\) or \(\overline1\), every nonzero \(G\in A\) has a \(*\) subposition. Thus
\[
 \operatorname{pf}(A)\subseteq\{0\},
\]
since the paper (p. 4) defines \(\mathscr P\)-free to require the absence of \(\mathscr P\) outcomes at every subposition, and explicitly distinguishes this from the convention of being equal to a \(\mathscr P\)-free form. If \(0\in A\), the inclusion is equality.

In particular every universe without the integers excludes both \(1\) and \(\overline1\): if it contained either, conjugation gives the other and addition gives every integer form (also explicitly noted in the paper). Every universe contains zero and is hereditary, so \(\operatorname{pf}(U)=\{0\}\). The dicot universe is one such universe, since the forms \(1,\overline1\) give a move for only one of the players.

There is therefore a recursive comparison test as requested, trivially: for \(G,H\in\operatorname{pf}(U)\), both are the zero form and \(G\ge_{\operatorname{pf}(U)}H\) holds. Membership of a finite presented game in this restricted set is simply the literal zero test. If instead one asks for comparison of arbitrary short forms modulo the test set \(\operatorname{pf}(U)\), the only test summand is zero, so compute the two misère outcomes recursively and compare them in the usual outcome partial order. That is also decidable.

This is a literal-form observation rather than an extension of the nontrivial recursive machinery for universes containing integers. Questions about equivalence to \(\mathscr P\)-free forms or possibly different conventions would be separate. Literature exclusion: not counted among the new research results.
