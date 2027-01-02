# Tsaprounis Q7.2: no set forcing can separate higher ultrahugeness from ultrahugeness

**Status (2027-01-02):** complete negative paper-proof candidate for the **set-forcing** branch of Q7.2. No Lean proof or independent review. The nontrivial class-forcing branch for \(n\geq2\) remains open here. This is a short application of published results, not a new ground-model theorem.

## 1. Exact question and result

K. Tsaprounis, *Ultrahuge cardinals*, Mathematical Logic Quarterly 62 (2016), 77–87, [DOI 10.1002/malq.201400049](https://doi.org/10.1002/malq.201400049), [author manuscript, Question 7.2, p.12](https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf#page=12), asks whether a specified \(C^{(n)}\)-ultrahuge cardinal can be forced to lose that higher property while remaining ultrahuge. The source explicitly mentions the possibility of class forcing, so a set-forcing obstruction is not an answer to the whole question.

For fixed finite \(n\ge1\), the source Definition 4.1 requires, for every sufficiently large \(\lambda\), an elementary embedding \(j:V\to M\) with critical point \(\kappa\), \(j(\kappa)>\lambda\), \({}^{j(\kappa)}M\subseteq M\), \(V_{j(\lambda)}\subseteq M\), and \(j(\kappa)\in C^{(n)}\) in the ambient universe. The ordinary version is exactly \(C^{(1)}\)-ultrahugeness. Do not substitute hyperhugeness, whose closure requirement is different.

**Theorem.** Let \(V\subseteq W\) be an arbitrary set-forcing extension. If \(\kappa\) is ultrahuge in \(W\), then \(W=V[g]\) for a partial order \(\mathbb P\in V\) of \(V\)-size strictly below \(\kappa\) and a \(V\)-generic \(g\subseteq\mathbb P\). Consequently, every finite degree \(C^{(n)}\)-ultrahugeness that \(\kappa\) had in \(V\) persists in \(W\).

In particular, for a cardinal already ultrahuge in \(V\), preservation of ordinary ultrahugeness in a set-generic extension is equivalent to the existence of a presentation of that extension by forcing of size \(<\kappa\). The same criterion preserves **all** its previously held higher \(C^{(n)}\)-degrees without any extra correctness assumption on the final \(\kappa\).

## 2. Proof

The two following facts suffice.

**Fact A (smaller extendibles).** Every ordinary ultrahuge cardinal \(\kappa\) is a limit of extendible cardinals. In the paragraph immediately after Definition 4.1 on [p.7 of the author manuscript](https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf#page=7), Tsaprounis records that a \(C^{(n)}\)-ultrahuge cardinal has a normal measure concentrating on \(C^{(n)}\)-extendible cardinals below it, using the results on \(C^{(n)}\)-superhuge cardinals. Set \(n=1\); ordinary ultrahugeness is \(C^{(1)}\)-ultrahugeness, and \(C^{(1)}\)-extendibility is ordinary extendibility. In particular a strictly smaller actual extendible exists. This is a fact in the model where the ultrahugeness holds, not a statement about the relative consistency of the two large cardinals or extendibility only in \(V_\kappa\).

**Fact B (quantitative ground bound from an extendible).** In a ZFC universe with an extendible cardinal \(\xi\), each set-forcing ground \(U\) presents the universe using a poset of cardinality at most \(2^{\xi^+}\). This quantitative consequence of the proof of Usuba's mantle theorem is explicitly recorded in G. Goldberg, *Usuba's theorem is optimal*, [published author version, p.2, the parenthesis after the formulation of Usuba's question](https://math.berkeley.edu/~goldberg/Papers/UsubasTheoremIsOptimal.pdf#page=2), [DOI 10.1142/S0219061324500259](https://doi.org/10.1142/S0219061324500259). This is the bound on the **size of a presenting poset**, not the separate bound on the number of grounds. In particular, if \(\chi>\xi\) is inaccessible in that universe, every ground is a \(\chi\)-ground. This last inference holds even if the bound on the poset size is read externally to its ground: a ground injection of \(\chi\) into the poset would still be an injection in the universe, contrary to the strict upper bound there.

Now work entirely in \(W\). Since \(\kappa\) is ultrahuge there, it is inaccessible in \(W\). Fact A in \(W\) gives a genuine extendible \(\xi<\kappa\) in \(W\). Since \(\kappa\) is inaccessible, \(\xi^+<\kappa\) and
\[
 (2^{\xi^+})^W<\kappa.
\]
Apply Fact B to the particular ground \(V\) of \(W\). Thus there is a poset \(\mathbb P\in V\) and an actual \(V\)-generic \(g\) with \(W=V[g]\) and \(|\mathbb P|^V<\kappa\). It does not matter how large the original poset witnessing \(V\subseteq W\) was, or whether the poset is definable. If its size were merely bounded in \(W\), the injection argument in Fact B still shows the strict bound in \(V\).

Return to \(V\). Tsaprounis's [Proposition 4.4, author manuscript p.8](https://myria.math.aegean.gr/~ktsap/ultrahuge_cardinals.pdf#page=8) proves preservation of \(C^{(n)}\)-ultrahugeness by arbitrary set forcing of size \(<\kappa\) for each fixed finite \(n\ge1\). The proposition uses small-forcing preservation of \(\Sigma_n\)-correctness of the targets, not just preservation of ultrahugeness. Apply it to the presentation just obtained. Since this is one and the same extension \(W\), every \(C^{(n)}\)-ultrahuge degree of \(\kappa\) in \(V\) persists. This also gives the converse of the stated preservation criterion when \(\kappa\) was ultrahuge to begin with, by using \(n=1\).

This proves the theorem. \(\square\)

## 3. Consequences and remaining scope

* The original \(n=1\) branch is negative for every forcing category by the source's definitional equivalence. For each \(n\ge2\), there is no set forcing (including a large, non-small presentation) performing the requested separation at the same \(\kappa\). A potential positive answer must therefore use class forcing.
* In a universe containing an ordinary ultrahuge \(\kappa\), all grounds are \(\kappa\)-grounds by the same proof. Since the mantle is a ground by Usuba (there is an extendible), the universe is a small forcing extension of its mantle. The intermediate-model theorem then bounds the number of grounds strictly below \(\kappa\): for a mantle presenting complete Boolean algebra \(B\) of size \(<\kappa\) in the mantle, every intermediate ground arises from a complete subalgebra and the generic restricted to it, hence there are at most \(2^{|B|}\) such grounds. The cardinal bound remains \(<\kappa\) in the ambient universe by inaccessibility.
* This differs from the nontrivial result of Goldberg about an extension retaining the **least extendible cardinal** via genuinely non-small forcing. Fact A prevents an ultrahuge from being in precisely that vulnerable position in the final extension. No new general theorem about extendible cardinals is being claimed.
* See the existing repository [Tsaprounis Q6.1 note](../tsaprounis-q61-extendible-separation/PaperProof.md) for the distinct set-forcing obstruction and bottom-level class separation for the extendibility hierarchy. See [PaperProof.md](PaperProof.md) for the Q7.1 preservation construction. Neither can be counted again as a separate solution of Q7.2.
* This note does not show that a progressively closed class forcing preserves each degree whenever it preserves ordinary ultrahugeness. The quantitative ground bound only concerns actual set grounds, and applying it to class-generic universes would be invalid.

**Prior-art check and attribution.** Checked the published Q7.2 and its precise definitions and small-forcing proposition in the author manuscript, the quantitative bound in the later published author version of Goldberg's paper, the existing repository, and targeted searches for Tsaprounis Q7.2, ultrahugeness and small grounds, including publicly indexed WRS/Hexagon/GitHub results. No matching deduction expressly answering Q7.2 was located. This is not an exhaustive priority claim. The entire substantive input is credited to Tsaprounis, Usuba and Goldberg. The contribution is the deduction for the set-forcing branch; do not count it as a solution of the unqualified question.

中文摘要：只要集合强迫后的同一个 \(\kappa\) 仍为普通 ultrahuge，就在扩张中有更小的真正 extendible \(\xi<\kappa\)。Usuba 的定量 ground 界给出原模型到该扩张一个大小 \(\leq 2^{\xi^+}<\kappa\) 的呈现，再由原论文 Proposition 4.4 小强迫保持全部原有有限层级 \(C^{(n)}\)-ultrahugeness。故 Q7.2 的集合强迫分支全部否定，无需 hyperhuge 或预备强迫。\(n\ge2\) 类强迫分支仍未解决。
