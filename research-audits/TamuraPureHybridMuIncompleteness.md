# One pure hybrid axiom can prevent every effective completeness theorem for the modal μ-calculus

**Status:** Complete paper proof for the unrestricted pure-extension question, pending independent external review.

Kuniaki Tamura, [*Completeness of Kozen's Axiomatisation of the Hybrid μ-Calculus*, arXiv:2612.32246v1, §7, “Pure extensions”](https://arxiv.org/html/2612.32246v1#S7), asks whether adjoining pure axioms to the hybrid Kozen system preserves completeness for the defined frame classes, as it does for basic hybrid logic with the Name and Paste rules, and whether those rules can be avoided. In unrestricted generality the answer is negative even if the rules are added. In fact a single pure axiom in one modality, using one nominal and no satisfaction operators or fixed points, defines a class whose modal μ-calculus validities are not computably enumerable. The lower-bound formulas themselves use no nominals and are alternation-free. No claim is made about an exact analytical upper bound for the entire logic of the class.

## 1. The one fixed pure axiom

Use one Kripke relation \(R\), with its modalities \(\Diamond,\Box\). Define closed marker formulas
\[
 D=\Box\bot,\qquad J=\Diamond\top\wedge\Box D,\qquad Q=\Diamond^3\top .
\]
Thus \(D\) identifies dead ends and \(J\) identifies nondead worlds all of whose successors are dead ends. The following disjoint tests describe core, horizontal intermediary, and vertical intermediary roles:
\[
 \begin{aligned}
 C&=Q\land\neg\Diamond D\land\neg\Diamond J,\\
 H&=Q\land\Diamond D\land\neg\Diamond J,\\
 V&=Q\land\neg\Diamond D\land\Diamond J .
 \end{aligned}
\]
These tests have no letters, nominals, or fixed points. Define syntactic abbreviations
\[
 \langle h\rangle A=\Diamond(H\land\Diamond(C\land A)),\qquad
 \langle v\rangle A=\Diamond(V\land\Diamond(C\land A)).
\]
Write \([h]A\) and \([v]A\) for the respective Boolean duals. Their expansions are \(\Box(H\to\Box(C\to A))\) and \(\Box(V\to\Box(C\to A))\). In particular these are not extra relation symbols, and both the box and diamond abbreviations preserve positivity in their arguments. Let \(i\) be one nominal and let \(\alpha\) be the conjunction
\[
\begin{aligned}
 C&\to\bigl(\langle h\rangle\top\land\langle v\rangle\top\bigr),\\
 C\land\langle h\rangle i&\to[h]i,\\
 C\land\langle v\rangle i&\to[v]i,\\
 C\land\langle h\rangle\langle v\rangle i&\to
                      \langle v\rangle\langle h\rangle i .
\end{aligned}
\tag{1}
\]
It is one finite pure formula of the basic one-relation hybrid language; the four lines can equivalently be taken as four fixed axioms. Let \(\mathcal C\) be the class of frames validating \(\alpha\) at every world under every singleton interpretation of \(i\).

To understand \(\mathcal C\), evaluate all the variable-free tests on a frame. The two guarded binary relations on its \(C\)-worlds are the ones induced by the displayed diamond abbreviations. The first line of (1) makes both total on the \(C\)-worlds. For functionality of \(h\) at a core \(x\), interpret \(i\) as any one \(h\)-successor \(y\) of \(x\); the second line then says that all \(h\)-successors are \(y\). Conversely functionality makes that line true for every interpretation. The vertical argument is identical. Given the two total functions, take \(i\) to name \(v(h(x))\) in the last line. It follows that \(h(v(x))=v(h(x))\). Conversely commuting functions satisfy that last line under all valuations. The condition imposes no requirements at noncore worlds, nor does it require the two functions or their finite iterations to take distinct values.

For later use, the class really realizes the ordinary quadrant. Take one core \(c_{m,n}\) at each \((m,n)\in\mathbb N^2\). Its only immediate \(R\)-successors are distinct new worlds \(h_{m,n}\) and \(v_{m,n}\). The horizontal intermediary has just two successors: \(c_{m+1,n}\) and a fresh dead leaf. The vertical intermediary has just two successors: \(c_{m,n+1}\) and a fresh marker with exactly one successor, a fresh dead leaf. All these auxiliary places are disjoint except for the specified targets. A core or intermediary has arbitrarily long walks via the grid, so satisfies \(Q\), and none of these worlds satisfies \(D\) or \(J\). The auxiliaries of heights zero and one fail \(Q\). A core sees no \(D\)- or \(J\)-successor; the horizontal intermediary sees a \(D\)-successor but no \(J\)-successor; the vertical intermediary sees a \(J\)-successor but no \(D\)-successor. Hence their actual \(C,H,V\) tests are exactly the designated roles. The two guarded paths on cores are precisely the two unit shifts, so (1) is valid on this frame. This also confirms that \(\mathcal C\) is nonempty and has a fixed countably infinite member.

## 2. Recurring dominoes

Use [David Harel, *Recurring Dominoes: Making the Highly Undecidable Highly Understandable*, 1985](https://doi.org/10.1016/S0304-0208(08)73075-5), [§2.1, problem R2 and Fact (v)](https://www.weizmann.ac.il/math/harel/sites/math.harel/files/users/user56/RucurringDominoes.pdf#page=4). The \(\Sigma^1_1\)-complete input problem asks whether a finite tile set \(T\) can tile the quadrant with its distinguished tile \(t_0\) occurring infinitely often in the first column. Tiles are fixed in orientation and neighboring side colors must agree. Let \(E_h,E_v\subseteq T^2\) give the two side-matching relations. The underlying grid/tiling and global-prefix-recurrence argument is classical; specifically compare [Harel, §4, proof of Theorem 4.8](https://www.weizmann.ac.il/math/harel/sites/math.harel/files/users/user56/RucurringDominoes.pdf#page=14), which uses global constraints \(\Lambda(\mathrm{PDL})\) and a recurring domino test in a program logic with separate directional relations. Here the distinguishing point is the fixed *pure one-modality hybrid frame axiom* and the use of an ordinary nominal-free μ-calculus test formula. We give the translation in full.

For each tile \(t\in T\) take a distinct propositional letter \(p_t\). At a core let \(B_T\) assert exactly one \(p_t\) holds, together with the assertions
\[
  \bigwedge_{t\in T}
  \left(
   p_t\ \to\
   [h]\bigvee_{(t,u)\in E_h}p_u
   \ \land\
   [v]\bigvee_{(t,u)\in E_v}p_u
  \right).
\]
An empty disjunction is \(\bot\). The formula to be satisfied is
\[
 \Psi_T=
 C\ \land\
 \nu Z.\bigl(B_T\land[h]Z\land[v]Z\bigr)
 \ \land\
 \nu X.\bigl((\mu Y.(p_{t_0}\lor\langle v\rangle Y))\land[v]X\bigr).
\tag{2}
\]
In (2) the inner least fixed point is closed in \(X,Z\), so there is no mixed least/greatest fixed-point dependency cycle. The formula is thus alternation-free; in positive normal form all fixpoint variables are positive and occur only within their scopes. It is an ordinary single-relation μ-calculus formula after expansion, with neither nominals nor the satisfaction or universal modality. This construction is effective (indeed of polynomial size with the usual encoding of tiles, colors and variable names).

On any frame in \(\mathcal C\), at a core \(s\) the first greatest fixed-point conjunct holds exactly if \(B_T\) is true at all cores reachable from \(s\) by finite \(h,v\)-words. In one direction any member of the greatest fixed point is in \(B_T\) and closed under both transitions, so induction along finite words applies. In the other direction the set of cores with that universal finite-reachability condition is postfixed, hence included in the greatest fixed point. Similarly, the least fixed point for \(Y\), restricted to cores, is the set of cores \(x\) for which \(v^k(x)\) satisfies \(p_{t_0}\) for some \(k\ge0\). This set is closed under the local fixed-point equation, and it lies in every prefixed point by induction on \(k\). To see the equality on cores even when there are noncore worlds, one can first evaluate the ordinary reachability formula on all worlds using the \(v\)-guarded relation, whose endpoints are always core worlds. No dependency on noncore valuations can arise once at a core.

The last greatest fixed point of (2), by the same finite-word argument for \(v\) alone, says at \(s\) that for every \(n\ge0\) there exists \(k\ge0\) with \(p_{t_0}\) true at \(v^{n+k}(s)\). This is exactly infinitely many occurrences at indices on the vertical trajectory. Distinctness of trajectory states is not needed: recurrence is a property of the indexed tiling we read out.

If \(T\) has a recurring tiling, label the core \(c_{m,n}\) in the fixed quadrant frame by exactly the corresponding tile. The matching and recurrence just checked give \(\Psi_T\) at \(c_{0,0}\). Conversely, if \(\Psi_T\) holds at \(s\) in a model over any frame in \(\mathcal C\), set \(g(m,n)=h^m v^n(s)\). Commutation and totality give
\[
 h(g(m,n))=g(m+1,n),\qquad v(g(m,n))=g(m,n+1).
\]
Let the tile at \((m,n)\) be the unique tile indicated at \(g(m,n)\) by \(B_T\). These equations and the boxed clauses verify both side compatibilities. The last conjunct makes \(t_0\) recur infinitely often at the indices \(g(0,n)\), so the tiling meets R2. This proof is valid for cyclic or overlapping images of the quadrant, without any unjustified injectivity or infinitude assumption on the image.

## 3. The completeness consequence

Let \(\operatorname{Val}(\mathcal C)\) be the hybrid μ-calculus sentences valid in \(\mathcal C\), with validity at all worlds and all legal valuations. The effective reduction above satisfies
\[
 T\text{ has no recurrent quadrant tiling}\quad\Longleftrightarrow\quad
 \neg\Psi_T\in\operatorname{Val}(\mathcal C).
\]
Write \(\neg\Psi_T\) in positive normal form by commuting negation through the Boolean and modal operations and interchanging \(\mu,\nu\) where appropriate. This is effective and preserves the absence of mixed dependency cycles. The validity problem is therefore \(\Pi^1_1\)-hard, even in the nominal-free alternation-free fragment. The reduction also works if only countable models are considered: a satisfying test always has the displayed countable realization and any arbitrary countermodel extracts the same sort of tiling.

In particular the validities are not computably enumerable. Any effective finitary proof calculus with c.e. axioms and rules has a c.e. theorem set, including the system \(\mathsf{Koz}_{@}\) with the one pure axiom (1) and with the standard finitary Name and Paste rules. Thus no such calculus can be both sound and complete for this pure frame extension; already **weak** completeness for validities fails for the sound systems in question. The assertion does not rule out complete non-effective or infinitary systems, nor positive completeness theorems covering particular classes of pure axioms. It concerns the unrestricted transfer property in Tamura's §7, not the basic hybrid theorem of [Blackburn and ten Cate, *Pure Extensions, Proof Rules, and Hybrid Axiomatics*, Studia Logica 84 (2006), Theorem 2](https://doi.org/10.1007/s11225-006-9009-6), whose input language has no fixpoints.

**Source audit.** Tamura's preprint v1 explicitly states the general pure-extension questions in §7. Direct Git grep of the refreshed project main at fedc9fcf found no matching result; targeted searches for the title, pure hybrid fixed-point extensions and grid/recurring-domino hardness found the classical program-logic argument just cited, not the one-modality pure-frame obstruction with nominal-free μ-calculus test formulas. No global priority claim is made for the tiling strategy.
