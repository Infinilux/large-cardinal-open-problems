# Exact stabilization ranks and transfinite truth trajectories for believed announcements

**Status:** Complete paper proof for the specified frame-class branch, pending independent external review. This answers the part of Eiji Yamada's [*Stabilization and Convergence of Models, Truth, and Knowledge under Iterated Public Announcements*, §5](https://arxiv.org/html/2612.41772v1#S5) which asks what persists on initial frame classes other than K, for stabilization ranks and simultaneous truth, belief, possibility and true-belief trajectories. It does not purport to extend all the implications in that paper, add common knowledge to the announcement language, or give finite-announcement realizations of final outcomes by different formulas.

There are two sharp boundaries. With one agent on Euclidean frames, every announcement with \(n\) proposition letters stabilizes the whole model by stage \(2^n\), optimally even on a finite S5 model. With two agents, one fixed one-letter announcement on initial S5 models realizes **every ordinal** as the first equality stage. Moreover one fixed two-letter observation at one point simultaneously realizes any prescribed ordinal-length binary trajectory for truth, belief, possibility and true belief, including either prescribed constant tail. A similar split gives the complete model-identity stabilization boundary for the usual single-agent combinations of T, D, 4, 5 and B.

## 1. Update convention and absolute size bound

For a Kripke model \(M=(W,(R_i)_i,V)\), the believed announcement of \(\varphi\) keeps \(W,V\) unchanged and restricts **all** relations to arrows whose targets currently satisfy \(\varphi\). This is Yamada's Definitions 6 and 8, not truthful public announcement by induced submodel. Put \(S_0=W\) and
\[
 S_{\alpha+1}=S_\alpha\cap\{x:M^\alpha,x\models\varphi\},
 \qquad S_\lambda=\bigcap_{\alpha<\lambda}S_\alpha
 \quad(\lambda\text{ a limit}).
\]
Then \(R_i^\alpha=R_i^0\cap(W\times S_\alpha)\) by transfinite induction. A target that was removed cannot return, even if its formula later becomes true. If \(M^\alpha=M^{\alpha+1}\), all later models are equal, by determinism at successors and intersection at limits. At every strict step some still-available target loses its incoming edges, and any such target can witness at most one strict step. Thus the least equality stage, denoted \(\rho(M,\varphi)\), exists and satisfies \(|\rho(M,\varphi)|\leq |W|\). When the initial relations are reflexive on \(W\), at least one of the original self-edges ensures each decrease of \(S_\alpha\) is a decrease of the model. We impose frame properties on the **initial** model; later stages need not remain reflexive or serial. Restrictions to targets do preserve transitivity and Euclideanness, if present.

Write \(B_i\psi=\Box_i\psi\), \(P_i\psi=\Diamond_i\psi\), and \(K_i\psi=\psi\land\Box_i\psi\) for belief, possibility, and true belief respectively, as in the source. Here observations use only the ordinary modal language.

## 2. The exact Euclidean single-agent bound

Let \(R\) be Euclidean, without assuming transitivity or reflexivity. Put \(Y=\operatorname{ran}(R)\). If \(xRy\), then \(yRy\) by Euclideanness, and \(R|_Y\) is an equivalence relation: it is reflexive as just observed; whenever \(yRz\) with \(y\in Y\), apply Euclideanness to \(yRy,yRz\) to get \(zRy\); and from \(xRy,yRz\) inside \(Y\), use \(yRx,yRz\) to obtain \(xRz\). All edges of \(R\) lead into \(Y\). Each original equivalence class \(C\) in \(Y\) has the following property at every stage: all its members, even those no longer in \(S_\alpha\), have the same successors \(C\cap S_\alpha\). Worlds outside \(Y\) are never targets; their announcement truth cannot affect an edge from any world.

Let \(n\) be the number of letters in \(\varphi\). At stage \(\alpha\) two worlds in the same original \(C\) with the same \(n\)-letter valuation have the same truth for \(\varphi\). In fact the claim holds for each subformula, since their successor sets are identical, and their atomic valuations agree on the letters in question. Consequently each strict update of \(C\cap S_\alpha\) deletes the entirety of at least one still-present valuation type. The process in each \(C\) is autonomous: no successor of a member of \(C\) is outside \(C\), at any stage. Equality of its survivor set at two consecutive stages therefore persists. There are at most \(2^n\) strict updates in each class, so all classes, and thus **all** edges (including edges originating outside \(Y\)), stabilize by the common stage \(2^n\). No union over unbounded class-specific times is needed.

More precisely, the evolution of the set of present types from a fixed \(C\) depends only on that set. Induct on a formula's construction: to evaluate a box inside \(C\) it suffices to inspect the currently present types \(T\) and evaluate the scope at each such type in that same context \(T\); other operations are propositional. Thus the type dynamics of \(\varphi\) is a deterministic **contracting** map \(F_\varphi(T)\subseteq T\) on the powerset of the \(2^n\) types. Conversely **every** contracting map on that powerset occurs already for an announcement of modal depth at most one. Let \(\delta_\tau\) be the propositional conjunction specifying type \(\tau\). For each type set \(T\) let
\[
 \chi_T=\bigwedge_{\tau\in T}\Diamond\delta_\tau\ \land\
         \bigwedge_{\tau\notin T}\neg\Diamond\delta_\tau .
\]
The announcement
\[
 \bigvee_{T}\Bigl(\chi_T\land\bigvee_{\tau\in F(T)}\delta_\tau\Bigr)
\]
has precisely the prescribed effect, since \(\chi_T\) specifies the current successor types. All displayed Boolean operations are finite, with the standard empty-operation conventions.

For sharpness, order the \(m=2^n\) types as \(\tau_0,\ldots,\tau_{m-1}\), and use the contracting map deleting only the least type of each nonempty set, fixing the empty one. On an S5 cluster with one world of every type this gives \(\rho=m\). Explicitly one can use
\[
 \varphi_n=\bigwedge_{j<m}
 \left[\left(\Diamond\delta_{\tau_j}\land \bigwedge_{i<j}\neg\Diamond\delta_{\tau_i}\right)
       \ \longrightarrow\ \neg\delta_{\tau_j}\right].
\]
For \(n=0\), take \(\delta_{\tau_0}=\top\), so one self-loop is removed in one step. Starting with only \(k\) of the \(m\) types realizes every positive \(k\le m\), even with this same formula, and an announcement of \(\top\) realizes rank \(0\). On any fixed theory of initial frames containing finite S5 clusters and imposing Euclideanness, the uniform bound is therefore exact.

## 3. Two initial S5 agents realize all ordinal ranks and trajectories

Use two agents \(a,b\). The fixed announcement is
\[
 \varphi=(p\land\Diamond_a\neg p)\ \lor\ 
              (\neg p\land\Diamond_b p).
\]
This is the formula used in Yamada's December preprint, Remark 29, for an \(\omega\)-stage example. Changing its initial frame yields the following full ordinal construction.

Fix an arbitrary ordinal \(\gamma\). For each \(\eta<\gamma\) take the tree with root \((\eta)\) whose nodes are all nonempty finite strictly decreasing ordinal sequences starting at \(\eta\). Distinct trees are disjoint. The children of a node with last entry \(\eta'\) are obtained by appending any \(\xi<\eta'\); the node has the tree rank \(\eta'\). Put \(p\) true at even depths (roots have depth zero). For each even-depth node \(x\), make \(x\) and its children an \(a\)-equivalence class. For each odd-depth node \(x\), make \(x\) and its children a \(b\)-equivalence class. These are disjoint within each modality: a child belongs to its parent's class for the agent it does not itself use in its own test. The only unassigned \(b\)-classes are those of the roots.

To have a single observation point with lasting access to the current rank, add four permanent vertices \(r,s,t,u\), with \(p\) true at \(r,t\) and false at \(s,u\). Take \(a\)-classes \(\{r,s\}\), \(\{t,u\}\) and \(b\)-classes \(\{s,t\}\), \(\{r,u\}\cup\{\text{tree roots}\}\). Together with the tree classes these are complete partitions, so both initial relations are S5. The arrows \(rR_asR_btR_auR_br\), read as the four displayed edges, make the four permanent points continue to satisfy \(\varphi\) and remain targets at every stage.

For a tree vertex \(x\), the only opposite-\(p\) points in the original class for the agent mentioned by its own disjunct of \(\varphi\) are its immediate children. In particular the special \(b\)-class of roots does not affect their own test, which uses \(a\). Thus for every ordinal \(\alpha\):
\[
\begin{aligned}
 S_\alpha &=
 \{r,s,t,u\}\ \cup\
 \{x\text{ in a tree}:\operatorname{rk}(x)\geq\alpha\},\\
 M^\alpha,x\models \varphi
 &\ \Longleftrightarrow\ \operatorname{rk}(x)>\alpha
 \qquad(x\text{ a tree point}).
\end{aligned}
\tag{1}
\]
The first line is immediate for \(\alpha=0\) and preserved by intersections at limits. Given the first line at \(\alpha\), a tree vertex passes its test iff some child has rank \(\ge\alpha\), iff its own last entry exceeds \(\alpha\) (take the child with appended entry exactly \(\alpha\) in the nontrivial direction). The second line and the update rule then give the first line at \(\alpha+1\). This argument applies even to points that are no longer targets. Since a root of rank \(\alpha\) exists whenever \(\alpha<\gamma\), all changes before \(\gamma\) are strict, and there is no change after \(\gamma\). This establishes \(\rho(M,\varphi)=\gamma\), including \(\gamma=0\).

Now prescribe any \(e:\gamma\to\{0,1\}\) and a tail value \(\epsilon\in\{0,1\}\). Use a new letter \(q\), true at \(u\) iff \(\epsilon=1\), true at a root of rank \(\eta\) iff \(e(\eta)\ne\epsilon\), and false elsewhere. The fixed two-letter observation is the exclusive disjunction
\[
 \psi=\Diamond_b(p\land q\land\neg\varphi)\
           \mathbin{\mathrm{XOR}}\
           \Diamond_b(\neg p\land q).
\]
Here XOR is the usual Boolean connective written in terms of negation and biconditional if desired. By (1), the first diamond at \(r\) detects precisely whether the visible newly failing root of rank \(\alpha\) has \(q\), and is false at \(\alpha\ge\gamma\). The second is constantly \(\epsilon\), because the sole \(\neg p\) point in \(r\)'s original \(b\)-class is the permanent \(u\). It follows that \(\psi\) has the prescribed truth value \(e(\alpha)\) at every \(\alpha<\gamma\) and the prescribed value \(\epsilon\) afterwards. Every member of \(r\)'s original \(b\)-class has exactly the same \(b\)-successors at every stage, and that successor set always contains \(r,u\). Since \(\psi\) is a Boolean combination of \(b\)-diamonds, its truth at \(r\) equals its truth at all these successors. Thus
\[
 \psi,\qquad B_b\psi,\qquad P_b\psi,\qquad K_b\psi
\]
at \(r\) have the same prescribed trajectory simultaneously. No third agent or state-dependent announcement is used. For any fixed larger agent group, give the unused agents identity relations initially; the active formula, common target sets, and exact equality stages are unchanged.

For just the rank, the four points and the special connections are unnecessary when \(\gamma>0\): give unused root \(b\)-classes singleton blocks. For infinite \(\gamma\) the construction uses \(|\gamma|\) vertices, attaining the size bound of §1. For a positive finite \(\gamma\) use a single alternating chain of \(\gamma\) vertices to attain the same bound exactly. The observation theorem uses the permanent points regardless, and does not claim minimal finite size for trajectories.

## 4. Exact boundary for standard combinations of single-agent axioms

For any combination of T (reflexivity), D (seriality), 4 (transitivity), 5 (Euclideanness), and B (symmetry) imposed on one initial relation, every ordinal occurs as an equality stage **unless the conditions impose Euclideanness**. The Euclidean bound and its sharpness are §2. In this list, Euclideanness is imposed if 5 is present or if 4 and B are both present: symmetry and transitivity imply Euclideanness. The following constructions cover every other combination and show there is no additional obstruction.

* **A reflexive transitive relation (covering T, D and 4 without B or 5).** For a positive target rank \(\gamma\) use the disjoint trees just described and make \(xRy\) iff \(y\) is \(x\) or a descendant of \(x\). Again \(p\) alternates with depth. Announce
  \[
    (p\land\Diamond\neg p)\ \lor\ (\neg p\land\Diamond p).
  \]
  A world of rank \(\eta\) can see an opposite-color available world at stage \(\alpha\) iff \(\eta>\alpha\). If \(\eta>\alpha\), an immediate child of rank \(\alpha\) suffices. Conversely every opposite-color successor is a proper descendant and has rank strictly less than \(\eta\). Thus adding all transitive shortcuts did not change the rank recursion, and the same induction as in (1), without permanent points, yields exact rank \(\gamma\). Reflexivity makes the frame serial.

* **A reflexive symmetric relation (covering T, D and B without 4 or 5).** Use the same forest, with the relation consisting of all loops and all undirected parent–child edges. Cycle through three distinct propositional types \(\tau_0,\tau_1,\tau_2\) according to depth modulo \(3\), using two proposition letters, and announce
  \[
  \bigvee_{j<3}(\delta_{\tau_j}\land\Diamond\delta_{\tau_{j+1\bmod 3}}).
  \]
  At type \(\tau_j\), the parent, if any, has type \(\tau_{j-1\bmod 3}\), not the requested next type; the loop likewise cannot help. The test therefore reads exactly the children. The same rank induction applies. This relation is serial as well as symmetric. With or without either relation requirement, a one-world model with a true announcement gives rank \(0\).

If B and 4 are both absent, the first construction suffices for any remaining T and D requirements. The initial S5 examples of §3 meet **every** subset of the five requirements independently for each agent, so with two or more agents there is no ordinal bound even under all five. No mixed requirements linking different agents' relations are asserted.

## Source comparison

Yamada, [December preprint arXiv:2612.41772v1](https://arxiv.org/html/2612.41772v1), Definitions 6 and 8 (target restriction and limit intersection), Lemma 17 (fixed-point persistence and image-finite stabilization), Theorem 28(4) (arbitrary infinite binary behavior in K), Remark 29 (the same announcement formula on an \(\omega\)-stage initial S5 example, with a third observing agent), and §5 (the open other-frame-classes direction). The September preprint, [*Eventual and Strong Eventual Notions in Public Announcements*, arXiv:2609.24006v1](https://arxiv.org/html/2609.24006v1), Lemma 6 already contains the disappearing-valuation-type argument for the pointed K45 upper bound; the rank-peeling example following it uses a descending-sequence tree of rank \(\omega\) on a two-agent K45 frame. The new assertions here are the exact K5 bound and full finite-type dynamics, the ordinal rank spectrum under initial S5 and the specified single-agent classes, and the simultaneous arbitrary **transfinite** trajectories with exactly two initial S5 agents. Earlier iterated relational-update and inflationary fixed-point work, including [Miller–Moss (2005)](https://people.math.wisc.edu/~jsmiller8/Papers/iterated.pdf), concerns related settings; no novelty is claimed for monotone rank peeling in itself. Targeted follow-up searches and direct public-project grep at main `e907fb07` did not identify a duplicate of these exact statements.
