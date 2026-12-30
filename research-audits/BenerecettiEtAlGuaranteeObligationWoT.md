# Guarantee and obligation languages on words-on-trees

**Status:** Complete paper proof for the guarantee and obligation question in §7, pending independent external review.

Massimo Benerecetti, Dario Della Monica, Angelo Matteo, Fabio Mogavero and Gabriele Puppis, [*PDL Strikes Back: Expressiveness and Definability on Words-on-Trees Languages*, arXiv:2612.44710v1](https://arxiv.org/html/2612.44710v1#S7), ask in the last open question of §7 which logics characterize the guarantee and obligation levels on words-on-trees. The following answers both levels by fixed syntactic fragments of the ordinary modal μ-calculus. For the obligation level there is also a paired characterization using the authors' native Loop PDL. We do not address the separate conjecture \(\mathrm{LPDL}=\mathrm{MCL}\cap\mathrm{WMSO}\) on all regular tree languages.

## 1. Setting and statement

Work on full, unordered, infinite binary \(\Sigma\)-trees, where \(\Sigma=2^{AP}\) for a finite set \(AP\) of proposition letters. For notation represent a tree by labels on \(2^{<\omega}\), without allowing the modal language to see a distinction between left and right children. A branch spells the word starting with the label at its root. For \(W\subseteq\Sigma^\omega\), write \(\triangle[W]\) for the class of trees on which **every** root branch spells a word in \(W\), and \(\nabla[W]\) for the class with **some** such branch. For each \(w\), let \(t_w(s)=w(|s|)\); then \(w\mapsto t_w\) is continuous and is a simultaneous section, in the sense that
\[
 t_w\in\triangle[W]\quad\Longleftrightarrow\quad
 t_w\in\nabla[W]\quad\Longleftrightarrow\quad w\in W.
\tag{1}
\]
The regular guarantee languages are the open \(\omega\)-regular word languages. The regular obligation languages are the \(\omega\)-regular word languages in \(\Delta^0_2\), equivalently finite Boolean combinations of regular guarantee languages, equivalently the deterministic weak word automaton languages. These are the Manna–Pnueli conventions in the source; see [Manna and Pnueli, *A Hierarchy of Temporal Properties*, PODC 1990](https://doi.org/10.1145/93385.93442), and [Landweber, *Decision Problems for ω-Automata*](https://doi.org/10.1007/BF01691063). In §4 below we give the short conversion from the two deterministic Büchi presentations to the weak one.

**Theorem.** For every \(\omega\)-regular \(W\):

* \(\triangle[W]\) is definable by a **least-fixed-point-only modal μ-calculus formula in positive normal form** exactly when \(W\) is a guarantee language.
* \(\triangle[W]\) is definable in the **deterministic guarded weak-block fragment** of §3 exactly when \(W\) is an obligation language. This fragment consists of ordinary native modal μ-calculus formulas with a fixed syntactic form, after eliminating finite simultaneous fixed points.
* \(W\) is an obligation language exactly when **both** \(\triangle[W]\) and \(\nabla[W]\) are LPDL-definable (equivalently, both are WMSO-definable).

All constructions are effective given an automaton for \(W\). The two positive syntax results concern properties of formula shapes, not a syntax defined by first testing the output tree language.

## 2. Guarantee: least fixed points only

The grammar uses propositional literals and \(\top,\bot\), \(\land,\lor,\Diamond,\Box\), positive variables, and least fixed points \(\mu\). In particular it does **not** permit arbitrary negation of a subformula with a fixed point, which would give greatest fixed points via duality.

Suppose \(W\) is open and \(\omega\)-regular. The language \(G(W)=\{u\in\Sigma^*:u\Sigma^\omega\subseteq W\}\) is regular. In a deterministic parity automaton for \(W\), a finite word is in \(G(W)\) exactly when its ending state accepts all continuations. The universal-continuation states can be computed by the standard finite automaton emptiness test from each state, using complement to look for a rejecting continuation. Openness says \(w\in W\) iff \(w\) has a prefix in \(G(W)\). Use a total deterministic finite automaton for \(G(W)\) and make the success states absorbing, since an extension of any good prefix is good. Let the state set be \(K\), the success set \(F\), and the transition \(\delta\). Let \(p_a\) be the full conjunction of literals describing the alphabet letter \(a\). The universal branch test is given by the simultaneous **least** fixed point of
\[
 X_q=
 \begin{cases}
 \top,&q\in F,\\
 \displaystyle\bigvee_{a\in\Sigma}
          (p_a\land \Box X_{\delta(q,a)}),&q\notin F.
 \end{cases}
\tag{2}
\]
Take the component of the initial state. Before reading a node's label, the component \(q\in F\) succeeds immediately; otherwise the current label is read at that node and its children continue in \(\delta(q,a)\). Thus an empty successful prefix is handled at the root, and no level is skipped.

The finite iterates from all-empty sets certify a uniform finite time until success on every branch. Conversely, if all branches succeed after finite (possibly a priori branch-dependent) times, the tree of unfinished prefixes has no infinite branch. It is finitely branching, so König's lemma bounds its height. Hence the state is in a finite iterate. The operator of (2) preserves unions of increasing \(\omega\)-chains by finite branching, so its least fixed point is exactly the union of the finite iterates. Finite simultaneous least fixed points are eliminable by Bekić with no greatest binder, giving a scalar formula in the stated grammar.

Conversely, every formula in the least-only grammar defines an open subset of the full space of binary labelings. One precise way to see this is to interpret it on the single transition structure whose worlds are all binary labelings and whose two successors of a labeling are its two child subtrees. Propositional letters are clopen coordinate tests. Both successor maps are continuous, so \(\Diamond\) (union of two preimages) and \(\Box\) (intersection of two preimages) preserve openness, as do finite Boolean operations used positively. With open sets as inputs for free fixpoint variables, the least fixed-point approximants are open: start at the empty set, apply the induction hypothesis at successor stages, and take unions at limits. They stabilize on this set-sized structure at the least fixed point. Taking the subtree rooted at each node is a bounded morphism into this structure, in the sense that the images of the children are exactly the successors of the image. Inverse image therefore commutes with the modalities and with the inductive fixed-point approximations, so the resulting interpretation is exactly tree-root truth. Apply (1) to conclude that \(W\) is open.

In fact, for **arbitrary** \(W\subseteq\Sigma^\omega\) (not necessarily regular),
\[
 \triangle[W]\text{ is open in the space of binary labelings}
 \quad\Longleftrightarrow\quad W\text{ is open}.
\tag{3}
\]
The forward direction uses (1). For the converse fix \(t\in\triangle[W]\). Each direction branch has a finite label prefix whose whole word cylinder is in \(W\). The corresponding direction cylinders cover \(2^\omega\). There is a finite subcover, so fixing the tree labels up to one finite depth is enough to stay in \(\triangle[W]\). This also shows why the regular guarantee level is the exact topological openness boundary on WoT.

## 3. Obligation: deterministic guarded weak blocks

Here is a grammar for a vectorial fragment with an effective ordinary scalar expansion. A sentence specifies finitely many variables partitioned into numbered nonempty blocks. Each block is marked either \(\mu\) or \(\nu\). The equation for each variable has the form
\[
 X_q=\bigvee_{a\in\Sigma}(p_a\land\Box X_{j(q,a)}).
\tag{4}
\]
For every \(q,a\) there is exactly one \(j(q,a)\); it belongs to the block of \(q\) or to an earlier block. Each block is solved by a simultaneous fixed point of its own sign after earlier blocks have been solved, and one designated component is output. These are grammar restrictions on matrix entries, dependency and binders, requiring neither a semantic test nor any reference to the provenance of the formula. The class of scalar formulas can be taken to be their specified Bekić expansions. The usual same-sign two-variable identity, for monotone \(f,g\), passes from simultaneous \(\eta(x,y).(f(x,y),g(x,y))\) to
\[
 x=\eta x.\, f(x,\eta y.\,g(x,y)),\qquad y=\eta y.\,g(x,y)
 \quad(\eta=\mu\text{ or }\nu),
\]
with the computed \(x\) substituted in the second expression. For the least case this pair is fixed and below every prefixed pair, by monotonicity and extremality of each coordinate fixed point; the greatest case is dual. Iterate the same identity for any finite block and substitute the previously computed closed formulas for earlier components. This is a truth-preserving effective translation into the ordinary modal μ-calculus. Every block is guarded, and signs do not mix within a dependency cycle.

To interpret (4), read the letter at the current node and continue in state \(j(q,a)\) at both children. Thus each branch has a unique state sequence starting in the designated component before the root is read. The block number never increases, so every branch eventually stays in a single block. We prove by induction on the blocks that the formula accepts iff every branch eventually stays in a \(\nu\)-block.

For a fixed block, let a successful exit mean that the state at the first node outside the block belongs to an earlier-block value. Within a greatest block, the local property is that every branch that first exits does so successfully, with nonexiting branches permitted. This property satisfies the one-step rules and is postfixed. Conversely membership in a postfixed solution forces all earlier-block tests at finite exits, by following each finite branch prefix. This gives exactly the greatest solution.

Within a least block, the property is that every branch exits successfully in finite time. The within-block prefix tree of such an input has bounded height by König's lemma, so the tuple belongs to a finite approximant. Conversely all finite approximants certify that all exits succeed and no branch can stay forever. The block's operator preserves unions of increasing chains, so these are exactly the members of its least fixed point. For either sign the earlier-block values then determine the eventual signs on the exiting branches by the induction hypothesis. This proves the claim without interchanging different branchwise exits or making a uniform choice of branch suffixes.

The deterministic complete word automaton with state transitions \(q\mapsto j(q,a)\) and Büchi accepting states being the \(\nu\)-blocks is weak. The computation just proved says that the tree sentence is exactly \(\triangle[W]\) for its word language. Conversely, given a deterministic weak word automaton, order its SCCs so every transition between distinct SCCs goes to an earlier one. Use one block per SCC, marking an accepting component \(\nu\) and a rejecting one \(\mu\). Its matrix has form (4), and the proof just given realizes \(\triangle[W]\). The bounded nature of eventual block changes is essential: merely allowing arbitrary alternation-free formulas would also express the strictly larger recurrence level (e.g. \(\nu X.(\mu Y.(p\lor\Box Y)\land\Box X)\)).

## 4. A native LPDL test and the topological distinction

By §5, Lemma 22 and Theorem 14 of [the source](https://arxiv.org/html/2612.44710v1#S5), and the WMSO to alternating weak-automata characterization recalled there,
\[
 \triangle[W]\text{ is LPDL-definable}
 \quad\Longleftrightarrow\quad
 \triangle[W]\text{ is WMSO-definable}
 \quad\Longleftrightarrow\quad W\text{ has a deterministic Büchi automaton}.
\tag{5}
\]
Both logics are closed under Boolean complementation. Since \(\nabla[W]\) is the complement of \(\triangle[\Sigma^\omega\setminus W]\), the paired LPDL (or WMSO) test means that both \(W\) and its complement have deterministic Büchi automata. This condition is exactly weak determinism, with a direct finite construction. Take a product of deterministic Büchi automata for \(W\) and its complement. In any reachable cyclic SCC there cannot be accepting states from both coordinates: one could reach that SCC then follow a loop visiting an accepting state of each coordinate infinitely, giving a word accepted by both. There must also be accepting states from one coordinate, since otherwise following a cycle there gives a word accepted by neither. Mark the SCC as accepting iff the first coordinate supplies its accepting states, and choose any marking for transient SCCs. Every run eventually stays in one cyclic SCC, and exactly one of the two Büchi conditions is satisfied. Thus this marking accepts precisely \(W\). The reverse implication is obtained by complementing the component markings of a deterministic weak automaton. In particular one-sided LPDL alone does not characterize obligations.

For comparison with the Boolean-combination definition of obligation, for each accepting SCC \(S\) of a deterministic weak automaton, “the run enters \(S\)” and “the run enters \(S\) and then leaves \(S\)” are regular open prefix tests. The difference is precisely “the run eventually stays in \(S\),” since there is no return to an SCC after leaving it. Taking the finite union over accepting SCCs proves the Boolean-combination claim. Conversely a finite Boolean combination of regular open languages is regular and \(\Delta^0_2\); by Landweber's \(\omega\)-regular \(G_\delta\)/deterministic Büchi criterion it and its complement have the requisite Büchi presentations. Similarly, universally lifted safety is exactly the greatest-fixed-point-only level in positive normal form. For the forward implication take a deterministic finite automaton for the bad prefixes of the closed word language, use \(\bot\) rather than \(\top\) when it has reached a bad state, and use a greatest rather than a least block in (2). An accepted tree is exactly one on which no branch reaches a bad prefix. For the converse, the complement of a greatest-only formula is least-only under positive normalization, so its original tree language is closed and (1) reflects closedness to \(W\).

There is also a paired topological form, valid for arbitrary \(W\):
\[
 W\in\Delta^0_2(\Sigma^\omega)
 \quad\Longleftrightarrow\quad
 \triangle[W]\in\Pi^0_2\text{ and }\nabla[W]\in\Sigma^0_2.
\tag{6}
\]
Indeed \(\triangle\) commutes with intersections and \(\nabla\) with unions, and (3) and its complement give preservation of the respective open/closed base levels. Reflection in both cases uses (1). It would be incorrect to replace (6) by \(\triangle[W]\in\Delta^0_2\). For an explicit regular obligation take \(W=G(\neg a)\lor F b\), meaning either the word never reads \(a\) or it eventually reads \(b\), over symbols \(a,b,\#\). Given \(x\in2^{\omega\times\omega}\), build a tree with an all-\(\#\) spine. At the \(n\)-th spine node its side child reads \(a\), and the subtree below that child labels each successive level \(k\) uniformly by \(b\) if \(x(n,k)=1\), and by \(\#\) otherwise. This is a continuous map to binary labelings. Its \(\triangle[W]\)-preimage is \(\{x:\forall n\,\exists k\ x(n,k)=1\}\). This set is comeager and has empty interior, because any finite assignment misses an entire row that can be made zero. It is not \(F_\sigma\): with empty interior all closed subsets of it are nowhere dense, contrary to being comeager. Thus an obligation can give a genuinely non-\(F_\sigma\) universally lifted tree language.

The resulting levels on WoT are strict: \(G a\) is an obligation but is not a guarantee, while the recurrence \(GF a\) has deterministic Büchi complexity and is not an obligation. For the latter over two letters, its complement is dense and meager (a countable union of closed nowhere dense sets of words with no \(a\) past a particular index); if \(GF a\) were \(F_\sigma\) that complement would be dense \(G_\delta\), hence comeager, a contradiction. For an automaton given under the promise that its tree language is WoT, its underlying \(W\) can also be recovered effectively by restricting to \(t_w\): on homogeneous trees both child successor modes inspect the same next-level word behavior, giving an alternating word automaton with the same parity condition. Standard word-automaton conversion and the finite guarantee and Büchi tests then produce the above fragments when applicable.

**Scope.** The source already characterizes recurrence via one-sided LPDL and safety via WMCL; those are not new results here. The additions are the precise native least-only boundary for guarantees, a deterministic guarded weak fixed-point fragment for obligations, and a two-sided native LPDL and topological criterion. The preprint v1 labels itself accepted to ICALP 2027 with camera-ready forthcoming; no later public version or direct earlier answer to the specific pair of syntax characterizations was found in targeted searches. The current main fedc9fcf was checked directly for the source/title and related terms without a matching solution.
