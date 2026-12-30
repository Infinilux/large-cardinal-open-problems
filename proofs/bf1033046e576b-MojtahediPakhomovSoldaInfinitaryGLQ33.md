# Infinitary GL validity is Π¹₂-complete and its Hilbert calculus is incomplete

**Status:** complete paper proof, pending independent review.

## Source and statement

Mojtaba Mojtahedi, Fedor Pakhomov and Giovanni Soldà, [*Infinitary provability logic*, arXiv:2609.24795v1](https://arxiv.org/html/2609.24795v1), Question 3.3, ask whether their \(\mathcal H{\sf GL}_{\omega_1}\) proves every countably infinitary propositional modal formula valid on all transitive conversely well-founded Kripke frames. These frames have no sequence \(w_0Rw_1R\cdots\). The answer is **no**.

We prove that validity for this frame class is \(\Pi^1_2\)-complete, already for computably coded formulas of modal depth at most two. The published-in-the-preprint Hilbert rules of §§2.2 and 3.1 have only a \(\Sigma^1_2\) provability predicate on computable codes. We give both the complexity obstruction and an effective diagonal specification of a counterexample. The argument concerns the pure infinitary modal language and its frame validity; it makes no assertion about which extra principles are valid under interpretations into provability over admissible sets.

## 1. Coding well-founded trees by formulas of depth two

Use the standard uniform tree normal form: a \(\Sigma^1_2\) predicate of an integer \(j\) has the form
\[
\exists b\in2^\omega\ \mathrm{WF}(T_{e,j,b})
\tag{1}
\]
for a suitable index \(e\), where \(T_{e,j,b}\subseteq\omega^{<\omega}\) is a tree arithmetical in \(b\), and \(\mathrm{WF}\) means no infinite branch. Indeed a \(\Sigma^1_2\) predicate is \(\exists b\) followed by a \(\Pi^1_1(b)\) predicate; its inner predicate is well-foundedness of a tree recursive in \(b\), by the relative Kleene tree normal form for the complementary \(\Sigma^1_1(b)\) predicate. Thus one may in particular choose \(e\) for a \(\Sigma^1_2\)-complete predicate.

For a convenient everywhere-defined enumeration, take \(e\) to be an oracle-program index and, apart from always including the empty sequence, put \(s\in T_{e,j,b}\) just when the program with oracle \(b\) and integer parameter \(j\) never rejects any prefix of \(s\). This is a tree for every \(e,j,b\): if \(s\) is included, all its prefixes are included. Every prefix-closed tree with an oracle-recursive membership test occurs by using its total membership program, adding the empty sequence if necessary; this does not affect well-foundedness.

Take distinct propositional letters \(q_i\) for bits of the oracle and \(p_s\) for the nodes \(s\in\omega^{<\omega}\). For fixed \(e,j,s\), let \(A_{e,j,s}\) be a purely propositional infinitary formula expressing that \(s\in T_{e,j,b}\) under the valuation \(q_i=b(i)\). For example, enumerate all finite oracle assignments certifying that the program on some prefix of \(s\) rejects, and conjoin the negation of the finite literal conjunction describing each of those assignments. The latter formula is computably coded uniformly: index the conjuncts by all finite computation candidates, using a tautology for noncertificates; checking a specified finite computation with its oracle answers is decidable. Use \(\top\) for the empty sequence. In particular the resulting formulas can be coded by computable well-founded syntax trees of uniformly bounded finite height; repeated subformulas at a countable conjunction are harmless in coding the paper's unordered sets of formulas.

Write \(\Diamond B=\neg\Box\neg B\), and put
\[
\begin{split}
D_{e,j}&=\bigwedge_{s\in\omega^{<\omega},\, i<\omega}
       \big((p_s\wedge A_{e,j,s^\frown i})\ \longrightarrow\ \Diamond p_{s^\frown i}\big),\\
C&=\bigwedge_{i<\omega}
       \big((q_i\longrightarrow\Box q_i)\wedge(\neg q_i\longrightarrow\Box\neg q_i)\big),\\
\Phi_{e,j}&=p_{\varnothing}\ \wedge\ C\ \wedge\ D_{e,j}\ \wedge\ \Box D_{e,j}.
\end{split}
\tag{2}
\]
The map from \(e,j\) to a computable code for \(\Phi_{e,j}\) is effective; its modal depth is two.

If \(\Phi_{e,j}\) holds at a point \(r\) in a frame of the indicated class, let \(b(i)\) be the truth value of \(q_i\) at \(r\). The conjunct \(C\) synchronizes these bits across every \(R\)-successor of \(r\). The root and all of those successors satisfy \(D_{e,j}\). Any infinite branch through \(T_{e,j,b}\) would therefore give an infinite \(R\)-walk starting at \(r\): its point corresponding to \(s\) has tag \(p_s\); the implication indexed by the next branch step produces a successor with the next tag. Transitivity ensures each later point is an \(R\)-successor of \(r\) and hence still satisfies the synchronized requirements. This contradicts converse well-foundedness; neither uniqueness of tags nor immediate-successor semantics is needed.

Conversely, if \(T_{e,j,b}\) is well-founded, take the nodes of that tree as the worlds and strict extension as \(R\). This is a transitive conversely well-founded frame, since any infinite strict-extension chain produces a branch by taking the union. At a node \(s\) give \(p_s\) truth and all other node tags falsity; put the same oracle bits \(b\) at every world. Every local implication in \(D_{e,j}\) holds: whenever active, it points to the actual one-step extension in the tree. Its empty node satisfies (2). We have proved
\[
\Phi_{e,j}\text{ satisfiable on the specified frames}
\quad\Longleftrightarrow\quad
\exists b\ \mathrm{WF}(T_{e,j,b}).
\tag{3}
\]

## 2. The exact analytic complexity

By (3), satisfiability is \(\Sigma^1_2\)-hard and validity is \(\Pi^1_2\)-hard, since for any such formula \(\neg\Phi_{e,j}\) is valid iff \(\Phi_{e,j}\) is not satisfiable. This uses computable reductions on the integer indices into the specified well-formed computably coded formulas.

For the matching upper bound, a satisfiable countably infinitary formula has a countable model in the same frame class. To see this, start at a satisfying point in a given model. For every selected world and each false \(\Box B\) in the countable subformula closure, select one successor falsifying \(B\). Iterate for \(\omega\) steps and restrict to the selected worlds. The restricted relation is still transitive and conversely well-founded. A structural induction on the well-founded formula syntax preserves truth at every selected world: a true box remains true by restriction, and a false box retains its chosen witness; the Boolean steps use the retained truth of all operands. The selection procedure is in the ambient ZFC metatheory.

Thus satisfiability is an existential real quantification of codes for a countable relation, a valuation, a distinguished point, and the truth table for all subformula occurrences at all worlds. Transitivity and the conditions on the truth table are arithmetical in these codes: the clauses for countable connectives and for boxes quantify only over integer codes for their arguments or worlds. The clause of converse well-foundedness is \(\Pi^1_1\). On well-formed inputs the table is uniquely correct by syntax recursion; if desired, syntax well-foundedness itself is one more \(\Pi^1_1\) test for arbitrary raw input codes. This gives the \(\Sigma^1_2\) upper bound and the \(\Pi^1_2\) validity upper bound on the well-formed domain. The bounds already give exact completeness for the effective indices of the depth-two instance above (or with well-formedness added for raw syntax codes).

## 3. Hilbert provability has the wrong complexity

The chosen calculus uses the classical schemes of §2.2, modus ponens and the two countable join/meet rules, and the modal schemes and necessitation of §3.1. Its proofs are well-founded proof trees. Such a tree admits a real code because every node has countably many children and every node is at finite graph distance from the root. The union of all its formula-syntax trees is countable, by the same countability and the syntax formation rules.

For precision, a certificate may encode the formulas in a shared countable syntax graph, in addition to the proof tree. Require that the two structures be well-founded along child edges. Local syntax tests, the proof-rule checks and the formula comparison at the root are arithmetical with auxiliary matches included in the same real certificate:
- At an atom or ordered finitary connective, a match requires identical atom or connective and corresponding child matches. At a countable conjunction or disjunction it requires the same connective and both directions of matching between the sets of children. A single real can record all pairs required to match and their recursive back-and-forth matches, including checks against the countable input syntax graph. With well-founded syntax, these arithmetic clauses force equality of the unfolded formulas by well-founded recursion, including extensional equality of sets of conjuncts or disjuncts. Conversely actual equality admits these matches.
- At an axiom carry the finite scheme tag and the formula indices for its placeholders. For the infinitary introduction and elimination schemes, check membership of the appropriate child or matching of the child sets. At a rule, check the premise-node indices against the prescribed premises. In particular an infinitary rule requires for every member of its principal set of formulas a matching premise, and all premise labels to fit that rule. For the Barcan scheme in §3.1, verify that the boxed family on one side consists of boxes of exactly the members of the other family's conjunction, by both integer-quantified inclusions with syntactic matches. Implications, repeated formulas and metavariables are then ordinary local syntax checks.

These checks are independent of the ordinal heights of the formula and proof trees. If common subformulas are shared, they may all use the same index, but the verification does not need a decidable normal form for extensional infinitary syntax. Correctly matching the possibly duplicated countable codes suffices, and every genuine proof has such a certificate. The only remaining second-order universal checks are the well-foundedness of the proof tree and of the syntax graphs. Therefore, uniformly on the indices of computably coded inputs such as (2), Hilbert provability is a \(\Sigma^1_2\) predicate. Since \(\Pi^1_2\)-complete validity is not \(\Sigma^1_2\) by the strictness of the effective analytical hierarchy, this Hilbert calculus cannot be complete. The same complexity obstruction applies to any sound countably branching well-founded calculus whose local checks admit arithmetic real certificates of this kind; it does not forbid calculi with more complex rule side conditions or the paper's non-well-founded deep inference system.

One may also specify a particular counterexample by a diagonal construction, without reducing the conclusion to a pure separation of pointclasses. For the uniform family (2) let \(Q(e,j)\) be the computable formula code for \(\neg\Phi_{e,j}\). The predicate
\[
P(e):\quad \mathcal H{\sf GL}_{\omega_1}\vdash Q(e,e)
\]
is \(\Sigma^1_2\) by the preceding proof. Apply the uniform normal form (1) to \(P\) to produce an index \(e_0\) with \(P(j)\) equivalent to \(\exists b\,\mathrm{WF}(T_{e_0,j,b})\) for every \(j\). At \(j=e_0\) this says that \(Q(e_0,e_0)\) is provable iff its negation is satisfiable. Soundness (the source's Theorem 3.2) forbids both, so \(Q(e_0,e_0)\) is unprovable and its negation is unsatisfiable. Consequently this effectively specified computably coded formula of modal depth two is valid but unprovable. By the source's already established completeness of its non-well-founded calculus, that calculus does prove it.
