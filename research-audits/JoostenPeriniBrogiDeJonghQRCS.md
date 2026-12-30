# The exact complexity and a cut-free calculus for true quantified positive provability

**Status:** Complete paper proofs for the three stated questions, pending independent external review. The source is Joost J. Joosten, Cosimo Perini Brogi, and Dick de Jongh, [*The Strictly Positive Fragment of the True Quantified Provability Logic of Peano Arithmetic*, arXiv:2612.43614v1, §5, after Corollary 5.5](https://arxiv.org/html/2612.43614v1#S5). There the authors ask about NP-completeness, cut elimination, and whether the atomic instances of the new reflection axiom suffice. The answers below are: NP-completeness already for **closed, constant-free, modal-depth-one sequents over one binary predicate**; a two-mode cut-free calculus with a single concluding reflection rule, and explicit elimination of true-level cuts; and failure of atomic reflection to generate full reflection in the indicated calculus.

The three syntactic answers do not depend on the source's arithmetical completeness proof. We also give direct arithmetical hardness for the same closed family, using the source's stated Solovay embedding lemma. We do not claim a decision procedure for full quantified provability or closure under necessitation of truth-only sequents.

## 1. Setup

Write \(A\vdash_Q B\) for \(\mathsf{QRC}_1\) and \(A\vdash_S B\) for \(\mathsf{QRCS}_1\) as defined in §5. The strictly positive formulas use \(\top,\wedge,\Diamond,\forall\), relational atoms with variables and constants but no function symbols or equality. The author's base calculus \(\mathrm{GQRC1}\) is cut-free and complete for \(Q\) (Definition 3.2, Theorem 3.3, and the corresponding Hilbert rules). We use standard rigid constant-domain Kripke models: a single assignment of the free individual variables is carried unchanged along an accessibility edge, and constants keep their values. This is the constant-domain case of [de Almeida Borges and Joosten, *An Escape from Vardanyan's Theorem*, JSL 88 (2023), Definition 4.1, Theorems 4.4 and 5.11](https://doi.org/10.1017/jsl.2022.38), whose transition functions in this case are identities. It is enough to check soundness directly against the Gentzen rules as in §4 below; we do not need the later preprint's world-indexed assignment notation in its Definition 2.5.

Let \(R^0(A)=A\) and \(R^{n+1}(A)=A\land\Diamond R^n(A)\), as in Definition 3.4. Let \(d(B)\) be modal depth, with a universal quantifier not increasing depth. Section 3 below proves syntactically (using the source's Lemma 3.6, equation (16), for the cutoff)
\[
 A\vdash_S B\quad\Longleftrightarrow\quad
 R^{d(B)}(A)\vdash_Q B.
\tag{1}
\]
The source's Theorem 5.2 and Corollary 5.5 identify \(\vdash_S\) with the arithmetic relation \(\mathsf{TQPL}^{+}(\mathsf{PA})\); we do not use that identification to prove (1) or the syntactic lower bound. As in the source, the syntactic definition of \(S\) takes all \(Q\)-derivable sequents plus all \(A\Rightarrow\Diamond A\), closing under cut and right conjunction; base \(Q\)-rules are used in the base layer, not as rules freely mixing the two layers.

## 2. NP-completeness at depth one over one binary predicate

The arithmetic upper bound is the source's Corollary 5.3. The syntactic upper bound follows independently: (1) grows the antecedent to \(O((d(B)+1)(|A|+1))\), and [Mitar Nedeljković, arXiv:2611.33345v2, Theorem 8.4](https://arxiv.org/pdf/2611.33345v2#page=38) gives the \(Q\) upper bound for any fixed polynomial-time presented signature, including the one used here. For the matching lower bound we adapt his hard family from [Theorem 8.5](https://arxiv.org/pdf/2611.33345v2#page=39), credited for the reduction from **Complete Partition**. The issue is to ensure that the extra truth reflection creates no false positive. For clarity the proof below gives both directions of the modified reduction, including a direct finite countermodel.

Complete Partition takes a finite simple graph \(H=(U,E_H)\) and an integer \(k\), and asks for a map \(f:U\to\{0,\ldots,k-1\}\) whose images of edges cover all edges of \(K_k\). Edges of \(H\) may collapse to loops; the map is not required to be a proper coloring. This is the NP-complete problem used in Nedeljković's source. We may assume \(3\le k\le |U|\): the finitely many thresholds \(k<3\) are directly decidable and \(k>|U|\) is negative. Thus even for a binary input \(k\) the quadratic target graph has polynomial size.

Fix the entire signature to one binary predicate and no individual constants. Use ordinary polynomial-length indexed variable names. Write the predicate as \(E\). Take pairwise distinct bound-variable names \((x_u)_{u\in U},(y_i)_{i<k}\). Put
\[
\begin{aligned}
 C(\vec x)&=\bigwedge_{\{u,v\}\in E_H}
        \bigl(E(x_u,x_v)\land E(x_v,x_u)\bigr),\\
 D(\vec y)&=\bigwedge_{i<j<k}
        \bigl(E(y_i,y_j)\land E(y_j,y_i)\bigr),\\
 A_H&=\forall\vec x\ \Diamond C(\vec x),\qquad
 B_k=\forall\vec y\ \Diamond D(\vec y).
\end{aligned}
\]
Empty conjunctions in \(C\) mean \(\top\). These formulas are closed and contain no constants. Both have modal depth one, and the construction has polynomial size.

If \(f\) exists, take distinct fresh free eigenvariables \(v_i\) for the target vertices and instantiate the left quantifiers with \(x_u:=v_{f(u)}\). The resulting \(C\) proves \(D(\vec v)\) by conjunction projections and conjunction introduction: each target edge is supplied by a source edge of the prescribed two colors. Apply diamond monotonicity, then the left universal rules to recover \(A_H\), then right universals to replace the fresh eigenvariables by \(y_i\). Their eigenvariable conditions hold because \(A_H\) is closed. This is a direct \(Q\)-derivation of \(A_H\Rightarrow B_k\), hence also an \(S\)-derivation.

If \(f\) does not exist, use the rigid domain \(I=\{0,\ldots,k-1\}\) at every world. Form a finite star with root \(r\) and one irreflexive leaf \(w_h\) for each map \(h:U\to I\). At \(w_h\) the predicate \(E\) is exactly the ordered image of both orientations of every source edge under \(h\); loops in the predicate are permitted. Make \(E\) empty at \(r\). For any \(n\geq 0\), place \(n\) successive new strict predecessors above \(r\), all with empty \(E\); take the transitive closure of the strict tree edges. All \(n+1\) points on the resulting chain satisfy \(A_H\): each assignment \(h\) is witnessed at its leaf \(w_h\), since the assignment is carried rigidly. All chain points fail \(B_k\), for the single assignment \(y_i=i\) has no matching leaf by assumption, and \(E\) is empty at the other chain points. At the first chain point \(R^n(A_H)\) holds, by induction back along the chain. Base soundness on this transitive rigid model shows \(R^n(A_H)\not\vdash_Q B_k\) for every \(n\). The syntactic normalization in §3 gives \(A_H\not\vdash_S B_k\), without the cutoff or arithmetical completeness.

This proves the lower bound by a polynomial many-one reduction; the finite countermodels may be much larger than the input and need not be computed in the reduction. The extra predecessors matter: ordinary \(Q\) failure does not imply \(S\) failure. The universally bound target variables are what remove the constants from the earlier \(Q\) hard family.

The **same reduction works directly for arithmetical nonvalidity**, rather than appealing to the source's identification of \(\vdash_S\) with true consequence. Use just the original star, with root \(r\) and leaves \(w_h\), and the Solovay sentences \(\lambda_w\) of [source Lemma 4.1](https://arxiv.org/html/2612.43614v1#S4). In particular \(\mathbb N\models\lambda_r\), PA proves their disjunction and mutual exclusivity, and \(\mathrm{PA}\vdash\lambda_r\to\Diamond_{\mathrm{PA}}\lambda_{w_h}\). For the arithmetic realization take
\[
 E^*(a,b)=\bigvee_{w}\left(\lambda_w\land
   \bigvee_{(i,j)\in E_w}(a\equiv i\bmod k\ \land\ b\equiv j\bmod k)\right).
\]
For each actual tuple \(\vec a\) of natural numbers, choose \(h(u)=a_u\bmod k\). PA proves \(\lambda_{w_h}\to C^*(\overline{\vec a})\), and consequently proves \(\lambda_r\to\Diamond_{\mathrm{PA}} C^*(\overline{\vec a})\) by standard provability derivability rules. Thus \(\mathbb N\models A_H^*\). For \(\vec y=(0,\ldots,k-1)\), each \(\lambda_w\) implies in PA that some conjunct of \(D^*(\overline{\vec y})\) fails: no \(w_h\) covers all target edges, and at \(r\) the predicate is empty. PA proves the disjunction of the \(\lambda_w\), hence proves \(\neg D^*(\overline{\vec y})\). This makes the corresponding arithmetic diamond false in \(\mathbb N\) and refutes \(B_k^*\). The positive direction follows from base arithmetical soundness (or the same graph substitution on any arithmetic realization). In particular, this argument makes no appeal to a minimal model or an assignment-transport statement in the newer paper.

**Depth zero is polynomial time.** By the syntactic (1) modal-free sequents coincide with their \(Q\) consequence. The corresponding arithmetic consequence has the same criterion: a match gives universally valid substitution, and the finite relational counterexample below can be realized periodically on the natural numbers using residues modulo its domain size. Distribute \(\forall\) over finite conjunctions and discard vacuous quantifiers to read each side as a conjunction of universally closed atomic patterns relative to its original free parameters and constants. This can be done without copying any atom: record its ancestor binders in a syntax traversal. For each right atom, require a left atom of the same predicate whose universally bound variables can be mapped to terms of the right atom so that the strings match, fixing all free variables and constants. The right atom's quantified variables are treated as distinct symbols during this test, after renaming away capture. The existence of a map is checked by a scan of argument positions, testing the fixed terms and consistency of repeated variables. Satisfaction follows by universal instantiation. Conversely, for a right atom with no match, take a nonempty finite domain with distinct elements for all free parameters, constants, and the fresh names of its universally bound variables; interpret the predicates by exactly the tuples required by the left patterns under all assignments of their bound variables. The selected right tuple is not among those tuples: otherwise its distinct designated elements read off a consistent syntactic map from the left pattern. The resulting one-world model witnesses non-entailment. Nullary atoms and empty conjunctions obey the same criterion. Hence the first modal depth at which NP-hardness occurs is one (in the usual sense that depth zero is in P).

## 3. Direct elimination of true-level cuts

A convention matters here. Simply deleting cut from the generating rules in Definition 5.4, with no replacement, is incomplete. For example \(p\vdash_S\Diamond\Diamond p\) uses two reflections, but with these remaining rules its diamond-headed conclusion is neither a base consequence (use a one-point irreflexive countermodel) nor one of the axiom instances \(A\Rightarrow\Diamond A\) with left side \(p\); right conjunction cannot conclude it. Use \(P(v)\) in place of \(p\) if the signature has no nullary predicates.

Here is a two-mode cut-free Gentzen presentation. Base sequents \(A\Rightarrow_Q B\) use the source's cut-free \(\mathrm{GQRC1}\). The second mode \(A\Rightarrow_t B\) has only the two rules
\[
  \frac{A\Rightarrow_Q B}{A\Rightarrow_t B}\quad\mathrm{lift},
  \qquad
  \frac{A\land\Diamond A\Rightarrow_t B}{A\Rightarrow_t B}\quad\mathrm{refl_L}.
\tag{2}
\]
A finite derivation in this presentation consists of a cut-free base derivation followed by one lift and finitely many reflection-left steps. In particular there is no promotion from the truth mode into modal or quantifier rules of the base mode. Both rules preserve \(S\)-derivability: for the second, \(A\vdash_S A\land\Diamond A\) by base identity, true reflection, and right conjunction, so apply the original cut rule. We now eliminate that use of cut in arbitrary proofs by a separate normalization proof, rather than assuming it can be used within (2).

Here are the needed base derivations. For each \(m\), the map \(A\mapsto R^m(A)\) is monotone for \(\vdash_Q\) by induction using conjunction and diamond monotonicity. The sequents \(R^{j+1}(A)\vdash_Q R^j(A)\) follow by induction: use projection for \(j=0\); otherwise use the induction hypothesis under the diamond, and conjoin with the other projection to \(A\). Also for every \(m,n\),
\[
 R^{m+n}(A)\vdash_Q R^m(R^n(A)).
\tag{3}
\]
For \(m=0\) this is identity. At the next step, \(R^{m+n+1}(A)\) entails \(R^n(A)\) by the preceding monotonic chain, and entails \(\Diamond R^m(R^n(A))\) by the right projection, the induction hypothesis, and diamond monotonicity. This gives (3).

Induct over the \(S\)-proof to associate to any derived \(A\Rightarrow B\) a number \(n\) and a base derivation \(R^n(A)\vdash_Q B\).
* A base result takes \(n=0\). A new axiom \(A\Rightarrow\Diamond A\) takes \(n=1\).
* For right conjunction take the larger of the two indices, use the monotonic chain of \(R\)-formulas, and conjoin in the base calculus.
* For a cut on \(B\), the two inductive derivations have the form \(R^n(A)\vdash_Q B\) and \(R^m(B)\vdash_Q C\). By monotonicity \(R^m(R^n(A))\vdash_Q R^m(B)\). Apply (3) and base composition to derive \(R^{m+n}(A)\vdash_Q C\).

All of these are transformations in the base calculus with base cut admissible; no step requires modal monotonicity of the truth mode. For the converse, one can simulate any \(n\)-prefix derivation by (2), as follows. Write \(T(A)=A\land\Diamond A\), and use \(T^n\) for the **ordinary composite iterate** of \(T\), which need not be the expression \(R^n\). For all \(n\), \(T^n(A)\vdash_Q A\) by repeated left projections, and \(T^n(A)\vdash_Q R^n(A)\) by induction: the next stage implies \(A\) and implies \(\Diamond R^n(A)\) via its right projection and diamond monotonicity. Therefore \(R^n(A)\vdash_Q B\) gives \(T^n(A)\vdash_Q B\), with a cut-free base proof by Theorem 3.3. Now lift and apply reflection-left \(n\) times, at the successive ordinary iterates \(T^j(A)\), to get \(A\Rightarrow_t B\). In particular
\[
 A\vdash_S B \iff (\exists n)\ R^n(A)\vdash_Q B
 \iff A\Rightarrow_t B\text{ is derivable by (2)}.
\]
Adding true-level cut to (2) is admissible: such a derivation gives an \(S\)-derivation, and the normalization just proved converts it back.

Finally, the proof of the source's Lemma 3.6 explicitly proves equation (16): \(R^{j+1}(A)\vdash_Q B\) implies \(R^j(A)\vdash_Q B\) when \(d(B)\le j\). The potentially modal \(j=0\) subcase mentioned there cannot occur under \(d(B)=0\). Descend one exponent at a time from \(n>d(B)\), or use the decreasing entailment chain when \(n<d(B)\); this proves (1). Consequently there is also a bounded, polynomial-antecedent presentation with a single concluding rule \(R^{d(B)}(A)\Rightarrow_Q B\;/\; A\Rightarrow_t B\). This is an alternative to expanding \(T^n\), and is not necessary for termination of the direct cut reduction.

## 4. The atomic scheme is strictly weaker

Extend the original \(\mathrm{GQRC1}\) by the sequents \(P(\vec t)\Rightarrow\Diamond P(\vec t)\) for atomic formulas, as in the source's proposal. This is the atomic scheme in the object language; it does not include a separate rule replacing predicate symbols by arbitrary modal formulas in the new axiom. With the latter operation it would no longer be the atomic proposal.

Use a singleton individual domain and a three-world transitive frame. The root \(r\) sees two distinct leaves \(v,w\); \(vRv,wRw\) are their only outgoing arrows; \(r\) has no self-loop. Let two unary predicates \(P,Q\) both hold on the singleton at \(r\), only \(P\) hold at \(v\), and only \(Q\) at \(w\). Interpret other predicate symbols as empty. For **every** variable assignment and at every world, each atomic reflection sequent is true: at the root any true atom has its own designated successor, and at a leaf its loop suffices. All term constants, if present, denote the sole domain element.

Every base Gentzen inference preserves validity at all worlds and assignments in this model. For the propositional and individual-quantifier rules this is the ordinary pointwise constant-domain argument (including the eigenvariable condition on the right). The diamond rules are ordinary monotonicity and the rule deriving \(\Diamond A\Rightarrow\Diamond B\) from \(A\Rightarrow\Diamond B\), sound by transitivity. Identities, \(\top\), and cut are sound as usual. This direct soundness check is why the loops are legitimate, even though irreflexive models suffice for the base completeness theorem. The rules may be used without the two-mode restriction for this **atomic** extension and still preserve this model's validity. Uniform substitution of terms for parameters is covered by truth for all assignments, whereas uniform substitution of arbitrary modal formulas for atomic predicates was not added.

The sequent
\[
 P(v_0)\land Q(v_0)\ \Rightarrow\ \Diamond\bigl(P(v_0)\land Q(v_0)\bigr)
\]
fails at \(r\), though it is an axiom of \(S\). If a closed example is desired, universally close the left and right formulas using \(\forall x\) and compare \(\forall x(P(x)\land Q(x))\) with its diamond; the singleton-domain calculation is identical. The countermodel also applies to the propositional analogue of the atomic proposal. In this soundness argument the predicate extensions just described are **fixed**, and sequents are checked at all worlds and under all assignments of individual variables. We do not assert that this nonreflexive-root frame validates atomic reflection under every interpretation of the predicates; closure under hypothetical substitution of an arbitrary modal formula for an atom would invalidate that strategy and make all formula instances available by definition. Figure 1 and Figure 2 of the source list only the term/eigenvariable substitutions in the quantifier rules, not such a formula-substitution rule.

The failure holds also in the one-binary-predicate, closed, constant-free signature. Use the same frame, domain \(\{0,1\}\), and let \(E\) be full at \(r\), the diagonal at \(v\), and its complement at \(w\). Every true atomic instance at the root has a successor satisfying it under the same assignment, and the two leaf loops deal with true atoms there. But \(A\Rightarrow\Diamond A\) for \(A=\forall x\forall y\,E(x,y)\) fails at the root.

**Priority and scope.** The three questions are explicitly distinguished from the source's already-proved NP upper bound, base cut admissibility, and full reflection axiom. Nedeljković's earlier November preprint gives ordinary \(Q\)'s NP-hardness, not the additional true-reflection requirement. The argument here proves the stronger closed constant-free lower bound in the true case by the arbitrary finite predecessor chain, and gives a separate direct arithmetic counterrealization. Targeted later-work searches and direct grep of refreshed public project main e0fa8c02 found no matching answer. The draft does not attribute novelty to graph coloring as a hardness source or to the earlier reflection bound.
