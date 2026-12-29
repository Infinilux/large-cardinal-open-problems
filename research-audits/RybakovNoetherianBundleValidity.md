# Intuitionistic validity on Noetherian Kripke bundles is Π¹₂-complete

**Status:** Complete paper proof, pending independent review.

**Source.** Mikhail Rybakov, [*Incompleteness of intuitionistic predicate logic with respect to Kripke bundles over Noetherian frames*, arXiv:2612.45016v1](https://arxiv.org/html/2612.45016v1), “Left on the cutting-room floor”, immediately after Theorem CR.2, proposes the bundle analogue of the non-enumerability result CR.1. We prove that the set of valid formulas of his \(\mathbf{QInt}^{\mathrm{kb}}_{\mathrm{noeth}}\) is lightface \(\Pi^1_2\)-complete under computable many-one reductions; refutability is lightface \(\Sigma^1_2\)-complete. The hardness already uses closed formulas in a fixed finite relational signature, with no equality, individual constants, function symbols or falsum. It also holds with a fixed bound on the number of variable names. The soundness part works for general bundles with relational transitions; completeness of the reduction uses only constant-domain identity-transition bundles. This does not settle whether \(\mathbf{QGrz}\) is a modal companion of \(\mathbf{QInt}\).

## 1. Bundle semantics and the upper bound

A model has a partially ordered set \(W\) of worlds, nonempty fibers \(D_w\), and, for \(w\le v\), a pointwise-total relation \(\rho_{wv}\subseteq D_w\times D_v\). Here total means every \(a\in D_w\) has some \(\rho_{wv}\)-image in \(D_v\). Each \(\rho_{ww}\) is reflexive, and composable transitions are included in \(\rho_{wu}\) when \(w\le v\le u\). A relation symbol's truth on a tuple persists under such transitions when equal source coordinates have equal images. These are the conventions in §7 of the source. We use Noetherian in the source's sense: there is no infinite strictly ascending sequence of worlds.

Implication tests all accessible worlds and all pointwise-transported assignments; universal quantification does so and then varies the quantified variable in the destination fiber. Existential witnesses are in the current fiber. Truth depends only on the free variables: a partial transport of finitely many relevant variables extends to an assignment by totality, and structural induction applies. We do not assume that an arbitrary pointwise transport of an open formula preserves equality of the values of two distinct variable names. Every premise used below is a conjunction of universally closed formulas. Each closed universal formula is persistent directly by its semantics: it tests all worlds above the current one and all values of its first bound variable there, and there are no free variables whose values must be transported. Transitivity of the base gives the same tests, or fewer, at a later world. Thus the whole closed conjunction of premises persists at every accessible world. By using the identity transport at the same world at all quantifiers and at implication, a forced universal Horn clause gives its ordinary pointwise implication for that world's predicate relations.

For the upper bound, code a bundle model as a two-sorted first-order structure with world and object sorts, relation \(\le\), fiber predicate \(D(w,a)\), transition relation \(\rho(w,v,a,b)\), and a world-indexed predicate \(P(w,\bar a)\) for each used symbol. All the bundle axioms other than Noetherianity are first-order; formulate tuple-heredity as an ordinary sentence for each symbol, restricting repeated source coordinates to equal images. There is a finite first-order standard translation of each formula, uniform in its code. For example, for an implication quantify over \(v\ge w\) and over arbitrary pointwise images in \(D_v\) of the free-variable tuple, and require implication of the two translated formulas at \((v,\bar b)\). For a universal quantifier use the same translated transport and quantify the bound object in \(D_v\); for an existential quantifier stay in \(D_w\). Conjunction and disjunction are pointwise.

By downward Löwenheim–Skolem, any countermodel has a countable elementary substructure in this two-sorted expanded language containing the counterexample world and its finite tuple of free-variable values. It is a bundle model, satisfies the same counterexample translation, and its base remains Noetherian, since a strict ascending sequence in the substructure would also be one in the original base. Countable countermodels may therefore be coded by reals, containing separate world and object domains coded by subsets of \(\mathbb N\). Existentially include a real truth table for the finite list of first-order axioms and the counterexample translation (all subformulas and their assignments to coded elements); the Tarski recursion checks are arithmetical uniformly in the input formula. No uniform arithmetical first-order truth predicate is assumed. Noetherianity is one universal real quantifier ruling out a strictly ascending sequence in the coded base. Hence refutability is \(\Sigma^1_2\).

## 2. Universal trees and a register program

Use the relativized Kleene tree normal form: there is a uniformly oracle-decidable family \(T_{e,X}\subseteq\omega^{<\omega}\) of trees such that
\[
  \{e:\exists X\subseteq\mathbb N\ (T_{e,X}\text{ is well founded})\}
  \quad\text{is lightface }\Sigma^1_2\text{-complete}. \tag{2}
\]
Here is one way to make the oracle decision procedure uniform and total even on arbitrary program indices. Index oracle programs by (e). Keep a finite sequence (s) at level (m=|s|) unless program (e), with oracles (X) and the finite function (s), rejects some input (nle m) in at most (m) steps, without querying (s) outside its domain. Evidence of rejection persists on extending (s), so this is a tree; include the empty sequence unconditionally. Its branches are the total functions (f) for which no computation with full oracles (X,f) ever rejects. For any lightface (Sigma^1_2) subset of (mathbb N), write its membership condition as (exists X,orall f,exists n,Q(k,X,f,n)), with (Q) uniformly oracle recursive, by the relativized Kleene normal form. (A Baire-space existential witness can be arithmetically coded by a subset of (mathbb N).) Map (k) to the index (e) for the program that rejects input (n) just when (Q(k,X,f,n)) holds. Every such rejection uses only a finite prefix of (f) and a finite amount of time; thus the tree for (e,X) is well founded precisely when the universal condition on (f) holds. This proves the completeness in (2). For the underlying effective tree normal form see Akihiro Kanamori, [*The Higher Infinite*, §13, Thm. 13.1](https://math.cs.kitami-it.ac.jp/~fuchino/xbooks/The-Higher-Infinite-optimized.pdf#page=181). Choose a computable injective numerical code of finite sequences with root code 0. Write \(E_{e,X}(a,b)\) when \(a,b\) are codes of nodes of this tree and \(b\) is an immediate child of \(a\). This edge relation is uniformly oracle decidable, including the domain checks.

Fix a deterministic oracle register program \(M\) deciding \(E_{e,X}(a,b)\) on input \((e,a,b)\), with finitely many counters and instruction labels. Its instructions are increment, zero-test/conditional decrement, query \(X(i)\) at the value of a counter, and accept/reject. We use the ordinary register-machine simulation of a Turing tape by integer counters (e.g. [Dudenhefner, *Certified Decision Procedures for Two-Counter Machines*, FSCD 2022, §§2–3](https://doi.org/10.4230/LIPIcs.FSCD.2022.16), for a counter-machine model and its simulation power). No two-counter optimality is used. The oracle version follows by keeping a counter for the oracle address: finite-register routines encode two tape stacks as integers, push/pop by multiplication/division with remainder by a fixed base through finite increment/decrement loops, and read the query address from its tape into the query counter before branching on its bit. Thus a fixed oracle Turing machine for \(E_{e,X}\) gives one finite register program for all inputs and \(X\).

## 3. Positive Horn encoding of the program

Use predicates \(Z,S,O_0,O_1,E,P,B\), where \(Z,O_0,O_1,P,B\) are unary and \(S,E\) binary. With \(k\) counters, use one \((2+k)\)-ary predicate \(C_i(a,b;\bar z)\) for each instruction \(i\) of the **fixed** program, retaining its two input node codes \(a,b\) as tags. The semicolon is only typographic. There are no object-language constants. Put
\[
 \begin{split}
 \operatorname{Num}_0(u)&= Z(u),\\
 \operatorname{Num}_{j+1}(u)&=\exists v\,\bigl(S(v,u)\land\operatorname{Num}_j(v)\bigr).
 \end{split}
\]
Use two alternating variable names locally in \(\operatorname{Num}_j\), chosen not to capture the other variables in the containing formula. At ordinary natural-number interpretations these formulas say exactly \(u=j\). In an arbitrary bundle, if \(d_0,d_1,\dots\) is a sequence in one fiber with \(Z(d_0)\) and \(S(d_i,d_{i+1})\), that world forces \(\operatorname{Num}_j(d_j)\), by local witnesses. The sequence is not required to have distinct values.

The computation premises \(\mathrm{Code}_e\) contain \(\forall x\exists y\,S(x,y)\) and \(\forall x(O_0(x)\lor O_1(x))\). The remaining premises are universal closures of the following implications. List the first three registers as the input registers and all other registers as initially zero:
\[
 Z(t)\land \operatorname{Num}_e(u)
 \ \longrightarrow\ C_{\mathrm{start}}(a,b;u,a,b,t,\ldots,t).
\]
In the following rules \(C_i\) abbreviates \(C_i(a,b;\bar z)\) and \(\bar z[j\mapsto v]\) means syntactic replacement of the indicated register variable:
\[
\begin{array}{ll}
\text{increment register }j \text{ and go to }\ell:
 & C_i\land S(z_j,v)\to C_\ell(a,b;\bar z[j\mapsto v]);\\
\text{test zero, then go to }\ell_0:
 & C_i\land Z(z_j)\to C_{\ell_0}(a,b;\bar z);\\
\text{otherwise decrement and go to }\ell_1:
 & C_i\land S(v,z_j)\to C_{\ell_1}(a,b;\bar z[j\mapsto v]);\\
\text{oracle query register }j,\text{ bit }h:
 & C_i\land O_h(z_j)\to C_{\ell_h}(a,b;\bar z)\quad(h=0,1);\\
\text{accept}:
 & C_i\to E(a,b).
\end{array}
\]
There is no rule for rejection. The two displayed test/decrement rows belong to the one conditional instruction. A goto with no change, if used, is just \(C_i\to C_\ell\). The only non-atomic part of the initial rule's antecedent is positive existential successor tracing.

Here is the precise use of \(\mathrm{Code}_e\). At a world forcing it, choose an infinite \(S\)-sequence \(d_j\) from a \(Z\)-point, and a real \(X\) with \(O_{X(j)}(d_j)\) for every \(j\). For each standard pair \(a,b\) with \(E_{e,X}(a,b)\), the world forces \(E(d_a,d_b)\). To verify this, start the simulated configuration using \(\operatorname{Num}_e(d_e)\) and \(Z(d_0)\). Follow the genuine finite accepting computation, interpreting each counter value \(j\) as \(d_j\). Increment and positive decrement use \(S(d_j,d_{j+1})\) or \(S(d_{j-1},d_j)\); true zero tests use \(Z(d_0)\); oracle tests use the chosen atom. The universally closed clauses can be evaluated on these values at the same world. Each step forces the configuration atom for this actual configuration, and the accept rule forces the edge. Additional \(O_h\), \(Z\), \(S\), or \(C_i\) instances, and accidental equalities between some \(d_j\), do not invalidate this positive induction. It does not assert absence of spurious edges in an arbitrary model.

Conversely, on ordinary \(\mathbb N\) with \(Z=\{0\}\), \(S(j,j+1)\), the exact \(X\)-bits, and \(E=E_{e,X}\), interpret \(C_i(a,b;\bar z)\) by configurations reached at instruction \(i\) in the actual deterministic computation for \((e,a,b)\). All the computation premises then hold with their ordinary pointwise meaning. When these interpretations are rigid across a constant-domain identity-transition bundle, the computation premises hold intuitively as well: induction gives the classical truth value for the sublanguage of rigid predicates on such a bundle.

## 4. Turning edges into changes of world

The two universally closed movement principles are
\[
 \begin{split}
 \mathrm{Before}&:\ E(x,y)\land P(y)\to B(x),\\
 \mathrm{Move}&:\ E(x,y)\land P(x)\to
     \bigl((P(y)\to B(y))\to(P(y)\lor B(x))\bigr).
 \end{split}
\]
Define the closed formula
\[
 \theta_e=\bigl(\mathrm{Code}_e\land\mathrm{Before}\land\mathrm{Move}\bigr)
 \ \to\ \forall x\,\bigl((Z(x)\land P(x))\to B(x)\bigr).
\]
This construction is computable in \(e\), over the one fixed signature. The two mutable marks \(P\) and \(B\) generalize the two boundary marks in the source's §8, but allow many alternative edges. In particular, in \(\mathrm{Move}\) the disjunct \(B(x)\) is **inside** the consequent of the inner implication; this matters on branches that diverge.

Call \(a\) a boundary at \(w\) if \(w\Vdash P(a)\) and \(w\nVdash B(a)\). Suppose \(w\) is above a world forcing the three premises, \(a\) is a boundary, and \(w\Vdash E(a,b)\). By \(\mathrm{Before}\), \(w\nVdash P(b)\); in particular \(a\ne b\) as fiber objects. By \(\mathrm{Move}\), the implication \(P(b)\to B(b)\) cannot be forced at \(w\), since neither \(P(b)\) nor \(B(a)\) is forced there. Thus some \(v\ge w\) and \(b'\) with \(b\,\rho_{wv}\,b'\) give \(v\Vdash P(b')\) and \(v\nVdash B(b')\). If \(v=w\), use \(\rho_{ww}\)-reflexivity to keep \(a\) fixed and move \(b\) to \(b'\). Since \(a\ne b\), this respects the equality condition on source tuples. Atomic heredity yields \(w\Vdash E(a,b')\); then \(\mathrm{Before}\) gives \(w\Vdash B(a)\), a contradiction. Hence \(v>w\), and \(b'\) is the next boundary. This is the same-world obstruction from the proof of Rybakov's Proposition 8.4 with different movement premises.

Now suppose \(\theta_e\) is refutable in a Noetherian bundle. Unfolding the implication, universal quantification, and inner implication, and using persistence of closed premises, find \(w_0\) forcing them and a boundary \(d_0\in D_{w_0}\) with \(Z(d_0)\) forced. Build one infinite sequence \(d_0,d_1,\ldots\) within this fiber using \(\forall x\exists y\,S(x,y)\); choose \(X(j)\in\{0,1\}\) with \(O_{X(j)}(d_j)\) forced there. The choice is made once, not on successive worlds.

If \(T_{e,X}\) had an infinite branch with consecutive node codes \(c_0=0,c_1,c_2,\ldots\), we could follow it. At stage \(n\), retain in the current fiber an entire \(S\)-sequence which begins at a \(Z\)-point, carries the original chosen bits for \(X\), and has a boundary at index \(c_n\). The computation argument proves \(E(d_{c_n},d_{c_{n+1}})\). The movement argument gives a strictly later world and a chosen image of \(d_{c_{n+1}}\) which is a boundary. Transport the entire sequence to this later world, using that prescribed image at index \(c_{n+1}\), and selecting one image per **distinct source object** for all other values; if the prescribed source occurs several times, use its one prescribed image at all those occurrences. By totality this is possible, and it respects equality of coordinates, so all \(S,Z,O\) instances in the maintained sequence persist. This proves the induction and gives an infinite strict ascent of worlds, impossible. Thus \(T_{e,X}\) is well founded.

## 5. A countermodel from a well-founded tree

Suppose \(T_{e,X}\) is well founded. Take its nodes as worlds with the prefix order and constant domain \(\mathbb N\) with all identity transitions. There is no infinite strict ascent: a strict extension chain has unbounded finite length and unions to an infinite branch. Use the rigid interpretations of §3 for the computation and oracle symbols. At world \(s\), put \(P(a)\) precisely when \(a\) codes a prefix of \(s\), possibly \(s\) itself. Put \(B(a)\) precisely when \(a\) codes a proper prefix of \(s\). Both are hereditary.

If \(E(a,b)\) and \(P(b)\) hold at a world, \(a\) codes a proper prefix of that world. This verifies \(\mathrm{Before}\) at every world. To verify \(\mathrm{Move}\), it suffices to consider any test world \(s\) with \(E(a,b)\) and \(P(a)\). At every later test world \(t\ge s\), either \(B(a)\) holds, so the consequent of the inner implication holds, or \(a\) codes \(t\) itself. In the latter case the immediate child with code \(b\) is an accessible world witnessing that \(P(b)\to B(b)\) does not hold at \(t\). This verifies the inner implication at \(s\) and hence the full universal movement axiom. At the root the code 0 witnesses \(Z(0)\) and \(P(0)\) but not \(B(0)\); the consequent of \(\theta_e\) fails. Thus \(\theta_e\) is refutable in a Noetherian bundle.

Combining §§4–5 gives
\[
 \theta_e\text{ is refutable in some Noetherian bundle}
 \quad\Longleftrightarrow\quad \exists X\ (T_{e,X}\text{ is well founded}).
\]
By (2) and §1, refutability is \(\Sigma^1_2\)-complete and validity \(\Pi^1_2\)-complete, proving the proposed bundle analogue of CR.1, with the exact complexity. The same completeness bound applies to validity on Noetherian **ordinary** intuitionistic expanding-domain frames and on the constant-domain subclass: the upper bound is still by countable elementary substructures, the forward argument works on the identity-transition subcase, and the constructed reverse witnesses already use constant domains.

## Provenance and limits

Rybakov's existing result that the Noetherian bundle semantics is incomplete for \(\mathbf{QInt}\) is not new here. We explicitly reuse his local strict-ascent observation from §8; the guarded movement across arbitrary countably branching oracle-recursive trees and the reduction give the additional classification. His CR.1 concerns ordinary frames, and the item after CR.2 explicitly leaves the bundle non-enumerability assertion for later work. Targeted searches of current author/preprint references and of bundle non-enumerability and analytical hardness found no earlier proof of this exact classification; repository main checked at 9ef3ffa121d4e63bb821c330df4d53fbab4af971. This is a paper proof for review, not a priority claim.
