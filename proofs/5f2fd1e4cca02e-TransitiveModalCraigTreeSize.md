# Singly exponential tree-size Craig interpolation for K4, S4, GL, and Grz

**Paper proof for review. Theorem.** Let \(L\in\{\mathsf{K4},\mathsf{S4},\mathsf{GL},\mathsf{Grz}\}\), and let \(n\) be the number of distinct subformulas in the input implication \(\varphi\to\psi\). If \(L\vdash\varphi\to\psi\), there exists a Craig interpolant whose **tree** has \(2^{O(n^3)}\) nodes. In particular, this is a single-exponential bound \(2^{\mathrm{poly}(n)}\) even in the input DAG-size. We do not assert the sharper \(2^{O(n)}\) estimate.

This addresses the tree-representation question at the end of Section 7 of [ten Cate–Kuijer–Wolter, *The Size of Interpolants in Modal Logics*, LICS 2026](https://doi.org/10.4230/LIPIcs.LICS.2026.26). The question there concerns Craig interpolants, not uniform interpolants. The proof uses a polynomial branch-height normalization of cut-free proofs, before applying a local Maehara construction that counts actual occurrences.

## 1. Analytic sequent calculus with tagged sets

Use classical multiple-succedent sequents with the propositional basis \(\bot,\neg,\wedge,\to\). Other usual connectives can be translated with a constant-size construction per distinct input connective; thus this does not alter the \(O(n)\) bound on distinct subformulas. The tags \(1,2\) record the two parts of a Maehara partition. A sequent is given by four finite sets, written
\[
            \Gamma_1;\Gamma_2\ \Longrightarrow\ \Delta_1;\Delta_2.
\]
A formula may occur with both tags on either side. Tags have no effect on validity. The initial sequents are the ordinary identity and left-\(\bot\) sequents, independently of the tags involved.

Backwards propositional steps are **cumulative**: retain all of the conclusion in every premise, and add the signed subformula or subformulas of the standard classical rule, marked with the tag of its principal formula. For example, left implication has two premises adding its antecedent to the right and its consequent to the left, respectively. In \(\mathsf{S4}\) and \(\mathsf{Grz}\), also allow cumulative left T: add \(A\) on the left with the tag of a left \(\Box A\).

For any modal step let \(B\) denote the set of **all tagged left boxed formulas** of the conclusion, and \(B^{-}\) the corresponding set of their contents with the same tags. A right principal \(\Box A\) of tag \(j\) gives a premise with succedent consisting only of \(A\) of tag \(j\). The left premise is as follows, where \([C]_j\) denotes \(C\) with tag \(j\).

| Logic | Left side of the modal premise |
|---|---|
| \(\mathsf{K4}\) | \(B\cup B^{-}\) |
| \(\mathsf{S4}\) | \(B\) |
| \(\mathsf{GL}\) | \(B\cup B^{-}\cup\{[\Box A]_j\}\) |
| \(\mathsf{Grz}\) | \(B\cup\{[\Box(A\to\Box A)]_j\}\) |

The modal rule's conclusion contains \(B\) and the right principal, and may have other side formulas. In \(\mathsf{S4}\) we use precisely the standard box-right rule with only boxed antecedents and a separate T-left rule. For the \(\mathsf{GL}\) and \(\mathsf{Grz}\) rules before cumulation and the addition of side contexts, see the displayed \(\mathrm{GLR}\) and \(\mathrm{GRZa}/\mathrm{GRZc}\) rules in [Goré–Ramanayake, *Cut-elimination for Weak Grzegorczyk Logic Go*, §4](https://doi.org/10.1007/s11225-012-9432-9), which also gives primary references for cut elimination in the traditional systems. The \(\mathsf{K4}\) rule before cumulation is the usual transitivity rule of [Andrikonis, *Sequent calculus for modal logic K4*, §1](https://www.zurnalai.vu.lt/LMR/lt/article/download/17971/17132/30278).

For clarity, the tagged-set formulation and the requirement to carry every left box do not strengthen the proof-theoretic assumptions:

* **Weakening is admissible.** Induct on the proof. For a propositional step or T-left, pass the additional tagged context to both the conclusion and all premises. For a modal step, every additional left box is added to its premise; in \(\mathsf{K4}\) and \(\mathsf{GL}\) also add its unboxed content. The principal retains its tag and the remaining additional formulas are side contexts. The induction hypothesis applies to the premise in every case. This does not require any standalone weakening nodes.
* From an ordinary cut-free proof with weakening and contraction, propagate the root tags backwards: parallel context occurrences retain their tags, copies made by contraction have the original tag, and components or auxiliary formulas receive the principal's tag. Inductively, turn each ordinary premise proof into a proof over tagged sets. When the ordinary propositional or T-left step discarded the principal or other context, weaken its premise proof by the missing tagged formulas of the cumulative premise. Any differing occurrences of the same signed formula with the same tag are merged. An ordinary modal step using only a subset of the left boxes is simulated by weakening its premise by any remaining required boxes and their contents when relevant. This gives the displayed rules' cut-free proof, including the full boxed context condition.
* Alternatively, for \(\mathsf{K4}\) and \(\mathsf{S4}\) completeness of these exact set rules follows directly. Starting with an underivable tagged sequent, choose an underivable premise at every available cumulative propositional/T-left step until saturated; every chosen step adds a signed formula from the finite subformula closure, so one can require it to change the set. For each right \(\Box A\), the displayed modal premise is underivable and supplies a saturated successor state with \(A\) on the right. Use these steps as edges in the tree of successor states and take their transitive closure, reflexive also for \(\mathsf{S4}\). Interpret an atom at a state exactly when it occurs on the left. All left boxes persist along edges; their contents occur at every direct successor in the \(\mathsf{K4}\) case and at every state retaining the box by T-left in the \(\mathsf{S4}\) case. Right boxes have their direct witnesses. The propositional saturation clauses and formula induction now make every left formula true and every right one false at each state. The resulting countermodel belongs to the required frame class.

## 2. A polynomial branch-height bound

For \(\mathsf{K4},\mathsf{S4},\mathsf{GL}\) all underlying formulas occurring backwards are subformulas of the input. For \(\mathsf{Grz}\), add \(A\to\Box A\) and \(\Box(A\to\Box A)\) to the repertoire for each input boxed subformula \(\Box A\). This repertoire is closed under all backwards steps. Indeed, a guard not already among original subformulas is introduced only on the left, and T-left puts its possibly new implication content on the left as well. Decomposing this implication on the left adds only the original subformulas \(A\) on the right or \(\Box A\) on the left. No new right boxed principal can arise. If an auxiliary already is an original subformula the same bound is automatic. In every case the underlying repertoire \(F\) has size \(O(n)\).

Among proofs in the displayed system of the end sequent (with its specified tags), choose one with the fewest nodes. No sequent repeats on a branch, since replacing the earlier subtree by the later subtree with the identical conclusion would strictly reduce the node count. In each interval between modal steps, every backwards step strictly adds a signed tagged formula. So each such interval has length at most \(4|F|\), irrespective of the order in which cumulative propositional or T-left rules were chosen. In particular, T-left cannot repeatedly reintroduce a previously processed formula and cause an unbounded phase.

The left tagged boxed set is nondecreasing on a backwards branch, both for cumulative steps and for all four modal rules. It changes strictly at most \(2|F|\) times. For a fixed left tagged boxed set \(B\), a modal premise is determined solely by \(B\) and the tagged principal \(\Box A\). There are at most \(2|F|\) such principals. Any repetition would repeat the entire premise sequent on the branch, which is excluded by the minimality of the proof. Thus every branch contains at most \((2|F|+1)2|F|\) modal steps. The height is \(O(n^3)\) and the branching degree is at most two. In particular the proof itself has at most \(2^{O(n^3)}\) nodes. No proof sharing is used in this conclusion.

## 3. Extraction of a Maehara interpolant

For every tagged sequent in this proof we extract \(I\) with the following properties (sequents here mean validity, or equivalently derivability in the logic):
\[
       \Gamma_1\Longrightarrow\Delta_1,I,\qquad
       I,\Gamma_2\Longrightarrow\Delta_2,
 \tag{1}
\]
and every variable of \(I\) occurs both in the entire part of tag \(1\) and in the entire part of tag \(2\). Treating the derivability assertions in (1) in the original sound sequent calculi allows ordinary weakening and contraction.

For an identity axiom, if its two matching occurrences are both in part \(1\) take \(\bot\), if both in part \(2\) take \(\top\), and if they cross use the identity formula itself (left part \(1\), right part \(2\)) or its negation (the other orientation). Left-\(\bot\) axioms use \(\bot\) or \(\top\) according to the tag of that occurrence. The one-premise classical rules and T-left retain the premise interpolant: apply the ordinary corresponding rule to the side of (1) carrying the principal and contract the retained principal if necessary. For a two-premise classical rule, combine the premise interpolants by disjunction when the principal has tag \(1\) and by conjunction when it has tag \(2\). For example, in right conjunction with principal in part \(1\), weaken the two part-1 succedents to use the disjunction of the interpolants and apply right conjunction; part \(2\) uses left disjunction. For a principal in part \(2\) instead, the part-1 succedents combine by right conjunction, and their conjunction on the left in part \(2\) supplies the two premises of the original rule. The same derivations with the principal's required sequent sides give left implication. Since all added component formulas carry the principal's tag, no new common variable is introduced.

It remains to check the modalities, including their dependence on the guard formula. First suppose the principal \(\Box A\) has tag \(2\). Split the full boxed context \(B\) into \(B_1,B_2\), and adopt their respective modal-premise left additions from the table. The antecedent guards \(\Box A\) for \(\mathsf{GL}\) and \(\Box(A\to\Box A)\) for \(\mathsf{Grz}\) are in part \(2\). The premise interpolant \(I\) gives
\[
 \begin{array}{ll}
  B_1,U_1\Longrightarrow I, &
  I,B_2,U_2,C(A)\Longrightarrow A ,
 \end{array}
\]
where \(U_i=B_i^{-}\) for \(\mathsf{K4},\mathsf{GL}\) and is empty otherwise, and \(C\) is the stated guard or empty in the other logics. The conclusion interpolant is \(\Box I\):

* For the part-1 sequent, apply the same modal right rule with principal \(\Box I\) and modal context \(B_1\). Add the guard \(\Box I\) or \(\Box(I\to\Box I)\), respectively, to the given premise by weakening if the rule requires it.
* For the part-2 sequent, use \(B_2\cup\{\Box I\}\) as the boxed context and right principal \(\Box A\). In \(\mathsf{K4},\mathsf{GL}\), its premise requires both \(I\) and \(\Box I\); use the displayed part-2 sequent and weaken by \(\Box I\). In \(\mathsf{S4},\mathsf{Grz}\), replace the displayed left \(I\) by \(\Box I\) using T-left. The original \(C(A)\) remains in the premise whenever required.

Restore the two parts' nonmodal side contexts by weakening. The new box does not introduce a variable, and the guard's variables were already present in the principal with the same tag. For a principal of tag \(1\), swap the two parts: the input interpolant for the swapped premise is \(\neg I\) by classical negation, the preceding construction boxes it, and swapping back negates it. The resulting output is \(\neg\Box\neg I\). These are constant-size operators on the one premise interpolant.

In these extractions each premise interpolant occurs **once** in the formula constructed at its parent. At a leaf the identity formula, if used, can contribute its tree size (not merely its DAG size). Each leaf formula belongs to \(F\); an input formula with \(n\) distinct subformulas has tree size at most \(2^{O(n)}\) by unfolding its binary DAG in topological order, and the finitely many auxiliary guard shapes have the same bound. All other local operations add only a constant number of formula nodes per proof node. The extracted tree therefore has at most \(2^{O(n^3)}\) nodes, even without sharing identical subtrees. Applying (1) at the root partition \(\varphi;\varnothing\Longrightarrow\varnothing;\psi\) gives exactly the claimed Craig interpolant.
