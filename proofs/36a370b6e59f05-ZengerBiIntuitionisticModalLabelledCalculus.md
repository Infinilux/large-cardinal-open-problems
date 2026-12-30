# Analytic labelled calculi for the six expanding bi-intuitionistic modal logics

**Status:** Complete paper proof, pending independent review.

Lukas Zenger, [*Intuitionistic Dynamic Logic*](https://arxiv.org/html/2607.13528v1#S6.SS9), §6.9, Question 8, asks for a “nice” proof theory for the six bi-intuitionistic modal logics studied in Chapter 6, explicitly suggesting labelled or nested sequents. The answer below is in the labelled sense: one uniform finite list of schemes, finite cut-free completeness, a direct fair-saturation countermodel construction, and an explicit syntactic cut-admissibility proof. It makes no claim about a label-free nested calculus, intrinsic termination of fair saturation, complexity Question 7, or temporal fixed points. The underlying six semantics and their Hilbert axiomatizations and finite model property are prior work: Zenger, §§6.1–6.9, and Fernández-Duque–McLean–Zenger, [*A Family of Decidable Bi-intuitionistic Modal Logics*](https://proceedings.kr.org/2023/26/kr2023-0026-fernandez-duque-et-al.pdf), KR 2023.

## 1. Frames, constraints and rule convention

A model consists of a nonempty partially ordered set `(W,≤)`, an upward-closed valuation of each propositional letter, and a binary relation `R` satisfying the following two conditions (Zenger Definition 2.34):
* **Forth-up:** `x≤x′, xRy ⇒ ∃y′ (x′Ry′ and y≤y′)`.
* **Forth-down:** `x′≤x, xRy ⇒ ∃y′ (x′Ry′ and y′≤y)`.

Exactly as in Definition 6.7, the choices on `R` are:

| Logic | Extra condition on `R` |
|---|---|
| `biM_K` | none |
| `biM_KD` | serial |
| `biM_KT` | reflexive |
| `biM_K4` | transitive |
| `biM_KD4` | serial and transitive |
| `biM_S4` | reflexive and transitive |

For `A→B`, all `y≥x` must satisfy `A` only if they satisfy `B`. Denote co-implication by `A≺B`: it holds at `x` iff some `y≤x` satisfies `A` and falsifies `B`. The box requires truth at every `R`-successor, and the diamond asks for truth at some `R`-successor, exactly as in Definition 6.4 for the two-confluence class. They are not related by any classical negation rule; neither is an inverse-edge modality. The downward quantification of co-implication runs along the reverse of the intuitionistic order, not along `R`. Despite our signed presentation, this is not classical propositional negation in the object language. The signs mean the positive and negative semantic tests of the same object formula.

A cumulative refutation sequent `C` comprises a finite nonempty set of active labels, a finite set of relation atoms `x≤y,xRy`, and finite sets of signed labelled formulas `+A(x), −A(x)`. A realization assigns worlds to the labels (labels need not denote different worlds), satisfies the relation atoms, makes all positive formulas true and all negative ones false. A derivation refutes all realizations. The following is a backward rule convention: from `C` construct its premises by **adding** the displayed constraints to `C`; semicolon-separated alternatives give separate premises, all of which must be proved. A rule asking for a fresh label adds it to the active set. All nonfresh labels must be active. All undisplayed contexts are retained. In a derivation, premises are above the conclusion `C`. The initial sequents contain `+p(x),−p(x)` for a propositional letter, `+⊥(x)`, or `−⊤(x)`; `⊤` can equally be treated as a definitional abbreviation. No starters for the noncontradictory signs of the constants are needed.

## 2. Rules

The bracket in the middle column lists the data required in `C` in addition to the first column.

| Signed formula in conclusion | Guard or fresh label | Addition(s) to premise(s) |
|---|---|---|
| `+(A∧B)(x)` | | `+A(x),+B(x)` |
| `−(A∧B)(x)` | | `−A(x)` ; `−B(x)` |
| `+(A∨B)(x)` | | `+A(x)` ; `+B(x)` |
| `−(A∨B)(x)` | | `−A(x),−B(x)` |
| `+(A→B)(x)` | `x≤y` | `−A(y)` ; `+B(y)` |
| `−(A→B)(x)` | fresh `y` | `x≤y,+A(y),−B(y)` |
| `+(A≺B)(x)` | fresh `y` | `y≤x,+A(y),−B(y)` |
| `−(A≺B)(x)` | `y≤x` | `−A(y)` ; `+B(y)` |
| `+□A(x)` | `xRy` | `+A(y)` |
| `−□A(x)` | fresh `y` | `xRy,−A(y)` |
| `+◇A(x)` | fresh `y` | `xRy,+A(y)` |
| `−◇A(x)` | `xRy` | `−A(y)` |

The following structural rules each have one premise. Again, a line “data ⇒ additions” requires the data in the conclusion and adds the listed constraints above it.

| Rule | Data ⇒ additions |
|---|---|
| Order reflexivity | active `x` ⇒ `x≤x` |
| Order transitivity | `x≤y,y≤z` ⇒ `x≤z` |
| Upward persistence | `+p(x),x≤y` ⇒ `+p(y)` (letters only) |
| Forth-up | `x≤x′,xRy` ⇒ `x′Ry′,y≤y′` (fresh `y′`) |
| Forth-down | `x′≤x,xRy` ⇒ `x′Ry′,y′≤y` (fresh `y′`) |
| Source congruence | `x≤x′,x′≤x,xRy` ⇒ `x′Ry` |
| Target congruence | `y≤y′,y′≤y,xRy` ⇒ `xRy′` |
| Modal seriality, if selected | active `x` ⇒ `xRy` (fresh `y`) |
| Modal reflexivity, if selected | active `x` ⇒ `xRx` |
| Modal transitivity, if selected | `xRy,yRz` ⇒ `xRz` |

The two congruence rules are sound because mutual order in a poset means equality of the denoted worlds. They avoid silently asserting that transitivity of an arbitrary relation is inherited by an existential quotient of a preorder. For the S4 choice seriality is automatic; adding its rule redundantly changes nothing.

## 3. Soundness and analytic completeness

Each initial sequent lacks a realization. Every realizing assignment of a rule's conclusion extends to a realization of a premise: branching is justified by the indicated Boolean condition at the chosen world; fresh labels are genuine semantic witnesses; and the structural table holds in the specified frame class. Thus finite derivability is sound.

For completeness begin with an underivable finite sequent. Extend it by ordinary fair saturation, always following one underivable premise: if every premise of an enabled rule were derivable, so would be its conclusion. Use a fixed enumeration of finite rule triggers (principal sign and old labels, and old guard/structural atoms). Only mark triggers already processed; when a trigger first becomes enabled it will eventually be handled. For existential rules the trigger does not include the fresh label; choose the least unused label when applying the rule and mark the trigger afterward. One can at stage `n` visit the first `n` currently enabled unprocessed triggers among the first `n` entries in the fixed enumeration. There are countably many labels available, the formula stock is the finite subformula closure of the input, and all additions persist. If saturation stops, use that finite branch, otherwise take the increasing union `C∞`. It contains no initial conflict, since a finite conflict would occur at some underivable stage.

On the active labels in this union, the recorded `≤` is reflexive and transitive. Set `x∼y` iff both `x≤y` and `y≤x`; quotient by `∼`. Both the recorded order and the recorded `R` are independent of representatives: transitivity gives this for the order, and the two congruence rules give it for `R`. The quotient order is antisymmetric by construction. For either quotient forth condition choose representatives `x,x′,y` of the three class parameters. The corresponding order and `R` atoms hold on those very representatives, so the applicable saturation rule gives a label `y′` whose class witnesses the condition. Seriality and reflexivity descend by the rules for the label representing each world. Two consecutive quotient `R` edges can be represented with the same middle label, again by congruence, so the transitivity rule applies literally.

Declare `p` true at `[x]` exactly if `+p(x)` is recorded. Persistence makes this representative-independent and upward closed. Initial conflict exclusion makes every recorded `−p(x)` false. By induction on formula length, every positive signed formula in the branch holds at its label class and every negative one fails there. The positive universal tests (implication, box) and negative universal tests (co-implication, diamond) have been processed for every matching recorded edge, including any edge added later. In the two rules that branch on an implication-type test the selected alternative suffices. Opposite signs have the required fresh witnesses; conjunction and disjunction give the four local cases in the table. For the universal step an edge in the quotient is an edge for the displayed principal label and some representative of its target, by the representative-independence just proved. This yields a countable realizing model of the input, proving completeness. In particular `{−A(x)}` is derivable precisely when `A` is valid. For any finite local assumptions use their positive signs at the same label; for arbitrary local assumptions, strong completeness in the ordinary finite-premise sense follows from first-order compactness applied to the usual satisfaction translation and the displayed frame conditions. 

Moreover, the complete finitely branching fair search tree for a valid sequent has no infinite branch (any such branch would yield the same kind of realizing model), and no open saturated terminal node. König's lemma then makes it a finite proof. This does not supply finite stopping on invalid input.

Every proof is analytic in the object language: new signed object formulas are proper subformulas, except that persistence moves a letter already present. None of the structural rules introduces an object formula of its own.

## 4. Syntactic cut admissibility

We prove admissibility of
`C,+A(x)   C,−A(x) / C`.
Semantically the rule is immediately admissible: any realization of `C` realizes one of the two signed premises, so if both premises are cut-free derivable, soundness rules out a realization of `C`, and cut-free completeness gives a derivation of it. Here is a separate syntactic reduction.

In the cut-free system, label substitution (even noninjective) and addition of arbitrary ambient constraints or active labels are height-preserving. Prove these by induction on the derivation, first renaming each rule's eigenlabel to avoid the new ambient labels and the images of the other labels at that rule. All nonfresh tests are preserved under an arbitrary label map, and sequents are sets, so coincidences and contraction require no further rules. Initial sequents remain initial. Thus it suffices to prove the shared-context cut stated above; the general two-context form follows by weakening each premise to the context union.

Take cut-free derivations of the two premises and induct lexicographically on the pair
`(size of A, sum of premise derivation heights)`.
If a cut sign is already present in `C`, one premise is the conclusion. If one derivation is initial, either its conflict is in `C` or the other cut sign is already present in `C` (the initial atomic pair case). A contradictory constant sign cannot give an exception: if it is the cut sign, the other sign has no rule introducing it as principal, so commute on that other side as below; if both sides are initial without a conflict in `C`, their constant cut signs would both have to be contradictory, which never holds.

**Nonprincipal case.** If a derivation's last rule does not use the cut sign as principal, its trigger belongs to `C`. Rename any eigenlabel so that it is fresh also for the opposite derivation where necessary. For each premise, weaken the opposite derivation by that premise's added constraints and use the induction on the smaller height sum; the nonprincipal derivation was replaced by a strict subtree. Reapply the last rule to the cut-free premises so obtained. Structural rules other than persistence only use relations/active labels, hence are always nonprincipal for this cut. Persistence can be principal on the positive side only when cutting a letter. It cannot be principal on the negative side; an initial derivation was already treated.

**Both logical rules principal.** First ignore any witness substitution. For each last-rule premise, remove the *inherited* cut sign by cutting that strict subtree against the opposite **whole** derivation weakened by the premise's additions. The same-rank induction has smaller height sum, yielding a cut-free derivation of `C` with those additions alone. Apply this on both sides. For a modal or order-guarded principal pair, the universal rule on one side used an old matching edge already in `C`. On the existential side, before applying this height reduction, substitute the universal rule's tested label for the fresh witness in its strict subtree. This turns its added edge into the already present guard in `C`, and the premise height does not increase. The preceding height argument therefore gives expansions on both sides with only the signed immediate operands added at the same tested label.

What remains is one of the following patterns, with signs possibly swapped and with a common label in each row:

| Principal pair | Available cut-free expansions of `C` | Reduction |
|---|---|---|
| `∧` | `+A,+B` and the separate `−A`, `−B` expansions | weaken `−A` by `+B`, cut on `A`, then cut on `B` |
| `∨` | `−A,−B` and the separate `+A`, `+B` expansions | dual of the previous row |
| `→` or `≺` | `+A,−B` and separate `−A`, `+B` expansions | weaken `−A` by `−B`, cut on `A`, then cut on `B` |
| `□` or `◇` | `+A` and `−A` expansions | cut on `A` |

All these residual cuts have strictly smaller formula size. If the ambient context already contains a residual sign, the induction applies with its trivial-case convention. There is no pair of logical rules both principal on an atom or constant. This covers all rules, completing the lexicographic induction. A derivation with finitely many cuts is made cut-free by treating its cuts from the premises down.

## 5. Context and scope

Labelled sequents, analytic signed decompositions, and the conversion of positive relational clauses to fresh-witness rules follow the general methodology of Negri and of Pinto–Uustalu's [cut-free labelled calculus for propositional BiInt](https://cs.ioc.ee/~tarmo/papers/pinto-uustalu-tableaux09.pdf). Related cut elimination by Goré–Postniece–Tiu, [*Cut-elimination and Proof Search for Bi-Intuitionistic Tense Logic*](https://users.cecs.anu.edu.au/~tiu/papers/biinttense.pdf), concerns a bi-intuitionistic tense calculus with different modality structure; Stell–Schmidt–Rydeheard, [*A bi-intuitionistic modal logic: Foundations and automation*](https://doi.org/10.1016/j.jlamp.2015.11.003), concerns stable tense semantics. The exact calculus above handles both required forth conditions for the Chapter 6 logics, including their transitive instances, with the same proof. It establishes the finite analytic labelled proof-theoretic result called for by Question 8, not the stronger existence of a terminating cut-free nested calculus or a new time complexity bound.
