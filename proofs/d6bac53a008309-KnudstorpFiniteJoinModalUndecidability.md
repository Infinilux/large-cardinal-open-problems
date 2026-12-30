# Finite and infinite satisfiability for the join modality

**Status:** Complete paper proof, pending independent review.

 This is a finite-model companion to Søren Brinck Knudstorp, [“Diamonds and Dominoes,” JSL, DOI 10.1017/jsl.2026.10256](https://doi.org/10.1017/jsl.2026.10256), especially Theorem 3.7 and §§3–4. The paper already proves undecidability of validity on unrestricted semilattices, and introduces the factor-chain tiling device used here. The new statements concern **finite satisfiability** on the actual finite semilattice frames, including the powerset frames, and its exact recursion-theoretic relationship to unrestricted satisfiability. This is not a solution to the different question in [Knudstorp’s 2022 thesis, §6.5, pp. 96–98](https://eprints.illc.uva.nl/id/eprint/2226/1/MoL-2022-24.text.pdf#page=102) concerning FMP with respect to **all validating relational frames**. Such frames need not themselves be semilattices. The thesis already proves the lack of FMP over actual finite join semilattices (Remark 1.9); the complexity classification and recursive inseparability, not the bare lack of this restricted FMP, are the results here.

## 1. Results and semantics

In the language with ordinary Boolean connectives and one binary modality, interpret
`M,u ⊨ A ◦ B` iff `u=x∨y` for some `x⊨A`, `y⊨B`. Valuations are arbitrary. Join semilattices need not have a bottom or top. Write `[≤]A = ¬(¬A ◦ ⊤)`: this tests `A` at every `v≤u`, since `v≤u` iff `u=v∨u`, and any join operand lies below the result.

**Theorem.** Finite satisfiability is r.e.-complete for (i) all finite join semilattices, (ii) finite powerset frames `(P(U),∪)`, and (iii) finite nonempty-powerset frames `(P(U)∖{∅},∪)` for nonempty finite `U`. In the fixed one-modality signature, the same effective map from a deterministic machine `M` to a formula `φ_M` simultaneously satisfies:

* `φ_M` is satisfiable in a finite join semilattice iff `M` accepts;
* `φ_M` is satisfiable in any join semilattice iff `M` does not reject.

The finite realizations can always be taken in **both** powerset classes, and the positive unrestricted realizations can always be taken in `(P(ω),∪)` or its nonempty version. Consequently finite-satisfiable and unsatisfiable formulas are recursively inseparable; satisfiable-but-not-finitely-satisfiable formulas form a co-r.e.-complete set. Finite-frame validity on each of (i)–(iii) is co-r.e.-complete. The same bounds extend to the full hyperboolean language on finite Boolean algebras, since the reduction uses only the join modality and the other finitary Boolean operations can be evaluated on finite frames. Here “finite-frame validity” quantifies over all valuations of the formula's finitely many variables at all worlds in the indicated finite frames.

## 2. Rectangular computation constraints

We first work with finite tile data: tiles `D`, horizontal and vertical allowed ordered pairs `H,V⊆D²`, and four allowed boundary sets `D_L,D_R,D_T,D_B⊆D`. A rectangle has positive width and height, each a positive integer or `ω`. Indices start at zero. Require the corresponding boundary tile constraint on left and top, and on right or bottom only when that coordinate length is finite. Corners must obey all their applicable constraints.

For completeness, the following standard radius-one computation construction gives exactly the machine decision problems needed. Use a deterministic machine on a one-way infinite tape, starting on blank input with its head at the permanently marked leftmost cell. Transform the machine so that on accepting it sweeps the head back to that cell and stutters there with a designated accepting state, while its designated rejecting state has no update. This is a computable transformation preserving acceptance, rejection, and divergence. A finite configuration alphabet records the tape symbol, the permanent mark when present, and the head state when present. The partial local update `F(l,b,r)` computes the new central letter from a triple: a centrally present head writes and either stays or passes its state to the corresponding neighbour; a central cell not containing the head retains its symbol and receives the state if its adjacent head is moving into it. For triples arising in a well-formed one-head configuration, make the update undefined at a central rejecting head or a central head which would leave the interval through a wall. Unused malformed triples may be left undefined or assigned arbitrary ordinary outputs. A special wall symbol `#` is allowed only in the left and right slots; it is never a central letter or output.

Take tiles `(l,b,r,d)` with `d=F(l,b,r)` defined. Horizontal overlap is `(b,r)=(l',b')`; vertical compatibility is `d=b'`. The left/right sets require `l=#` and `r=#`. The top set requires the initial blank, marked leftmost cell with head in its initial state when `l=#`, and ordinary unmarked blank elsewhere. The bottom set requires the marked accepting head when `l=#`, and puts no requirement elsewhere.

Horizontal overlap and the absence of central walls prohibit every interior wall. Induction on rows gives the actual deterministic computation. In a finite width, a move outside that width gives an undefined update, not a spurious computation. In infinite width there is an actual cell for every natural index. If a bottom row exists its first cell must contain the accepting head. Hence there is a finite rectangle iff the machine accepts: an accepting run fits in a sufficiently large width, including its stuttering last row. And there is some rectangle with lengths at most `ω` iff the machine does not reject: divergence gives its complete `ω×ω` history; a rejecting run cannot reach an allowed finite bottom, and on an infinite height the rejecting row has no tile at the head. The one-way machine model disallows crossing the permanent left boundary.

## 3. The formula

Use two parity labels per axis, denoted `X₀,X₁,Y₀,Y₁`; use two fresh propositional letters per axis and set `X_i=x_i∧¬x_{1−i}` and similarly for `Y_i`, so the two labels on an axis are disjoint. Set `X=X₀∨X₁`, `Y=Y₀∨Y₁`, `G_{ij}=X_i ◦ Y_j`, and `G=X◦Y`. Fresh letters `L,R,T,B` mark first and last states of their respective axes; `s_X,s_Y` mark step factors. For each `t∈D`, let `t!` assert that its fresh tile letter and no other tile letter holds. For a tile set `A`, denote the disjunction of `t!` over `t∈A` by `[A]`, with `[∅]=⊥`. Define `H(t)={t':(t,t')∈H}` and similarly `V(t)`.

The formula says at the designated world:
`(X₀∧L) ◦ (Y₀∧T)`, and `[≤]` of the conjunction of all these clauses:

1. For each `i,j∈{0,1}`,
   `X_i∧¬R → s_X ◦ (X_{1−i}∧¬L)` and
   `Y_j∧¬B → s_Y ◦ (Y_{1−j}∧¬T)`.
2. `G → [D]`, and
   `(X∧L)◦Y → [D_L]`,
   `(X∧R)◦Y → [D_R]`,
   `X◦(Y∧T) → [D_T]`,
   `X◦(Y∧B) → [D_B]`.
3. For every `i,j,t`,
   `G_{ij}∧t! → ¬(s_X ◦ (G_{1−i,j}∧¬[H(t)]))` and
   `G_{ij}∧t! → ¬(s_Y ◦ (G_{i,1−j}∧¬[V(t)]))`.

Quantifiers in this display specify finite conjunctions. Empty tile data causes no exceptional case.

## 4. From an actual semilattice model to a rectangle

At a satisfying world `u`, choose the two starting operands `a₀,b₀`. Unless `a_i` carries `R`, clause 1 gives `a_i=p_i∨a_{i+1}` with `p_i⊨s_X` and `a_{i+1}` of the opposite parity and not carrying `L`. Stop immediately upon `R`; otherwise continue. Construct `b_j` analogously using `B,T,s_Y`. These are strictly decreasing chains: the next operand is below the previous one and opposite parity excludes equality. If the model is finite both stop. Otherwise take finite length when they stop, or enumerate the resulting `ω`-chain. No positive step has an endpoint outside the downset of `u`.

For each index pair take the cell `c_{ij}=a_i∨b_j≤u`. It has a unique tile by clause 2. Marked endpoint operands give all applicable side constraints; start labels do not recur in these chosen chains and the chain stops at its first terminal label. For adjacent horizontal cells, associativity gives `c_{ij}=p_i∨c_{i+1,j}`, and `c_{i+1,j}` satisfies the required opposite-x-parity cell formula. If its tile were disallowed, it would therefore witness the forbidden decomposition of clause 3. Vertical adjacency follows from `b_j=q_j∨b_{j+1}` and commutativity and associativity. It is not necessary to assume all `c_{ij}` distinct, nor that a general model has unique decompositions, since every chosen decomposition is covered by the universal prohibition. The extracted labeling is a valid rectangle.

## 5. From a rectangle to a powerset model

Let the axis lengths be `m,n` with `1≤m,n≤ω`. Use disjoint physical blocks
`U_X={α}∪{a_i:i+1<m}` and `U_Y={β}∪{b_j:j+1<n}` of distinct elements. (For a countably infinite model one may embed the union of these blocks into `ω` and work at their union.) In the powerset frame set
`x_i={α}∪{a_k:i≤k, k+1<m}` and
`y_j={β}∪{b_k:j≤k, k+1<n}`.
Give exactly these points the corresponding exact axis parity; mark the starts and, when present, the last points; label exactly the singleton sets `{a_i}`, `{b_j}` as their axis step factors. Give the tile of coordinate `(i,j)` to exactly `x_i∪y_j`.

The two permanent elements make the axes, step points, and cells separate, and avoid using the empty world. Each point with one x-operand and one y-operand has a unique such pair, obtained by intersecting it with each physical block; therefore it is exactly one cell, with the right parity and side memberships. All nonterminal axis transitions have the required explicit singleton factor. There are no unwanted horizontal decompositions tested by clause 3: if
`x_i∪y_j = {a_k}∪(x_{i'}∪y_{j'})`
with the x parity changed, the y projections give `j'=j`. The x projections give `x_{i'}⊂x_i` (inclusion by union and strictness by parity), and their difference is the singleton `{a_k}`, forcing `i'=i+1` and `k=i`. The same proof works with the axes exchanged. These checks cover all points below the starting world `x₀∪y₀`; other unlabeled points cannot trigger clauses. The construction works unchanged after deleting the empty world. This completes the equivalences.

## 6. Complexity and scope

Finite model enumeration is effective in each of the three stated finite classes, including enumeration of the valuations for just the variables in the input formula. The finite equivalence gives r.e.-hardness. For arbitrary join semilattices the ordinary first-order translation (a binary function with associativity, commutativity and idempotence, and unary predicates for the letters) shows unsatisfiability is r.e. by first-order completeness. Thus satisfiable-but-not-finitely-satisfiable is co-r.e.; on our formulas it is exactly divergence, so it is co-r.e.-complete. If a total algorithm separated finite-satisfiable formulas from all unsatisfiable formulas, composing it with `M↦φ_M` would give a recursive set containing all accepting machines and no rejecting machines. Precisely, use the disjoint sets of program indices whose blank-input partial computation terminates with output 1 and output 0, respectively; compile these outcomes to accept and reject. By the recursion theorem a program knows its own index, tests the putative separator on that index, and returns 0 when the separator says yes and 1 otherwise. Both possible outputs contradict separation.

The negative statement also applies to any intermediate finite class containing either of the two finite powerset families and contained in finite join semilattices, by the same reduction; the r.e. upper bound for such an arbitrary class requires an effective enumeration or some independent argument. The result does not settle the unary Medvedev logic problem: Knudstorp’s §3.3 identifies `A◦⊤` with its unary modality, but the proof genuinely uses binary `◦`. Nor does it claim a characterization of all finite frames validating unrestricted semilattice modal logic.


## 7. A fixed finite propositional alphabet

The reductions can even use one fixed finite set of variables. Fix a deterministic universal machine, with fixed tape alphabet and local transition table as above, that reads a finite binary program/input word on cells 1 through k and has its ordinary marked start cell 0. The fixed top-side clause now only requires the start head on the marked leftmost cell and non-head, unmarked letters elsewhere. All tile variables and other labels are fixed; the finite input determines just the following extra pointed formula.

For a desired word, use one fresh letter `Tail`. Globally require each `G_{i0}∧Tail` to have ordinary blank central letter and forbid a decomposition `s_X ◦ (G_{1−i,0}∧¬Tail)`. Define `I_{k+1}=Tail`. For `i=k,k−1,…,0` define `I_i` as the conjunction of:
* the disjunction of tile labels whose central letter is the desired initial letter at position `i` (the fixed marked start letter for 0);
* `¬((X∧R)◦Y)`;
* `¬(s_X ◦ (G_{1−(i mod 2),0}∧¬I_{i+1}))`.

Conjoin `I_0` to the pointed formula of §3. The distinguished world is exactly the initial chosen cell, since it was the join of the two first operands. The second conjunct prevents that chosen x-chain from stopping before position `k+1`; the last conjunct propagates the tests along the actual first row by the same decomposition as in §4. From `k+1` onward the `Tail` rule enforces blanks on all remaining cells of that row. Conversely, in the powerset construction mark exactly the top cells at positions at least `k+1` with `Tail`; the genuine-successor calculation of §5 verifies the extra clauses and all nested tests by backwards induction. For finite accepting computations, choose width at least `k+2`. The number of additional formula symbols is linear in the input word length because each `I_{i+1}` occurs only once in `I_i`.
