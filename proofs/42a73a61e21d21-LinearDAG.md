# Linear, not quadratic, DAG complexity of Σ-chain reset-automata pastification

**Candidate solution to Borelli–Bresolin–Geatti–Montanari–Zavatteri, *The Σ-Chain Product: A Succinct Model of Automata (De)Composition*, TIME 2026, [DOI 10.4230/OASIcs.TIME.2026.3](https://doi.org/10.4230/OASIcs.TIME.2026.3), §6; [extended arXiv:2607.16884v1, §5.4 and §6](https://arxiv.org/html/2607.16884v1#S6).** The source gives a quadratic DAG upper bound for translating a Σ-chain of reset automata into an equivalent pure-past LTL formula, and explicitly asks if it is tight. The answer is no: the worst-case bound in terms of the compact Σ-chain input size is linear. We use the source's formula semantics (nonempty finite traces, evaluation at the last position) and input size measure.

A chain C=[A₁,…,A_n] has component state sets Q_i, initial states q_i^0 and acceptance sets F_i. Its global input alphabet is Σ=2^AP for a finite set AP. The first component's input alphabet is Σ₁=Σ; for i>1 it is Σ_i=Σ×Q_{i−1}, where the second coordinate is the preceding component's state **before** the current input letter. Every local input acts either as the identity or as a constant reset. The connected initial and accepting tuples are the Cartesian products prescribed in the source. The size |C| is Σ_i |Q_i||Σ_i|, the total size of the local complete transition tables. Formula DAG size |φ|_d counts syntactically distinct subformulas.

**Theorem.** There is a ppLTL sentence φ with L(φ)=L(C) minus the empty word and |φ|_d=O(|C|) with an absolute constant. No asymptotically smaller universal bound in |C| is possible, even when AP consists of one proposition.

## 1. Shared translation

First build a formula A_a testing each valuation a∈Σ. Order AP and share the conjunction tests for every binary prefix of a valuation; the prefix tree has fewer than 2|Σ| nodes. Including the positive/negative literals, all these tests together require O(|Σ|) distinct subformulas, rather than O(|Σ||AP|) when built independently. For empty AP use the source's truth constant convention.

Induct on component i, defining formula Ψ_{i,q} that holds at a position iff component i is in state q after reading the prefix through that position. Use the source's strong yesterday Y and weak yesterday Z: at the first position Y is false and Z true, and otherwise each tests the previous position. Define tests for a local input letter:
    P_{1,a}=A_a,
    P_{i,(a,r)}=A_a ∧ Y Ψ_{i−1,r}, if r≠q_{i−1}^0,
    P_{i,(a,r)}=A_a ∧ Z Ψ_{i−1,r}, if r=q_{i−1}^0.
By the induction hypothesis and the initialization of yesterday, these tests identify exactly the letter presented to component i.

Partition its input alphabet into E_i, the letters acting as identity, and R_{i,q}, the remaining (nonidentity) constant resets to q, for each q∈Q_i. In the one-state case identity is also a constant reset, so assign it to E_i and put all R empty; this makes the partition disjoint and exhaustive even then. Define
    I_i=∨_{a∈E_i}P_{i,a},    B_{i,q}=∨_{a∈R_{i,q}}P_{i,a}.
Use false for an empty disjunction. Put
    Ψ_{i,q}=( I_i S B_{i,q} )                              if q≠q_i^0,
    Ψ_{i,q}=( I_i S B_{i,q} ) ∨ ( false T I_i )           if q=q_i^0.
Here S is since, including a witness at the current position; false T I_i is the historically-I_i formula by the standard dual operator T. The first term says there is a reset to q at some prefix position, and all later positions through the current one are identity actions. The second says every action so far is identity, which keeps the initial state. Since local letters form the indicated partition, these are exactly all ways of being in q, proving the component induction for all nonempty prefixes. No circular definition occurs because current component input tests reference only the preceding component.

The desired language is expressed by φ=∧_i ∨_{q∈F_i} Ψ_{i,q}. This uses only permitted ppLTL operations and literal negation; the truth/false constants can be written as p∨¬p and p∧¬p when AP is nonempty.

## 2. Count of distinct subformulas

Each P_{i,a} creates only a constant number of new nodes with pointers to already built A and Ψ subformulas, even if yesterday formulas are not shared among different inputs. The disjoint partition of Σ_i means all of I_i and B_{i,q} collectively can be built with O(|Σ_i|+|Q_i|) new Boolean nodes, using binary disjunctions, since each tested input appears in exactly one group. Each state creates O(1) new temporal/Boolean nodes. The final conjunction and disjunctions create at most O(n+Σ_i |Q_i|) nodes. Old formulas are shared as syntactically identical subformulas and are never charged a second time. Therefore the total is
    O(|Σ|+Σ_i (|Σ_i|+|Q_i|))=O(Σ_i |Σ_i||Q_i|)=O(|C|).
This avoids expanding the chain to a full cascade (which can have exponentially larger local transition tables) and avoids the repeated charging of old formula sets in the extended paper's counting recurrence.

## 3. Matching lower bound

Fix AP={p}, so |Σ|=2. For h≥1, the language L_h=Σ^hΣ* is recognized by a chain of h two-state reset components as in source Proposition 5.1: initial state 0; the first component resets to 1 on every letter; each subsequent component resets to the previous state r of the preceding component on input (a,r). Accept state 1 in each component. After m letters component i is 1 iff m≥i, seen by induction, so this indeed gives L_h. The exact table size is |Σ|(4h−2)=Θ(h).

For any ppLTL formula ψ let d(ψ) be the largest number of Y or Z operators on a syntactic path from its root to an atom or constant. Fix any single letter a∈Σ. The last-position value of ψ on a^m for m≥1 is constant once m≥d(ψ)+1. This follows by structural induction. Literals are constant; Boolean operations take the maximum stabilization threshold. Yesterday shifts length by one, adding one to the bound. For S the truth value at length m obeys s_m=b_m∨(a_m∧s_{m−1}), with initial value b₁; once both operand values are constant, the recurrence is either a constant map or copies the preceding truth value, and therefore stabilizes by the same threshold. For T the dual recurrence t_m=b_m∧(a_m∨t_{m−1}) gives the same result. Thus neither temporal operation increases the threshold beyond those of its operands.

Any formula defining L_h on nonempty words, with h≥2, changes from false to true between a^{h−1} and a^h. Hence d(ψ)≥h−1. A syntactic path containing h−1 nested yesterday operators contains at least h distinct subformulas (a proper subformula is syntactically smaller than its parent), so |ψ|_d≥h. Together with the size of C_h this gives Ω(|C_h|) and proves the worst-case lower bound (h=1 is trivial). This is a bound on compact table size; we do not claim tighter general bounds as a function only of height or width.

## Attribution and scope

The classical last-reset state test and the linear DAG bound for explicitly given cascades are existing methods: see Maler–Pnueli and Borelli–Geatti–Montali–Montanari, *On Cascades of Reset Automata*, STACS 2025 ([DOI](https://doi.org/10.4230/LIPIcs.STACS.2025.20)), and the source's cited 2026 extended work Theorem 8.4. The new answer is the direct linear count for the **compact Σ-chain** input and the matching fixed-alphabet lower bound. It does not settle the separate questions about chain expressiveness or arbitrary LTL pastification. The official TIME paper and public extended version's explicit question, actual WRS research/answers, TruReTuring, Transoperability, ProjectDiderot and mathematics.distributed.systems indexes and author publication lists were checked, with no matching later answer. IIS queries returned errors and were not counted as a complete check. Candidate proof subject to specialist review, not a claim of world priority.
