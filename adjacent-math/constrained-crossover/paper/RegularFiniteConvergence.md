# Decidable finite convergence of constrained crossover for regular languages

Source: Hughes, [Undecidability of Adjacent Equality](https://arxiv.org/pdf/2608.27755v2#page=11), §14 asks for restricted decidable finite-convergence families and further work on constrained crossover. Here we prove decidability for regular languages, with an algorithm for the least stabilization stage. It complements the [one-step context-free complexity](OneStepComplexity.md).

Let L be a language and form L₀=L, L_{m+1}=L⊗_c L_m with the initial language fixed as one source at every step. The analogous parallel self-crossover uses L_{m+1}=L_m⊗_c L_m. We allow the end cuts as in the source's definition.

## Minimal segment number

For a nonempty word w of length n define τ(w) to be the minimum number of nonempty contiguous segments into which one can partition w so that each segment agrees, at its corresponding coordinates, with a word of L_n. Put τ=∞ if none exists, and for the empty word take τ=1 if it belongs to L and ∞ otherwise.

Then fixed-source iteration gives L_m={w:τ(w)≤m+1}. For the forward induction, crossover glues an original prefix or suffix to a portion of a word with at most m+1 segments; truncating a segment does not break its realization, so at most one segment is added. For the converse, start with the original word realizing the final segment. Working backwards through the remaining consecutive segments, at each step take the entire prefix of its witness original word through the end of that segment and switch to the already correct suffix. After at most τ−1 steps the word is realized. Words obtained earlier can be retained at each step by an end cut with an original word of the same length; no new length is ever introduced. This proves the equality.

Parallel iteration gives instead L_m={τ≤2^m}: gluing two prefixes/suffixes adds their segment budgets; for the reverse, split a segment partition in two groups of ≤2^m, independently realize words with the required prefix or suffix (extend an end segment's witness through the extra coordinates), and cross them. The union of the stages is in either case the product of the coordinate projections of each nonempty original length layer. Therefore finite stabilization is equivalent to boundedness of finite τ values. Adjacent equality in either recurrence implies permanent equality because the operation is deterministic on the sequence of language sets.

## A distance automaton for τ−1

Let an epsilon-free NFA with state set Q, start set I, accepting set F recognize regular L. For words of length n put U_i equal to the states reachable from I by some word of length i, and V_i equal to the states from which some word of length n−i reaches F. U_i is computed forward by the all-letters successor function, and V_i by the backwards all-letters predecessor function, with V_n=F.

A distance automaton, having weights 0 or 1 on transitions, recognizes the words with finite τ. A state at reading boundary i records (U_i,V_i,q_i), where q_i is a current state in the NFA path for the segment witness. It guesses V_i nondeterministically, requiring its exact backward recursion at adjacent steps and final value V_n=F; this ensures the guessed V_i are uniquely correct for any accepting run. Initially require U₀=I and q₀∈I.

For each next letter, either continue the current path in the original NFA at cost zero, or start a new witness segment at cost one. The latter is allowed at boundary i if q_i∈V_i (the previous partial run can be extended to a full word of length n); choose a replacement state in U_i (some compatible original prefix of length i) and follow the next input letter. At the end require q_n∈F. No switch is needed at boundary zero and one can disallow it without effect. The empty word is handled separately. The U and V coordinates are finite subsets of Q, the local updates are finite relations, so this is a genuine finite distance automaton.

Every accepting run's reset positions partition the input into witness segments: each segment can be extended backwards using U at its start and forwards using V at its end (or accepting state at the final end), yielding an original length-n accepted word. Conversely any such partition and witnesses give an accepting run with exactly one unit cost per switch. Thus the least finite cost on nonempty w is τ(w)−1.

By Hashiguchi's [limitedness theorem for finite automata with distance functions](https://doi.org/10.1016/0022-0000(82)90051-4), boundedness of the minimal accepting cost over accepted words is decidable. This decides finite convergence by the characterization above. For each k, the languages with cost ≤k are regular by adding a bounded cost counter to the automaton. Equality to its full accepted domain is decidable by ordinary regular-language equivalence. If limitedness holds, test k=0,1,… until equality holds, obtaining the least bound k= max(τ−1) on nonempty accepted inputs (treat empty domain specially). The least fixed-source stage is k; for parallel iteration the least stage is the least m with 2^m≥k+1. If L contains only the empty word or is empty, stabilization is immediate.

Thus both self-constrained and fixed-source constrained crossover finite stabilization and exact least stage are decidable for regular languages, without claiming the analogous context-free finite convergence issue is settled.

Status: a complete restricted-family theorem, using the published limitedness theorem. External review pending.


## Context-free finite convergence is undecidable

Use the same segment characterization, but reduce from context-free universality. Let K⊂Σ* be a CFL with ε∈K; this condition can be checked beforehand, and a failing input may be replaced by a fixed nonuniversal language satisfying it, e.g. {ε} over a nonempty alphabet. Add separator # and let
    L=(K#)* Σ* (#K)*   over Γ=Σ∪{#}.
This is effectively context free by the closure operations, and regular if K is regular. Its words are exactly the separator-block strings having at most one block outside K. Both Σ^n and the word #^n are in L for every n (the latter uses ε∈K), so every position in every length admits all of Γ in the coordinate-projection closure. Hence the eventual union of constrained-crossover stages is Γ*.

If K is universal, L=Γ* and it is already closed. Otherwise choose nonempty w∉K and v_r=#w#w#…#w# with r copies of w. In any valid partition of v_r into t witness segments, at most t of the r occurrences of #w# are wholly contained in one segment: each would constitute a complete bad block in its original witness word, and that witness has at most one bad block. Every remaining occurrence must contain at least one partition boundary strictly between its first and last character. Distinct occurrences of #w# share at most a boundary separator character, so each such internal cut can account for at most one occurrence. There are only t−1 cuts. Hence
    r≤t+(t−1),   τ(v_r)≥(r+1)/2.
All these τ values are finite by the full coordinate-projection product, yet they are unbounded. Neither fixed-source nor parallel self-crossover reaches finite stabilization. This proves finite convergence iff K is universal in the constructed instance, so it is undecidable for CFL inputs and PSPACE-hard for NFA inputs. The regular decidability theorem remains applicable to the NFA case.

More explicitly finite convergence is co-r.e.-hard for CFL inputs and lies in Σ⁰₂: boundedness says there exists a block bound k such that all words with finite τ qualify for τ≤k, where both predicates are decidable for a given word by finite search in the corresponding length layer and CFL membership tests. We do not assert Σ⁰₂-completeness.
