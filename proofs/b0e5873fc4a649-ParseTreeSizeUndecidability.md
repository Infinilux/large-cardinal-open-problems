# Parse-tree-size DSL synthesis is undecidable

Source: Krogmeier–Madhusudan, [Synthesizing DSLs for Few-Shot Learning](https://arxiv.org/pdf/2508.16063v2#page=22), OOPSLA 2025, DOI 10.1145/3763073, the open problem at the end of Section 6. The depth-based theorem's decidability and regularity both fail when using parse-tree size, even for acyclic ordinary grammars without macros.

We use the source's convention that an instance is solved when a minimum-complexity expression consistent with both training and test exists and is at least as small as every expression consistent with training but not test (ties are allowed). The semantic examples used below are finite tree recognizers: each deterministic complete bottom-up automaton is a finite algebra on the fixed ranked alphabet, with its finite accepting-state subset determining consistency. This is an effective semantics of the required automata-evaluable kind.

Fix ranked alphabet with constants a,b, two binary symbols f,pair, and unary t,l,r. Write C_0(U)=a and C_{n+1}(U)=f(U,C_n(U)). In each grammar the production Z→a is fixed. For every positive-integer variable x, introduce V_x with two productions
    V_x → b  |  C_{n_x}(Z),   n_x≥1 .
The length n_x is independently chosen by the meta-grammar. These productions are acyclic, with the only dependency on Z.

For clarity one may count each nonterminal expansion with weight α and each terminal node with weight β, where α>0, β≥0 are fixed nonnegative integers. This includes counting all nodes (α=β=1) and counting nonterminal expansions only (α=1,β=0). All parses that will be compared are unique, and both counts give the reduction. Set b₀=α+β and k=α+2β>0. The costs of the low and high expressions from V_x are
    low(V_x)=b₀,  high(V_x)=b₀+k n_x.
The low expression is b, the unique high expression is a comb with all side leaves a, generated using Z→a.

For a multiplication constraint x·y=z, add an auxiliary nonterminal P with one production
    P → C_m(V_y),  m≥1 .
Its meta-chosen m is independent. The two unique extremal forms we use are the all-low comb (every side leaf b) and the all-high comb (where every V_y is high). Their costs are
    low(P)=b₀+km,  high(P)=b₀+km(1+n_y).
Mixed choices exist but will be excluded by the training recognizers.

## Enforcing equality with two learning instances

For each comparison numbered j, provide the start nonterminal S with exactly two new productions
    S → t^j(l(L))   |   t^j(r(R)),
where L and R are the two relevant nonterminal expressions or fixed wrapper contexts. Require the training example to recognize precisely these tagged forms with the specified all-low or all-high body conditions. These are regular tree languages: the outer tag is fixed, the all-low P pattern is a nonempty comb with b as every side leaf and a as its end, and all-high means no b (within the tagged grammar forms). All compared high-variable occurrences and auxiliary productions are unique after fixing the lengths, so for the given candidate grammar exactly one expression from each specified tagged class is admitted. All other tags and mixed forms are excluded from the training example.

Use two instances with this same training example; the first tests membership in the left class and the second membership in the right class. The first is solved exactly when the left cost is no larger than the right cost, and the second exactly for the reverse inequality. Both are solved iff the costs agree. The outer productions incur the identical extra α+(j+1)β on the two sides. This enforces equality, not any strict ordering or universal-tie convention (the source's criterion explicitly permits ties).

## Arithmetic constraints

To impose x+y=z compare the high forms of pair(V_x,V_y) and pair(V_z,Z). The pair terminal contributes equally, and the costs equate n_x+n_y=n_z.

For x·y=z use the production P above. First compare low(P) with high(V_x), forcing m=n_x. Then compare the high forms of pair(P,Z) and pair(V_x,V_z), forcing
    m(1+n_y)=n_x+n_z.
Together these impose exactly n_x n_y=n_z. Each arithmetic equality is encoded by the two learning instances just described. Equality of two variables can also be imposed directly by comparing their high forms. Positive-integer constants are imposed by fixing their comb lengths in the meta-grammar.

A finite system of positive-integer addition, multiplication, and constant constraints can express any instance of Hilbert's tenth problem: shift nonnegative variables by one, move positive and negative polynomial terms to opposite sides, and introduce circuit variables for addition and multiplication (use the constant 1 to arrange positive terms). Thus existence of admissible lengths is undecidable by the Davis–Putnam–Robinson–Matiyasevich theorem. The constructed DSL synthesis instance has a solution exactly when that Diophantine system does.

The grammar list has a fixed finite shape for the system; its independently varying right-hand sides C_n(U), n≥1, are regular tree languages, so the meta-grammar restricting this list is regular. All candidate grammars have an acyclic dependency graph S→P→V→Z (or shorter paths), and hence finite ground-expression languages, with no macros or recursion. The base language can be fixed as all ground terms of the alphabet, using its standard recursive term grammar (unused in the acyclic candidate DSLs); this makes no additional candidate expressions.

Even the arithmetic system can be fixed: choose a fixed undecidable recursively enumerable set of positive integers, apply DPRM to its fixed Diophantine predicate, and fix its circuit and all instance recognizers. On input n only the meta-grammar's constraint on the corresponding parameter comb length changes, to require n_x=n. The nonterminal set and learning instances are then fixed as well. Undecidability remains.

For this restricted family the problem is recursively enumerable, by enumerating the meta-grammar's finite encodings and computing the minimum costs of the finite admitted expressions. Thus the restricted problem is already recursively enumerable complete.

## The actual solution set need not be regular

A separate, single equality x=y needs only two independently chosen comb lengths n,m and the two comparison instances for high(V_x) and high(V_y). Its solutions are exactly the candidate grammar encodings with n=m. If this set were recognized by a finite bottom-up tree automaton, determinize it; two distinct admissible n,n' must give the same automaton state at the first variable's comb subtree. Fix the second variable at n and the remaining grammar context. Replacing the first comb of length n by the one of length n' preserves the root state, though the equality has changed from true to false. Contradiction.

Thus neither the analogue of the depth decision theorem nor its regular-language conclusion holds for parse-tree size. The argument does not rule out decidability for narrower syntactic fragments of the problem.

Status: complete negative answer to the stated open problem. Actual WRS and IIS indexes (including source number, title and author), TruReTuring and Transoperability lists, and later-publication searches found no matching result; aiXiv public-index search found no hit but its full endpoint was inaccessible. External review and priority pending.
