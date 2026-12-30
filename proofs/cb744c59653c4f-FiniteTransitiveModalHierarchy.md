# The finite modal correspondence hierarchy on transitive frames

[Van Benthem, ten Cate and Xi Yang, final questions in §5.5](https://arxiv.org/html/2603.12171#S5.SS5) ask how their hierarchy behaves on finite transitive frames. All three strict separations persist unconditionally, even with a single accessibility relation. In each step the separator is a modal frame-validity class, not merely an arbitrary FO extension property. See the companion note for the source inexpressibility theorems and the unrestricted-frame results.

## A transitive frame for a Horn theory

Use a root, clause nodes, a positive proxy for each head occurrence and a negative proxy for each body occurrence, a node for each variable, and one dummy variable node. Variable and dummy nodes are reflexive terminals (their only successor is themselves). A proxy points to its associated variable. A clause points to its own proxies and to the dummy. The root points to all clauses and to the dummy. Attach a fresh directed tail to each proxy, clause or root by making it point to the first tail vertex: the first tail vertex has height 0, 1, 2 or 3 for positive proxy, negative proxy, clause or root respectively. A tail of height h has h directed edges, with no loops. Take transitive closure, preserving the terminal loops. The nonloop portion has uniformly bounded path length, so this closure uses only a fixed FO disjunction over path lengths, not TC in the interpretation.

Define variable-free modal formulas with H_j = ◇ʲ⊤ ∧ ¬◇ʲ⁺¹⊤,

    V = ◇⊤ ∧ □◇⊤,
    Pure_j = ¬◇V ∧ H_j,
    M_j = ◇V ∧ ◇Pure_j ∧ ¬◇Pure_{j+1}.

In these frames V recognizes precisely the variable/dummy terminals: tail leaves are dead, higher tail nodes see a dead end, and every mixed node (root, clause, proxy) sees a dead end in its own tail. Only the tail nodes lack a V-successor, and on them H_j measures outgoing height even after transitive closure. Every mixed node sees both V and its own pure tail, and any inherited tail has lower height. Thus M₀,M₁,M₂,M₃ recognize the positive proxies, negative proxies, clauses and root respectively. These claims hold also for empty clauses, because of the dummy.

Use ◇_c α = ◇(M₂ ∧ α), ◇₊ α = ◇(M₀ ∧ ◇(V ∧ α)), and ◇₋ analogously with M₁. Use the corresponding dual boxes. In the code a clause's virtual plus/minus successors are exactly its head/body variables: it sees its own proxies and no others, and each proxy sees only its designated terminal among V-worlds. The root sees all clauses. Hence

    Ψ_H = (M₃ → ◇_c(□₋p ∧ □₊¬p)) ∧ (M₂ → (◇₊p → □₊p))

is valid in the code precisely when the Horn theory is unsatisfiable. Explicitly, the functionality test holds in the code, and the root condition says some clause fails under each valuation.

On arbitrary frames translate all role tests and virtual relations to FO. The functionality test in Ψ_H under all valuations is equivalent to saying every M₂-world has at most one virtual plus successor. If it holds, each M₃-world supplies a Horn theory from just its virtual clause successors, using their virtual body/head successor sets. Global frame validity is equivalent to each such theory being unsatisfiable: propositional valuations range over all subsets of the frame, including all assignments to each individual theory's variables. Compute the root-local least set closed under all clauses with a head, starting from the empty set. A head is added when all body variables are already present. The theory is unsatisfiable iff some headless clause has its whole body in the least set. This yields a monadic LFP definition with the root as a parameter, including empty bodies, empty heads and absence of roles.

For the lower separation strengthen Ψ_H by conjoining M₂→(◇₋p→□₋p), calling the result Ψ_U. This checks also that bodies have at most one variable. On arbitrary frames satisfying both functionality tests, for each root the forced set consists exactly of the variables reachable by zero or more unary implications from the variables forced by units. This uses monadic TC over the FO-definable relation consisting of the pair (body,head) of each unary implication in that root's theory. Unsatisfiability means a headless clause either has an empty body or forbids a forced variable. Therefore Ψ_U validity is monTC-definable on arbitrary frames.

## Nondefinability for the two Horn witnesses

For Ψ_H, use the finite labelled tree automaton reduction in the companion note. Adding proxies and their private tails preserves finite-copy one-dimensional FO definability: each proxy is attached to a clause tag and a fixed occurrence slot (zero, one or two body slots, at most one head slot), tails use finitely many further tags, and the single root/dummy tags may be placed over the tree root. The bound on closure length makes all relations FO on the one-dimensional coordinates. A monTC definition of Ψ_H validity restricted to finite transitive frames would pull back to a monTC definition of the complement of the same non-monTC-definable regular tree language, by the finite-copy closure argument in the companion note. This gives FO+monTC < FO+monLFP in the claimed modal sense.

For Ψ_U, use finite directed reachability with marked source s and target t. Input graph vertices are variables; include a unit forcing s, an implication x→y for each directed edge, and a headless clause forbidding t. The clause system is unsatisfiable iff t is reachable from s, allowing length zero. This time variable nodes carry one input coordinate, edge clauses carry an input pair, and all added vertices are in finitely many tags on such tuples or singleton tags. Incidence, marked vertices and bounded-length closure are FO definable, so a finite-transitive-frame FO definition would give an FO definition of finite directed reachability, which is impossible. This gives FO < FO+monTC in the claimed modal sense.

## A transitive frame for the upper witness

Use the hypergraphs from the affine reduction in the companion note. Make a root see every hyperedge node, and make each hyperedge node see its member vertices; now use no loops at all and take the transitive closure (just adds root-to-member edges for members of some edge). Every hyperedge is nonempty and there is at least one hyperedge. On the resulting strict transitive frame H₂ recognizes the root, H₁ hyperedge worlds, and H₀ member vertices (including any unused vertices). The formula

    H₂ → (□(H₁ → ◇(H₀ ∧ p)) → ◇(H₁ ∧ □(H₀ → p)))

can fail only at the root. It fails there precisely when every hyperedge contains both colors of the valuation. This is a fixed FO interpretation of affine satisfiability to nonvalidity using the same tags and a bounded path construction. Any full LFP definition of its validity on finite transitive frames would contradict the cited affine lower bound by the pullback argument in the companion note. Its validity is MSO-definable, as for any fixed modal formula, by quantifying over its propositional valuation. This gives FO+monLFP < MSO in the claimed modal sense.

The three conclusions do not assert the same separations on finite *reflexive* transitive frames, or that the unguarded McKinsey axiom has the upper complexity on transitive frames.
