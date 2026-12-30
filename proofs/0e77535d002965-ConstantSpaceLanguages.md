# Exact constant-memory classification for out-of-order regular-language membership

**Source.** Amarilli, Labbé and Paperman, *Out-of-Order Membership in Regular Languages*, ICALP 2026, [arXiv:2602.13100v2, §6](https://arxiv.org/html/2602.13100v2#S6), explicitly asks for the constant-space regime for languages, and separately for determining the regime from an input automaton. We give an effective characterization of the constant regime, including NL-completeness for DFA input and PSPACE-completeness for NFA input. This does not classify every nonconstant regime. Space is the persistent bits between successive triples (letter, position, length), exactly as in §2 of the source; temporary computation and memory within a transition are uncharged.

## 1. Statement

For a regular language L, let μ:Σ*→M be a morphism into a finite monoid recognizing it, with acceptance set F⊆M. Put P_l=μ(Σ^l). This finite sequence is eventually periodic: P_{l+p}=P_l for l≥N, for suitable positive integers N,p.

Then L admits constant persistent space if and only if the following condition holds:

(C) For every u,v,w≥N with p dividing v+1, every x∈P_u, y∈P_v, z∈P_w, and letters a,b, one has

    x μ(a) y μ(b) z ∈ F  iff  x μ(b) y μ(a) z ∈ F.

Equivalently, sufficiently interior positions in the same residue class can be interchanged without changing membership. The criterion is finite by periodicity. It applies to the language, not necessarily the evaluation problem for its syntactic semigroup.

## 2. A finite-function lemma

For a function f:Σ^X→{0,1}, write R(Y) for all distinct residual functions on Y obtained by fixing all variables in X minus Y. Suppose |R(Y)|≤K for every Y containing B⊆X. Then the variables in X minus B split into a number bounded solely by K and |Σ| of equivalence classes under the relation “transposing these two coordinates preserves f.” This relation is an equivalence by the group law for transpositions.

Here is a direct proof, alongside the older arbitrary-partition communication-complexity literature discussed below. Induct on K. Greedily add variables to B to form B' whenever a single addition increases |R(B')|; at most K such additions occur. Write r=|R(B')|. For every remaining x and α∈Σ the evaluation map e_{x,α}:R(B'∪{x})→R(B') restricts x to α; its source has size at most r.

If there is an x for which none of these maps is surjective, every restricted function f_{x=α} has at most K−1 residuals on every Y⊇B' not containing x. To see this, choose a residual on B' missing from the image of e_{x,α}. Extend its witnessing outside assignment to get a residual on Y for f; it cannot be among the residuals obtainable under x=α, since restricting it back to B' would give the missing residual. Thus the latter residuals are at most |R(Y)|−1. Induct on each of the |Σ| restricted functions, and intersect their partitions of the remaining coordinates. Coordinates in the same intersection cell can be swapped in f regardless of the value of x. The finitely many added coordinates and x themselves can each occupy a singleton cell.

Otherwise, for each outside x choose α_x such that e_{x,α_x} is surjective and hence bijective. Associate to x the tuple consisting of α_x and all r-element maps

    T_{x,β}=e_{x,β} ∘ (e_{x,α_x})^{-1},  β∈Σ.

There are at most |Σ| r^(r|Σ|) such tuples. Coordinates x,y with the same tuple are interchangeable: fix everything outside B'∪{x,y}, and first set both to their common reference α. On the resulting residual g∈R(B'), changing x to a applies T_a, changing y to b applies T_b. Both orders necessarily result in the same residual because they are the two evaluations of the same function with x=a,y=b. Thus T_b T_a(g)=T_a T_b(g). Interchanging a,b gives the same result. As the other coordinates were arbitrary, this is the required transposition symmetry. This proves the inductive bound, including K=1 (the nonsurjectivity case is then impossible).

In a constant-space deterministic out-of-order algorithm, after all coordinates outside Y have been streamed in a prescribed order, the residual on Y is determined by its bounded memory state. Hence the lemma applies uniformly to the length-n Boolean membership functions, with B empty and K fixed.

## 3. Necessity of (C)

If (C) fails, fix the lengths u,v,w and witnesses in the stated monoid products. For arbitrary t, choose t positions in an arithmetic progression of step d, a multiple of p with d≥N+1. Choose the first position's prefix length congruent to u modulo p, and the final position's suffix length congruent to w modulo p, both at least N. For each ordered pair of distinct positions i<j, the prefix, intervening gap and suffix lengths are respectively congruent to u,v,w modulo p and at least N (the gap length is j−i−1). Thus their monoid image sets contain the same witnesses by periodicity. There is a word whose membership changes when these two coordinates are exchanged. All t positions are pairwise inequivalent under swapping. As t is arbitrary this contradicts the finite-function lemma. 

## 4. Sufficiency of (C)

Store the first N and last N letters individually, plus a short tail of length r=(n−2N) mod p adjoining the suffix (for small n simply store all letters). The remaining central interval consists of m complete p-position blocks. Any two central positions of the same residue class with separation at least N+1 may be interchanged by (C). For sufficiently large m, an arbitrary pair in the same column can be swapped via a third column position far from both, using three such transpositions. Hence membership within the central interval depends only on the letter counts in each of its p columns, not their order.

Choose positive T,e such that z^{T+e}=z^T for every z∈M; finiteness provides uniform choices. Store for each column and letter its count, exactly while below B0=T+e, and thereafter only its large-status and residue modulo e. This takes a constant number of bits, as p, Σ, T,e are fixed. Also store the finite edge data above. These data can be maintained from each streamed triple.

We verify that the stored signatures determine membership among words of fixed n. Take any two compatible count matrices. In a column the counts have fixed sum m; a disagreement can be removed by transferring e from a count presently in excess to one in deficit, both large and without crossing below B0. To see each such transfer preserves membership, arrange the central letters by the already-proved column symmetry. In the selected column put T+e copies of the excess letter followed by T of the deficit letter in a segment of 2T+e blocks. In every other column choose a letter occurring at least 2T+e times (possible whenever m≥|Σ|(2T+e)) and fill that segment constantly. The blocks in the segment evaluate to X^{T+e}Y^T where X,Y are the corresponding monoid products. Change to T excess copies and T+e deficit copies; the segment now evaluates to X^T Y^{T+e}. Both equal X^TY^T. All remaining blocks and all edge data can be kept fixed. Iterating transfers, column by column, makes the count matrices equal. Small m is an individually stored bounded case. We may enlarge the small-length cutoff also to guarantee the third far position used above.

At the final triple, a representative count matrix of the known n matching all signatures can be reconstructed by finite search, or any other temporary computation, and the ordinary automaton run on a representative word. The model charges only inter-triple persistent memory. Equivalently the output is a fixed function of the bounded state and the final length; this is an effective algorithm. Therefore (C) suffices.

## 5. Exact complexity of determining the constant regime

We avoid computing the potentially enormous syntactic monoid. For a complete q-state DFA let h=q² and p=lcm(1,…,h), N=h+(h²+1)p. Consider the unlabeled reachability graph on individual states and the graph on ordered pairs of states whose arcs use the same letter on both components. Each has ≤h vertices. In each graph, for lengths l≥h, the length-l path relation is contained in the length-(l+p) relation: repeat a simple cycle encountered on the path, whose length divides p. For a fixed residue class the monotone sequence stabilizes within h² strict inclusions; equality at one step persists by relational composition. Thus both reachability relations are periodic past N.

We can use the same swap condition with this N,p, interpreted directly in the DFA rather than requiring periodicity of its monoid image sets. Necessity proof §3 only needs the periodicism of the prefix state, simultaneous pair-middle path, and pair-suffix path reachability relations, so works unchanged. Sufficiency only needs the swaps and finite monoid powers, also unchanged.

Failure has the following existential test. Guess a prefix state reachable from the initial state by an arbitrarily long path, two letters a,b, then a synchronized path on the pair of states reached by a,b of length l≥N with l≡−1 mod p. Apply b to the first component and a to the second. Finally take an arbitrarily long synchronized suffix ending in a pair of one accepting and one rejecting state. Arbitrarily long paths between specified endpoints exist iff a path via a cyclic vertex exists (ordinary graph reachability). Prefix/suffix can be selected independently of the middle length.

The middle test is also in NL without storing p: it is equivalent to guessing an integer 1≤d≤h and a vertex z on a closed walk of length d, plus a path from the middle source through z to the target having total length ≡−1 mod d. From a witness of length ≥N choose a simple cycle on its path, whose length divides p. Conversely repeat that closed walk enough times so that the total length is −1 modulo p and ≥N (d divides p). Congruence reachability uses a product graph with the counter modulo d, of polynomial size. All guesses and bounded reachability checks use logarithmic space. The complement is in NL by NL=coNL.

For NL-hardness, given a DFA A, over fresh symbols #,a,b consider L(A)#(aa|bb)*. If L(A) is empty the new language is empty, while if it is nonempty, fixing an accepted prefix leaves the pair-equality language. Streaming all first letters of the pairs followed by all second letters gives 2^m residuals, so no constant space. The reduction is logarithmic space and DFA emptiness is NL-complete (by NL=coNL).

For NFA input, run the DFA test on the implicit subset DFA in polynomial space. PSPACE-hardness is by NFA universality: over disjoint fresh symbols, take the union of the complement of the regular format Σ*#{a,b}*, the language L(A)#{a,b}*, and Σ*#(aa|bb)*. This has a polynomial-size NFA. If A is universal the union is all words; if not, fix a prefix not in L(A), and the equality-pair obstruction again applies. This proves both exact complexities.

## 6. Relation to prior literature and scope

The finite-function phenomenon has a classical precursor in Szegedy, *Functions with bounded symmetric communication complexity and multilective automata*, JCSS 47(3), 405–423 (1993), [DOI](https://doi.org/10.1016/0022-0000(93)90039-Y), including bounded arbitrary-partition communication in the binary setting. Related nonuniform-program results for commutative monoids appear in Grosshans–McKenzie–Segoufin, LMCS 18(3):14 (2022), [DOI](https://doi.org/10.46298/lmcs-18(3:14)2022). We credit these precursors and do not claim that generic bounded-communication symmetry is new. Here the new candidate answer is the explicit uniform interior-residue criterion for regular languages in the exact ICALP 2026 streaming model, with an effective sketch and DFA/NFA decision complexity. The proof does not imply a classification of square-root or other nonconstant regimes. Searches by the paper ID, title, authors, conclusion and related keywords, including WRS, IIS (a precise query failed with HTTP 500), aiXiv, Hexagon and Transoperability, did not locate this explicit criterion and decision result. External review is pending.
