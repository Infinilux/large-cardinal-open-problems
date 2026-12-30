# An independent deterministic translucent-word automaton with a nonsemilinear language

**Candidate negative answer to Friedrich Otto, *Finite Automata with Translucent Words: Many Variants and Open Problems*, IFIG Research Report 2501, 35th Theorietag, Schotten 2025, [Research Problem 3.1(b), pp.65–68](https://www.informatik.uni-giessen.de/theorietag2025/2025-Theorietag35-Schotten.pdf#page=76).** The question asks whether languages of all the generalized code-restricted and/or independent NFAwtw variants are semilinear. We give a counterexample that is deterministic in global maximal-prefix mode, has finite prefix codes for every translucency set, and uses the independent rather than dependent separation condition. It is an ordinary returning automaton, not a repetitive model.

Use the source's definitions: in state q skip a longest prefix in τ(q)^* (global mode) and read/delete the next letter, if its ordinary transition is defined. Restart at the left of the remaining word after each deletion. If the full remaining word lies in τ(q)^*, the sentinel decides acceptance or rejection. The independent variant permits a readable letter also to begin a translucent word.

Let Σ={a,b,c,d,#}. Use six states q₀,s,A,B₀,B,e with q₀ initial. Their translucency sets and ordinary transitions are:

|State|Translucent set|Defined ordinary letter transitions|
|---|---|---|
|q₀|{ab,cd} ∪ {#x : x∈Σ}|#→s|
|s|∅|a→A|
|A|{bab}|a→A, c→B₀, b→e|
|B₀|∅|b→B|
|B|{ab}|b→B, d→s|
|e|∅|none|

Only e accepts at the sentinel; all other sentinel cases and all unlisted ordinary transitions reject. All listed translucency sets are finite prefix codes (the initial one uses only two-letter words, and each other nonempty one is a singleton). The readable # in q₀ and readable b in A are starts of translucent words in those states, as the independent model permits. The longest prefix is unique in global mode and transitions are single-valued; thus the automaton is deterministic.

## 1. Restriction to one separator

Consider only the words with exactly one #. The only way to leave q₀ is to read this #. If it is at a valid matching boundary and has a next letter x, then #x is translucent and a maximal skip must swallow the #; it cannot be read. If the matching fails earlier, the next letter is not # and the machine rejects. Consequently the automaton leaves q₀ exactly on the words in (ab|cd)^*#, deleting the final # and entering s with the prefix of paired blocks.

The restriction here is only in the proof, not an assumption on the machine's full language. Intersecting Parikh images with the coordinate condition #=1 will be legitimate for a semilinearity contradiction.

## 2. Each successful round halves an active portion and consumes fuel

At every entry to s the remaining tape is a word of paired blocks. If it contains a cd, write it as (ab)^m cd u, using the first cd and u in (ab|cd)^*. Otherwise it is simply (ab)^m. When m=0 the machine rejects. Otherwise s deletes the first a, entering A. After j≥1 deletions of a in this round, for 2j≤m the remaining tape is
    (bab)^j (ab)^{m−2j} cd u
or the analogous word without fuel. This holds on the first deletion (when m≥2), and if m−2j>0 then skipping the displayed bab blocks leads to the next a, deleting which gives the next bab block provided another ab remains.

For even m=2h>0, after h such deletions A skips exactly (bab)^h. If fuel remains it reads and deletes c, leaving (bab)^h d u in B₀. B₀ deletes the first b, and B subsequently skips the completed ab blocks and deletes the next b of any bab block. After t of these b deletions the tape is (ab)^t(bab)^{h−t}d u. Eventually t=h, B skips (ab)^h and deletes d, returning to s on (ab)^h u. Thus one round consumes exactly one cd pair and halves the initial active ab-prefix, leaving all later pairs unchanged. Without fuel the even case reaches the rejecting sentinel in A.

For odd m=2h+1, the final deletion of a leaves (bab)^h b followed by cd u if fuel exists. The remaining b does not complete a translucent bab, so A reads it by the independent transition b→e. State e has no ordinary transitions and accepts exactly an empty tape. If any fuel exists it rejects. In the no-fuel case it accepts exactly h=0, i.e. m=1; for larger odd m the nonempty skipped bab blocks remain. The case m=1 also follows directly by s deleting a and A deleting b.

These computations prove that every accepting path in the one-# section consumes one fuel pair per successful round and terminates exactly with a final single ab pair and no fuel. No other branch can accept.

## 3. Nonsemilinearity

Let N be the original number of ab pairs and k the number of cd pairs in such an accepted word. In every successful round, if the active prefix has m pairs and the untouched remainder has N_u pairs of ab, the total changes from m+N_u to m/2+N_u, at least half its previous value. The k successful fuel-consuming rounds leave exactly one ab for the final acceptance. It follows that N≤2^k for every accepted word having one #.

Conversely the words (ab)^{2^k}(cd)^k# are accepted for every nonnegative integer k: every active positive length is even before a remaining fuel pair, and is halved until exactly one pair remains after exhausting fuel.

If the Parikh image were semilinear, its intersection with the constraint #=1 and projection to (number of c, number of a) would be semilinear S'⊆N². The constraint is linear and semilinear sets are closed under intersections and projections. Each fiber of the first coordinate k is finite, by the bound N≤2^k, and (k,2^k)∈S' for every k. A semilinear subset of N² with finite fibers has a linear upper bound on its second coordinate in terms of the first: in any of its finitely many linear components, a generator (g,h) with g=0 must also have h=0, otherwise a fiber is infinite. For all generators with g>0 take a common finite C at least h/g (or zero if none), and take D at least every second-coordinate base point. Then every (k,N) in the set satisfies N≤Ck+D. This contradicts (k,2^k)∈S' for all k. Thus the recognized language is not semilinear.

## Scope and provenance

The half-deletion bab mechanism is related to the repetitive automaton construction of Mráz–Otto, NCMA2025, arXiv:2507.15315, Theorem 15. The independent finite prefix-code variant here uses an explicit final-separator guard and consumes a pair of fuel symbols per round, yielding nonsemilinearity in the ordinary global-mode class, not relying on repetitive sentinel transitions. The source's precise definitions and explicit problem statement were checked. Ordinary exact-result and author-literature searches and public research indexes have been inspected; no direct answer was found, though full future-work priority cannot be guaranteed. This candidate answers the universal semilinearity question (b) negatively; it does not settle all comparisons, membership complexities or closure questions in the other parts of 3.1.
