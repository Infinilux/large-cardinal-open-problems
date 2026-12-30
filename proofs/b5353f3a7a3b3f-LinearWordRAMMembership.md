# O(n log n) log-cost RAM membership for non-returning deterministic automata with translucent letters

**Candidate answer to Mráz–Otto.** The conference version [arXiv:2208.14729, §6 Question 3](https://arxiv.org/pdf/2208.14729#page=16), and the [2023 journal version](https://doi.org/10.1051/ita/2023009), RAIRO 57:8, §6 p.34 Question 4, ask whether the fixed nrDFAwtl membership bound O(n log²n) in their logarithmic-cost RAM model can be improved to O(n log n) over an arbitrary fixed finite alphabet. We give an affirmative answer using O(n) word operations on O(log n)-bit integers, and O(n) words of memory. No extra unit-cost bit operations are needed.

## 1. Simulation reduction

Fix the automaton and its finite alphabet Σ. Keep the original input positions 1,…,n, with a deletion flag represented by the data structure below. The current head is an original position h or the end position n+1. In state q, the visible letters are those outside its translucent set. For each visible letter a, query the smallest remaining a-position at least h, or n+1 if none. Take the minimum over those constant-many queries (including the end marker). If a letter is found, use exactly the automaton's transition at that letter, reject if undefined, delete its position x, and set h=x+1. This is precisely the non-returning semantics, since the skipped visible-to-no-one letters were translucent to the current state and no other positions were moved. If no such position exists, apply the end-marker transition, accepting/rejecting if prescribed, and in a continuation state set h=1.

There are at most n deletions. Between consecutive deletions the tape is unchanged. Every continuation from the end marker resets the head to the beginning; if a starting state at the beginning repeats before a deletion, the whole configuration repeats. For the deterministic machine such repetition guarantees an infinite loop, hence rejects by the usual acceptance definition. We track these states between deletions, including the initial and final no-deletion segments. There are at most |Q|+1 end-marker steps in each of the n+1 segments before a repeat or deletion or halt. Thus only O(n) queries/deletions/state updates are needed for a fixed machine. It remains to implement the successor queries and deletions in total O(n) word operations, even when the head can return to the beginning many times.

## 2. Small blocks and an explicit table

Take block length B=max(1,floor(log₂(n)/2)) (handle bounded n directly), N=ceil(n/B). Divide the original positions into N successive blocks, padding the last block with nonexistent positions. For each a∈Σ and each block store a B-bit unsigned integer mask of the positions of a that remain in that block. Store an immutable input letter array and tables giving each position's block and offset, and the original position corresponding to each valid block offset.

Use a common table
     
    T(m,b) = smallest j≥b with the j-th bit of m equal to 1,
             or ∞ if there is no such j,

for 0≤m<2^B and 0≤b<B. Construct this table by enumerating every B-bit pattern, and scanning its bits for each offset. At most O(2^B B²)=O(n) word operations suffice (as n grows, (log n)²/√n is bounded). This construction needs only additions, subtractions, comparisons, indirect reads/writes: enumerate masks along the binary tree of patterns using precomputed powers 2^j, storing the current bit choices, and fill the table row on reaching a leaf. Row-start addresses can be precomputed by successive additions of B, so access requires no multiplication or division. Build the powers, position translations and per-letter masks in one pass over blocks/input, adding the appropriate 2^j for each true bit. A deletion subtracts its known 2^j from the mask. No general bit search or special RAM instruction is assumed.

Thus a successor query restricted to its starting block, and a deletion within a block, each cost O(1) basic word operations. The remaining problem is finding the next nonempty block for that letter.

## 3. Successors of blocks by disjoint sets

For each letter separately create N+1 disjoint-set nodes, one for each block plus a sentinel N+1 declared permanently nonempty. Maintain adjacent-block unions: whenever block k is empty initially or becomes empty, union its node with node k+1. Do this for every initial empty block once (any order), and for every later first transition to empty. Since deletions never recreate a letter, each block causes at most one such union. Store at the root of every component its largest block index, updating it on union. Use union by rank and path compression.

By induction the components consist of consecutive empty blocks followed by exactly one nonempty block (possibly the sentinel), including the singleton nonempty case. In particular the largest index in the component containing k is exactly the smallest nonempty block index at least k. This invariant also holds during initialization after all the prescribed empty-block unions have been performed.

To query the first remaining a-position at or beyond h, first use T on a's mask in h's block with h's offset. If it has no answer, use find on the next block number and get its component maximum. If this is the sentinel, report none; otherwise look up its first one-bit at offset zero and translate back to the original position. If a deletion clears a mask, perform the prescribed union. This is exact even when the current block contains remaining letters only before h.

## 4. Elementary amortized bound

There are O(N) unions and O(n) finds, including the finds used in unions. All root-rank values are at most floor(log₂(N+1)); ranks strictly increase along parent edges. On a find path charge the last edge and the root check to O(1) per operation. For every other traversed edge from node v, path compression sets v's parent to the root, whose rank is strictly greater than that of the old parent. The rank of a node's current parent never decreases over time: unions attach a root to a root of greater rank or raise the new root's rank in the equal case; compression only raises the rank of the parent along the path. Hence each node can be charged for non-last traversals at most O(log N) times in total. Union bookkeeping costs O(1) other operations per union. Thus the total cost of the data structure is

    O(n + N log N) = O(n),

since N=O(n/log n). This deliberately uses a weaker but elementary bound rather than needing a more advanced inverse-Ackermann theorem. The same analysis applies independently to each of the fixed number of letters.

The table, masks, translations, disjoint sets and simulation therefore take O(n) word operations and O(n) words in all. All positions, component indices, rank values, mask values, table addresses and relevant counters have O(log n) bits. The source's log-cost RAM model (journal §5) charges O(log n) for operations on such quantities; addition, subtraction, comparison and indirect access suffice for every step. Hence total time O(n log n) on precisely that model. This answers its Question 4 (conference Question 3) affirmatively, for every fixed finite alphabet, not just binary. Constants may depend on the fixed machine.

A nondeterministic extension gives the analogous nondeterministic time bound: choose transitions nondeterministically; an accepting computation can have repeated configurations in no-deletion segments removed, so no more than O(n) significant actions need be considered on an accepting branch. The same data structure implements every such bounded branch.

## Sources and status

The non-returning semantics and the earlier O(n log²n) bound are from the cited original paper, including its [journal author version](https://www.researchgate.net/publication/374835684_Non-returning_deterministic_and_nondeterministic_finite_automata_with_translucent_letters). The binary-alphabet log-cost result and returning variants were already known; they are not claimed here. Actual WRS research/answer indexes, IIS claims/journal, TruReTuring, Transoperability and targeted literature searches with ID, DOI, title and automaton abbreviations found no matching previous solution of the arbitrary fixed alphabet non-returning question; incomplete indexing prevents an absolute priority claim. Later work on closure and emptiness is different. No Lean verification or external referee review yet.
