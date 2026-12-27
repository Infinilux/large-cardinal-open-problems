# Finite languages whose smaller intersection factors must all be infinite

**Source and scope.** Berry–Héam–Jecker, *Decomposition of Automata recognizing Ideals*, CONCUR 2026, §7 ([arXiv:2604.25619](https://arxiv.org/abs/2604.25619), [DOI](https://doi.org/10.4230/LIPIcs.CONCUR.2026.16)) asks whether some finite languages necessarily need infinite languages in their decompositions. We answer this explicit existence question affirmatively, for intersection decomposition as defined in the paper: a finite intersection of languages recognized by complete DFAs each strictly smaller than the minimal complete DFA of the target. The general classification of decompositional closure classes is not claimed.

## Theorem

Let the alphabet be nonempty and finite. A singleton language {w} is intersection-composite exactly when w uses at least two different letters. In that case every factor of every strictly smaller intersection decomposition is infinite.

**Proof.** Put n=|w|. Its minimal complete DFA has n+2 states: the prefix chain and a dead state. More generally any finite language H containing w has a longest accepted word of length m≥n. Its m+1 successive prefix states are distinct, as repeated states would pump the word to a longer accepted one. From the last state, reading any symbol reaches a state with no accepting continuation, distinct from all prefix states. Thus H needs at least m+2≥n+2 states. In any intersection decomposition every factor contains w; consequently every strictly smaller factor is infinite.

If w contains at least two distinct letters, let B consist of all words containing w as a scattered subword. Tracking the maximal matched prefix length, greedily, gives a complete DFA of n+1 states for B. For each alphabet letter a define C_a to consist of all words having exactly as many a's as w does. The ordinary count-and-overflow automaton for C_a has #_a(w)+2≤n+1 states. Then

    {w} = B ∩ ⋂_{a∈Σ} C_a.

Indeed the counts imply that the length is n, so containing the length-n scattered subword w forces equality. All factors are strictly smaller. For example over {a,b}, {ab} is the intersection of the two three-state languages “exactly one a” and a*b, whereas the singleton has four states.

Conversely if w=a^n, including n=0 with any fixed a, a complete DFA with at most n+1 states that accepts a^n has already reached the periodic part of its a-orbit at step n. If its period is p>0, it also accepts a^{n+kp} for every k≥0. Any finite family of such DFAs therefore accepts the strictly longer word a^{n+lcm(p_1,…,p_t)} simultaneously. Such an intersection cannot be {w}. This proves primality and finishes the proof. ∎

For union decompositions of finite languages every factor is automatically finite; the affirmative answer concerns the intersection operation.

## Source and prior-art audit

Spenner, [*Decomposing Finite Languages*](https://arxiv.org/abs/2307.06802), already gives a general finite-language compositeness criterion and the longest-word lower bound for complete DFAs. In particular, the singleton compositeness criterion is not asserted to be novel in isolation. The explicit conclusion here is that a genuine decomposition exists while finite factors are impossible, answering the CONCUR 2026 closure question. The illustrative proof above is self-contained. Searches of Spenner's later papers [2605.07031](https://arxiv.org/abs/2605.07031) and [2612.05989](https://arxiv.org/abs/2612.05989), exact question wording, author and title searches, WRS papers/answers, TruReTuring, Transoperability, IIS journal, Project Diderot and math.distributed found no directly stated earlier answer in this bounded audit. AFTD OP3013 concerns intersection width rather than this closure question. This is a candidate answer pending independent external review; no global priority claim is made.
