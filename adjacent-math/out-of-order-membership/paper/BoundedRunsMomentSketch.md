# Logarithmic space for out-of-order membership in bounded-run languages

**Candidate complete answer to the explicit question after Proposition 5.3** of Amarilli–Labbé–Paperman, [*Out-of-Order Membership in Regular Languages*, arXiv:2602.13100v2, §5](https://arxiv.org/html/2602.13100v2#S5), formal [ICALP 2026](https://doi.org/10.4230/LIPIcs.ICALP.2026.161). The paper asks if its O(√n) space bound is optimal for a*b*a*b*a*b* and general fixed alternations, or if logarithmic space may suffice. We prove a tight Θ(log n) deterministic space bound for (a*b*)^k and (a*b*)^k a* for each fixed k≥1, including the original six-block language k=3. The problem is language membership on the original alphabet, not evaluation in the syntactic monoid with extra neutral symbols.

## 1. A bounded-run word is uniquely characterized by finitely many moments

Fix a finite alphabet Σ and a constant R≥1. For a word w of length n define the integer positional moments
M_{c,d}(w)=Σ_{i∈[n]: w_i=c} i^d,    c∈Σ, 0≤d≤R.
Suppose a candidate word v of length n has at most R nonempty maximal constant runs, and all its displayed moments agree with w. We claim v=w, even if w has arbitrarily many runs.

For each c, the binary indicator 1_{v_i=c} changes value at most R−1 times. Choose a real polynomial P_c(t) by taking the product over its switching positions j of (t−j−1/2), and multiply by a sign so that P_c(i)>0 exactly when v_i=c and P_c(i)<0 otherwise. This includes an empty product (constant +1 or −1). The sign alternates precisely at the desired half-integer roots, with no zero at integer input positions. Degree is at most R−1.

Moment equality implies
Σ_{i=1}^n P_c(i)(1_{v_i=c}−1_{w_i=c})=0
by expanding the polynomial. Every term is nonnegative: if v_i=c and w_i≠c, the polynomial is positive; if v_i≠c and w_i=c, it is negative and the indicator difference is −1. If any indicator differs the corresponding term is strictly positive. Hence all indicators agree for all i and c. This proves the claim.

## 2. Exact logarithmic-space algorithm

The paper's original model streams every position-symbol pair exactly once in arbitrary order, with known n. Maintain all M_{c,d} by adding i^d when the pair (i,c) arrives. Each integer is between 0 and n^(d+1); there are constantly many integers, so the stored bits are O(log n). The arithmetic for fixed d also fits O(log n) working bits.

At the end enumerate all words with at most R runs by enumerating their run endpoints and letters. This uses O(log n) working bits because R and Σ are fixed. For each candidate, compute its moments and test whether it belongs to the fixed regular language L (using its finite automaton, for example by generating the candidate's letters). Accept if a candidate in L has the same moments as the stream word. If w∈L and L only contains words with at most R runs, the correct candidate appears. Conversely by the preceding uniqueness lemma any matching candidate is precisely w. Thus the algorithm is exact. Enumeration is only finite postprocessing within the proved logarithmic memory budget, and the mathematical certification works for all word lengths without exhaustive case proof.

Both (a*b*)^k and (a*b*)^k a* have at most 2k and 2k+1 nonempty runs respectively. The algorithm applies with these fixed R values. Section 2 of the paper counts persistent bits between streamed elements, allowing arbitrary per-element computation; our procedure in fact can do the final search with O(log n) temporary bits too. The construction does not require randomness, error probability, or access to earlier streamed entries.

## 3. Matching lower bounds

Adapt the fooling-set construction of Proposition 5.1 in the source. Take m≥2, length n=2m+2(k−1), and for 1≤i≤m−1 let the first part of the stream consist of all odd positions among the first 2m word positions, carrying a at the first i odd positions and b at all the other odd positions. Also supply the identical fixed suffix (ab)^(k−1) at the final 2(k−1) positions. This common-domain first part can be received in the same position order for all i. For i<j define the second part on the even positions of the first 2m letters: a at the first j even positions, b at the rest.

Combining the first partial word for j with this second part gives
(aa)^j (bb)^(m−j) (ab)^(k−1),
starting with a and ending with b, with exactly k b-runs. Combining instead the first partial word for i gives
(aa)^i (ba)^(j−i) (bb)^(m−j) (ab)^(k−1),
also starting with a and ending with b, now with k+j−i>k b-runs. On words starting with a and ending with b, either target language admits exactly those having at most k b-runs. Thus the second stream distinguishes these first-part states. Every pair i<j is distinguishable, giving at least m−1 states after the first part and hence Ω(log n) bits. A common extra a prefix handles intervening odd lengths, so this bound holds uniformly for all sufficiently large n. Together with the upper bound, both languages have Θ(log n) space complexity.

## Scope and provenance

The formal §5 and latest v2 (2026-05-08) explicitly leave this language complexity open after Proposition 5.3; its heading says evaluation, but the surrounding text and question deal with membership on the alphabet. We resolve that exact question and the stated fixed-k generalization, counted as one. The source's O(√n) algorithm and Proposition 5.1 fooling-set idea are credited; the new candidate contribution is the moment-uniqueness lemma and general logarithmic-space construction. No claim is made for repeated streaming positions, default unstreamed letters, or syntactic monoid evaluation.

The authors' official publications pages, their Oct2026 follow-up arXiv:2610.16610 (different conditional query model), Sept2026 presentation and current formal paper were checked. Actual WRS index (12,572 papers), IIS, aiXiv, Hexagon and Transoperability catalog, plus targeted source/author/title/phrase searches including Zenodo/EvidencePress, revealed no matching answer. This bounded search does not establish global priority; external review pending.
