# Exact probabilistic membership for reversal matching and Shamir's factor language

Candidate answers to two explicitly unresolved languages in Amarilli–Monet–Raphaël–Salvati, *On the Complexity of Language Membership for Probabilistic Words*, STACS 2026, [DOI 10.4230/LIPIcs.STACS.2026.5](https://doi.org/10.4230/LIPIcs.STACS.2026.5), [latest arXiv:2510.08127v2, §8](https://arxiv.org/html/2510.08127v2#S8). Both are #P-hard under the paper's polynomial-time Turing reduction convention, and hence FP^#P-complete in its rational-output sense. For the reversal language the hardness already holds for DCCCP over the binary subalphabet; for Shamir's language it holds for ordinary partial-word completion counting. The separate fixed-k ambiguous NFA question has been addressed in v2 Proposition 7.6 and is not claimed new.

A probabilistic word has independent letters with specified distributions. All random positions in our construction are independent fair bits and all other positions are fixed letters. We use the original source's #P-hard positive partitioned 2-DNF counting problem (Theorem 3.3); the proof works for any monotone 2-DNF.

## 1. A common exact-probability reduction

Let x∈{0,1}^n be a uniformly random assignment to a given monotone 2-DNF with m clauses, each clause a conjunction of two different positive variables. Pad with unused variables if necessary to ensure n≥3; their contribution to the total assignment count is easy to divide out. For each clause i generate a separate random vector y_i in which its two clause coordinates are fixed to 1 and all other coordinates are independent uniform bits. Conditional on x,
    Pr(y_i=x | x) = q · 1_{x satisfies clause i},   q=2^{−(n−2)}.
For an integer t≥1, create t independent such vectors for each clause. Denote by E_t the event that at least one of these mt candidates equals the shared assignment x. If s(x) clauses are satisfied, conditional independence of the candidates gives
    Pr(not E_t | x)=(1−q)^{t s(x)}.
Writing N_s for the number of assignments satisfying exactly s clauses, we have
    2^n Pr(not E_t)=Σ_{s=0}^m N_s ((1−q)^t)^s.
Thus querying exact Pr(E_t) for t=1,…,m+1 evaluates a degree-at-most-m polynomial at m+1 distinct rational points (since 0<q<1). Recover its constant N₀ by rational interpolation and subtract it from 2^n to count satisfying assignments. All vector instances have total size polynomial in m,n; each rational input, output and matrix entry has polynomial bit length (exponents at most m(m+1), base denominator 2^{n−2}), and exact interpolation requires polynomial bit complexity using standard integer/rational algorithms. This is a Turing reduction in precisely the sense of the source. We now realize the event using the two fixed languages.

## 2. Reversal matching language

Let Σ={0,1,#} and
    L_eq={ v # u # w # u^R # z : v,w,z∈Σ*, u∈{0,1}* }.
For any fixed t, create probabilistic binary blocks B₀=0 x 1 and B_i=1 y_i^R 0 for all mt independent candidates (index them in any fixed order). Form the word
    # B₀ # 0 # B₁ # ⋯ # B_{mt} #.
All hashes and the dummy block 0 are fixed. All other random letters range independently over {0,1}. There are no consecutive hashes, so a matched u must be an entire nonempty block. The length-one dummy block occurs only once and cannot take part in a matched pair. All candidate blocks start with 1 and end with 0, so no two of them are mutual reversals. The single assignment block starts with 0 and ends with 1, so the only possible matching pair consists of B₀ and a later candidate. The dummy block ensures their delimiters do not overlap, even for the first candidate, as required by the four literal hashes of L_eq. The pair reverses exactly when y_i=x, and hence membership of the word is exactly E_t.

It follows that exact #pM(L_eq) is #P-hard. Since each random letter is a uniform binary choice, an oracle for DCCCP with Σ'={0,1} supplies the probability by dividing the integer count by a known power of two. The deterministic language is decidable in polynomial time (scan candidate binary blocks and compare reversed pairs); therefore DCCCP belongs to #P, and the source's general upper bound gives #pM in FP^#P. In particular this establishes completeness for DCCCP under polynomial-time Turing reductions. We make no claim here about ordinary CCP when '?' can also be completed by '#'.

## 3. Shamir's factor language

Use the formulation from Shamir (1971), DOI 10.1016/S0019-9958(71)90455-4: words s2v over {0,1,2} with s,v binary and s^R a contiguous factor of v. Equivalently, for two independent probabilistic binary words u and v, compute the probability that u is a factor of v (write the input as u^R 2 v).

Encode a bit by h(0)=000, h(1)=010. For the shared assignment x take the pattern
    u=1110 h(x₁)…h(x_n) 0.
For each candidate vector y_i in the reduction, form the block
    V_i=1110 h((y_i)_1)…h((y_i)_n) 0
and let v be the concatenation of all blocks. Each h-codeword has at most one 1, separated from any other 1 by zeroes; each entire block ends in 0, and its marker 111 appears exactly at the start. Consequently an occurrence of u in v must start at one of these markers. The fixed equal block lengths force the entire pattern to equal that candidate block, and the injective bit encoding yields y_i=x. Again the event is exactly E_t. Each random input bit appears in only one varying position of the h-encoding, so the resulting pattern and text are independent probabilistic words with independent position distributions, as required.

The interpolation therefore proves #pM-hardness for Shamir's language. In fact ordinary CCP over {0,1,2} is #P-hard: use the partial input u^R 2 v in which wildcards may formally be completed by all three symbols. Any completion with an additional 2 is rejected because the language has exactly one separator 2 and binary sides. Thus its accepted completions are precisely the valid binary completions in our reduction. Dividing the ordinary CCP count by 2 to the number of wildcard positions yields Pr(E_t). Ordinary CCP is in #P by guessing all substituted letters and deciding whether a string is in the fixed factor language in polynomial time; the probabilistic membership function is in FP^#P by the paper's general result.

## Provenance and limitations

The latest v2 is important: Proposition 7.5 concerns a partial pattern with existential completion and a random text, a distinct event from equality of two independent random patterns; Proposition 7.6 settles bounded-ambiguity NFAs. The open questions concerning the two exact languages remain in §8. Direction tags and the marker 111 are standard kinds of encodings used in the source itself, especially its Propositions 3.6 and 7.5. The contribution here is the independent candidate repetition and probability interpolation which extracts the number of satisfying assignments without conflating existential completion and random matching. The direct checks of current WRS research/answers, TruReTuring, Transoperability, IIS, ProjectDiderot and mathematics.distributed.systems, and ordinary semantic searches found no matching answer to these two current questions. Candidate complete proofs subject to external review and further priority checks.
