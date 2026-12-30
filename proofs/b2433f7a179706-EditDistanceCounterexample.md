# Hamming and edit-distance classifications are not identical

**Source.** Bathie–Fijalkow–Mascle, *The Trichotomy of Regular Property Testing*, ICALP 2025, [arXiv:2504.19152v2, §§1.2 and 7](https://arxiv.org/html/2504.19152v2#S7), conjectures that the edit-distance version has the same three classes with the same characterization. We give a counterexample to the proposed same-characterization statement for ordinary edit distance allowing insertions and deletions (distance to any word of the language). The existence or description of a possibly different edit-distance trichotomy is not settled here.

Over Σ={a,b}, consider

    L = (aa)* ∪ {w∈Σ*: |w| is odd}.

For even n the only accepted word of length n is a^n. For odd n every word is accepted. Therefore, for Hamming distance, a perfect completeness nonadaptive tester accepts all odd-length inputs without queries, and at even lengths samples O(1/ε) positions, rejecting as soon as it finds a b. The distance at even length is exactly the fraction of b's, so the rejection probability for an ε-far word is at least 2/3 with an appropriate absolute sample constant. The language is not Hamming-trivial: for even, arbitrarily large n, there exist accepted and ε-far words of the same length, so zero queries cannot work with perfect completeness. Equivalently the source's nontrivial lower bound gives Ω(1/ε), and the language is Hamming-easy.

For ordinary edit distance every word is at distance at most one from L: words of odd length already belong, and a single insertion converts every even-length word to odd length. Thus for each fixed ε>0 and sufficiently large n there are no ε-far inputs; the zero-query always-accept algorithm suffices. It is edit-trivial, contradicting the proposed identical characterization. The argument is also unaffected by standard normalization by the longer of the two word lengths.

The unrestricted edit-distance conjecture with the identical classes is therefore false. A distance variant that insists on the target having precisely the same length is not the ordinary edit-distance-to-language variant used in this counterexample, and we do not claim to settle such a variant.

Source §7 expressly distinguishes the same-characterization conjecture from the DFA complexity question. Searches of original source v2, author follow-ups, and public answer indexes in the bounded audit found no matching direct correction; the simple role of word length makes the distinction crucial. External review pending.
