# Complexity and structure of constrained self-crossover

Source: Hughes, [Undecidability of Adjacent Equality](https://arxiv.org/pdf/2608.27755v2#page=4), §4, explicitly asks for the complexity of determining whether L⊗_c L=L for context-free L. We show Π⁰₁-many-one-completeness, even on a fixed binary alphabet, and exact complexities for the regular representations.

Constrained self-crossover C(L) forms the words wz and yx from wx,yz∈L with |w|=|y| and |x|=|z|. Thus only equal-length input words participate, and one may switch at a common position. In particular L⊂C(L) by crossing a word with itself.

## Context-free languages

Membership in CFLs is decidable. Nonclosure is recursively enumerable: enumerate all equal-length pairs of words and all their common cut positions, testing whether the two originals belong to L and some crossed output does not. Thus closure belongs to Π⁰₁.

For hardness, reduce binary CFL universality (Π⁰₁-complete). Given K⊂Σ* with Σ={0,1}, effectively form the CFL
    L=(Σ*\(00Σ*)) ∪ 00K.
This consists of all words not beginning in 00, plus those beginning in 00 whose tail is in K. If K=Σ*, then L=Σ* and is closed. Otherwise choose w∉K. The words 01w,10w belong to L; crossing just after their respective first symbols generates 00w, which does not belong to L. This argument includes w empty. Therefore closure iff K is universal. If one starts from an arbitrary finite alphabet, encode its letters by equal-length distinct binary strings, and add the regular complement of the valid concatenations of codewords; the resulting binary CFL is universal iff the original is universal (injectivity of the fixed-length code). Standard CFL universality hardness thus applies on the fixed alphabet.

Even if we allow only the first-letter cut and restrict to words of length at least two, the same reduction works, by intersecting L with the length-at-least-two regular language. In the universal case it is then all words of length at least two and is closed under that cut. This avoids any convention about cutting empty strings.

## Structural criterion

Writing L_n=L∩Σ^n, and A_{n,i} for its projection onto coordinate i, we have
    C(L)=L iff every nonempty L_n is the full product A_{n,1}×...×A_{n,n}.
The product is always closed. Conversely choose any desired word from that product. Construct its prefix one coordinate at a time: once the first i−1 symbols have been realized by a word of L_n, switch at position i−1 to the suffix of an original word having the desired ith letter. Closure keeps the result in L_n. After n steps the arbitrary desired word is realized. The length-zero case is trivial.

## NFA and DFA inputs

From an NFA for L construct an NFA for C(L) by tracking two synchronized original-state paths and a bit indicating before/after the common cut. Before the cut, the observed output letter is used in the first path and an arbitrary guessed letter in the second; after it, reverse their roles. Both original paths must end in final states. A nondeterministic phase change takes place at the cut, possibly before or after all letters. The automaton has O(n²) states for n original states. Thus for an NFA input, closure is in PSPACE by standard regular-language inclusion, and is PSPACE-hard by the same prefix construction from binary NFA universality (the prefix surgery has polynomial description size).

For a DFA input the comparison is easier: take the product of the above NFA for C(L) with the complement DFA for L and decide emptiness (NL, and NL=coNL). The same prefix construction from DFA universality is a deterministic logspace reduction, implemented by reading the first two symbols before starting a copy of the original DFA. DFA universality is NL-hard by reachability, even over a binary alphabet. Therefore closure is NL-complete for DFA inputs, PSPACE-complete for NFA inputs, and Π⁰₁-complete for CFL grammars.

Status: complete solution of the source's §4 question together with the regular restrictions. Searches using the latest paper, WRS full source/keyword indexes, IIS actual claims, TruReTuring and Transoperability lists and related literature found no matching prior solution; aiXiv public-index search found no result but its complete corpus endpoint was inaccessible. External review and priority remain pending.
