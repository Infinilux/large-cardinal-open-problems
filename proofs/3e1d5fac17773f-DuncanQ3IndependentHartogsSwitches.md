# Independent Hartogs switches with failure of choice on the reals

**Draft for independent review.** This answers [Hope Duncan, *A note on the modal logic of symmetric extensions*, arXiv:2605.05462v1, §4.2, Question 3](https://arxiv.org/html/2605.05462v1#S4.SS2). Use the paper's symmetric-extension reading of Definitions 4.4–4.5 and its ZF + SVC setting. The standard use of continuum values as switches goes back to [Hamkins–Löwe, *The modal logic of forcing*](https://arxiv.org/abs/math/0509616); the change here is to record the continuum value without asserting that the corresponding power set is well orderable.

For a set X, let h(X) be its Hartogs number, the least ordinal that does not inject into X. For n<ω, use the uniformly expressible sentences

\[s_n:\quad h(\mathcal P(\aleph_{3n+1}))=\aleph_{3n+3}.\]

All alephs are calculated in the model evaluating the sentence. In fact, for every W satisfying ZF + SVC and every a⊆ω in W, there is a symmetric extension N of W in which sₙ holds exactly for n∈a, and N has an infinite Dedekind-finite set of reals. Accordingly, in every world of the standard symmetric multiverse, one can use the current pattern and change any selected bits while preserving the others. The endpoint failure of choice is inside every power set used by a switch, not at a remote higher rank. This does not address mixed independence with buttons or the paper's separate question without SVC.

## 1. Realizing the pattern in an ordinary ZFC extension

By Blass's theorem, stated as part of Duncan's Theorem 2.4, first force AC over W by set forcing. The chosen pattern a remains a set of natural numbers. Work in the resulting ZFC model and perform the following full-support iteration of length ω (each stage itself has two steps).

At the start of stage n, calculate μ=ℵ₃ₙ and κ=μ⁺ in the current model. First, if needed, collapse the cardinality of P(μ) onto κ using the collapse with partial functions of size <κ (a generic surjection from κ onto the former cardinality). This forcing is <κ-closed. It preserves κ and all smaller cardinals and does not add subsets of μ. In the resulting model 2^μ=κ, including the case where no forcing was needed. Consequently κ^{<κ}=κ: for each nonzero θ<κ, a θ-sequence in κ can be coded by a θ-sequence of subsets of μ, and θ·μ has cardinality μ.

The second step sets 2^κ to κ⁺ if n∈a and to κ⁺⁺ if n∉a; these symbols denote the cardinals after the first step.

- If 2^κ is at least the specified value δ, use the <δ-closed collapse onto δ when needed. It preserves δ and the smaller cardinals and adds no subsets of κ. The old set of subsets of κ then has cardinality δ. This covers every n∈a.
- Otherwise n∉a and 2^κ=κ⁺. Use Add(κ,κ⁺⁺) with conditions of size <κ. Closure is by unions and κ⁺-cc follows by the generalized Δ-system lemma from κ^{<κ}=κ. Thus the cardinals in question are preserved. The generic columns give at least κ⁺⁺ distinct subsets of κ. For the upper bound the forcing has size κ⁺⁺ and every nice name for a subset of κ is described by at most κ conditions. The relevant cardinal arithmetic in the preforcing model is (κ⁺)^κ=(2^κ)^κ=κ⁺ and (κ⁺⁺)^κ=κ⁺⁺, since functions from κ to the regular κ⁺⁺ have bounded ranges. There are therefore at most κ⁺⁺ nice names, giving the exact required value.

Fix n and work just after stage n, writing κₙ=ℵ₃ₙ₊₁ at this stage. In the next stage the first μ is precisely the current κₙ⁺⁺; its first forcing is <κₙ⁺⁺⁺-closed and the subsequent forcing in that stage is at least as closed. Every further stage of the tail remains <κₙ⁺⁺⁺-closed: prior steps preserve that ordinal as a cardinal, and the later first and second thresholds are at least that high. A full-support iteration of <λ-closed posets forced to have that closure, for fixed regular λ=κₙ⁺⁺⁺, is <λ-closed: for any descending sequence of length <λ, construct its common bound recursively on coordinates, letting the already chosen lower part force that the coordinate values form a descending sequence and taking a name for a bound. This argument also verifies inductively the preservation of λ at the intermediate endpoints. Thus the tail, including the limit, preserves the relevant cardinals and P(κₙ). No disappearing or shifting aleph below the protected threshold changes the statement at n. The final ordinary extension U satisfies ZFC and, for every n, has

\[2^{\aleph_{3n+1}}=\begin{cases}\aleph_{3n+2},&n\in a,\\\aleph_{3n+3},&n\notin a.\end{cases}\]

The AC-restoring forcing and this ordinary iteration can be combined into one ordinary set-forcing extension U=W[H]. For the two-step identification one may take an actual name for the iteration in the given first extension, and work below a condition in its generic forcing that the name is a poset. This uses the truth lemma and ordinary two-step set forcing, not a general maximum principle in W.

## 2. A single symmetric extension of W with the prepared cardinal arithmetic in Hartogs form

Let Q=Fn(ω×ω,2) add countably many Cohen reals, one per row. Form over W the product of the ordinary forcing leading to U with Q; the normal filter of subgroups is generated by pointwise stabilizers of finite sets of rows for the group of **finite** permutations of ω acting on Q, acting trivially on the first factor. Finite permutations and their supports are the same in W and U. This gives directly a symmetric extension N of W with

\[U\subseteq N\subseteq U[c],\]

where c is the Q-generic object over U. For the first inclusion, all names lifted from the first factor are hereditarily fixed by the group. The ordinary product identifies the full extension with U[c].

Write cᵢ for the i-th coordinate real, and A={cᵢ:i<ω}. Each cᵢ has support {i}, and the name for A is invariant under all permutations, so A and all its elements lie in N. Distinct coordinates are forced distinct, and A is infinite in N. For completeness, suppose a hereditarily symmetric name ḟ yields an injection from ω into A. The assertion that the evaluated f is such an injection is absolute to the full product extension. Let E be a finite support of ḟ. Below a condition forcing injectivity, take a stronger product condition (p,q) and n forcing ḟ(n)=ċᵢ for some i∉E; this is possible since an injection cannot have its range in the finitely many rows E. Pick j outside E and outside the rows mentioned by q, with j≠i. Transpose i and j. The transposition fixes ḟ and the first coordinate p, while q and its image are compatible (their common row data are identical and row j was fresh). A common extension forces ḟ(n)=ċᵢ and ḟ(n)=ċⱼ, contradicting distinctness. Thus A is Dedekind-finite. This is the usual first Cohen-model argument, applied directly to the product to avoid needing an abstract symmetric iteration identification.

Over U the forcing Q is countable. It preserves all cardinals and the value of 2^κ for every infinite cardinal κ: in U, names for subsets of κ are coded by subsets of κ×Q, so there are at most (2^κ)^U such names and all old subsets remain. Consequently U, N and U[c] have the same ordinal cardinals: all old bijections are in N, and no new collapse of an old cardinal is possible in N since none exists in U[c]. Let δ=(2^κ)^U, for κ one of the designated cardinals. An old injection δ→P(κ)^U has its graph in U and therefore in N. On the other hand, an injection δ⁺→P(κ)^N would also be one into P(κ)^{U[c]}, impossible. The shared ordinal successor cardinal is δ⁺, and restricting the old injection gives injections from all ordinals below it. Thus

\[h(\mathcal P(\kappa))^N=\delta^+.\]

For κ=ℵ₃ₙ₊₁ this is ℵ₃ₙ₊₃ when n∈a and ℵ₃ₙ₊₄ when n∉a. The Dedekind-finite set A is a subset of P(κ) in each case, so these switch states do not require that power set to be well orderable. In the symmetric multiverse over a ZFC ground, each world satisfies SVC by Duncan's Theorem 2.4, and its whole current truth pattern exists by Separation using the uniform formula for sₙ. The construction can be repeated there for every desired new pattern, establishing independence and the stated form of failure of choice.
