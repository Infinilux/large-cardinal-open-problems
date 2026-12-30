# Sequential limits suffice globally for generalized Borel functions

**Status.** Candidate affirmative answer to the **global generation subquestion** of Motto Ros–Pitton Question 8.1, not a solution of the separate rank-by-rank double-limit subquestions. This is a paper proof, independently checked by a second automated reviewer; it has not undergone human peer review.

**Source.** Luca Motto Ros and Beatrice Pitton, *Generalized Baire class functions*, [arXiv:2411.17650v1, pp. 30–31, Question 8.1](https://arxiv.org/pdf/2411.17650v1#page=31); J. Symbolic Logic, online 12 Nov 2025, [DOI 10.1017/jsl.2025.10163](https://doi.org/10.1017/jsl.2025.10163). The arXiv's only indexed version is v1. The authors ask whether for regular λ and X,Y in their class M_λ the λ⁺-Borel functions can be generated from continuous functions under ordinary pointwise κ-limits, with κ ranging over the regular cardinals at most λ. Their Theorem 4.5 uses these limits together with Fin_λ-limits, and their Theorem 4.8 uses one modified finite directed set. It is the elimination of nonsequential limits from the global generating operation that we establish.

## 1. Statement

Work in the source's standing hypothesis 2^{<λ}=λ, with λ uncountable and regular. Let X,Y∈M_λ, i.e. the source's generalized metrizable spaces of weight at most λ. Write
```
Seq_λ(X,Y)
```
for the smallest collection of functions X→Y that contains the continuous functions and is closed under limits of pointwise-convergent sequences indexed by any infinite regular cardinal κ≤λ. This is the D-closure convention of the paper's §4, for D={κ:κ infinite regular, κ≤λ}; no uniform bound on construction rank is imposed. If one includes finite ordinal directed sets, they do not change this class.

**Theorem.** Under exactly the above assumptions,
```
Seq_λ(X,Y) = { f:X→Y : f is λ⁺-Borel measurable }.
```
In particular, all regular-cardinal sequential limits together suffice globally; genuine nonsequential Fin_λ-directed nets need not be used in a generating family.

There is a broader version under a clopen basis of size ≤λ for X and a metric/uniform neighborhood parametrization for Y, discussed in §5. The stated theorem is already the full first subquestion of Q8.1. We do not infer the two proposed exact formulas at limit complexity levels from this global equality.

## 2. Finite continuous operations preserve sequential generation

For this lemma we permit the notation Seq_λ(X,Z) for arbitrary topological codomains Z, even when an intermediate product is not under discussion in the source. Let Y_1,...,Y_n,Z be topological spaces and H:Y_1×...×Y_n→Z continuous. If
```
f_i ∈ Seq_λ(X,Y_i) for 1≤i≤n,
```
then the pointwise composite x↦H(f_1(x),...,f_n(x)) belongs to Seq_λ(X,Z).

For completeness, we give the closure proof without assuming that the same cofinality or construction rank generates all inputs.

When all inputs are continuous the conclusion is immediate. Inductively suppose the conclusion holds whenever the first k inputs are generated functions and all remaining inputs are continuous. Fix any such first k inputs and continuous last n-k-1 inputs, and consider the collection of all g:X→Y_{k+1} for which replacing the (k+1)-st input by g makes the pointwise composite belong to Seq_λ(X,Z). By the induction hypothesis this collection contains every continuous g. It is closed under each allowed κ-limit: if g_α converge pointwise to g, then at each x all the other input coordinates are fixed, and continuity of H gives pointwise convergence of the composites; closure of Seq_λ(X,Z) gives the claim. Consequently it contains Seq_λ(X,Y_{k+1}), by the *minimality* of that closure. Induction on k completes the proof.

This argument is valid for arbitrarily nested transfinite constructions and does not synchronize sequences of different lengths. Equivalently one could prove it by induction on the transfinite ranks of the inputs. In particular it applies to the discrete two-point space 2, Boolean negation and disjunction, and the continuous switching operation
```
S:2×Y×Y→Y,   S(1,u,v)=u,  S(0,u,v)=v.
```
The latter is continuous because 2 is discrete and the restrictions to the two clopen pieces are coordinate projections. Thus the lemma does not need additive, convex, or extension properties of Y.

## 3. Generating indicators of every Borel set

First let X have a clopen basis of cardinality at most λ. This holds for every X∈M_λ in the regular uncountable setting, by the source's Theorem 2.1 (equivalently X embeds in the bounded-topology space λ^λ, whose basic cylinders are clopen; there are at most λ of them since λ^{<λ}=λ).

Let
```
G = { A⊆X : 1_A ∈ Seq_λ(X,2) }.
```
All clopen sets are in G because their indicator functions are continuous. The finite continuous-operations lemma implies closure under complements and finite unions. We show G is closed under unions of δ members, for every cardinal δ≤λ, by induction on the cardinal δ.

For finite δ this is proved. Take an infinite cardinal δ≤λ and a family (A_i)_{i<δ} in G. Choose an increasing cofinal sequence (δ_α)_{α<cf(δ)} of ordinals strictly smaller than δ. By induction on the union cardinality,
```
B_α = ⋃_{i<δ_α} A_i
```
belongs to G for every α, since |δ_α|<δ. The cardinal cf(δ) is infinite regular and at most λ. For every x, the indicator 1_{B_α}(x) is eventually constant at 1 if x belongs to the whole union, and is constantly 0 otherwise. Hence
```
1_{⋃_{i<δ} A_i} = lim_{α<cf(δ)} 1_{B_α}
```
belongs to Seq_λ(X,2). This proves closure of G under the desired arbitrary unions, including unions of size λ.

As open sets are unions of at most λ basic clopen sets, all open sets are in G. It follows from the definition of the λ⁺-Borel algebra, generated by opens under complements and unions of cardinality at most λ, that every such Borel set lies in G.

Notice that the induction here is on the *cardinality of the union*, not on Borel rank, and does not require λ to be regular. Regularity of λ in the main theorem is only used for the source's topological setting. In particular this argument does not claim that rank of the resulting indicator agrees with the rank of its Borel set.

## 4. From indicators to arbitrary functions

Suppose X has the same clopen basis, Y is any nonempty topological space, and y_* ∈Y is a fixed default point. Let (A_i)_{i∈I} be a pairwise disjoint family of λ⁺-Borel sets in X, |I|≤λ, and for each i let y_i∈Y. Define
```
g(x) = y_i if x∈A_i,
     = y_* if x is in none of the A_i.
```
We claim g is in Seq_λ(X,Y). For one piece this follows by applying the continuous map 2→Y that takes 1 to y_i and 0 to y_* to its generated indicator. For finitely many pieces use the switching operation successively and the finite-operations lemma. (Constant maps to Y are continuous.) For an infinite cardinal δ=|I|, enumerate I by δ and proceed by induction on δ exactly as in §3: truncate to the pieces with index i<δ_α for a cofinal sequence of length cf(δ), using the default elsewhere. Each truncated function is generated by the induction hypothesis, and each x has its prescribed value eventually (or the default at all stages). Thus their cf(δ)-limit is g. This proves the claim for every λ⁺-Borel partition of size at most λ and any assignment of representatives to its cells; there is no bound on |Y|.

Return now to the source's regular uncountable λ and M_λ spaces. By its Theorem 2.1, work without loss of generality with Y a subspace of λ^λ in the bounded topology. Homeomorphisms of codomain preserve membership in Seq and Borel measurability; this follows from continuity under limits, applied to the map and its inverse. Let f:X→Y be λ⁺-Borel measurable. For each α<λ and every t∈λ^α with N_t∩Y nonempty, choose y_t∈N_t∩Y. The cylinders N_t∩Y form a clopen partition of Y of size at most λ; the cardinal bound follows from λ^{<λ}=λ, which in turn follows from regularity and 2^{<λ}=λ. Define
```
g_α(x) = y_{f(x) restricted to α}.
```
Each g_α is constant on the Borel partition given by the f-preimages of those cylinders. The claim therefore gives g_α∈Seq_λ(X,Y). For every x and every basic neighborhood of f(x) given by a prefix of length β<λ, we have g_α(x) in that neighborhood whenever α≥β. Thus f=lim_{α<λ}g_α, an allowed regular-cardinal limit. This proves inclusion of every Borel f in Seq_λ(X,Y).

For the reverse inclusion, continuous functions are Borel and the λ⁺-Borel functions are closed under every allowed κ-limit. Indeed for a clopen U⊆Y and a convergent sequence (f_α)_{α<κ},
```
f^{-1}(U) = ⋃_{α<κ} ⋂_{α≤β<κ} f_β^{-1}(U),
```
because membership in U is eventually correct for the pointwise limit. The right side is Borel since κ≤λ. Every open subset of Y is a union of ≤λ basic clopen sets. This establishes closure under limits and proves the reverse inclusion by minimality. It is also precisely the relevant special case of the already known reverse direction of source Theorem 4.5.

Empty domains or codomains cause no problem: an existing map into an empty codomain must have empty domain, and its unique map is continuous. This concludes the theorem.

## 5. Further scope and what remains open

The argument is more general than the regular-cardinal instance: for singular λ with 2^{<λ}=λ and μ=cf(λ), the indicator and partition lemmas remain valid whenever X has a clopen basis of size ≤λ. If Y is a μ-metrizable space of weight ≤λ as in the source, quantize any Borel f using, at each accuracy stage α<μ, an open ball cover of Y of size ≤λ, replacing it by the disjoint Borel partition obtained by subtracting all earlier balls in a fixed enumeration. Representatives can be chosen from nonempty cells of the partition (or from the corresponding balls). The sizes of balls shrink along a coinitial neighborhood sequence and g_α→f pointwise. Since μ is regular, the limit is allowed. The source's Theorem 4.5 reverse closure direction supplies the converse for these hypotheses. In particular, when μ=ω we should retain the zero-dimensional (clopen-basis) condition on X; without it the universal generalization is false (e.g. X a connected interval, Y=2: continuous functions and all limits are constant, while Borel maps need not be constant).

There is a separate elementary consequence about the global branch of Q8.3: for any λ and any regular κ≤λ, the order-preserving map p:Fin_λ→κ given by p(d)=max(d∩κ) with value 0 on the empty intersection is cofinal. Reindexing a convergent κ-sequence by p gives a convergent Fin_λ-net. (Indeed more generally Fin_λ has order-preserving cofinal maps to all directed sets of size ≤λ, by recursively taking finite upper bounds.) The global generation assertion of Q8.3 follows under source Theorem 4.5's hypotheses from that theorem alone; it is not an independent new proof milestone here.

We do not claim λ-limits alone suffice: the source gives examples where closure under only λ-limits captures only finite levels. The use of all relevant smaller regular cofinalities is essential to our induction. Nor does our proof identify exact rank costs of indicators, arbitrary unions or partitions. The limit-level identities in Q8.1, the rank-by-rank clause of Q8.3 and Q8.4 are expressly not settled by the global argument. Also the separate non-collapse and intermediate-Borel-hierarchy problems analyzed in later work are not addressed.

The result is a structural closure theorem: every generalized Borel map on the entire space class specified by Q8.1 is obtainable from continuous maps without invoking a nonsequential directed net. It uses finite operation closure and induction on cardinal arities rather than reproducing the source's Borel-rank induction, and is consistent with the source's obstruction to a single sequential limit at certain limit ranks.

## 6. Bounded prior search

Bounded source/novelty audit, 29 Dec 2026: arXiv lists only 2411.17650v1; §2 Theorem 2.1, §4 exact closure definition and Theorem 4.5, §8 Q8.1 and Q8.3 checked. Direct web searches for exact title/DOI/authors + Q8.1/regular-cardinal sequential closure, corrections/Tukey, and candidate proof keywords identified the original paper, adjacent literature and follow-up but no matching sequential-only arbitrary-space proof. Four actual Hexagon catalog searches (identifier, title, author keywords and generalized sequential Baire limits) returned zero works. The Semantic Scholar citing-list API returned HTTP 429, hence that list was not checked. Fresh main backlog (742 lines) and checked local repository grep showed no matching item. The published JSL abstract and Pitton’s 2026 BSL thesis abstract were accessible; their full journal/thesis PDFs were not available through attempted authorized public links, so we make no claim about the exact text of the inaccessible versions. The source's Theorem 4.5 and its Proposition 4.6, and its distinction between global generation and rank-by-rank limits, are explicitly retained. The authors’ follow-up [arXiv:2511.15663v2, revised 28 Sep 2026, Corollary 7.21](https://arxiv.org/pdf/2511.15663v2#page=54), explicitly referring again to Q8.1, gives a consistent example where λ-limits alone suffice on a special space with collapsed hierarchy; this is not the arbitrary-space global Q8.1. The 2026 doctoral thesis abstract of Pitton in [BSL 32(4), pp.629–631](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/issue/3A784FBA2B65B6CB426E460B8F4D94A4) still describes sequential limits together with Fin_λ-limits. No assertion of global first priority.
