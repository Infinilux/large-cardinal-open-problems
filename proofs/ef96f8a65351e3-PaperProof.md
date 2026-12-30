# A parameter-free Σ₃ definition of the mantle need not reduce to Σ₂

**Source and scope.** Gabriel Goldberg, *Usuba's theorem is optimal*, Journal of Mathematical Logic 26 (1) (2026), DOI [10.1142/S0219061324500259](https://doi.org/10.1142/S0219061324500259), [author PDF, p.16, Question 4.5](https://math.berkeley.edu/~goldberg/Papers/UsubasTheoremIsOptimal.pdf#page=16), asks whether the mantle can be Σ₃-definable but not Σ₂-definable and whether it can be Π₃-definable but not Σ₃-definable. We address the **first** question in the parameter-free sense (the paper explicitly mentions parameters when allowing them in Theorem 2.5 and Proposition 4.4). This does not claim non-Σ₂-definability *with arbitrary set parameters*: the constructed mantle is L[A], hence is low-complexity definable if A is named. In fact, a sufficiently high block index as ordinal parameter also permits a Σ₂ definition in this construction: existentially certify the block calculation, decode its unique A, and use x∈L[A]. Thus we exclude neither set- nor ordinal-parameter Σ₂ definitions. No large-cardinal hypothesis is used. The second question is not settled here.

**Theorem.** Relative to ZFC, there is a universe W of ZFC whose mantle is parameter-free Σ₃-definable, but for every parameter-free Σ₂ formula φ(x) there is a set x for which φ(x) in W has the wrong truth value to define the mantle. In fact the mantle is L[A] for a subset A of ω₁, and W has no large-cardinal requirement.

We give the forcing construction over L. As usual, the class-forcing presentation can be made over a model of ZFC with a definable global well-order; only set recursions and the standard progressively closed Easton class product are used.

## 1. An admissible class of posets over a fixed small forcing

Work first in L. Put δ=ω₁ᴸ, and let R=Add(δ,ω) consist of partial functions δ×ω→2 of cardinality <δ, ordered by extension, with empty top condition. It is <δ-closed and has size δ (GCH in L). Write x_n for the nth Cohen subset of δ. The names for these sets are fixed throughout.

For a regular L-cardinal λ>δ, say that an R-name Q-dot for a set poset with top is **λ-admissible** if, in L, there is a set poset T with top which is <λ-closed in L and a projection

    π : R×T → R*Q-dot

whose first coordinate is the original R coordinate. A projection is top-preserving, order-preserving, and has the usual property that every strengthening of the image of a condition can be refined to by the image of a stronger source condition. We use set-sized presentations of iterations and the usual harmless identification of equivalent names below a condition. The projection data, not merely its existence, are selected in the recursive construction. The trivial poset is admissible.

**Fact 1 (countable products).** Suppose in L that ⟨Q-dot_i,T_i,π_i:i∈I⟩ is a sequence indexed by a finite or countably infinite set I, with every Q-dot_i λ-admissible. The R-name for the full-support product of the Q-dot_i in the R-extension is λ-admissible, witnessed by the full-support product T=∏T_i in L. Indeed T is <λ-closed. The projection sends (r,⟨t_i⟩) to (r,the sequence of Q_i-coordinate names of π_i(r,t_i)). This is order-preserving. To lift a target strengthening, enumerate I, and use π_i for one coordinate at a time, successively strengthening r and that coordinate t_i. At earlier coordinates, further R-strengthenings preserve the obtained inequalities. The countably many r-refinements have a common lower bound in R, since δ=ω₁ᴸ. This lower bound together with the selected t_i's lifts the target. (Finite I is the same argument.) This is a projection with the same R coordinate.

**Fact 2 (relative distributivity).** Let A=R*P-dot be a set iteration, using an R-name for a poset P-dot, of forcing size <λ in L. If Q-dot is λ-admissible, then after A forcing, the fixed poset Q-dot evaluated by the R-generic is <λ-distributive.

Proof: π for Q gives a projection

    (R*P-dot)×T → R*(P-dot×Q-dot),

viewing both sides as A followed by their last factor. On a source condition ((r,p-dot),t) keep the A condition and use the Q-coordinate of π(r,t). For lifting, a target strengthening may use an A-name for a Q-condition; strengthen the target A-condition to identify that condition with an R-name for a member of Q-dot. Such R-names exhaust the elements of Q in the R-extension. Since equality/order among conditions of the fixed Q are statements about the R-extension, the R-coordinate of this strengthened A-condition forces the required Q-inequality. Otherwise an R-strengthening contradicting the inequality could be combined with the P-condition, which is forced to be a P-condition. Apply π's lifting property in R×T and retain the P-name at the new R-coordinate. This gives the required lift.

The forcing A is λ-cc; by Easton's lemma, T (which is <λ-closed in L) is <λ-distributive after A. By the projection, any Q-extension over the A-extension is an intermediate model of a T-extension over it (one may force with the quotient to see this). Consequently Q adds no new ordinal sequences of length <λ, as claimed.

**Fact 3 (small-subextension posets).** Suppose S⊆ω belongs to L, R_S=Add(δ,S), and Q-dot_S is an R_S-name such that R_S forces Q-dot_S is <λ-closed, where λ>δ is regular in L. Regard Q-dot_S as an R-name via the product decomposition R=R_S×R_{ω−S}. Then it is λ-admissible.

Use as T the usual term forcing in L: terms are R_S-names forced by 1 to be members of Q-dot_S, with t'≤t if 1 forces t'≤t. Use a set of equivalent names obtained by mixing the given set of names for possible elements of Q over antichains in R_S. This is a set, and it suffices for representing every name for a condition. A descending sequence of terms of length η<λ in L is forced by R_S to be descending; since R_S is small, λ remains regular, and a name for a lower bound is supplied by the forcing maximum principle. Thus T is <λ-closed. Send (r,t) to (r,t interpreted as an R-name). For a target strengthening (r',q-dot), strengthen r' so that q-dot equals an R_S-name u. This is possible because all conditions of Q belong to the R_S-extension. The relevant inequality u≤t is forced by the R_S projection of the strengthened r', since the complementary factor cannot alter the order of Q. Mix u below this R_S-condition with t elsewhere (over a maximal antichain deciding the condition), obtaining a term t' with t'≤t and with the stricter R-condition forcing t'≤q-dot. This proves the projection. It is important that we do **not** claim that the old Q remains closed after the larger R-forcing; Facts 2 and 3 use projection and distributivity instead.

## 2. Diagonalization in L, before choosing any generics

Enumerate the parameter-free Σ₂ formulas in one free variable as φ_n(x), n<ω; use the standard ∃u Π₁ normal form. We construct in L:

- R-names Q-dot_i, and admissibility witnesses T_i,π_i, for i<ω;
- regular cardinals λ_n>δ, increasing, such that Q-dot_n is λ_n-admissible;
- a descending compatible system of source conditions s_n in R×∏_{i<n}T_i;
- a set S⊆ω in L.

Let P-dot_n be the R-name for the full-support product of Q-dot_i for i<n, and π_n the product projection of Fact 1. Initially P-dot_0 is trivial and s_0 is the top condition. At stage n choose λ_n in L larger than δ, the sizes of the set forcing presentations R*P-dot_n, all previous λ_i, and the hereditary sizes of all earlier chosen witness names. In particular it is larger than the cardinalities needed to preserve the interpretations of those names in H(λ_n). Pick λ_n regular (a sufficiently large successor suffices).

Perform the following test **in L**, not in an already chosen generic extension:

> Is there a λ_n-admissible R-name Q-dot (with projection data) and a condition in R*(P-dot_n×Q-dot), extending the embedded prefix condition π_n(s_n), that forces φ_n(x-dot_n)?

If yes, choose such data, and refine the target condition further to force Π₁(w-dot_n,x-dot_n) for a particular name w-dot_n witnessing φ_n. This is possible by the maximum principle. Put Q-dot_n=Q-dot, and n∉S. The finite-product projection lifts this strengthened target condition to a source condition s_{n+1} below (s_n,1_{T_n}). In the next stage λ_{n+1} exceeds the hereditary size of w-dot_n as well as the size of R*P-dot_{n+1}.

If no, put n∈S, use trivial Q-dot_n,T_n, and leave the existing source coordinates unchanged. The negative assertion refers to **all** λ_n-admissible names and all strengthenings of π_n(s_n).

This is a set recursion of length ω in L: fixed-complexity forcing relations are uniformly first-order definable for the enumeration of Σ₂ formulas, admissibility is first-order expressible using set posets and set projections, and L has its definable global well-order for selecting witnesses. In particular S and the *entire* sequences of names, projections and conditions belong to L. There is no selection of S or of a poset in response to a later generic. Equivalence of presentations of forcing (or of names forced equivalent) makes no difference to the test; one uses set-sized name presentations throughout.

By <ω₁-closure of R and countable closure of every T_i, the system s_n has a common lower bound s∞ in R×∏_{i<ω}T_i: take a lower bound of the R-coordinates, and separately of the descending ith coordinate sequence once that coordinate has appeared. These countably many choices are made **in L**. The projection of Fact 1 gives a target condition in R*P-dot_ω below the images of every prefix decision. Force below that condition. Let B=L[⟨x_n:n<ω⟩] be the R-extension, let P be the interpretation of P-dot_ω in B, and let W₀=B[G_P]. Each finite prefix of this generic contains its designated target condition.

## 3. The class coding product

Put M=L[⟨x_n:n∈S⟩]. Because S was selected in L, this is precisely the R_S-extension of L, and every omitted x_n (n∉S) is Cohen generic for its coordinate over M and is **not in M**. Thus n∈S iff x_n∈M. Later forcing does not change these facts about the already specified inner model L[⟨x_n:n∈S⟩].

Use a fixed elementary ordinal coding into δ to write M=L[A], A⊆δ encoding the selected coordinates. One explicit code uses positions ω·α+(n+1)<δ for α<δ, n<ω, setting them to record membership of α in x_n for n∈S, and false otherwise; the bits at the finite positions n+1 (i.e. α=0) would overlap, so instead reserve positions ω·(α+1)+(n+1) for the columns, and finite positions n for S. These positions are disjoint, and all lie below δ. Unused positions are false. The decoding is definable in L[A], hence M=L[A]. In fact S∈L, but coding its finite-index characteristic real avoids any ambiguity.

Choose in L a regular cardinal χ above sup_n λ_n, above δ, and above the size of a set forcing presentation of R*P-dot_ω. Choose it further sufficiently high that in every R_S-extension the forcing which adds the complementary coordinates and P is of size less than χ. Such a rank/cardinality bound exists using the set of names in L for the entire product; alternatively use a bounded R-name for its enumeration, since the sequence of names is a set in L. None of the preliminaries collapses χ. (It would also suffice to increase the cutoff after computing a uniform cardinal bound in L.) We now use in M a standard Easton class product K beginning above χ, encoding the *same* A on unboundedly many disjoint high blocks of successor cardinals.

Here are explicit block positions, to fix definability. For each infinite aleph fixed point θ=aleph_θ above χ and each ξ<δ, put ρ(θ,ξ)=aleph_(θ+ξ+1). These are successor, hence regular, cardinals, and the blocks for different fixed points θ are disjoint: the next fixed point is a larger cardinal and so is greater than θ+δ. Set the Easton function at ρ(θ,ξ) to ρ(θ,ξ)^{++} if ξ∈A and to ρ(θ,ξ)^+ otherwise. At all other regular cardinals above χ use the ordinary successor value. This is a nondecreasing Easton function with output cofinality greater than the input; at adjacent successors equality of consecutive output values is permitted. M is a small (size δ) set-forcing extension of L, so GCH holds there above δ. The standard Easton product theorem applies above χ (see Reitz, *The Ground Axiom* dissertation, [Definition 96 and Generic Model Theorem 98 for products, Appendix A.15](https://openlab.citytech.cuny.edu/jonasreitz/files/2018/12/Reitz-Dissertation.pdf#page=176)): K has Easton support, is progressively closed, preserves cardinals there, and realizes the prescribed continuum values. All its set-sized bounded initial factors are <χ-closed in M (increase the starting cutoff if necessary). Its progressively closed tails have the usual arbitrarily high distributivity/closure. Specifically, for arbitrarily large regular ρ, GCH above δ gives ρ^{<ρ}=ρ. The bounded Easton product through ρ is ρ⁺-cc by the generalized Δ-system argument, and the remaining product is ≤ρ-closed in M, so Easton’s lemma gives the needed tail distributivity after the bounded factor. This is the progressive-closure hypothesis of the generic-model theorem; in particular the class extension satisfies ZFC. The product and its initial segments are definable over M from A and the fixed ordinal cutoff. We use the ordinary Easton class-product theorem here, not a claim that arbitrary class iterations have these properties.

Choose K-generic H over W₀ for this M-computed class product. More explicitly, W₀ is a set extension of M by the complementary R-coordinates followed by P, and we use a generic for the product (over M) of that set forcing with K. This can be arranged while keeping the chosen set forcing generic, by forcing with the M-computed K over W₀. Product factorization gives the same final universe

    W = M[H][G_small] = W₀[H],

where G_small carries the prescribed complementary coordinates and P. The set forcing G_small is generic over M[H], and its forcing size is below χ. The standard product factorization can be checked at every bounded K-prefix; progressive closure gives the corresponding class product extension and ZFC in M[H], hence in its set extension W. Every set in W belongs to some W₀[H restricted to a bounded prefix]. No low-rank collapse by the coding tail is used.

For each bounded K-prefix, the name for it over R_S is forced <χ-closed there, including for all choices of the R_S-generic: the selected S and all bounds were fixed in L, and the coding rule uses its interpreted A. Thus its lift to an R-name is χ-admissible by Fact 3. Notice that W₀'s possession of additional, possibly unrelated generics never enters the cardinal arithmetic rule of K. This distinction is what permits the tail grounds used next.

## 4. The exact mantle

We prove that the mantle of W equals M.

First, every set-forcing ground N of W contains A. For sufficiently high regular cardinals, N and W have the same cardinals and the same continuum function: if W=N[g] by a poset of N-size μ, then above μ large cardinals are preserved, and the usual counting of names for subsets of λ shows that 2^λ agrees for λ≥μ sufficiently high. Indeed there are at most (2^λ)^N many nice names if |P|≤λ, and this cardinal is preserved above μ. The operation of taking a sufficiently high aleph fixed point and its subsequent successor cardinals can be computed the same way in both models. More precisely, if θ is a common high cardinal and fixed point of the aleph function in W, above the threshold of cardinal agreement, then θ is also an aleph fixed point in N: the common cardinal sequence in the interval from the threshold up to θ has order type θ (because θ is an infinite initial ordinal and removing an initial segment of size <θ from an enumeration of type θ leaves order type θ). Adding the possibly different bounded initial lists gives again order type θ. Then the successors indexed θ+ξ+1 for ξ<δ agree. The same argument works between M[H] and W, or between M and its cardinal-preserving high coding extension. Thus choose such a block θ far above all relevant forcing sizes and χ, and recover A by the continuum pattern on ρ(θ,ξ), ξ<δ. The ordinal parameters δ,θ are available in N. This gives A∈N and L[A]⊆N. (The same high-cardinal and continuum argument shows that W still exhibits the coding in §3; the small set forcing over M[H] cannot erase it above χ.) Hence M is contained in the mantle.

Conversely, for every sufficiently large ordinal β the tail-product extension M[H_{>β}] is a ground of W. To obtain W from that tail, first adjoin the omitted bounded K-prefix by a set forcing (the factors are a product split with Easton support), then use the small set forcing from M[H] to W. The intersection of these tails is exactly M: for any given rank, sufficiently high tails add no new sets of that rank by progressive closure/distributivity in M. Therefore the mantle, being contained in every such tail ground, is contained in M. This proves equality.

## 5. The diagonal sentences are verified in W

Fix n.

If n∉S, the chosen prefix condition forces φ_n(x_n), with a Π₁ witness w_n. Work over the extension by R*P-dot_{n+1}, which has forcing size less than λ_{n+1} in L. The remaining countably many Q_i names, i≥n+1, are all λ_{n+1}-admissible, since λ_i≥λ_{n+1}. Together with any fixed bounded K-prefix (also λ_{n+1}-admissible), their full product is λ_{n+1}-admissible by Fact 1. Fact 2 shows that over this prefix extension no such tail adds new ordinal sequences of length <λ_{n+1}. The regular cardinal λ_{n+1} and H(λ_{n+1}) are consequently preserved. Both x_n and w_n belong to this H(λ_{n+1}); the chosen names and λ bound ensure this. A Π₁ statement with parameters in H(λ) that is true before a forcing preserving H(λ) stays true afterwards, because H(λ) is Σ₁-elementary in each ambient ZFC universe (for regular uncountable λ). It follows that the Π₁ witness remains valid after every bounded coding stage and all remaining set-product factors. It remains valid in the full class extension: any counterexample would be a set appearing at one of the bounded stages, and the quantifier-free/bounded matrix is absolute. Hence W satisfies φ_n(x_n), whereas x_n∉M.

If n∈S, suppose towards a contradiction W satisfies φ_n(x_n). A Σ₂ witness belongs to some W₀[H restricted to a bounded K-prefix], and its Π₁ property is downwards absolute to that transitive intermediate stage. Thus φ_n is true there. That stage is an extension by

    R*(P-dot_n × (∏_{i≥n}Q-dot_i × K-dot_prefix)),

where the final parenthesized product is λ_n-admissible by Facts 1 and 3. The generic contains the prefix condition π_n(s_n). By the forcing truth lemma there is a condition in that generic, extending the embedded prefix condition, forcing φ_n(x-dot_n). Such a condition is a positive answer to the stage-n test, contradiction. Thus W satisfies ¬φ_n(x_n), whereas x_n∈M.

This gives a counterexample to each parameter-free Σ₂ definition of M, simultaneously in one universe. In particular the selected coding set is not determined from a future generic in a way that defeats the diagonalization.

## 6. A parameter-free Σ₃ definition

The preceding construction preserves ω₁: R is <ω₁-closed, the entire preliminary product adds no new countable sequences over the R-extension by Facts 1 and 2 at λ₀>δ, and the coding factors satisfy the same distributivity bound. Thus δ=ω₁^W, and this δ needs no parameter.

Define the following statement about an ordinal θ, δ, and a subset A' of δ:

    C(θ,δ,A'): if θ is an infinite aleph fixed point, then for every ξ<δ
    the continuum at aleph_(θ+ξ+1) has the value prescribed by A'
    (successor if ξ∉A', double successor if ξ∈A').

This has a Π₂ formulation. For clarity about the quantifier complexity, one can quantify universally over set codes of the full ordinal/cardinal computation up to any fixed index θ+δ+3: the code includes the sequence of all cardinals up to that index, functions certifying that the skipped ordinals are not cardinals, and for the finitely or δ-many relevant cardinals ρ the actual power sets P(ρ) and bijections from the appropriate ordinals to those power sets. Equivalently use a sequence indexed by all ordinals in this bounded range. Verifying a candidate code's correctness is Π₁: function, ordinal, bijection, enumeration and recursion conditions are bounded; proving that an indicated ordinal is a cardinal uses the universal prohibition of smaller bijections; certifying that a listed power set is the full power set likewise uses a universal quantifier. Every noncardinal between two listed cardinals has its explicit smaller surjection in the code. The codes also contain the bounded computations of ordinal addition, and the continuum *cardinal* of each P(ρ) is certified by a bijection to a code-listed cardinal, including this ordinal's cardinality check (allow an extra bound for the computed continuum cardinals, not only the block index if the actual continuum is unexpectedly large). Such correct set codes always exist in ZFC. Therefore the statement “every correct code gives the prescribed bits, conditional on θ being an aleph fixed point” is Π₂ (universal quantification of an implication from a Π₁ correctness predicate to a bounded check). All correct codes compute the same cardinal/power set values, so this is equivalent to C. This formulation does not require any false assertion that computing the full power set is bounded.

There is similarly a Π₁ certificate for δ=ω₁: δ is an uncountable cardinal, every smaller ordinal is countable (include the witnesses in a set sequence), and δ>ω. The certificate's existence can be absorbed into existential variables below. Membership x∈L[A'] is the usual Σ₁ constructibility predicate with A' as parameter (one set-code for a sufficiently long relative constructible hierarchy and its satisfaction data suffices).

In W the following formula has complexity Σ₃ without parameters:

    there are δ,A',γ and the certificates just described such that
        δ=ω₁, A'⊆δ, x∈L[A'], and
        for every ordinal θ>γ, C(θ,δ,A').

Here the certificates for the Σ₁ constructibility assertion and for ω₁ may be bundled with the initial existential witnesses. The remaining universally quantified block test is Π₂, and the conjunction retains that level. There are arbitrarily high aleph fixed points, and every sufficiently high block in W gives exactly A from §3. Hence a subset A' has the stated eventual code property if and only if A'=A. The formula therefore defines L[A]=M, which is W's mantle. This completes the theorem. ∎

## Prior work and limitations

The standard continuum-coding-to-all-grounds argument is credited to Reitz’s continuum coding axiom / ground axiom construction, as is the Easton class product yielding the tail-ground intersection. See also Fuchs–Hamkins–Reitz, [*Set-theoretic geology*](https://arxiv.org/abs/1107.4776), APAL 166 (2015), Theorem 66 p. 491, which already realizes arbitrary models as mantles by class forcing. Realization as a mantle alone is not the new result. Goldberg's own Section 3 supplies the motivating Σ₂-potentialist idea (high closure and preservation of bounded-complexity witnesses); we use a countable diagonal rather than his large-cardinal-preserving potentialist preparation. The additional ingredient here is the fixed-small-forcing term-projection class, which permits a final coding in the *selected intermediate model* while making the earlier negative potentiality tests valid. Without this projection argument a product coded only in M need not retain closure over W₀, so the simpler directed-closure-only diagonal would not suffice.

The result addresses the parameter-free first clause of Q4.5 and does not establish the second clause, nor exclude Σ₂ definitions using arbitrary parameters (A itself is such a parameter). No large cardinal consistency upper bound, Lean verification, external refereeing or exhaustive priority claim is made. Targeted searches by paper title, complete question wording, and mantle definability levels found the author's original questions and related forcing-axiom/ground-definability work, but so far no matching separation. An independent internal mathematical audit checked the frozen argument, including the relative term projections, H(λ) preservation, ω₁ preservation, class-product factorization, and the Π₂ code test. It found no mathematical gap; this is not Lean or peer review. The repository and bounded literature search located no duplicate. Direct Hexagon searching was unavailable (403), so this is not a complete source-index or novelty check.

**Independent importance assessment (v1.3).** K=3.8 (mantle definability level separation rather than a large-cardinal strength result); A=4.0 (one independent clause for parameter-free definitions, second clause open); effective A=3.84; I=4.0 (pre-generic diagonalization and relative term-projection/preservation control, with known Easton realization credited); D=2.7 (exact definability complexity strengthens existing mantle realization, but broader applications not established); T=3.4 (reusable countable high-closure tests over a fixed small forcing, without demonstrated major transfer). Total 3.548/5, plausible interval 3.30–3.80, below the 4.20 priority line.


**Strengthening (same mathematical contribution).** [BoundedParameters.md](BoundedParameters.md) excludes all Σ₂ definitions from any specified rank bound on parameters, preserving that rank segment. No one model ruling out unrestricted parameters, and no second-clause solution, is asserted. Combined independent v1.3 score 3.6856/5 (K3.8, A4.3, effective A4.128, I4.1, D2.8, T3.6), interval 3.40–3.95; previous main-only 3.548 retained above for provenance.
