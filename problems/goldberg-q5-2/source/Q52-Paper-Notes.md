# Q5.2: least closure jumps and regular cardinals in a theta interval

**Status:** paper proofs and limitations, not Lean declarations and not a
solution to [Goldberg Q5.2](https://arxiv.org/pdf/2106.05916#page=26).
Work in ZF with a rank-Berkeley cardinal λ. Ordinal arithmetic and
well-ordering below do not use the Axiom of Choice.

## 1. A least closure jump

Fix a cardinal Θ with cf(Θ)>λ, a high rank Vσ above Θ+ω, and finite
ordinal parameters p in Vσ. Let E consist of its elementary self-maps
fixing λ, Θ and p, with critical point below λ. This family is closed
under composition. There is a least m<Θ such that sup{e(m):e∈E}=Θ.

For existence, otherwise build the increasing sequence H of length λ
starting at 0, taking at successors one more than the supremum of the
images of the previous term under E (also include the term itself),
and taking suprema at limits. All terms are below Θ since cf(Θ)>λ.
At a higher rank, the recursion and its unique result are correctly
computed from σ, λ, Θ and p. By finite ordinal marking (see
[Adkisson–Ben Neria, Remark 10](https://arxiv.org/pdf/2511.07622#page=4)),
obtain a self-map q fixing these parameters with critical point c<λ.
Its restriction belongs to E, and q(H(c))=H(q(c))≥H(c+1), contrary
to the successor rule.

For every e∈E, e maps ordinals below m into m: if e(β)≥m for β<m,
composing e on the left by maps from E would make the images of β
cofinal in Θ. If Θ is a limit cardinal, m is a limit cardinal too.
If c=|m|<m, every e(c)<m is a cardinal, hence e(c)≤c and then
e(c)=c. This puts every e(m) below c⁺<Θ. If m is a successor
cardinal c⁺, the same argument fixes c and hence m. Cardinality
and successor computation are absolute with the chosen rank headroom.

If m is regular uncountable, any e∈E with e(m)>m gives a weakly Mahlo
cardinal m: for C club in m, e[C] is cofinal in m and e(C) is
closed in e(m), so m∈e(C). Since the target sees m as regular,
elementarity puts a regular cardinal in C. This implication is
[already formalized](https://github.com/Infinilux/goldberg-q5-1/commit/db9c2df)
as a separate Lean theorem. The shared least cofinally movable ordinal
is not the first ordinal moved by an individual map; an individual map
may move ordinals below m without moving them out of m.

### Why adding the cofinality as another fixed parameter does not finish it

The following deduction is under the **counterexample assumption** that
there is no weakly Mahlo above λ. Include λ among the fixed parameters,
so all least cofinally movable ordinals below lie above λ. For i<λ
let Eᵢ be the maps satisfying the original conditions, fixing all
indices below i and fixing the ordinals γⱼ for j<i. Recursively let
mᵢ be the least ordinal with Eᵢ-images cofinal in Θ and put γᵢ=cf(mᵢ).
Each Eᵢ is closed under composition.

The recursion cannot stop first at an i<λ for lack of a least
ordinal. At a sufficiently high rank its data before i and the
hypothetical failure are uniquely definable from the fixed ordinal
parameters. Use the preceding H construction for Eᵢ and a high map
q with i<crit(q)<λ fixing the ordinal parameters. It fixes the
prefix and each of its entries, so q restricted to Vσ belongs to Eᵢ;
the same H contradiction applies. All mᵢ are singular under the
counterexample assumption because a regular one would solve Q5.2.
A map in Eᵢ fixing cf(mᵢ) fixes mᵢ: apply the map to an increasing
cofinal sequence of that length and use the closure of mᵢ. Thus
mᵢ₊₁>mᵢ, since Eᵢ₊₁ is a subfamily of Eᵢ and fixes mᵢ.

For a high map q fixing the defining parameters and with critical
point c<λ, its restriction belongs to E_c (indices below c and
the corresponding entries of the defined recursion are fixed).
Let dᵢ=sup{mⱼ:j<i}. If d_c<m_c, closure under q below m_c gives
q(d_c)<m_c, but q(d_c)=d_{q(c)}≥m_c. Therefore m_c is the
supremum of the strictly increasing sequence of previous mᵢ,
and cf(m_c)=c. The equality uses regularity of a critical point,
which follows by mapping a shorter cofinal sequence, whose indices
and values would be fixed. In this analysis the recursion is
continuous at these indexing critical points, not contradictory.
It does not prove that all possible least jumps are singular or
that Q5.2 is false.

## 2. Many regulars in an odd-to-even theta interval

Use L(Y) for the least ordinal not a partial surjective image of Y.
Take κ≥λ rank reflecting of cofinality ω and put X=V_(κ+2).
Choose ε sufficiently high, a singular rank-reflecting
almost-supercompact limit of cofinality ω, above L(X). Write
Θ=θ_(ε+2)=L(V_(ε+1)) in [Goldberg 2201.11557](https://arxiv.org/pdf/2201.11557).
Rank reflection and Lemma 2.1 give θ_ε=ε and θ_(ε+1)=ε⁺.
[Goldberg 2106.05916, Corollary 2.17](https://arxiv.org/pdf/2106.05916)
gives cf(Θ)≥ε by applying it to V_(ε+1) (pairs of subsets of V_ε
can be combined by tagging). Thus cf(Θ)≥ε⁺. Theorem 8.3 of
2201.11557 gives no surjection P(ζ)→Θ for ζ<Θ; we do not assume
L(P(ζ))<Θ.

There is no partial surjection X×P(ζ)→Θ for ζ<Θ. Each X-indexed
row has image of order type below Θ and these order types have a
common bound b<Θ, since otherwise X would map partially onto
cf(Θ)>L(X). Increasing enumerations would then map X×b onto Θ.
Transposing and enumerating each X-row embeds Θ in b×L(X) by
least first index and row position, impossible. Ordinal products
and finitely many ordinal tags below Θ can be absorbed by
changing ζ; also α⁺<Θ for each infinite cardinal α<Θ, by coding
well-orders on subsets of α.

Fix an infinite cardinal κ≤α<Θ and put δ=α⁺. The following
uniform bound is important: there is b(α)<Θ bounding the order
types of δ^α/E for **all well-founded** ultrafilters E on α.
For (ν,D) with ν<κ and D well-founded on ν, use codes in X and
graphs of maps ν→α to see that the union of the order types of
α^ν/D is a partial image of X×P(ζ) for some ζ<Θ. Choose
ι≥κ below Θ strictly above all these order types. By Lemma 8.1,
factor any E through such a D. The induced filter on the ordinal
order type of α^ν/D is κ-complete, and extends by Theorem 7.2
to a κ-complete ultrafilter. Push it by inclusion to ι. The
original E is recovered by testing whether the D-image of A⊆α
is in that ultrafilter. Concretely that image consists of the
positions of classes of maps which land in A D-almost
everywhere; the factor filter decides these images by membership
in E. Theorems 7.1 and 7.3 well-order the ultrafilters on ι of
the required completeness in order type μ<Θ. All E thus have
codes in X×μ. Evaluating ranks of graphs α→δ then gives a
partial surjection from X×μ×P(α×δ) onto the union of the order
types of δ^α/E. The non-surjection argument bounds this union
below Θ.

Choose a sufficiently high Σ₁-correct Vσ. Fix any γ<Θ and in
Section 1 take γ as an additional fixed parameter; write tγ for
the resulting least escape ordinal. If α≥max(κ,tγ) choose e
from this family with e(α)>b(α). For each x<e(α) the derived
ultrafilter Eₓ on α is well-founded: inside Vσ ordinal
quotients embed in an ordinal by seed evaluation, and failures
of well-foundedness of any such set quotient are reflected by
Σ₁-correctness. By the uniform bound
Rₓ={e(g)(x):g:α→δ} has order type ≤b(α).
If cf(δ)=γ, then e[δ] is cofinal in e(δ), by applying e to a
γ-length cofinal sequence and using e(γ)=γ. Consequently the
Rₓ cover e(δ): for y<e(δ), choose 0<ξ<δ with y<e(ξ), and
apply e to a surjection α→ξ to find such an x. Increasing
enumerations of the Rₓ would surject e(α)×b(α) onto
e(δ)=e(α)⁺, impossible.

Thus α↦cf(α⁺) on infinite cardinals in [κ,Θ) has bounded
fibers. Since its domain is cofinal in Θ, its range, a set
of regular cardinals below Θ, has cardinality at least cf(Θ).
At most ε of these regular cardinals are ≤ε⁺. Hence
|Reg∩(ε⁺,Θ)|≥cf(Θ)≥ε⁺. This is not stationarity. Even if
Θ is regular, the cardinality bound gives unbounded regulars,
not an intersection with every club. No proof of the ambient
stationarity required by Q5.2 is claimed.
