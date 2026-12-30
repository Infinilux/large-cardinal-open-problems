# Full local subcomplete diagonal reflection without the bounded forcing axiom

**Question answered.** The first question of Sean D. Cox and Gunter Fuchs,
*The Diagonal Strong Reflection Principle and its Fragments*,
[Question 8.2, p. 27](https://www.math.csi.cuny.edu/~fuchs/DSRPAndItsFragments.pdf#page=27)
([arXiv:2108.04400](https://arxiv.org/abs/2108.04400), J. Symbolic Logic 88 (2023), 1281–1309, [DOI:10.1017/jsl.2023.3](https://doi.org/10.1017/jsl.2023.3)),
asks for a separation of `SC-DSRP(ω₂) + CH` from `BSCFA(ω₂)`.
We obtain the separation from precisely the relative-consistency assumption
used in their Theorem 7.4. This answers the first, local question only, not the
global or ∞-subcomplete questions in the remainder of Q8.2.

**Prior announcement and scope of the contribution.** In the discussion after
Theorem 4.25 of Gunter Fuchs, *Canonical fragments of the strong reflection
principle*, [arXiv:2009.06065, p. 46](https://arxiv.org/pdf/2009.06065#page=46),
J. Math. Logic 21 (2021), 2150023, [DOI:10.1142/S0219061321500239](https://doi.org/10.1142/S0219061321500239),
the same local separation was already announced in prose, on the basis
of BFA(Γ, ≤ω₂)+CH+2^{ω₁}=ω₂; no proof removing the unrestricted-family
issue was provided there. Cox–Fuchs themselves explicitly explain on
[pp. 24–25](https://arxiv.org/pdf/2108.04400#page=24) that the earlier
separation had been alluded to but not made precise. Their subsequent
Theorem 7.4 establishes the bounded-family version and their Question 8.2
specifically asks to remove this restriction. The contribution here is
a proof filling that gap, not the first announcement of the separation.

Further, Fuchs, *Errata: on the role of the continuum hypothesis in
forcing principles for subcomplete forcing*, Arch. Math. Logic 63
(2024), 509–521, [DOI:10.1007/s00153-024-00905-w](https://doi.org/10.1007/s00153-024-00905-w),
identifies omissions of CH or above-continuum hypotheses in earlier
literature. Its abstract was accessible but the full erratum could not be
retrieved in our check. We therefore make the above-continuum restriction
explicit in the general lemma, and the separation uses the CH case of
Cox–Fuchs Theorem 7.4 throughout. We do not assert a version below or at the
continuum.

The point is that the cardinality restriction on the stationary families can
be removed at `ω₂` in the model of Theorem 7.4. We prove this by retaining
the correct trace of a possibly much larger family, while preserving all
requirements of an exact diagonal chain, including its countable initial
segments and the prescribed sequence of stationary sets.

## 1. A compression lemma

Work in ZFC. Let κ ≥ ω₂ be regular with κ > 2^ω, put μ = |Hκ| = 2^{<κ}, and assume μ^{ω₁} = μ. (The concrete application below has CH.)
Then

> SC-DSRP(κ, μ) implies SC-DSRP(κ).

The reverse implication is immediate. Here the two-parameter principle is
as in [Definition 7.2, p. 25](https://www.math.csi.cuny.edu/~fuchs/DSRPAndItsFragments.pdf#page=25),
and the one-parameter principle is as in Definition 3.10. No change is made to
the definition of SC-projective stationarity.

**Proof.** Let S be an arbitrary nonempty collection of stationary subsets
of [Hκ]^ω, and let T = ⟨T_i : i < ω₁⟩ be a sequence of pairwise disjoint
stationary subsets of ω₁ such that (S,T) is SC-projective stationary.
Fix a sufficiently large regular θ with S ⊆ Hθ, and any club
C ⊆ [Hθ]^{ω₁}. It suffices to find X in C witnessing DSRP(S,T).

Choose a regular Λ so large that all the parameters, including Hθ, Hκ, S,
T, C, are in HΛ. Obtain N ≺ HΛ such that

* |N| = μ and Hκ ⊆ N;
* Hθ, Hκ, S, T, C ∈ N;
* every sequence of length ω₁ of elements of N belongs to N.

For completeness, take an increasing elementary chain of length ω₂ of
submodels of HΛ of size μ, beginning with one containing Hκ pointwise and
the listed parameters, and at every successor stage add all ω₁-sequences of
members of the preceding model. This is possible since μ^{ω₁}=μ and
μ ≥ κ ≥ ω₂. Take the union. Each ω₁-sequence in the union has all its
entries in one stage, since cf(ω₂)>ω₁, and is added at the next stage.
Choose Λ regular above μ so that these sequences really belong to HΛ.

Put N₀ = N ∩ Hθ and S₀ = S ∩ N = S ∩ N₀. In particular, |S₀| ≤ μ.
We claim

    ⋃ S₀ = ⋃ S.

Indeed every x ∈ [Hκ]^ω belongs to Hκ, by regularity of κ: the transitive
closure of x is a union of countably many sets of size less than κ.
Consequently every such x belongs to N. If x ∈ ⋃S, the existential statement
∃A∈S (x∈A) holds in HΛ. Elementarity supplies A ∈ S ∩ N with x ∈ A.
The reverse containment is automatic. This also shows S₀ is nonempty.

By the characterization in Cox–Fuchs Theorem 5.5 and its subcomplete
version explicitly stated on [p. 25](https://www.math.csi.cuny.edu/~fuchs/DSRPAndItsFragments.pdf#page=25),
SC-projective stationarity of (S,T) is equivalent to two conditions:
every A ∈ S is fully spread out on every T_i; and ⋃S is fully spread out on
(⋃_{i<ω₁} T_i) ∖ ∇_{i<ω₁} T_i.
The first condition carries over to S₀ by taking a subfamily, and the
second carries over because the unions agree exactly. Thus (S₀,T) is
SC-projective stationary.

We next transfer the original arbitrary club C to a club for applying the
bounded principle. For every U ∈ [N₀]^{ω₁}, the sequence closure of N gives
U ∈ N: enumerate U by an ω₁-sequence from N, and take its range in N.
By unboundedness of C, HΛ satisfies ∃Y∈C (U⊆Y). By elementarity there is
such a Y in N. Since |Y|=ω₁ and ω₁ ⊆ N (indeed ω₁ ⊆ Hκ), a bijection from
ω₁ onto Y in N shows Y ⊆ N. It follows that C ∩ [N₀]^{ω₁} is unbounded
in [N₀]^{ω₁}.

Choose a sufficiently large regular Θ with Hθ ⊆ HΘ and N₀, S₀, T ∈ HΘ.
The set

    C* = {W ∈ [HΘ]^{ω₁} : W ∩ N₀ ∈ C}

is club. To see unboundedness, given any W₀∈[HΘ]^{ω₁}, enlarge
W₀∩N₀ to a member Y of C contained in N₀, by the preceding paragraph
(extending to an ω₁-sized subset of N₀ first if necessary). Then
W₀∪Y belongs to C* and extends W₀. For closure, take an increasing chain
of members of C* whose union has size ω₁; intersection with N₀ commutes with
this union, and the resulting union belongs to C by closure. This is in
particular closure under each of the increasing unions required by the
club convention on [HΘ]^{ω₁}.

Apply SC-DSRP(κ, μ) to (S₀,T) and C*. There is W ∈ C* with
ω₁ ⊆ W and a diagonal chain (Q,R) through S₀ up to W with respect to T,
in the sense of Definition 3.1. Define X = W∩N₀. Then X∈C and ω₁⊆X.
The two identities

    Hκ ∩ X = Hκ ∩ W,     S ∩ X = S₀ ∩ W

follow from Hκ ⊆ N₀ and S₀ = S ∩ N₀ respectively.
These are precisely the traces used in Definition 3.1. The very same
sequences Q,R consequently witness a diagonal chain through S up to X
with respect to T: the continuous ∈-chain Q and all its countable
initial segments are unchanged, its union is Hκ∩X, the range of R is S∩X,
and each membership Q_i∈R_j prescribed by i∈T_j is unchanged.

As C was arbitrary, this proves the required DSRP(S,T), and as (S,T)
was arbitrary it proves SC-DSRP(κ). ∎

The same proof applies to SSP and ∞-SC when their cardinal-bounded versions
are defined in the same way: the relevant pointwise-plus-union
characterizations are Cox–Fuchs Theorems 4.6 and 5.5 respectively.

## 2. The local separation

Let Γ be the class of subcomplete, uncountable-cofinality-preserving
forcing notions. Cox–Fuchs
[Theorem 7.4, pp. 25–26](https://www.math.csi.cuny.edu/~fuchs/DSRPAndItsFragments.pdf#page=26)
gives the relative consistency of

    ZFC + CH + BFA(Γ, ≤ω₂) + ¬BSCFA(ω₂) + SC-DSRP(ω₂, ω₂)

from the consistency of ZFC+BFA(Γ, ≤ω₂). In the proof of their theorem,
the authors specifically derive 2^{ω₁}=ω₂ from CH and BFA(Γ, ≤ω₂),
citing Fuchs's earlier work on fragments of SRP, Lemma 4.24(2),
Theorem 3.19 and Fact 3.15. We use their theorem and this explicitly
established cardinal-arithmetic consequence, not any stronger forcing
axiom.

In the resulting model CH ensures ω₂ > 2^ω, and μ = |Hω₂| = 2^{ω₁} = ω₂, and

    μ^{ω₁} = (2^{ω₁})^{ω₁} = 2^{ω₁} = μ.

Our compression lemma applies there. Hence

    Con(ZFC + BFA(Γ, ≤ω₂))
      ⇒ Con(ZFC + CH + SC-DSRP(ω₂) + ¬BSCFA(ω₂)).

This is the requested local nonimplication. In particular no new forcing
construction is needed: the same model from Theorem 7.4 works once its
family-size restriction has been removed.

**Scope.** This is a relative-consistency answer to the first independent
question of Q8.2. It uses known forcing-axiom consistency and reflection
results explicitly; it does not assert their absolute consistency. It
does not answer whether global SC-DSRP+CH fails to imply SCFA, nor the
two ∞-SC analogues. The compression lemma is stated with the indicated cardinal arithmetic,
which holds in the cited model.

## 3. Source and independent audit

Importance assessment: 4.2/5. The source explicitly reopens the local unrestricted question after deriving only a bounded-family theorem. The proof closes the gap with a general reflection-compression argument, not a first announcement of the separation. Author manuscript and arXiv:2108.04400 have matching Q8.2, Definition 3.1, and Theorem 7.4. Exact source and follow-up searches (including 2024–2026), four actual Hexagon queries (DSRP, subcomplete, Cox Fuchs, 2108.04400), and a fresh repository search at 49c4525 located no later matching complete proof. The journal full text and the full 2024 erratum were not accessible; the latter’s abstract identifies omitted CH/above-continuum hypotheses, so the stated application includes both. Independent mathematical review of the compression and source theorem passed on 29 December 2026; no Lean verification or external peer review is claimed. Prior prose announcement is explicitly credited.
