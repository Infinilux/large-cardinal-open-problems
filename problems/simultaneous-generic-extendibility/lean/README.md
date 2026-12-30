# Usuba Question 3.12

[Original question](https://arxiv.org/pdf/2209.12144v5#page=10) · [Paper proof, §§1–3](../PaperProof.md) · [Lean source](TwoCardinals.lean)

`TwoCardinals.q312` starts with two virtually extendible cardinals κ < λ. Under the stated background facts it gives one extension in which κ is ω₁, λ is ω₂ and both are generically extendible. `AtRank` requires the target to be the actual rank cut in a further forcing extension. It also requires the domain, target and graph of the embedding to have a code in that same extension, as in [Definition 1.1](https://arxiv.org/pdf/2209.12144v5#page=1).

## Deductions checked

1. `range_regular` uses regularity inside L[B] to bound the hereditary sizes of the values of a function from the fixed higher level. It then bounds the size of the transitive closure of its range. This is the regularity test for fullness. The functions in that test remain the ones in the fixed level.
2. `witness` takes a prescribed condition and rank. A large image of ω₁ makes the prepared model countable in the target rank Z. `ground_generic` proves the generic built there over M meets every dense set from V. Jensen's modified-embedding clause is applied **inside Z**. The outer generic is restricted to Z and the image model separately. The modified map and its lift are coded in Z[G]. The inclusion Z[G] ⊆ W[G] transfers the code to W[G] by `internal_up`. Restriction and the two rank equalities then identify the final graph inside W[G].
3. `fix_below` uses countable enumerations in the domain to prove that the modified map fixes each ordinal below κ. Agreement with the original map is needed only on the specified parameters. `exact_cut` uses small-forcing names to prove actual rank equality on both sides. The intermediate model theorem supplies the required further set-forcing extension.
4. `preserve` rules out a condition forcing failure at a decided ordinal. `q312` applies preservation to the subcomplete iteration for the larger cardinal.

## Inputs and limits

`Preparation` and `Rules` supply the bounded code and hereditary-level identities, size and absoluteness facts, verifier locality, standard elementary-map and forcing facts, [Jensen's clause](https://arxiv.org/pdf/1705.00386#page=37), the internal lifting criterion, restriction of set graphs and the forcing theorem. `Inputs` uses Usuba's Proposition 2.6, the small-forcing preservation of the **larger virtual** cardinal, the resulting supply of inaccessible heights, and the subcomplete iteration in [Theorem 3.9](https://arxiv.org/pdf/2209.12144v5#page=8). Preservation of the **smaller generic** cardinal by that iteration is proved here. This is a check of the deduction over those interfaces. The separate subproper-forcing supplement is outside its scope.

## Check with Lean 4.36.0 and Std

~~~sh
lake build TwoCardinals
lake env lean --trust=0 -DautoImplicit=false -DwarningAsError=true TwoCardinals.lean
lake env leanchecker --fresh -v TwoCardinals
~~~
