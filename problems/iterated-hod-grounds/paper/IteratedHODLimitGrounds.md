# All iterated HODs are ZF-grounds in the first prong

## An addendum answering the question following Question 18

Hamkins and Yao, [*The Contingent HOD Dichotomy*, arXiv:2611.19573v1](https://arxiv.org/pdf/2611.19573v1#page=24), §13, p.24, ask immediately after Question 18 whether every iterate HOD^α is a ZF-ground under ◇(V=HOD), even when a limit iterate fails Choice.

**Theorem.** In ZFC+◇(V=HOD), for every ordinal α, V is a set-forcing extension of HOD^α. All successor iterates are ZFC grounds; all limit iterates are ZF-grounds, not necessarily satisfying AC.

This strengthens the answer to the first clause of Question 18 in the companion paper *Successor iterates of HOD are grounds in the first prong of the contingent HOD dichotomy* (repository commit 6edbc345). The new bridge is already available in a 1975 theorem of Serge Grigorieff. We apply that theorem rather than claiming a new general result about intersections of forcing grounds.

## 1. Exact literature input

Serge Grigorieff, [*Intermediate submodels and generic extensions in set theory*, Annals of Mathematics 101 (1975), 447–490, §10.1, Theorem 1, p.487](https://people.math.wisc.edu/~awmille1/old/m873-03/grigor.pdf#page=42), proves the following relative HOD iteration theorem (notation adapted).

Let N satisfy ZF and let W be an inner model with N=W[a] for a set a∈N, where W[a] is the least transitive ZF inner model containing W and a. Then the relative iterates X_β exist at all ordinal stages:

    X_0=N,
    X_{β+1}=(HOD_W)^{X_β},
    X_λ=⋂_{β<λ}X_β   for limit λ.

Here HOD_W permits ordinal parameters and parameters from the fixed class W, and takes hereditary definability. The original article explicitly defines HOD X in these terms on printed p.448 (PDF p.3), so it does not grant the full class X as a predicate. Each X_β is W[x] for some set x∈X_β. Most importantly for our application, **if a⊆W, then N is a generic extension of X_β for every β**. This final clause of the original theorem is explicit. We apply it only with W an ordinary ZFC ground of N and a its original set generic filter.

The proof in Grigorieff §10.1 constructs unique sets of minimum-rank generating parameters for the relative iterates; at successors the forcing conclusion is obtained from his §9.3, Corollary 3. At a limit stage he uses the decreasing property to define the limit intersection in each earlier generated model using the definable relative-iteration tail, and applies §9.4, Theorem 3 to obtain set generation and the generic-extension conclusion. Thus the cited theorem includes the substantive limit step. It is not merely the assertion that the relative HOD at the next successor is a ground.

For comparison with modern notation, Usuba's [*Geology of symmetric grounds*, arXiv:1912.10246v3, Theorem 2.2](https://arxiv.org/pdf/1912.10246v3#page=3), explicitly states Grigorieff's intermediate-model criterion: if W is a ground of N and X is a ZF inner model with W⊆X⊆N, then N is a generic extension of X iff X=W(a) for some a∈X. The notation W(a) used by Usuba is the same set-generated inner model operation. Consequently even the set-generation clause of Grigorieff's §10.1 theorem suffices here. No assumption of SVC or AC in the limit X is required.

## 2. Applying the relative theorem to the actual HOD iteration

Let V satisfy ZFC+◇(V=HOD). Put K_0=V, K_{β+1}=HOD^{K_β}, and K_λ=⋂_{β<λ}K_β for nonzero limit λ.

The companion paper establishes the following facts about this *ordinary* iteration: its uniform presentation exists through every ordinal, all K_γ are inner models of ZF, and all successor K_{β+1} are ZFC grounds of V. Fix an arbitrary ordinal λ. Using that uniform presentation and the uniform definition of grounds, the family

    {K_{β+1}: β≤λ}

is a set-indexed collection of ZFC grounds. More explicitly, choose as a set the least-rank nonempty ground-index codes for these stages in the uniform recursion. Apply Usuba's downward set-directed grounds theorem to their union. It gives one ordinary ZFC ground W of V with

    W ⊆ ⋂_{β≤λ} K_{β+1}.                                    (1)

Here W is chosen separately for the fixed set-sized stage λ; there is no assertion that a single ground lies below the entire proper-class iteration. In particular all the models in (1), including K_{λ+1}, are already known ZFC grounds from the companion result. The construction of W does not presume that K_λ is a ground.

Write V=W[G], where G is set-forcing generic on a complete Boolean algebra B in W. This is V=W[a] in Grigorieff's set-generation notation with a=G. Indeed W[G] is the smallest transitive ZF inner model containing W and the generic filter, since it contains all the evaluations of W-names. Since G⊆B and B∈W and W is transitive, the hypothesis a⊆W of Grigorieff's full generic-extension conclusion holds.

Use Grigorieff's theorem with this fixed W to produce its relative sequence X_β starting at V. We claim

    X_β = K_β  for every β≤λ+1.                              (2)

This follows by induction. The assertion at zero is immediate. At limit stages both sequences take the same intersection of the earlier classes. For a successor β+1≤λ+1, suppose X_β=K_β. By (1),

    W ⊆ K_{β+1} = HOD^{K_β}.                                 (3)

Thus every element of W is already ordinal definable in K_β (indeed hereditarily so). In K_β permitting parameters from W adds nothing to ordinal definability: replace each of the finitely many W parameters in any definition by its unique definition using ordinal parameters and then combine the formulas. Conversely, an ordinal-parameter definition is certainly permitted in HOD_W. Hereditariness makes the same equality hold for the HOD classes. Consequently

    (HOD_W)^{K_β} = HOD^{K_β}.

The relative successor is therefore X_{β+1}=(HOD_W)^{X_β}=K_{β+1}, proving (2).

Grigorieff's theorem now gives that V is a set-generic extension of X_λ=K_λ. Equivalently, K_λ is a ZF-ground. Since λ was arbitrary, every ordinary HOD iterate is a ZF-ground, as desired. ■

## Scope

The proof combines the companion theorem on successor grounds, Usuba's downward set-directed grounds theorem, and Grigorieff's previously established relative iteration theorem. It is a paper proof applying published results, not a Lean verification. The fixed W is essential: even though an arbitrary ZF intermediate model containing a ZFC ground need not itself be a ZF-ground, the relative-HOD iteration theorem does supply that property for these particular intermediate models. This resolves the additional question immediately following Question 18, in addition to the already answered first clause of Question 18 and Question 19. It gives no assertion that AC holds in every limit iterate, nor that a single ordinary ground lies below all the iterations at once.


**Prior-art record:** Grigorieff's relative theorem is explicitly credited; the contribution is the application to Hamkins–Yao's ordinary iteration, using the newly established successor-ground conclusion. The original 1975 printed p.487 was inspected directly. Hexagon public searches for `Contingent HOD Dichotomy`, `iterated HOD`, and `Hamkins` returned zero matching works on 27 December 2026. This is not a guarantee of priority.
