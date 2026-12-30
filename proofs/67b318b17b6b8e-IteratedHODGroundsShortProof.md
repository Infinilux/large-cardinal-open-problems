# The iterated-HOD grounds theorem: consolidated proof

A short proof of the answers to Hamkins–Yao, [*The Contingent HOD Dichotomy*, arXiv:2611.19573v1](https://arxiv.org/pdf/2611.19573v1#page=24), §13, Question 18 (first clause and the subsequent question about ZF-grounds) and Question 19. This combines the earlier two repository papers with Grigorieff's relative-iteration theorem. It does not count as additional solved questions.

**Theorem.** In ZFC+◇(V=HOD), the iterated HODs have a uniform first-order presentation through every ordinal length. Every iterate, including every limit iterate, is a ZF-ground of V, and every successor iterate is a ZFC ground. If V has a bedrock, the HOD iteration stabilizes in every ZFC world of its generic multiverse.

## 1. Published results

We use the following established theorems.

* Hamkins–Yao, Theorem 7: the first-prong hypothesis ◇(V=HOD) is equivalent to HOD being a set-forcing ground of V, and is invariant among all ZFC worlds of the generic multiverse.
* The ordinary ZFC intermediate model theorem (including the representation by complete Boolean subalgebras), and Usuba's downward set-directed grounds theorem.
* The uniform ground definability theorem **including choiceless grounds**, in Usuba, [*Geology of symmetric grounds*, arXiv:1912.10246v3](https://arxiv.org/pdf/1912.10246v3#page=7), Theorems 3.10 and 3.15: under SVC there is a single first-order formula φ(x,r) whose classes W_r, r∈V, enumerate all ZF-grounds. Our ambient universe is ZFC, hence satisfies SVC. This is the version of the theorem needed below, rather than an enumeration restricted to ZFC grounds.
* Blass's theorem (Usuba, Theorem 3.14) that in ZF the Small Violation of Choice principle SVC is equivalent to the forceability of AC by set forcing. Here SVC means that there is a set T such that every nonempty set is a surjective image of T×δ for some ordinal δ.
* Grigorieff, [*Intermediate submodels and generic extensions in set theory*, Ann. Math. 101 (1975), 447–490, §10.1, Theorem 1, p.487](https://people.math.wisc.edu/~awmille1/old/m873-03/grigor.pdf#page=42): if N=W[a] is generated over a ZF inner model W by a set a, then all the relative iterates X_0=N, X_{β+1}=(HOD_W)^{X_β}, X_λ=⋂_{β<λ}X_β exist and have the form W[x]. Here HOD_W means hereditary definability using ordinals and finitely many parameters from W. When a⊆W, the final clause of the original theorem specifically asserts that N is a set-generic extension of every X_β. This is a theorem about the limit intersections as well as about successors.

## 2. A successor lemma for possibly choiceless grounds

**Lemma.** Suppose V satisfies ZFC+◇(V=HOD) and N is a ZF-ground of V. Then HOD^N is a ZFC ground of V.

**Proof.** Write V=N[H] for a set-generic filter over N. AC is forceable over N, as V satisfies AC (restrict the original forcing to a condition forcing AC, if necessary). By Blass, N satisfies SVC. Pick an SVC witness T and an ordinal β with T⊆V_β^N, and take P=Col(V_β^N), the finite partial functions from ω to V_β^N ordered by reverse inclusion. This forcing in N is ordinal definable from β and weakly homogeneous: permutations of ω can separate the finite domains of two conditions.

Let K be P-generic over V. In N[K] the generic union maps ω onto V_β^N, by the dense domain and range requirements, so T is well-orderable. Every set of N is therefore well-orderable in N[K] by SVC. Every set of N[K] is also well-orderable there: the set of immediate subnames of a name belongs to N, and the appropriate subset of this well-orderable set maps onto the value of the name. Thus N[K] satisfies ZFC.

The original forcing for H and the constant ground poset P are both in N. The product lemma for set forcing over ZF interchanges the two generic filters:

    V[K]=N[H][K]=N[K][H].

In particular N[K] is a ZFC ground of V[K]. Since V and V[K] are in the same first prong, so is this ZFC world N[K]. Hamkins–Yao's Theorem 7 implies HOD^{N[K]} is a ZFC ground of N[K].

We have HOD^{N[K]}⊆HOD^N. For a set of ordinals ordinal definable in N[K], weak homogeneity decides each membership assertion with ordinal parameters by the top condition. The forcing relation is definable in N, and P is ordinal definable there, so the corresponding subset of ordinals is ordinal definable already in N. An arbitrary member x of HOD^{N[K]} has an ordinal-definable set-of-ordinals code for its pointed transitive closure (use the canonical definable wellorder of HOD^{N[K]}). That code is therefore ordinal definable in N, and its absolute Mostowski collapse puts x in HOD^N. This argument for the inclusion needs no Choice in N.

Thus we have the ZFC intermediate models

    HOD^{N[K]} ⊆ HOD^N ⊆ N[K].

The intermediate model theorem makes HOD^N a ground of N[K]. It is therefore a ground of V[K] by composition of set forcings. Applying the intermediate model theorem again to HOD^N⊆V⊆V[K] gives that HOD^N is a ground of V. ■

## 3. A single definable ground-index recursion, with no failure

Hamkins–Yao's Theorem 17 already provides the ground-index presentation through the initial segment and the conditional iteration method. The new point here is that the recursion cannot fail at any ordinal, since the relative-iteration theorem supplies the missing limit-ground assertion.

Work in V. Use Usuba's uniform enumeration of all ZF-grounds. At each ordinal stage α use a code c_α consisting of **all** ground indices r of minimal rank which represent the target class. This is a uniquely determined nonempty set whenever an index exists (all indices of the minimal rank lie in a set rank level). If no index exists, use the empty failure marker, and use it at every subsequent stage.

As long as no earlier failure occurs, the target at stage zero is V, at stage β+1 it is HOD^{K_β}, and at a nonzero limit λ it is the intersection of the earlier represented classes K_β, β<λ. The class K_β is read as W_r for any r∈c_β; all indices in that code represent the same class. Each target description is a uniform first-order formula using the set history. In particular HOD of the previously represented ground is given by relativizing the customary uniform rank-structure definition of HOD to the class W_r; satisfaction is used only for set-sized rank structures. The limit intersection is expressed by quantifying over the old set of codes. Equality with a candidate ground is a first-order universal statement over sets. These rules give a total first-order set recursion on every ordinal length, with compatible histories by uniqueness. They avoid both a proper-class truth predicate and a choice of a canonical individual ground parameter.

We prove that the first failed stage cannot exist. The zero target certainly has an index. If the first failed stage were a successor, its predecessor would be a ZF-ground of V, and §2 would give a ground index for its HOD (indeed that target would be a ZFC ground).

Suppose instead that the first failed stage is a nonzero limit λ. All previously represented models satisfy ZF, by their ground status; all earlier successor models satisfy ZFC, by the HOD theorem inside ZF. Let W be a common ordinary ZFC ground of V below every earlier successor K_{β+1}, β+1<λ: its existence follows from Usuba's downward set-directed theorem applied to a set of ground indices from the history. The earlier classes are decreasing because HOD is a subclass of its universe and limits are intersections.

Write V=W[G] with G⊆B∈W a generic filter for a complete Boolean algebra in W. In the notation of Grigorieff §10.1 this is V=W[a] with a=G⊆W. Run his relative-HOD iteration X_β over the fixed W. We claim that X_β agrees with our actual ground-coded K_β for all β<λ. This is immediate at zero. At a successor β+1<λ, the predecessors agree by induction, and

    W ⊆ K_{β+1} = HOD^{K_β}.

Every allowed additional W parameter is already ordinal definable inside K_β. Replacing the finitely many such parameters by their ordinal-parameter definitions gives (HOD_W)^{K_β}=HOD^{K_β}; the hereditary classes agree as well. Thus the successor agrees. At any earlier limit both sides are the intersection of their identical preceding classes.

It follows in particular that the failed limit target, ⋂_{β<λ}K_β, is exactly Grigorieff's X_λ. His theorem says that V is a set-generic extension of X_λ because G⊆W. Consequently X_λ is a ZF-ground, so the uniform enumeration supplies a nonempty code at λ. This contradicts failure.

The recursion never fails. Its targets are exactly the ordinary HOD iterates at every ordinal stage, its code histories are uniformly first-order definable, and they represent ZF-grounds at all stages. By §2 the successors are ZFC grounds. This proves both the first clause of Question 18 and the subsequent question about arbitrary ZF-grounds. In particular the limit stage was *not* assumed to satisfy ZF or SVC in order to apply the successor lemma; Grigorieff's theorem supplies the limit ground conclusion before the successor lemma is used.

## 4. Bedrock and stabilization

If V has a bedrock R, downward directedness and the ZFC intermediate model theorem imply R is contained in every ZFC ground of V: any common deeper ground of R and another ground is itself a ground of R and so must equal R.

Represent V=R[J] by one complete Boolean algebra B∈R. All ZFC grounds of V are intermediate ZFC models over R, and so correspond to restrictions of J to complete subalgebras of B. There are at most |P(B)| distinct such grounds in V. By §3 all successor HOD iterates are among these grounds. If the iteration never reached an equality K_α=K_{α+1}, the successor iterates would form arbitrarily long well-ordered sequences of distinct grounds, contradicting this set bound. Once an equality occurs, successors and intersections leave the common model unchanged.

The first-prong hypothesis is invariant throughout the ZFC generic multiverse. The same bedrock R remains a bedrock in any such world: upon passing to a forcing extension R remains a ground by composition; upon passing to a ground of a world containing R as a ground, downward directedness produces a common ground below R and the new world, which must equal R by minimality, and the intermediate model theorem gives the new ground relation. R's lack of proper grounds is intrinsic to R. The stabilization proof therefore applies in every ZFC world of this multiverse, proving Question 19. ■

**Criterion relevant to Question 20 (not its solution).** In a first-prong ZFC world U, the entire ordinary HOD tower stabilizes if and only if there is a ZF-ground N of U contained in every stage. The forward implication uses the stabilized iterate itself, which is a successor iterate and hence a ZFC ground by §3. For the reverse implication, §2 makes HOD^N a ZFC ground of U contained in every stage. All successor iterates are then intermediate ZFC models over this fixed ground and range over at most a set of possibilities, by the intermediate model theorem. Strict descent must terminate. In particular, a possible Q20 example must have non-stabilizing HOD towers in every ZFC ground U of the example (including the example itself); this condition is also sufficient to exclude a V=HOD ground. Failure to stabilize in the example alone would not suffice.

Finally, the negative answers to the other two clauses of Question 18 (coinitiality and mantle intersection) already follow from the source's Theorem 15, a bottomless model of V=HOD: its ordinary HOD iteration is constant while it has proper grounds. The separate Question 20 about a first-prong model with no V=HOD grounds is not answered here.
