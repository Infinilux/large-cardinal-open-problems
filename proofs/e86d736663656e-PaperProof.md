# Downward absoluteness of κ-superineffability to L

**Source:** Peter Holy, Philipp Lücke and Ana Njegomir, *Small Embedding Characterizations for Large Cardinals*, the [2017 arXiv version 1708.06103v1, Question 11.2, p. 31](https://arxiv.org/pdf/1708.06103v1#page=31). The work was subsequently published in Annals of Pure and Applied Logic 170 (2019), 251–271, DOI [10.1016/j.apal.2018.10.002](https://doi.org/10.1016/j.apal.2018.10.002); the [shorter author manuscript corresponding to the journal publication](https://www.math.uni-hamburg.de/personen/luecke/publications/small_emb.pdf) omits the superineffability section and this question. Our source is explicitly the original arXiv version, not the journal numbering. In that original version the authors ask whether κ-superineffability is downward absolute to the constructible universe, after establishing the corresponding result for supersubtlety in Lemma 5.17. Here κ-superineffability means their Definition 5.11 with λ=κ, not other notions of super-ineffability introduced via ideals or partition relations.

**Theorem (answer to Question 11.2).** If κ is κ-superineffable in V, then κ is κ-superineffable in L.

## 1. Formulation and preliminaries

A small embedding for κ is an elementary map j:M→H(ϑ) with M transitive, M∈H(ϑ), and j(crit(j))=κ (Definition 1.2 of the source). For λ=κ, Definition 5.11 says exactly that for every sufficiently large cardinal ϑ there is such an embedding, with α=crit(j), such that
\[
 d_\alpha\in M
 \quad\text{for every κ-list }\vec d=\langle d_\xi:\xi<\kappa\rangle
              \text{ in ran}(j).
 \tag{1}
\]
A κ-list means d_ξ⊆ξ. Strictly, Definition 5.11 is stated for P_κ(κ)-lists instead of ordinal-indexed κ-lists. The δ appearing there must equal α when λ=κ, and j[α]=α. Restrict any P_κ(κ)-list to the ordinal entries ξ<κ; this definable restriction, with κ as parameter, is in ran(j) if the original list was. Conversely any ordinal-indexed κ-list extends to a P_κ(κ)-list by putting the empty set at nonordinal entries; this extension is likewise a definable construction inside the range of j. The inverse-image condition at j[α]=α is therefore exactly (1).

By Proposition 5.12 of the source, κ-superineffability implies κ-ineffability, which is the usual ineffability property (Lemma 5.8); hence κ is inaccessible. In particular it remains an inaccessible cardinal in L. By the source's Lemma 3.1, for a small embedding for the strong limit cardinal κ, its critical point α is an actual strong limit cardinal in V, and thus is an infinite cardinal also in L.

We also use the parameter-capture Lemma 3.3 of the source. The correctness property (1) is downward absolute in the sense of their Definition 3.2, as used in Proposition 5.12: if j is restricted to H(ν)^M for a cardinal ν>α of M and the target is sufficiently high, every κ-list in the restricted range is in the original range, its d_α belongs to M by (1), and belongs to H(ν)^M since it is a subset of α. Thus, for all sufficiently large ϑ, the embedding witnessing κ-superineffability may be required to have any given suitable parameter in its range.

For clarity, fix a canonical ordinal pairing function p:Ord×Ord→Ord, for example the order index obtained by ordering pairs first by their maximum coordinate and then by the two coordinates. Its restriction codes pairs below every infinite initial ordinal β into β. It is absolute between transitive set models containing the pertinent ordinals and performing the ordinary recursion on well-orders. Repeated pairing also codes finite tagged relations. At non-infinite-L-cardinal indices of lists below, we may put the empty set.

We use two standard facts about L, with their exact roles specified:
1. For an infinite L-cardinal β, H(β)^L=L_β. Every constructible subset of β belongs to L_{(β⁺)^L}, by condensation (its hereditary size is at most β).
2. A set tree of finite sequences which has an infinite branch in V has a branch in L if the tree belongs to L. Otherwise L, using Choice, would rank the well-founded reverse extension order by ordinals; that ranking would remain a ranking in V and preclude the external branch.

## 2. Working inside the constructible part of a superineffability witness

Fix any L-cardinal θ>(κ⁺)^L. By parameter capture choose a sufficiently large **regular V-cardinal** ϑ>θ+ω and a small embedding j:M→H(ϑ) for κ satisfying (1), with θ in its range. Put α=crit(j) and δ=j⁻¹(θ). Then α<δ and j(α)=κ, j(δ)=θ.

Write
\[
 K=L^M=L_{\mathrm{Ord}\cap M}.
\]
The use of L in this equation denotes the ordinary internally computed constructible universe. The equality is between its external set of elements and the stated actual initial segment of L. Indeed the target H(ϑ) is a transitive model of ZFC without Power Set (with Collection), and so is M by elementarity; on any ordinal belonging to either transitive model, its internally constructed L-level is the actual level, by transfinite recursion and absoluteness of satisfaction for set structures. The L computed by H(ϑ) is L_ϑ: every α'<ϑ has L_{α'}∈H(ϑ) by the ordinary size bound on L-levels. Since ϑ is regular in V it is regular in L, so L_ϑ=H(ϑ)^L satisfies ZFC⁻ with Collection and Choice. Relativizing each axiom to the inner L and using elementarity shows that K too is a transitive model of ZFC⁻ with Collection and Choice.

For every x∈K, elementarity yields j(x)∈L_ϑ, in particular j(x) is actually constructible. The ordinals α and δ belong to K; K contains L_δ as a set and computes its satisfaction relation correctly. Also K regards α as an infinite cardinal, since H(ϑ)'s constructible universe regards κ as one. By the choice of θ, H(ϑ) satisfies the first-order assertion that every constructible subset of κ is in L_θ. Apply j-elementarity to that assertion, with α and δ as the respective preimages of κ and θ, to conclude
\[
 \text{if }x\in K\text{ and }x\subseteq\alpha,
       \text{ then }x\in L_\delta .
 \tag{2}
\]
This use of elementarity is important: we need not assume that δ is a genuine external L-cardinal, nor that M computes every constructible subset of α. The target L_θ is the desired true H(θ)^L, while only the displayed bound for the subsets actually belonging to K is needed in the source.

## 3. Coding lemma: recovering constructibility inside M

Merely knowing that a subset d_α of α is in M and is constructible in V does not show it is constructible in M. We remedy this explicitly.

**Lemma.** Suppose \vec e is a constructible κ-list in ran(j). Then e_α belongs to K.

**Proof.** For each infinite L-cardinal β<κ, the constructible subset e_β of β belongs to L_{(β⁺)^L}. Within L take an ordinal ζ_β<(β⁺)^L such that L_{ζ_β} contains e_β. Using a bijection of a subset of β with this transitive set, code its membership relation, including its domain, as a subset c_β of β by the fixed ordinal pairing and finite tags. Choose the code canonically, say the <_L-least code of a transitive constructible level of such height containing e_β. A code exists since |L_{ζ_β}|^L≤β. At other β put c_β=∅. Then \vec c=\langle c_β:β<κ\rangle is a constructible κ-list. All choices can be made definably in H(ϑ) from \vec e and κ: the relevant L-levels, the sets and relation codes, and the canonical L-well-order on them are the actual ones (their level bounds are at most (κ⁺)^L<θ<ϑ; any particular <_L-least code is a constructible subset of β below the same β⁺ bound). The resulting list is in H(ϑ) since its hereditary size is κ. Thus \vec c∈ran(j) by elementarity and uniqueness of the construction from the parameters in ran(j).

Since α is an infinite L-cardinal, (1) yields c_α∈M and the code at α has its nontrivial prescribed meaning. Its domain and extensional relation can be recovered in M using the absolute ordinal pairing. That relation is actually well-founded and extensional, so M sees it to be well-founded and extensional as well (any alleged contrary subset or witness in M would be a genuine one). Its Mostowski collapse exists in M by ZFC⁻ with Collection, and agrees with the genuine collapse by uniqueness. The collapse is the actual set L_{ζ_α} containing e_α. Because this set belongs to M, Separation on its ordinals computes its ordinal height ζ_α as an element of M, below the height of M. Thus the internally computed L_{ζ_α} is this same level. Therefore e_α∈L^M=K. ∎

## 4. Closure of constructible hulls under the diagonal values

We construct in the ambient V an increasing sequence of sets X_n such that
\[
 X_n\prec L_\delta,\quad X_n\in K,\quad
 \alpha+1\subseteq X_n,\quad K\models |X_n|=\alpha,
\]
and for every κ-list \vec d in j[X_n], its entry d_α belongs to X_{n+1}. The construction is by recursion on natural numbers. It need not produce a sequence belonging to K or L, which is why a final tree argument will be used.

In K choose an elementary hull X_0≺L_δ of the set α+1 of ordinals. Such a hull exists by Choice, the set satisfaction relation for L_δ, and the finite-arity Skolem hull construction in ZFC⁻ with Collection. It has cardinality α in K since its seed has this size and α is infinite. Its elementarity and set inclusion are genuine because L_δ and its set satisfaction are actual.

Given X_n, choose in K a bijection f_n:α→X_n. The map j(f_n) is constructible and has domain κ, and for i<α its value is exactly j(f_n(i)). Therefore the restriction of the original map to this hull is itself constructible, by the formula
\[
 j\restriction X_n
    =\{\langle f_n(i),j(f_n)(i)\rangle:i<\alpha\}.
 \tag{3}
\]
Here both f_n and j(f_n) belong to L, as does the ordinal α; the displayed graph exists in L by Replacement. This is the ancient Kunen mechanism used in the source's Lemma 5.17, but we will close the hulls under additional operations before taking a single constructible embedding.

For each infinite L-cardinal β<κ form the subset of β
\[
 e_\beta
  =\{p(i,\xi):i,\xi<\beta,
              \ j(f_n)(i)\text{ is a κ-list and }
              \xi\in j(f_n)(i)_\beta\}.
 \tag{4}
\]
At other β put e_β=∅. The formula expressing whether an object is a κ-list is absolute for these sets (it checks its domain and entries). The resulting list \vec e is constructible, since it is obtained by Separation/Replacement in L from j(f_n), κ and the absolute ordinal pairing. It is also definable from j(f_n), κ in H(ϑ): L-cardinality at β<κ and the pairing function are computed correctly, and all the constructed list's pieces and the list itself have hereditary size at most κ, hence belong to H(ϑ). It follows by uniqueness that \vec e∈ran(j).

Apply the coding lemma to obtain e_α∈K. In K take the α-sequence of its decoded slices
\[
 x_i=\{\xi<\alpha:p(i,\xi)\in e_\alpha\},
       \qquad i<\alpha .
\]
The sequence exists in K by Separation and Collection. All these slices are the actual subsets of α, since K is transitive and the pairing computation is absolute. By (2), every x_i is in L_δ. Moreover every κ-list in j[X_n] appears as j(f_n)(i) for some i<α, and for that i (4) gives x_i=d_α. We do not need K to contain the external j-map or to recognize which i correspond to κ-lists; it simply decodes every slice, including empty slices.

Using in K the set of all decoded slices together with the set X_n, take an elementary hull X_{n+1}≺L_δ containing every element of both. Since there are at most α many slices and X_n has cardinality α, the new hull still has cardinality α in K. It contains the previous hull and α+1. This proves the recursion and the required closure property. Notice that neither X_n nor f_n was required to belong to L_δ; membership in the larger internally constructible model K was sufficient, and ensures the external constructibility in (3).

Put e_n=j↾X_n. Each X_n and e_n belongs to L; X_n is of size α in L, and e_n:X_n→L_θ is elementary. The latter follows by restricting the original j to the set-structure map from L_δ into L_θ: first-order satisfaction in the actual set L_δ is absolute to M, and satisfaction in L_θ absolute to H(ϑ). The restrictions agree as n increases. They fix every ordinal below α and send α to κ, since α+1⊆X_0.

## 5. A constructible branch and the final small embedding

Inside L define the following set tree T of finite sequences (Y_i,h_i) with the same fixed ordinal parameters α,κ,δ,θ:
- Y_i≺L_δ, has cardinality α and contains α+1;
- h_i:Y_i→L_θ is elementary, fixes each ordinal below α and maps α to κ;
- Y_i⊆Y_{i+1} and h_{i+1} extends h_i;
- for every actual κ-list \vec d in ran(h_i), d_α∈Y_{i+1} whenever i+1 is present.

All these requirements are expressible using only set structures, their satisfaction relations, and the listed ordinal parameters. In particular the tree's definition in L does **not** refer to κ-superineffability, the ambient embedding j, M or K. Its nodes are finite sequences of subsets and maps on the fixed set L_δ with target L_θ; it is a set of L by Power Set, Separation and Replacement. These elementarity and closure requirements are absolute for the constructible objects under discussion.

The sequence (X_n,e_n) constructed in V has each of its finite initial segments in this tree: its individual members are constructible, finite sequences of constructible sets belong to L, and the preceding requirements hold. Therefore T has an infinite branch in V. By the tree absoluteness fact of §1 it has a branch in L.

Work now inside L with such a branch. Put
\[
 Y=\bigcup_{i<\omega}Y_i,
       \qquad h=\bigcup_{i<\omega}h_i.
\]
The union of the increasing elementary hulls is elementary in L_δ, and the union h is an elementary map into L_θ. The set Y has cardinality α in L, contains α+1, and its image under h has the prescribed critical point behavior. Let π:Y→M' be its transitive Mostowski collapse in L; existence follows from extensionality (Y≺L_δ) and well-foundedness of membership. The collapse fixes every ordinal ≤α because every such ordinal and every one of its elements belongs to Y. Define
\[
 j'=h\circ\pi^{-1}:M'\longrightarrow L_\theta=H(\theta)^L .
\]
This map and the transitive M' belong to L, M' lies in H(θ)^L by its cardinality α<κ<θ, j' fixes ordinals below α and j'(α)=κ. It is thus a small embedding for κ in L.

For any κ-list \vec d∈ran(j')=ran(h), there is i with \vec d∈ran(h_i). The tree's closure condition yields d_α∈Y_{i+1}⊆Y. Since d_α⊆α and π fixes every member of α, π(d_α)=d_α∈M'. Equivalently the inverse-image set required by Definition 5.11 for δ'=crit(j')=α is in M', because j'[α]=α. We have proved (1) inside L for the small embedding j' and the particular original θ.

The argument works for every L-cardinal θ>(κ⁺)^L. Hence, by the original definition, κ is κ-superineffable in L, as required. ∎

## 6. Relation to prior terminology and scope

The proof uses the source's parameter-capture and critical-point facts, and the ancient Kunen computation (3) already appearing in its proof of Lemma 5.17. The additional work needed for superineffability is the level-code recovery of constructibility **inside** M, the sequence of all diagonal slices of each hull, and the final constructible branch argument. We do not assert downward absoluteness for arbitrary λ-superineffability beyond λ=κ, or for arbitrary inner models.

Other authors use the term superineffable for distinct properties: for instance Valenzuela Nuncio–Villegas Silva, *Non Regular Ultrafilters and Large Cardinals* (2023), [Definition 3.5](https://www.researchgate.net/publication/371905389_NON_REGULAR_ULTRAFILTERS_AND_LARGE_CARDINALS), defines a stationary agreement set which is itself ineffable; Foreman discusses a superineffable ideal (its properness is equivalent to complete ineffability) in [Oberwolfach Report 2/2025, pp. 103–104](https://publications.mfo.de/bitstream/handle/mfo/4296/OWR_2025_02.pdf?isAllowed=y&sequence=1#page=29). Neither definition is the elementary-embedding Definition 5.11 used here. We make no claim about the downward absoluteness of those differently defined properties.

## Audit and historical status

The original preprint question was confirmed directly. An independent mathematical reviewer checked the coding lemma, the internal L-level recovery, the diagonal closure and the set-tree argument, with the explicit Pκ(κ)-list equivalence now included. Searches of the authors' publication lists, Njegomir's 2019 dissertation, arXiv:2008.04019, arXiv:1710.10043, arXiv:1810.13209 and Cody's 2021 survey arXiv:2102.09591 found no answer or explanation for the omission. Since the question itself was omitted from the journal version, we cannot certify it as a currently open published question. This is a historical-source mathematical supplement only; not included in the current open-question completion count. No Lean or peer review.
