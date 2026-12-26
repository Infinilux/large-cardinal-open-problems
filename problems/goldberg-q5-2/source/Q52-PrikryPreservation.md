# Q5.2: finite Prikry singularization preserving rank Berkeley

**Status:** a source-based paper argument extending the positive/negative route audit. It does not resolve Question 5.2 under the original assumptions. The internal downward-absoluteness theorem is Lean-checked; the forcing arguments here are not yet transcribed into Lean.

## 0. Stronger preservation: a single box-filter tree forcing, with no measures

The finite-target argument below has a useful strengthening. Neither the Prikry property nor ultrafilter completeness was used in the lifting argument; what matters is a proper filter, finite-stem cone homogeneity, and a filter-large set of fixed points. Thus we can avoid both the availability of high measures and the symmetric-model support obstruction for a bounded target system of order type <λ.

**Claim (paper proof).** Suppose V satisfies ZF and λ is rank Berkeley. Suppose Δ is a set of regular uncountable cardinals >λ that is definable from finitely many ordinal parameters (which may include λ), and its increasing order type τ is <λ. There is a set-forcing extension preserving this very λ as rank Berkeley, in which every δ∈Δ is singular (or collapsed) and no new weakly Mahlo cardinal appears. For the application take Δ to be exactly the weakly Mahlo cardinals in a bounded interval (λ,b], defined by λ,b; correctness of that definition in a large enough rank follows because all relevant clubs and ordinal function graphs have bounded rank.

For each δ∈Δ put

    Dδ = {A⊆δ : there is an ordinary club C⊆δ with C∩Eω(δ)⊆A}.

This is a proper filter by regular uncountability of δ and stationarity of Eω(δ) in ZF: if C is a club, take successive least larger elements of C for ω steps; their supremum belongs to C and has cofinality ω. Finite club intersections are clubs without any form of Choice. Define X=∏_{δ∈Δ}δ and the box filter F on X by

    A∈F iff A⊆X and ∃ sequence (Aδ)_{δ∈Δ}
                 [ each Aδ∈Dδ and ∏_{δ∈Δ}Aδ ⊆ A ].

Each box is nonempty: select the *least ordinal* in each Aδ, which makes an actual function by Replacement. Finite intersections use the pointwise intersection of their given witness sequences, so F is a proper filter. No wellordering of X, ultrafilter extending F, or choice of club witnesses across δ is used.

Use the set forcing P(F) whose conditions have a finite stem in X and a tree of finite continuations with every successor set in F (ordered by stem extension and tree reduction). Future trees are coded relative to the end of the stem. This definition makes sense for arbitrary proper F. Its full tree with empty stem is a top condition. Intersecting finite many future trees is still a future tree. Replacing any finite stem by another of the same length while leaving its future tree unchanged gives the usual cone isomorphism. The generic branch s:ω→X is total (arbitrarily extend stems) and generates the generic filter: any ground condition through which s passes is compatible with every actual generic condition; the dense set deciding compatibility then puts it in the filter. For any A∈F it eventually belongs to A, since at every successor set one can intersect with A; the resulting subtree is a dense direct-extension requirement. For δ∈Δ and β<δ, the set {x∈X:x(δ)>β} is F-large. Thus the projected branch at each δ is an actual cofinal ω-sequence in δ. P(F) need not have the Prikry property; no such property is required.

Fix the desired extension rank η and lower critical-point bound ξ. Take the reflecting ground rank α as in §1C, large enough also to compute Δ,X,F,P(F) correctly; there are only finitely many fixed first-order definitions. Choose a rank embedding j:V_α→V_α with max(ξ,τ)<crit(j)<λ by rank Berkeley, fixing η, λ and the finite ordinal parameters defining Δ. Then j(Δ)=Δ. Its increasing enumeration has length τ<crit(j), so j fixes every coordinate δ: applying j to that enumeration leaves the same domain and the same unique increasing enumeration, and j fixes every index. In particular j(X)=X, j(F)=F, and j(P(F))=P(F). This requires neither Ketonen ranks nor wellorderability of a family of measures.

For each δ the closure-point club of j meets Eω(δ) only in fixed points, by the argument in §1B. The actual ground function δ↦Fix(j)∩δ exists by Replacement and all its values belong to Dδ. Its product is therefore an F-large box. Every x in that box, viewed as a function on Δ, satisfies j(x)=x: j fixes Δ pointwise and every ordinal value of x. Hence the componentwise image branch s'(m)=j(s(m)) equals s eventually. Exactly the same finite-stem cone argument and bounded names/satisfaction table in §§1B–C give an elementary self-embedding of the desired actual V_η in V[G], with the desired critical point and fixing λ. The last cardinal-preservation argument of §1C remains valid and does not use any Prikry property. The claim follows, and §2 gives the no-new-weak-Mahlo conclusion.

Consequences:
* No atom availability threshold is needed even to singularize a single regular cardinal >λ while preserving rank Berkeley.
* If the entire class of weakly Mahlos strictly above λ has order type <λ, it is a set and definable by λ and an ordinal bound. This forcing singularizes **all** of them and preserves rank Berkeley. Thus that extra ground hypothesis gives a relative negative result for Q5.2 without any measure hypotheses.
* In particular, if ZF + rank Berkeley proves a universally affirmative Q5.2, it must prove that every rank Berkeley λ has at least λ-many weakly Mahlo cardinals above it. Otherwise the preceding forcing provides another model of the same theory violating Q5.2. This is a necessary consequence of a hypothetical positive theorem, not a conclusion about the actual class of weak Mahlos under the bare assumptions.
* The proof still requires an actual target system with order type <λ. Beyond that length rank Berkeley no longer guarantees a critical point above the order type, and a moved coordinate creates an obstruction even to putting the fixed-function set into the box filter (the box allows independent values). We have not constructed a preservation forcing for an arbitrary class of weak Mahlos.

This strengthens §§1–2 and bypasses the small-coordinate symmetric-name gap discussed in §3. It is a paper argument using only elementary set-forcing machinery; this stronger forcing argument is not yet a Lean theorem.

## 1. A preservation lemma for finitely many coordinates

Work in ZF with a rank Berkeley cardinal λ. Fix finitely many regular uncountable cardinals δ_i>λ. For each i, suppose U_i is a well-founded, countably complete uniform ultrafilter on δ_i extending its ordinary club filter and containing Eω(δ_i)={a<δ_i:cf(a)=ω}. These extra hypotheses are available for all sufficiently large regular δ_i by Goldberg, *Measurable cardinals and choiceless axioms*, Theorems 3.3 and 4.11–4.12 ([source](https://arxiv.org/pdf/2106.05916#page=21)): select an actual club-filter atom inside Eω, and choose the sufficiently-high threshold to ensure the required completeness. Only finite choice of the U_i is needed. This does not assert availability at every regular δ>λ.

Let X be the finite product of the δ_i, W the corresponding left tensor of the U_i, and P=P(W) the tree-Prikry forcing as in [Adkisson–Ben Neria, §§4–5](https://www.math.ucla.edu/~adkisson/Ultrafilters%20above%20Choiceless%20LCs.pdf). A finite tensor of countably complete measures is countably complete. Work in the set-generic extension V[G]. The generic sequence s:ω→X has a projection cofinal in each δ_i (the coordinate measures are uniform, and each projection is Prikry generic).

**Claim (paper proof): the same λ is rank Berkeley in V[G].**

### A. Fixing all the finite inputs

Fix an arbitrary desired height η>λ and critical-point threshold ξ<λ. Choose a sufficiently large limit rank α: it must contain the forcing/name-table objects in part C below, compute those objects correctly, and be Σ₁-correct in V. This uses only ordinary finite-formula rank reflection, not V_α elementary for every formula.

Use rank Berkeley to obtain j:V_α→V_α with ξ<crit(j)<λ, fixing the finite tuple of ordinals

    η, λ, δ_0,...,δ_(n−1), |U_0|_k,...,|U_(n−1)|_k.

The standard ordinal-parameter trick is to code the tuple together with α into an ordinal τ in a larger rank V_(τ+1), then take a rank Berkeley embedding of that rank. The top ordinal τ is fixed, so the tuple and α are fixed; restriction to V_α is elementary. See Adkisson–Ben Neria Remark 10. By Goldberg [Lemma 4.6](https://arxiv.org/pdf/2106.05916#page=18), each U_i is fixed once its carrier and Ketonen rank are fixed in such a Σ₁-correct rank. In particular j(X)=X, j(W)=W, and j(P)=P.

### B. Same-extension lift of the generic

For each i, the set

    C_i={a<δ_i : j″a ⊆ a}

is closed unbounded in δ_i. For unboundedness iterate a↦j(a)+1 for ω steps; its supremum is below the regular uncountable δ_i. At any a∈C_i∩Eω(δ_i), take an actual ground cofinal ω-sequence in a; it belongs to V_α. Its pointwise image is cofinal in j(a), but all image values are <a, so j(a)=a. Consequently the fixed points of j below δ_i belong to U_i. The product of these fixed sets belongs to W.

A tree-Prikry generic sequence is eventually in any given W-large subset (shrink every available successor set to that subset). In particular s' defined by s'(m)=j(s(m)) differs from s in only finitely many entries. Replacing a finite initial segment by another of the same length preserves genericity here: below the conditions with these two finite stems and full future trees, the cones are isomorphic by swapping prefixes and leaving future coordinates unchanged. This is the finite-stem homogeneity of Adkisson–Ben Neria Remark 20 (the sequences are the tree-Prikry sequences of that paper). The exact generic filter G' generated by s' therefore satisfies

    V[G']=V[G],      j″G ⊆ G'.

For the inclusion, if p=(stem,T)∈G, the initial segment of s is stem and its tail is a branch through T. The finite nodes of the latter branch belong to T in the ground. Their j-images are nodes of j(T), since j fixes every finite index. Thus the image of the stem and branch give s' compatible with j(p)= (j(stem),j(T)), which is a condition in P. No generic for a different universe is assumed.

### C. Bounded names and all formulas of the requested rank

This part is important: a lift of just V_α does not by itself imply the target rank Berkeley statement. For any ordinal η, define the ground set of P-names by recursion

    N_0=∅,
    N_(β+1)=Powerset(P×N_β), using pairs (condition,name),
    N_χ=⋃_{β<χ}N_β for limit χ.

Every τ∈N_η evaluates to an element of V_η in any P-generic extension by induction. Conversely every element of V_η in a given extension has a name in N_η. For the successor case, if τ^G⊆V_β, use the single ground set name

    τ'={(p,σ)∈P×N_β : p forces σ∈τ}.

Every actual member of τ^G has some N_β-name by induction and satisfies the forcing truth lemma. Thus τ'^G=τ^G. No simultaneous choice of names is made. The limit case is immediate. This proof uses the set-forcing theorem in ZF.

There is accordingly the canonical set name W_η={(1,τ):τ∈N_η} for the entire V_η of the generic extension, where 1 is the condition with empty stem and full tree. Define the ground relation T_η consisting of triples (p,n,τ̄) with p a condition, n a valid first-order formula code, τ̄ a finite tuple of names in N_η of the appropriate length, such that p forces that the satisfaction relation of the set structure W_η holds for code n on the evaluations of τ̄. The predicate defining this is a single first-order formula of set theory: use the uniform satisfaction predicate of a set structure and the forcing predicate for that fixed formula. It does not require a truth predicate for the universe or uniform reflection for all formulas.

In part A choose α large enough to reflect the existence, definitions and uniqueness of N_η, W_η and T_η with the parameters P and η, and large enough to contain them. Since j fixes P and η, it fixes the three objects and the finite formula codes. Define, in V[G]=V[G'],

    J:V_η^(V[G])→V_η^(V[G]),
    J(τ^G)=j(τ)^G'   for τ∈N_η.

The forcing theorem, T_η preservation, and j″G⊆G' make this well-defined (use the code for equality) and elementary (use the actual formula code; for negation use the corresponding negated code). It is a set because j restricted to N_η is a ground set, G and G' belong to the same extension, and evaluation is definable by recursion. For every ordinal a<η, the canonical check name for a is in N_η and its image has evaluation j(a). Thus J fixes λ, fixes all ordinals below crit(j), and moves crit(j), exactly as required.

Finally λ remains a cardinal. If an ordinal γ<λ surjected onto λ in the extension, take the preceding J with ξ≥γ and η high enough to contain that surjection. It fixes λ and γ, and its image of the surjection would still be onto λ. Its values, however, all belong to j[λ], which omits crit(j). Contradiction. Hence the same ordinal λ is a cardinal and the preceding argument for every target height and threshold proves the claim.

No assertion about DC in the extension is used.

## 2. A relative finite-target negative result

Weak Mahloness cannot be newly created by passage from a transitive ground to a same-ordinal extension of ZF. A regular cardinal in the extension is regular in the ground (all old short cofinal functions remain available). Every ground ordinary club on the ordinal remains an ordinary club. Thus extension-stationarity of the extension's regulars implies ground-stationarity of the ground's regulars. The internal set-restriction form of this implication is Lean-checked as [weaklyMahlo_downward_transitive](Goldberg/Q52RegularStructure.lean), commit [9eb8c27](https://github.com/Infinilux/goldberg-q5-1/commit/9eb8c27ebabaf7b1b8938f3d1f2e7e959fc2ec86), with standard kernel axioms only.

Suppose, additionally to rank Berkeley λ, that the entire class of weakly Mahlo cardinals strictly above λ is finite, and that each of these cardinals admits a measure with the hypotheses of §1. (These hypotheses suffice, for example, if all the targets happen to be above the sufficiently-high threshold for the two Goldberg results.) Use the finite tensor tree-Prikry forcing on exactly these targets. They cease to be regular, no other weakly Mahlo cardinals are created, and λ remains rank Berkeley by §1. This gives a negative answer to Q5.2 in the resulting generic extension **relative to that extra ground hypothesis**. It does not show that the extra hypothesis follows from ZF + rank Berkeley, or that it is consistent from that theory alone. This is a paper result, not yet a Lean formalization of forcing.

## 3. Why the unbounded symmetric singularization does not solve Q5.2

Adkisson–Ben Neria Theorem 7 constructs a symmetric model N of ZF from a ground V_η with rank Berkeley λ and a higher strongly inaccessible η. Its coordinate set is all ground regulars above an almost supercompact κ_0≥λ. Their Lemma 57 makes every one of those ordinals singular, and N contains the ground. Therefore before any final collapse its regular cardinals are already bounded. It **cannot** retain a rank Berkeley cardinal at all: Goldberg [Theorem 2.20](https://arxiv.org/pdf/2106.05916#page=11) proves unbounded regulars from rank Berkeley. The final collapse is not the only obstruction.

One could instead try selecting just ground weak Mahlos as the coordinates, retaining unbounded regulars and avoiding the final collapse. Downward absoluteness shows exactly why killing these old targets would suffice on the Mahlo side. However the finite proof cannot simply be repeated for an unbounded coordinate collection; there is a genuine synchronization obstacle.

Suppose a ground j fixes the entire wellordered coordinate set Δ but moves some δ to δ'. This necessarily happens if the order type of Δ is at least λ and crit(j)<λ: the coordinate at index crit(j) is moved. For the finite tensor over {δ,δ'}, the graph of j restricted to δ is a null set for its measure. Whichever coordinate comes first, each fiber in the other coordinate has at most one element (j is injective), or is empty; uniformity gives nullness. A tensor generic sequence eventually avoids this graph. Therefore a prescription taking the actual tensor generic G to itself up to finite stem corrections cannot satisfy the required equality between the componentwise j-image of G_δ and G_(δ').

Even allowing an alternate full tensor generic H in the same symmetric model N may not suffice for such a direct lift. Here is a precise obstruction when j is defined on the whole ground coordinate system, j(Δ)=Δ, and a proposed lift has H_(jδ)=j″G_δ for every δ∈Δ. Any γ∈Δ outside j[Δ] would have an H_γ sequence in N. Adkisson–Ben Neria Lemma 63 then puts that sequence in a ground extension by a finite subtuple G_d. Each G_δ for δ∈d is reconstructible from H_(jδ) using the ground injective function j|δ. Hence H_γ is in the finite tensor extension by the other H-coordinates j[d], which is impossible by the coordinate cone homogeneity:

* In a finite tensor containing the coordinate γ and the other coordinates d', a measure-one set of next tuples cannot have at most one γ-value per tuple of the other coordinates. If γ is last in the tensor this is immediate by the singleton-fiber test. In the general position, fix the coordinates before γ and apply the fact that the sections indexed by distinct γ-values are disjoint on the remaining tensor, so at most one such section is large; the nonprincipal measure on γ rules this out.
* Extend any given stem by two such next tuples agreeing off γ and differing at γ. The future trees can then be restricted to a common large tree (intersection). The cone isomorphism swaps these prefixes and fixes all other projected sequences, while changing that γ-entry.
* Thus no name from the other finite tensor extension can be forced equal to the full γ-sequence. Such equality would persist under the cone isomorphism fixing its name and changing the γ-entry.

This rules out that particular whole-system lifting scheme. It does not rule out other constructions, local bounded-coordinate lifts with additional hypotheses, or new rank embeddings not obtained by lifting this entire ground j. In particular it is not a proof that the modified symmetric extension lacks rank Berkeley. Extending preservation from finite targets to the relevant full system remains open.

### A more general obstruction independent of tensor homogeneity

In fact a lift through an extension that changes a moved ground-regular ordinal to cofinality ω is impossible, for a simpler reason. Suppose j is a ground rank embedding with δ and j(δ) regular in the ground (the latter follows from rank elementarity when computed correctly), and j(δ)>δ. Since j[δ] has increasing order type δ<j(δ), its supremum is strictly below j(δ) by ground regularity. If an extension has a cofinal f:ω→δ, and a lift J agrees with j on the old ordinals and covers the new sequence f, then elementarity says J(f):ω→j(δ) is cofinal. But J fixes ω and J(f)(n)=j(f(n)), so its range is a subset of j[δ], already bounded in the ground. This contradiction does not use preservation of any additional cardinal, choice, ultrafilter, or tensor.

Consequently if the old coordinate set Δ is defined from ordinal parameters fixed by a ground j, has order type at least λ, and all its coordinates are made countably cofinal, any such global lift of a rank embedding with critical point <λ (on a rank tall enough to cover the moved coordinate and its new sequence) fails: j moves the coordinate at its critical-point index. This explains why simply enlarging the box-filter system cannot work via the same lifting mechanism. It leaves open other preservation arguments producing new rank embeddings, and does not disprove rank Berkeley preservation by every conceivable forcing. In the finite/small-coordinate case the proof in §0 avoids precisely this obstruction by fixing every target ordinal.

## 4. Inner-model route source audit

Goldberg's [Even ordinals and the Kunen inconsistency, Theorems 4.14, 4.16, 4.18](https://arxiv.org/pdf/2006.01084#page=30) does not supply either missing part of Q5.2. The transfer of regulars in 4.14 chooses one fixed η, puts all sequences of that length into L(V_(ε+1),B) for codomains γ below its θ, and takes a larger internally regular ι, obtaining the ambient regular cf(ι)>η. This is unboundedness of regulars, not stationarity at a single cardinal. The local Coding Lemma in 4.18 avoids DC in those inner models, but it does not make them code arbitrary ambient V-relations. To move an internal weak Mahlo to V one would additionally need preservation of the regulars meeting the club and sufficient coverage of external clubs on the same ordinal.

One source correction matters: arXiv v3 Lemma 4.15 printed A⊆V_(ε+2), but the [author's March 19, 2026 revision, p. 30](https://math.berkeley.edu/~goldberg/Papers/EvenOrdinalsAndTheKunenInconsistency.pdf#page=30) corrects this to **A∈V_(ε+2)**. Taking A to be the entire V_(ε+2) to force a local model to have all such ground relations would exploit the older typo, not the theorem. Even this imagined stronger capture would still not turn an unbounded regular class into a stationary one.
