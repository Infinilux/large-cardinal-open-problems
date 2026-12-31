# Every atomless set forcing destroys the properness of a suitable ground forcing

**Status (2026-12-31).** Complete candidate ZFC paper proof of Asaf Karagila's Open Problem 5 (23 November 2018). The proof is a uniform construction of a single proper ground-model poset tailored to the given atomless forcing, and the given forcing's maximum condition forces that ground poset to be improper. No assumption of properness, chain condition, or closure on the given forcing is made. The result builds on specific older inputs, especially the collapses of Shelah–Goldstern and the specialization construction of Yoshinobu. The bridge for arbitrary real-adding extensions is proved below, using the Groszek–Slaman basis theorem. The manuscript has not been peer reviewed or formalized.

## 1. The exact problem

In [Open Problems, item 5](https://karagila.org/problems), and in the companion [Preserving Properness, 2018](https://karagila.org/2018/preserving-properness/), Karagila asks: for every nontrivial atomless set forcing P, is there a proper ground-model forcing Q whose properness fails in every P-generic extension?

We prove the affirmative:

**Theorem.** In ZFC, if P is a nonempty set forcing with atomless separative quotient, there exists a proper poset Q such that

    1_P ⊩ "check Q is not proper."

Here check Q denotes the same underlying ground poset, not the corresponding forcing definition recomputed in the extension. Equivalently, among set forcings with separative quotient, preserving the properness of every ground-model proper forcing in every generic extension is characteristic of atomic forcing. In fact, the construction also proves the converse for a possibly mixed atomic/atomless forcing: if some condition has an atomless cone, then some condition forces a specified originally proper poset to be improper; if there is a dense set of atoms, there is no nontrivial extension and no such failure.

Fix P. In V choose two successive regular successor cardinals

    max(|P|, 2^ω, ω₁) < θ₀ < θ = θ₀⁺.

Consequently every P-generic extension preserves both θ₀ and θ as cardinals, since P has smaller size than either. In extensions preserving the original ω₁ we have ω₂^W≤θ₀<θ. We use a ground collapse R and a family of ground posets indexed by regular uncountable α≤|P|. Their lottery sum will be the desired Q. The key feature is that the argument for R does not require P to be proper, or even ω₁-preserving.

## 2. A ground collapse detects new countable ordinal sequences

Let R be the ground poset of countable partial injections from ω₁^V into θ, with reverse inclusion. It is σ-closed in V and hence proper. A generic filter for this set poset, even evaluated in an outer model, has union a bijection between the two original ordinals: for each ordinal in either the domain or range, the relevant set of conditions which already maps it or hits it is dense in R. These density assertions are about the same ground set and order and are absolute.

Let W=V[G] be any P-generic extension.

If ω₁^V is countable in W, forcing with R over W makes θ countable, since it bijects θ with ω₁^V. But θ≥ω₁^W (indeed θ remains a cardinal greater than ω₁^V), so R collapses the current ω₁ of W. Thus in this case R is not proper.

Assume next that ω₁^W=ω₁^V, and suppose R is proper in W. Write δ_M=M∩ω₁ for the usual countable ordinal attached to a countable elementary submodel M of H_χ^W, for large regular χ chosen so R, θ, and the relevant names and parameters are present. We first show the exact trace conclusion:

    for every such M,       M∩θ ∈ V.                                 (1)

This uses the collapse argument recorded by Goldstern from Shelah in his 2015 answer to [MathOverflow question 193522](https://mathoverflow.net/questions/193522/preservation-of-properness). We include the details, since we use it in arbitrary outer generic extensions.

By properness choose an (M,R)-generic condition q extending the empty condition. For any α∈δ_M the dense set D_α={p∈R:α∈dom(p)} is in M. Every p∈D_α∩M has p(α)∈M. Therefore any r≤q with r(α)∉M would be incompatible with all members of D_α∩M, contradicting its predensity below q. So every value q defines on δ_M belongs to M∩θ. If α<δ_M and q does not yet define q(α), choose β in θ outside both M and ran(q), possible because these sets are countable in W while θ>ω₂^W. The function q∪{(α,β)} belongs to V: q is in V and α,β are ground ordinals. It is a stronger ground condition, producing the forbidden value. Thus dom(q)⊇δ_M.

Conversely, for β∈M∩θ the dense set E_β={p∈R:β∈ran(p)} belongs to M. Every p∈E_β∩M has the preimage of β in M∩ω₁=δ_M. If β is already in ran(q), its preimage must lie in δ_M by predensity, since incompatible preimages cannot be jointly extended as partial injections. If β is not in ran(q), choose an unused α∈ω₁ outside both dom(q) and δ_M; this exists because the two sets are countable in W and the original ω₁ was preserved. Extending q by sending α to β again gives a ground condition incompatible with every p∈E_β∩M. This too contradicts predensity. Therefore q[δ_M]=M∩θ exactly. Since q∈V and δ_M is a ground ordinal, this proves (1).

We have in particular the following countable covering conclusion:

    each W-countable subset of θ is contained in a V-countable
    member of V.                                                       (2)

Indeed extend the given countable set into the trace of a countable elementary M of sufficiently large H_χ^W. By (1), M∩θ belongs to V, and it is countable there: its V-bijection to δ_M was exhibited by the ground q. Covering in (2) transfers to ground reals using the original V injection (2^ω)^V→θ. Thus every W-countable subset of the old reals is contained in a V-countable set of old reals.

We now prove that (1) and (2) imply that W has no new reals. Unlike the usual real-adding proper-forcing argument, the elementary models used below are constructed directly in W, so their existence and genericity do not require any master condition for P.

### 2.1 A binary-tree-of-models lemma

Work in W. Put κ=ω₂^W≤θ₀<θ, a regular cardinal strictly above ω₁. Let 𝔄 be a sufficiently large H_χ^W structure with fixed Skolem functions in a countable language and with all the preceding parameters, enlarged to include a fixed sequence of surjections

    F = (g_β : ω₁ ↠ β | ω₁ ≤ β < κ).

Build a tree (M_s:s∈κ^{<ω}) of countable elementary submodels of this structure such that M_s⊆M_t when s is an initial segment of t, and each ordinal labelling an entry of s belongs to M_s. This is ordinary Skolem closure on a finite tree path, performed in W. Set δ_s=M_s∩ω₁, a countable ordinal.

**Claim.** Some subtree, starting at some node and splitting into κ immediate successors at every subsequent node, has all δ_s bounded by one countable ordinal δ.

For each δ<ω₁ define T_δ to consist of the nodes s with δ_s≤δ. Apply the following derivative to T_δ: discard every node which has fewer than κ immediate successors in the current set, and at limit stages intersect. Repeat until stabilization. The operation is decreasing, and stabilizes since the set of nodes is a set. If the final kernel is nonempty, every point in that kernel has κ immediate successors in the kernel, giving the required splitting subtree from any point.

Suppose all kernels are empty. For every s∈T_δ assign its removal rank r_δ(s), namely the stage ξ at which s belongs to the ξ-th derivative but not to the (ξ+1)-st. For each δ for which s∈T_δ, there are fewer than κ immediate successors t of s which lie in T_δ and have r_δ(t)≥r_δ(s): otherwise s would have survived that successor derivative. There are only ω₁ many possible δ and κ is regular greater than ω₁. Thus we can choose a successor avoiding all these forbidden sets simultaneously. Repeating this from the root produces an infinite branch (s_n:n<ω). In W, δ=sup_n δ_{s_n} is still a countable ordinal, so the entire branch lies in T_δ. But r_δ(s_{n+1})<r_δ(s_n) for all n, contradiction. The claim follows.

Inside the splitting subtree build a binary subtree with associated models N_u for u∈2^{<ω}. At each node, the κ many available immediate-successor labels form a set of size κ in κ. Choose a successor label β≥ω₁ with at least ω₁ other available labels below it. Because g_β[δ] is countable, we may choose another available successor label α<β outside g_β[δ]. Use the α-successor as child 0 and β-successor as child 1, with α as this split's marker. The left model contains α. Every model further down the right subtree contains β and F, hence g_β. If it contained α then, by elementarity, the least inverse image of α under g_β would belong to its ω₁-trace, which is a subset of δ. This contradicts α∉g_β[δ]. Thus the marker permanently distinguishes the two subtrees. This does not require that each model's ω₁-trace be exactly δ; the uniform bound suffices.

For r∈2^ω define N_r=union_n N_{r restricted to n}, a countable elementary submodel of the same structure. Any two different branches have different membership of one of the split markers in N_r. If A is any countable set containing all markers, the function r↦N_r∩A is injective. It is Borel as a function into 2^A: for each a∈A, membership in the union is witnessed at a finite node and is therefore open in r; the complementary membership condition is closed. This completes the tree lemma.

### 2.2 Application of the basis theorem

Returning to (1) and (2), the list of split markers is a countable subset of κ⊆θ in W. By (2) choose A∈V, countable in V, containing all markers, and fix a V enumeration of A by ω. For each r∈(2^ω)^W, the set N_r∩θ is in V by (1), since N_r is a countable elementary submodel of the required structure in W. Therefore N_r∩A belongs to V, and its characteristic real in the fixed enumeration of A is an old real.

The tree lemma supplies an injective Borel map on (2^ω)^W with range contained in (2^ω)^V. Its range is an uncountable analytic set in W, so it contains a nonempty perfect subset by the analytic perfect set theorem in ZFC.

Now invoke M. J. Groszek and T. A. Slaman, *A basis theorem for perfect sets*, Bull. Symbolic Logic 4 (1998), 204–209, [Definition 2.3 and Theorem 2.4](https://math.berkeley.edu/~slaman/papers/prikry.pdf#page=4). This states: for models V⊆W, if every W-countable subset of (2^ω)^V is covered by a V-countable set in V, and W has a new real, then every nonempty perfect set of reals in W contains a real outside V. We have just verified their precise covering hypothesis by (2), and exhibited an old-real perfect set in W. Thus W cannot have a new real.

For completeness this basis theorem does not require that the outer model's forcing be proper: its exact model-pair covering condition is sufficient. The above proof establishes that condition from R's hypothetical properness, not from any special property of P.

Furthermore W cannot have a new ω-sequence of ordinals less than θ. By (2) its range is covered by a V-countable set of ordinals in V, a V enumeration of which turns the sequence into an ω-sequence of natural numbers. As there are no new reals, the code, and hence the original sequence, belongs to V.

Finally W cannot have any new ω-sequence of ordinals, without a range bound. Any P-name for such a sequence, on a condition forcing it to have ordinal values, can be coded by a name for an ω-sequence of ordinals below θ: in V choose for each coordinate a maximal antichain below the given condition deciding that ordinal, enumerate it by an ordinal of cardinality at most |P|<θ, and record the index of the element meeting G. The table of ordinal values is in V. A new ordinal sequence necessarily gives a new index sequence, contradicting the preceding conclusion.

We have proved:

    If R is proper in V[G], then V[G] has the same countable
    ordinal sequences as V, and preserves the original ω₁.            (3)

Thus R alone detects not only all real-adding forcings (without assuming properness of P), but also all other forcings adding new countable ordinal sequences or collapsing ω₁. In fact this is an exact criterion for the fixed collapse R in all P-generic extensions: (i) R is proper; (ii) R is σ-closed; (iii) V and V[G] have the same countable sequences of ordinals, are equivalent. We proved (i)⇒(iii). For (iii)⇒(ii), fix an old wellordering of the set R and code an arbitrary W-descending ω-sequence of R-conditions by its ordinal indices. The code, and hence the sequence, is old, so the ground σ-closure supplies a lower bound in R. The implication (ii)⇒(i) holds in ZFC. It is one uniform poset for the given size-bound θ. This is the main strengthening of the classical Shelah–Goldstern argument used here.

## 3. Every first new uncountable ordinal sequence can be detected

We use a uniform adaptation of Yoshinobu, *Properness under closed forcing*, [arXiv:1904.11168v2](https://arxiv.org/pdf/1904.11168v2), §2. His example is a complete binary tree at a regular height. Our adaptation only requires a ground tree with a newly added cofinal branch, all of whose individual nodes are old; the new branch need not be Cohen.

For each uncountable regular cardinal α of V with α≤|P|, define in V

    T_α = (θ^{<α})^V,

ordered by extension as a tree. Let B_α=(θ^α)^V be its family of full ground branches.

**Lemma.** There is a proper poset Q_α∈V such that in any P-generic extension W preserving ω₁^V in which T_α has a cofinal branch h∉V, the ground poset Q_α is not proper.

*Proof.* In V let Q_α^0 be the two-step iteration consisting of Cohen real forcing Add(ω,1), followed in the Cohen extension by the countably closed collapse of the ground cardinal |B_α|^V to ω₁ (using countable partial functions in that intermediate model). The iteration is proper in V. Work temporarily in V₀=V[H₀], for an arbitrary Q_α^0-generic H₀. This notation denotes an extension of V alone, not W.

There are no new cofinal branches of T_α over V in V₀. Indeed Hamkins's approximation/cover theorem for a forcing with a closure point (Lemma 13 of *Extensions with the approximation and cover properties have no new large cardinals*, [arXiv:math/0307229](https://arxiv.org/abs/math/0307229)) gives the ω₁-approximation property for the pair V⊆V₀: the first nontrivial forcing is countable, the tail is countably closed. A branch of T_α is a function h:α→θ with h restricted to any β<α in V. Its graph is a subset of the ground set α×θ, and for every ground countable a⊆α×θ the first coordinates of a are bounded below α, because α was a regular uncountable cardinal in V. Thus h∩a is computed from some ground initial segment and is in V. The approximation property implies h∈V. This is the general-height form of the branch-preservation input in Yoshinobu's §2.

Since the collapse is countably closed after a ccc forcing, ω₁ is preserved and α in V₀ has cofinality ω₁: its cardinality is at most ω₁ after the collapse, and its old uncountable cofinality cannot have become ω from these two forcings. Choose in V₀ a strictly increasing cofinal sequence C⊆α of order type ω₁. Restrict T_α to levels whose lengths belong to C, obtaining a tree T' of height ω₁ and cardinality at most ω₁. Every node of T' lies on a ground cofinal branch: extend any ground function of length <α by zeros in V. The cofinal branches of T' are exactly the restrictions of old full branches in B_α. In fact every branch through all of C determines by union a branch through T_α, which the preceding approximation argument makes old. Since the family B_α was collapsed, it can be enumerated in V₀ as (b_ξ:ξ<ω₁), using repetitions if needed.

For t∈T' define m(t) to be the least ξ such that t⊆b_ξ. It is nondecreasing along chains. Put

    S = {t∈T' : every proper T'-predecessor s of t satisfies m(s)<m(t)}.

This is the tree of first occurrences of successive values of m along any branch, ordered by the original tree order restricted to S. It has no uncountable chains in V₀. Indeed an uncountable chain is cofinal in the ω₁ levels of T', hence determines some old branch b_ξ. On that chain m(t)≤ξ, and the defining property of S makes m strictly increasing there, impossible for an uncountable chain since ξ<ω₁ is countable.

In V₀ take the usual Baumgartner–Malitz–Reinhardt specializing forcing for S: finite partial functions S→ω which assign different values to strictly comparable nodes. It is ccc because S has no uncountable chain (the BMR theorem applies also to wide trees). For a precise modern statement for generalized Aronszajn trees, see C. Switzer, *The special tree number*, [arXiv:2203.04186 §3](https://arxiv.org/pdf/2203.04186#page=8), citing BMR Theorem 3. Denote by dot Q_α^1 a Q_α^0-name for this forcing and put

    Q_α = Q_α^0 * dot Q_α^1.

It is proper in V as the iteration of ccc, σ-closed, and ccc posets. We have written the specializing step explicitly, rather than appealing loosely to specialization of a tree which itself has old uncountable branches.

Now suppose W=V[G] preserves the old ω₁ and has a new cofinal branch h through T_α. Assume toward contradiction that Q_α is proper in W. Force over W with the same ground Q_α and call its generic H. By product genericity H is also V-generic for Q_α, and this product extension can be viewed as V[H][G]. In particular the level sequence C, the enumeration of the ground branches, the change-point tree S, and the total specialization map of S all exist in W[H]: they are exactly the objects constructed in V[H] by the iteration. Both H₀ and its specializing extension are evaluated as ground names along H, so none of their definitions need to be recomputed as forcing definitions in W. The ordinal ω₁^V remains uncountable in W[H] by the assumption of properness of Q_α in W.

For each level in C, h has an initial segment t at that level in the ground node set T_α. On the h branch of T', the values m(t) are nondecreasing. They cannot be bounded in ω₁, since P's branch h differs from every member of the original ground family B_α: a bounded nondecreasing sequence of ordinals indexed by ω₁ would be eventually constant, and then some b_ξ would extend unboundedly many initial segments of h, giving h=b_ξ. More explicitly, an ω₁-indexed sequence of countably many possible distinct increasing values has only countably many first-occurrence indices, which have bounded supremum if ω₁ remains regular. Thus m takes uncountably many distinct values on h. For each distinct value, its first occurrence along the ω₁-indexed C-levels is a node of S: every proper predecessor in T' is the corresponding earlier initial segment of h, and must have strictly smaller m. Hence the specialized S has an uncountable chain in W[H]. Its specialization map into ω makes this impossible. Contradiction. ∎

This proof generalizes Yoshinobu's first example to every newly added branch of the fixed ground complete tree at a regular height. It shows failure by collapse if added above an outer model which has preserved ω₁; no assumption that P is closed was used.

## 4. Finding one of those branches in every remaining extension

Let W=V[G] be arbitrary for the atomless P. If R is improper in W, it already supplies the desired failure. Otherwise by (3), W preserves the original ω₁ and has no new countable ordinal sequences.

Since P has atomless separative quotient, G is new. For example after replacing by its atomless separative presentation, no ground filter can be generic: the complement of any proposed ground filter is dense, using an incompatible split below a condition in the filter. Coding G by a ground enumeration of P gives a new ordinal sequence of length at most |P|. Equivalently one may use the generic filter on the separative quotient, which has size at most |P| as a ground presentation. Thus choose the least ordinal α such that W has a new sequence of ordinals of length α. Necessarily α≤|P| and α is uncountable.

The ordinal α is a regular cardinal in V. If it were not a cardinal, a ground bijection with a smaller initial ordinal would reindex a witnessing new sequence to a shorter one. If α were singular in V, take a cofinal increasing sequence (β_i:i<cf^V(α)) in V. A witnessing new f:α→Ord has bounded ordinal range; each f restricted to β_i is old by minimality. In V fix wellorderings of the possible bounded-range functions at each of these shorter lengths; the indices of their actual initial segments form in W a sequence of ordinals of length cf^V(α)<α. By minimality the index sequence is old, and reconstructs f in V, contradiction.

As in §2.2, using a ground name for f and for each of its α coordinates a ground maximal antichain below a condition in G deciding the ordinal value, code f by a sequence h:α→θ of antichain indices. The entire deciding table is in V, so h is new, else f would be old. Every proper initial segment of h belongs to V by minimality of α. Thus h is a genuinely new cofinal branch through the original T_α; there has been no presumption that the full branch is a ground object. The corresponding Q_α from §3 is improper in W.

This exhausts every P-generic extension, including forcings which behave differently below different conditions. It is not necessary for the least α to be forced constant by 1_P.

## 5. Uniformizing the witness

In V take the lottery sum

    Q = R ⊕ ⊕_{α≤|P|, α regular uncountable in V} Q_α,

using disjoint branches with one common largest condition. There are set many summands, each proper in V. Their lottery sum is proper: below any selected branch this is just that branch's forcing, and from the common largest condition a countable elementary model containing the sum can choose a branch indexed in the model and obtain a master condition there. Formally, for model dense sets of the sum, their restrictions to the chosen branch are dense sets of that branch in the model, giving the required genericity.

Every generic extension W of V by P has at least one originally present branch of the lottery sum which is improper in W, by §4. If the ground Q were proper in W then all its ground branch cones would be proper in W, impossible. Hence P forces that the same ground Q is improper. The construction does not condition the conclusion on the branch selected by a particular P-generic filter. This proves the theorem.

A useful restatement is that preserving every ground proper forcing in all generic extensions forces the original forcing to have dense atoms. Indeed if not, below some condition there is an atomless cone; applying the theorem to that cone gives an originally proper Q whose properness fails in extensions through that condition. Dense atoms, conversely, give only trivial extensions. This reformulation concerns properness of the exact ground posets and is not a statement about a definable forcing notion rebuilt with new conditions.

## 6. Provenance and remaining validation

* The exact source is Karagila's separately listed Open Problem 5, not the 2018 Problem 3(b) already answered by Yoshinobu. The latter only required the existence of closed forcings destroying a proper poset, not all atomless forcings.
* Shelah's example for real-adding ccc/proper forcing, recorded by Goldstern in 2015, supplied the key form of the master condition in §2. Its use for arbitrary outer extensions here is via the trace, covering, binary-model-tree, and perfect-set argument, not via lifting elementary models using a possibly nonproper P. The tree derivative proof is included to make that extension explicit.
* The basis theorem is precisely Groszek–Slaman's countable-covering version, not an unrestricted claim that the old reals can never contain a perfect set.
* The fresh-branch method is credited to Yoshinobu and its predecessors Shelah and Mitchell. The adaptation in §3 works for any new branch at its first new sequence length, and the change-point tree specifies the specializing step without trying to specialize existing old cofinal branches.
* The uniform reduction in §4–5 handles arbitrary P and mixed possible first-new-sequence lengths. The entire proof uses only ZFC and classical forcing theorems.
* The original website still lists the question without a solution. Targeted searches for its exact wording, Karagila/Yoshinobu/Groszek–Slaman/properness, current arXiv, MathOverflow, Hexagon and WRS indexed results, and the repository's canonical main and audit indexes found the special cases credited here but no general answer. This is not exhaustive, especially regarding newly uploaded or unindexed work; historical priority is not asserted.
* This is a paper candidate and no external referee check is claimed.

## References

1. A. Karagila, [Open Problems, Problem 5](https://karagila.org/problems), and [Preserving Properness](https://karagila.org/2018/preserving-properness/) (2018).
2. M. Goldstern (attributing the example to S. Shelah), [Preservation of properness, MathOverflow question 193522](https://mathoverflow.net/questions/193522/preservation-of-properness) (2015).
3. M. J. Groszek and T. A. Slaman, *A basis theorem for perfect sets*, Bull. Symbolic Logic 4 (1998), 204–209, [author PDF](https://math.berkeley.edu/~slaman/papers/prikry.pdf), Def. 2.3, Thm. 2.4.
4. Y. Yoshinobu, *Properness under closed forcing*, [arXiv:1904.11168v2](https://arxiv.org/abs/1904.11168), §2.
5. J. D. Hamkins, *Extensions with the approximation and cover properties have no new large cardinals*, Fund. Math. 180 (2003), 257–277, [arXiv:math/0307229](https://arxiv.org/abs/math/0307229), Lemma 13.
6. J. Baumgartner, J. Malitz, W. Reinhardt, *Embedding trees in the rationals*, Proc. Nat. Acad. Sci. USA 67 (1970), 1748–1753, Theorem 3. For the generalized-tree forcing statement see C. Switzer, *The special tree number*, [arXiv:2203.04186, §3](https://arxiv.org/pdf/2203.04186#page=8).
