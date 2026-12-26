# Q5.2: direct club-shooting and the fixed-target lifting obstruction

**Status:** this is a partially verified paper analysis of a different possible negative route. It is not a forcing countermodel of Q5.2. The actual ordinal-elementarity lemma supporting the obstruction is Lean-checked; the forcing argument is written here in ordinary ZF mathematics.

## 1. The nonregular target is fat, in the ground ZF universe

For a regular uncountable cardinal δ, put Sδ={a<δ : a is not a regular cardinal}. Let C be any ordinary club in δ and θ<δ any ordinal. There is a closed bounded subset of C∩Sδ of order type θ+1: start above θ and ω; at every nonlimit step take the next member of C of cofinality ω, canonically the supremum of a countable increasing sequence of least available larger C-points. At each nonzero limit index i≤θ take the supremum of the earlier points. Every recursive supremum is below δ by regularity; it lies in C by closure, has cofinality ≤i≤θ, and exceeds θ, so cannot be a regular cardinal. Every successor-stage point was also chosen above ω with cofinality ω. The entire recursion is on a given ordinal with unique least choices, so it needs no Choice or DC.

Thus one may naturally try Pδ, whose conditions are closed bounded subsets of Sδ (including the empty condition), ordered by end-extension. The union Cδ of any Pδ-generic filter is unbounded by the dense requirement to add a larger stem point. It is closed, since any bounded initial segment of that union is captured by a condition extending beyond the bound. It avoids the ground regulars and hence also all regular cardinals of the extension. This destroys weak Mahloness at δ whether or not δ remains regular.

The elementary fatness proof does not itself show that Pδ is <δ-distributive in ZF. Standard proofs of that property use choices of extensions along an arbitrary sequence of dense sets. Nor does destroying stationarity by Pδ alone establish preservation of rank Berkeley.

## 2. The moved-coordinate master stem, if available in its intended model

Suppose j is a ground elementary rank embedding and δ'=j(δ)>δ, both regular in the ground. Let m=sup j[δ]<δ'. The increasing set j[δ] has order type δ, so cf^V(m)=δ, and m≥δ. This is the arbitrary-cofinality computation already formalized separately in Q52ClubMaster.lean (commit [348ab97](https://github.com/Infinilux/goldberg-q5-1/commit/348ab97fed88243f8a0b17f2524b99535879c6ec)).

For the actual source generic Gδ⊆Pδ consider

    mstem = ⋃ { j(p) : p∈Gδ } ∪ {m}.

If j maps Pδ to the target closed-stem forcing Pδ', these image stems are linearly ordered by end-extension, closed, and avoid ground regulars. Their maxima are cofinal in m. At every limit point b<m the union already extends beyond b through one of the image stems, which is closed; thus no further internal points have to be added. The only remaining terminal point is m.

* If m>δ, then m is singular in the ground (its cofinality is δ<m); the terminal point is legal.
* If m=δ, it is ground-regular and cannot be added. This is the regular closure-jump obstruction from the positive route.

If considering the ordinal closure of j[Cδ] instead of the union of the actual j(p), each new internal limit point b below m has the form sup j[a] where a is an accumulation point of Cδ below δ. That a belongs to Cδ, so is ground-nonregular. The restriction j|a is a ground increasing enumeration with supremum b≥a, giving cf^V(b)=cf^V(a)<a≤b (or b=j(a), already nonregular). This again does not place the set of all such points into any chosen intermediate model.

Crucially the master stem is definable from the source generic Gδ and the ground set function j. Hence it is present in an intermediate model *containing that source generic*, and not necessarily in a ground target forcing or an independent product factor. Even when it is a legal condition there, a complete compatible target generic must still be constructed; the master condition is only a necessary ingredient.

## 3. A simpler impossibility at fixed coordinates for bare end-extension

There is a stronger obstruction to the direct natural lift through this bare closed-stem forcing. It applies even at a fixed target δ, with no moved-cofinality issue.

Assume j:V_α→V_α is a nontrivial ground elementary rank embedding, α sufficiently high to compute Pδ and regularity correctly, j(δ)=δ, δ is ground-regular uncountable, and κ=crit(j)<δ. Both the fixed ordinals below δ and the nonimage nonregular ordinals below δ are unbounded:

1. Given any bound, iterate j along ω starting higher (or take successive j-images plus one). The supremum below regular δ is a fixed point, since j fixes ω and is continuous on the actual ω-sequence.
2. Choose such a fixed point c with room below δ for c+j(κ) (infinite initial ordinals are closed under addition of smaller ordinals). The ordinal c+κ is outside j[δ]: all smaller arguments have image below c+κ, since j fixes c and ordinals <κ, whereas j(c+κ)=c+j(κ)>c+κ. Its successor is also outside j[δ]; if the successor were in the image, its predecessor would be in the image by elementarity. This successor is not a regular cardinal. Thus Sδ\j[δ] is unbounded.

Define the following **actual ground** set of conditions using the ground function j:

    D_j={p∈Pδ : ∃ a<δ fixed by j,
                    min(p\(a+1)) exists and is not in j[δ]}.

D_j is dense: after any stem, choose a fixed a above its maximum and then an ordinal b>a in Sδ\j[δ], and append b as a new last point. The extended closed bounded stem has exactly this first point above a. It is open because end-extension preserves that first point.

But **no image condition j(p) belongs to D_j**. If a is fixed and j(p) has a point above a, the least such point is precisely j(min(p\(a+1))), by rank elementarity and uniqueness. The internal statement of this argument is Lean-checked as least_above_fixed_marker_in_image in [Q52RegularStructure.lean](Goldberg/Q52RegularStructure.lean), commit [2f74243](https://github.com/Infinilux/goldberg-q5-1/commit/2f74243db5a6cff5ee6e1086f826ca586a51edda). It uses an actual elementary rank-map graph and only the three standard kernel axioms.

Suppose a target ground-generic H⊆Pδ contained j″Gδ. The maxima of the conditions j(p), p∈Gδ, are unbounded in δ because jδ=δ and j[δ] is cofinal there. Since compatible closed stems are comparable by end-extension, every condition in H is end-extended by some j(p) in that family. If H contained an element of the dense open D_j, this larger image condition would also lie in D_j, contradiction.

Therefore **there is no ground-generic H with j″Gδ⊆H** in this situation. In particular the ordinary set-forcing lifting criterion cannot yield a rank-Berkeley witness from this ground j through the bare fixed-target end-extension forcing, even allowing H different from Gδ or allowing a later model in which δ was singularized. This obstruction is stronger than the earlier cofinality calculation for the given poset. Every large set of intended lifts can be chosen to fix one target ordinal as an ordinal parameter, so this fixed-coordinate obstruction matters for any attempt that claims all such lifts exist.

This does not rule out new embeddings in the extension that are not obtained by lifting a ground j, nor other forcing posets or iterations where a target is evaluated over a different intermediate model.

## 4. Why the earlier successful short-stem forcing is not contradicted

The box-filter tree forcing of [Q52-PrikryPreservation.md](Q52-PrikryPreservation.md) and the single-target cofinality forcing in Bagaria–Koellner–Woodin, [*Large cardinals beyond choice*, §6](https://www.researchgate.net/publication/335275399_LARGE_CARDINALS_BEYOND_CHOICE), allow an additional ω-club or filter-large tail restriction. In those forcings nonimage points can be prohibited on all later isolated steps by shrinking the tail to an appropriate ω-club. Therefore the set D_j above is not dense in those posets. Their short stems and fixed coordinate system were essential to the successful lift.

One could attempt to add a tail filter to the new club-shooting poset, restricting only newly added isolated points to a given ω-club and allowing other nonregular limit points. That removes the immediate dense-set argument when the allowed tail is j[δ]:
* the first point above a marker is isolated in the stem, so it cannot be required to fall outside this tail;
* however long closed stems can acquire additional isolated points under j at moved order-type limit indices, not necessarily in j[δ]. The mere fact that old isolated points lie in a given ω-club does not show the same full stem is admissible in a target generic;
* unlike the countable or short-stem case, a closed tail of fixed points cannot cover arbitrary lengths below δ when critical points are moved (at a moved regular index of the stem, a limit point has moved cofinality and cannot itself be fixed in the ground).

No replacement forcing with a complete simultaneous rank-Berkeley lifting proof has been obtained. In particular it would be incorrect to infer a countermodel merely from fatness, the moved-coordinate master endpoint, or the existence of the verified image-membership lemma.

## 5. The isolated-point tail repair also has a fixed-target obstruction

The proposed tail variant in §4 can be ruled out more sharply, when it genuinely allows stems of arbitrary lengths <δ. Let a condition consist of a closed bounded stem s⊂Sδ and an ω-club tail C⊂δ; an extension end-extends s, shrinks C, and requires its new *isolated* stem points to belong to the old C. The new limit points still have to belong to Sδ.

For every ordinal θ<δ there are dense extensions having stem order type >θ. From the given condition start a new isolated point above θ and the old maximum, inside C∩Eω; this set is unbounded because C is ω-closed and unbounded. Continue for θ+1 stages by taking isolated points canonically in C∩Eω, and at limit stages use the supremum. Each such limit point exceeds θ and has ground cofinality ≤θ, so belongs to Sδ. Each point and each stem is bounded in δ by regularity. This gives an actual ground extension with the stated length. In particular no choice of points from a family of arbitrary sets is used.

Fix a ground j with nontrivial critical point κ<δ and j(δ)=δ as in §3, and suppose again that H generic could contain j″G. In this case the dense set of §3 is no longer dense, because the tail might forbid new isolated nonimage points. However the **length** density gives a replacement contradiction.

For any t<δ, choose a fixed ordinal c>t with c+j(κ)<δ and put q=c+κ+1. This is a successor index outside j[δ] (as in §3). Take a source stem s from G of increasing order type ξ>q. The increasing enumeration of j(s) is the image j(e_s) of the increasing enumeration of s, and j(ξ)≥ξ>q. Put x=j(e_s)(q). Then:

* x is isolated in j(s), since q is a successor index.
* x≥q>t by monotonicity of the ordinal enumeration.
* x cannot belong to j[δ]. If x=j(y) for y<δ, membership elementarity gives y∈s, and if i is its index in e_s then x=j(e_s)(j(i)). Injectivity of the enumeration would give q=j(i), contrary to q outside j[δ].

It follows that the image stems contain arbitrarily high nonimage isolated points.

On the other hand j[δ] is an ω-club in δ: it is unbounded, and for any increasing ω-sequence of its elements the unique preimages are an increasing ground ω-sequence whose supremum maps to the original supremum. Hence H must meet the dense requirement to shrink its ω-club tail to a subset of j[δ]. Choose such a condition p in H. Every new isolated point above its stem maximum must belong to j[δ] in every condition extending p. Since isolated points above a marker are preserved under end-extension, any image stem with a higher nonimage isolated point is incompatible with p. The preceding paragraph supplies exactly such an image condition in j″G. This contradicts filter compatibility.

Thus **even this particular isolated-tail club-shooting poset cannot admit a natural lift of the fixed-target ground j**, provided it permits stems of arbitrary lengths <δ and the target generic can shrink its tail to j[δ]. The issue is no longer the dense set from §3, but the nonimage indices of the longer image stems themselves. The successful short cofinality forcing avoids this: its stems have length below the chosen critical point, so there are no such nonimage indices in their images. This is a paper argument, not a formalization of the forcing.


## 6. The half-open-interval insertion variant

A proposed more flexible poset P(δ,μ), with ground regular δ>μ and μ an infinite cardinal, uses positive conditions A that are closed bounded subsets of ground nonregulars in [μ,δ), of increasing order type <μ. It also uses a negative list N of fewer than μ forbidden half-open intervals (l,r]⊂δ, disjoint from A. Extension grows both constraints; it is not an end-extension order. A generic union of positives is unbounded, and is closed because a point not in a closed condition can be excluded by an interval around it. For moved targets this can potentially give master-condition capacity when j(μ)>δ and the source generic is in the target intermediate model. For fixed targets the following argument is decisive for this particular direct lifting method.

All negative interval right ends of a condition are bounded in regular δ. For any marker a>μ and any given condition, let b be the least ordinal >a not forbidden by N; it exists by boundedness. If b is a limit, the intervals covering (a,b) must have right endpoints less than b (otherwise they would cover b too). Those endpoints are cofinal in b. There are fewer than μ of them, so cf^V(b)<μ<b and b is nonregular. If b is a successor, it is also nonregular. Therefore one can add b to the positive closed bounded set, retaining its permitted size. This condition permanently settles b as the first generic positive point above a (all earlier ordinals in the gap are already forbidden). In particular this settlement is dense for every marker a.

Equivalently, a b of ground cofinality ≥μ cannot be isolated in this generic club: a condition containing b could not forbid the entire gap immediately below it with fewer than μ right-closed intervals without excluding b itself. A new positive successor could be inserted in that gap. Every actual isolated b instead has ground cf(b)<μ, making the entire gap coverable by fewer than μ right-closed prohibitions using a ground cofinal sequence of endpoints in b.

Suppose j is a ground embedding fixing δ, and carrying this poset to its corresponding target version (parameter μ may be moved). Take any marker a>max(μ,j(μ)) fixed by j. In the source generic G a condition settles the first point after a to b as just proved. In every proposed target generic H containing its image, the first point after a must therefore be j(b): the bounded statement that the source gap is covered by N transfers to the entire target gap (a,j(b)) under j. This is not defeated by the ability to insert other positive points.

Nevertheless in the target poset the condition that some fixed marker has a first positive point outside j[δ] is dense. Above all current constraints, choose a larger fixed a, and a nonimage successor b>a as in §3. Add b as a positive point; add the single half-open exclusion (a,b−1], where b−1 denotes its predecessor. These changes have permitted sizes and fix the target first point to b. Thus H must meet this dense set but cannot do so.

The restriction to right-closed intervals genuinely prevented just arbitrarily excluding an open gap ending at a high-cofinality point; the argument above addresses that issue rather than silently allowing an excluded interval of the wrong type. This rules out the same natural fixed-coordinate lifting prescription for this capacity variant as for bare end-extension. It does not rule out alternative constructions of new embeddings, arbitrary negative-constraint forcings, or all moving-coordinate master arguments. No general preservation or relative countermodel follows from the capacity computation.
