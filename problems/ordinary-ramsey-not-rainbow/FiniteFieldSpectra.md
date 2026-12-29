# Ordinary and rainbow Ramsey principles in all the finite-field models

**Paper proof for review.** We finish the finite-arity calculation for the [two-sort construction](PaperProof.md) and [its prime and binary-field thresholds](AffineRainbowThresholds.md). All positive principles below are **global**. One set witnesses all failures in each row. In particular, increasing the arity by one can restore a failed global rainbow principle even when ordinary Ramsey for pairs holds.

Use the formulations in [Palumbo, §2, Theorems 2.1–2.2 and the last paragraph](https://arxiv.org/pdf/1203.1126v2#page=3) and [Banerjee, Gopaulsingh and Molnár, Definition 2.2 and Question 8.1](https://arxiv.org/pdf/2401.02215v2#page=3). For \(m,n\ge2\), \(\mathsf{RT}^m_n\) asks for an infinite homogeneous subset for every \(n\)-coloring of the \(m\)-sets of any infinite set. For \(\mathsf{RRT}^m_n\) the palette is arbitrary, the fibers have size at most \(n\), and the restriction must be injective. Equivalently, use equivalence relations with classes of size at most \(n\). An infinite set cannot have just finitely many \(m\)-subsets, so the range of a bounded coloring is infinite.

## The table

**Theorem.** For each prime power \(q\), relative to consistency of ZF, there is a model of pure ZF with the following row of truth values simultaneously for all finite \(m,n\ge2\). Write \(b_m\) for the first failing bound, with \(\infty\) meaning no finite failure. Thus \(\mathsf{RRT}^m_n\) holds exactly when \(n<b_m\). For \(q>2\) write \(p(q)\) for the least prime divisor of \(\binom q2\).

| Field size | Arities with ordinary Ramsey for all finite palettes | \(b_2\) | \(b_3\) | \(b_4\) | \(b_5\) | \(b_m,\ m\ge6\) |
|---|---|---|---|---|---|---|
| \(2\) | \(2,3\) | \(\infty\) | \(4\) | \(2\) | \(4\) | \(2\) |
| \(3\) | \(2\) | \(3\) | \(3\) | \(2\) | \(2\) | \(2\) |
| \(4\) | \(2\) | \(2\) | \(3\) | \(2\) | \(2\) | \(2\) |
| \(q\ge5\) | \(2\) | \(p(q)\) | \(2\) | \(2\) | \(2\) | \(2\) |

At every omitted ordinary arity even two colors fail. In particular the \(q=4\) model answers Palumbo's question with \(\mathsf{RRT}^3_2\) still true. At \(q=2\) the conclusion \(\mathsf{RRT}^5_3\) coexists with \(\neg\mathsf{RRT}^4_2\). For the positive pair principle and negative triple principle take \(q=7\), where \(p(7)=3\). Thus the pair and triple rainbow principles at bound two are incomparable over ZF, even over ordinary pair Ramsey. This also exhibits both directions of noninclusion of the corresponding local failure classes, cf. [Venkataramani, Corollary 7.13 and Question 7.16](https://arxiv.org/pdf/2607.22196v1#page=13).

This is a classification for **this family of models**. It does not decide Question 8.1 for \(m=3,\ n=2,3\) or for \(m\ge4\). In those cases the table has no row with the required positive ordinary and negative rainbow values at the same arity.

## 1. Reducing to finite affine spaces

Use the permutation model of [§1 of the threshold proof](AffineRainbowThresholds.md#1-the-affine-action-on-arbitrary-infinite-sets) over \(F=\mathbb F_q\). To make the scope clear we recall the reduction. Two atom sorts \(U,V\) are countably infinite-dimensional spaces with the finite-sequence dot pairing. Automorphisms are pairs of linear automorphisms preserving it, with finite point supports on both sides. Isomorphisms between finite subspaces preserving the pairing extend by back-and-forth. Against finitely many independent vectors on the opposite side one may prescribe evaluations freely, with an infinite-dimensional kernel to spare.

Fix a joint support for an internal infinite set \(X\) and its coloring or equivalence relation. For ordinary colorings identify the finite palette with a finite ordinal first. In the pointwise fixed case an ambient well-order of the set has the same support. On a copy of \(\omega\) apply ordinary Ramsey, for the rainbow case coloring each \(m\)-set by its index within its class under an enumeration of the \(m\)-sets. Otherwise minimize a finite supplementary support for a moved element, remove one atom \(b\), say in \(U\), and write \(B,C\) for the two remaining support spans including the original support. For their pointwise stabilizer \(K\), minimality gives a nonconstant equivariant map \(f:Kb\to X\) by sending \(gb\) to the translate of the chosen element. The orbit is the evaluation fiber over \(C\) minus \(B\). Two points \(u,v\) of this orbit independent modulo \(B\) have different images, since otherwise comparison with a third point outside any prescribed finite span gives constancy.

Add to \(C\) forms dual to a basis of \(B\) vanishing on \(u,v\), and one form vanishing on \(B\) and taking value one on \(u,v\). In the resulting common fiber \(T\), any linear combination in \(B\) has coefficient sum zero and value zero by these forms. Therefore any correspondence of affine bases extends over the support by the pairing extension property. In particular the enlarged stabilizer acts doubly transitively on \(T\), making \(f\) injective there. Its image has finite support and lies in \(X\). We pull the relation back to \(T\).

For a finite class of an \(m\)-set \(e\) in this restriction, its union is invariant under the pointwise stabilizer of \(e\). Every point of \(T\) outside its affine span has infinite orbit. Thus a classmate \(e'\) lies inside this span. Reversing roles gives
\[
                  \operatorname{aff}(e')=\operatorname{aff}(e).
\]
All affine permutations of that span are available, and their action preserves the relation. Only equality of colors needs to be invariant.

Conversely every infinite supported subset of \(U\) contains affine flats of arbitrary finite dimension. For a point outside its finite support span the whole orbit lies in the subset. Take one additional form vanishing on that span and equal to one at the point, leaving an affine fiber of finite codimension within the orbit. Consequently an equivariant bad finite configuration on \(U\) defeats every infinite internal subset. The finite witnesses belong to the model.

Ordinary pair Ramsey follows at once. For \(q=2\) any three distinct points are affinely independent, giving ordinary triple Ramsey too. For \(q>2,\ m\ge3\) test for a collinear triple, and for \(q=2,\ m\ge4\) test for a four-point plane. Each test takes both values on every infinite supported subset, by completing a configuration to an \(m\)-set and also taking an affinely independent \(m\)-set.

## 2. Pairs

For \(q=2\) the line of a pair has just its two points. Otherwise the affine group of the line acts transitively on pairs, so every invariant equivalence relation restricted there has equal class sizes dividing \(\binom q2\). By §1 this proves every global bound below \(p(q)\).

For even \(q>2\) choose \(a\ne0,1\) and send \(\{x,y\}\) to its translate by \(a(x+y)\). This fixed-point-free involution on pairs has both partners on their common line. Its orbits give failure at \(2=p(q)\).

For odd \(q\) write a pair as \(\{z-d,z+d\}\), with \(d\ne0\) determined up to sign. If \(\ell=p(q)\) divides \((q-1)/2\), use the color \((z,Dd)\) for the subgroup \(D\le F^\times\) of order \(2\ell\). It contains \(-1\), so the class size is \(\ell\). Otherwise \(\ell\) is the characteristic and we use
\[
                  \big(\{d,-d\},\ z+\mathbb F_\ell d\big).
\]
There are exactly \(\ell\) choices of midpoint and one pair per midpoint. Both constructions give classes on a single line, so the presence of a full line gives the required collision.

## 3. Triples

At \(q=2\) the four triples in a plane are permuted as the four points by the full symmetric group. The action is primitive, so a nonsingleton class fills the plane's triples. Coloring by the plane gives failure at four.

For \(q=3,4\) consider a two-bounded relation. On a line of size three there is only one triple. On a line of size four the affine group acts doubly transitively on the four triples by taking complements. In an affine plane let \(e\) be an independent triple. If it has a distinct mate, the mate is fixed setwise by the stabilizer of \(e\), which permutes the three barycentric coordinates. Points are triples of coefficients summing to \(1\). Their orbits under coordinate permutations have sizes \(1,3,6\), with at most one orbit of size one. Thus an invariant triple must itself be an orbit of size three.

* For \(q=3\) the patterns, up to permutation, are \((1,0,0),(2,1,1),(0,2,2)\). The three triples are \(e,e+s,e+2s\), with \(s=\sum_{x\in e}x\ne0\). Translation by \(s\) cycles them.
* For \(q=4\) the patterns are \((1,a,a)\) for \(a\ne1\). With \(z=\sum_{x\in e}x\) the triples are \(z+d(e-z)\) for \(d\in F^\times\), since the coefficients other than the selected one equal \(1-d\). A generator of the scalar group about \(z\) cycles them.

In either case equivalence of two forces equivalence of all three. Thus the two-bounded global principle holds. For failure at three color each independent triple by this orbit of three and leave collinear triples singletons. In characteristic three translation of all points by \(s\) leaves their sum unchanged. For \(q=4\) scaling about \(z\) leaves their sum \(z\) unchanged. Thus these really are equivariant partitions into classes of the asserted sizes.

For characteristic greater than three, reflect an independent triple in its centroid. This operation is an involution and changes the triple, since invariance would put the centroid at a vertex and imply collinearity. Use singleton colors elsewhere.

It remains to obtain a two-bounded failure in characteristic two or three with \(q>4\). On the coordinate line choose \(E=\{0,1,a\}\) with trivial setwise affine stabilizer. In characteristic two avoid \(0,1\) and the roots of \(a^2+a+1=0\). A transposition would be a nonidentity affine involution with a fixed point, impossible in characteristic two. A three-cycle, after taking its inverse if needed, would map \(0\) to \(1\) to \(a\) to \(0\), giving the excluded equation. In characteristic three choose \(a\notin\mathbb F_3\). A transposition makes one point the midpoint of the others, and an affine map of order three is a translation. Either would force \(a\in\mathbb F_3\). No nonidentity affine map can fix two points.

Choose a nonidentity affine involution \(h\) of the coordinate line, translation by \(1\) in characteristic two and negation in characteristic three. Any copy \(gE\) in \(U\) via an affine embedding \(g:F\to U\) determines \(g\) uniquely. Pair it with \(ghE\). This is an equivariant involution with distinct partners. Leave other triples singletons. Every line contains a collision.

## 4. Two-bounded failures from arity four on

All operations in this section define invariant relations by taking the orbits of an equivariant involution, with points outside its specified domain fixed. We check that the moved configurations and their partners occur within a finite affine flat.

**Odd characteristic, \(q>3\).** For \(m\ge4\) take sets with a unique collinear triple of a specified kind. In characteristic greater than three use an arithmetic progression of length three, with its unique midpoint marked. Two different midpoints would imply three times their difference is zero. In characteristic three use the copies of \(E\) above, marking \(g(0)\). Reflect the whole \(m\)-set in its marked point \(z\), by \(x\mapsto 2z-x\). The unique triple is carried to a triple of the same kind and its marked point is still \(z\). For a moved example take the triple and \(m-3\) further points affinely independent over its line, meaning their differences from the chosen origin on the line are linearly independent modulo its direction. The reflected outside points are distinct from all original outside points by this independence and odd characteristic.

**The ternary field.** For \(m=4,5\) use a unique collinear triple and reflect in the centroid of the one or two remaining points. Take those points affinely independent over the line. Their centroid is outside the line, so reflection sends the line to a different parallel line. For \(m\ge6\) use sets with exactly two collinear triples, meeting at a single point. Reflect in that point. For a moved example take the two lines \(\{0,\pm u\},\{0,\pm v\}\) in affine coordinates, with \(u,v\) independent, and \(m-5\) further points affinely independent over their plane. There are no other collinear triples, since a ternary triple is collinear exactly when its sum is zero. The reflection moves the outside points. In both cases the center is recovered unchanged from the image.

**Even characteristic, even \(m\ge4\).** Put \(s(e)=\sum_{x\in e}x\), and translate \(e\) by \(s(e)\). This direction is unaffected by translation because \(m\) is even. An affinely independent \(e\) has \(s(e)\ne0\), and invariance under a nonzero translation would supply at least two pairs with the same difference, contradicting affine independence.

**Even characteristic, odd \(m\ge5,\ q>2\).** Take a unique collinear triple and translate by the sum of the remaining \(m-3\) points. This even sum is unchanged by the translation. Choose the outside points affinely independent over the line, giving a nonzero sum. A nonzero translation of order two cannot stabilize an odd set.

**The binary field, odd \(m\ge7\).** Let \(C(e)\) be the union of all four-point affine planes contained in \(e\). When \(|C(e)|\) is even, translate \(e\) by the sum of \(C(e)\). The plane union translates with the set and its sum is unchanged. In a three-space delete two distinct points, leaving six. The deleted pair and the remaining three pairs are parallel in the direction \(d\) of the deleted pair. Any two remaining pairs form a plane, and the sum of the six points is \(d\ne0\). Adjoin \(m-6\) points affinely independent over the three-space. No plane uses an adjoined point, so \(C(e)\) is precisely the six-point set. Translation moves \(e\) by oddness.

## 5. The exception at five over the binary field

Here is why the preceding construction cannot just be continued down to five. Work on the affine fiber of §1. A five-set \(e\) spans dimension three or four. Let \(H\) be its setwise stabilizer in the affine group of its span. For a class of size at most three, \(H\) acts on the at most two other members. Every product of elements of order three therefore fixes each classmate setwise.

In dimension four the five points form an affine basis and \(H=S_5\). The points of the span correspond to odd subsets of that basis by unique affine coordinates. The alternating group \(A_5\), generated by three-cycles, has orbits of sizes \(5,10,1\) according to subset size \(1,3,5\). Indeed it is transitive on subsets of each size, since parity can be adjusted within a subset or its complement. The only invariant five-set is \(e\).

In dimension three the complement of \(e\) is a triple \(T_0\) spanning a plane \(P\). Write \(x\) for the remaining point of \(P\). Then \(e\) consists of \(x\) and the four points outside \(P\). With origin \(x\), the group \(H\) is the linear stabilizer of the two-dimensional direction of \(P\). It has size \(6\cdot4=24\), by choosing an invertible map on that direction and the image of one point outside. It acts faithfully on the outside four points, which span the vector space with origin \(x\), so it acts there as \(S_4\). Its \(A_4\) acts transitively on those four and also on \(T_0\). Indeed \(H\) acts transitively on the three nonzero points of \(P\), and the number of orbits of the normal subgroup of index two must divide both two and three. Thus the orbits of \(A_4\), generated by three-cycles, have sizes \(4,3,1\). Again the only invariant five-set is \(e\).

There can therefore be no other classmate in either case. To see failure at four, for a five-set spanning a three-space \(D\), color by \(D\) together with the plane spanned by \(D\setminus e\). Inside that plane there are four possible omitted triples, all giving five-sets spanning \(D\) since a plane has only four points. Give the remaining five-sets separate singleton classes. Each supported infinite subset of \(U\) contains a three-space, giving a collision.

## 6. A single transfer for each field

Apply the finite-conjunction transfer used in [the threshold proof, §4](AffineRainbowThresholds.md#4-simultaneous-transfer). For the statement of the transfer theorem and the injective cardinal convention see [Keremedis, Tachtsis and Wajch, Theorem 7 and Definition 16](https://d-nb.info/1244745901/34#page=12) and the [restricted-quantifier example using Pincus's Theorem 3A3](https://people.math.ethz.ch/~halorenz/publications/pdf/RCC.pdf#page=13).

For a fixed row put all positive assertions inside one predicate of \(X\), with the arity and finite bounds ranging over \(\omega\). Restrict the universal \(X\) to injective cardinal at most \(\aleph_0\). For larger injective cardinal the copy of \(\omega\) argument in §1 works in ZF. The predicate is boundable. Even with variable finite arity the edges are subsets of \(X\), their sizes can be witnessed by graphs on finite ordinals, and the equivalence relations, color graphs, finite class enumerations and candidate infinite subsets all lie within a fixed power-set ascent over \(X\cup\omega\). For example \(\omega+30\) stages suffice with ordinary ordered pairs. The universal assertion is thus injectively boundable. For the failures assert that **one** infinite \(X\) has, for each listed negative arity, a binary ordinary obstruction when required and a bad equivalence relation at its finite threshold when required. This is a boundable existential sentence by the same coding. It asks for each witness separately inside the predicate. No sequence of choices is needed. Larger bounds fail by reusing the corresponding relation. These two sentences transfer together, giving the row in pure ZF.
