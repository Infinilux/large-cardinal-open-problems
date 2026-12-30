# A simple 4-planar graph that is not 2-colorable 2-planar

**Source.** Goetze–Kaufmann–Terziadis, *On t-colorable k-plane drawings*, GD 2026, [arXiv:2607.25682v1, §7 Question 1](https://arxiv.org/html/2607.25682v1#S7), asks whether a 4- or 3-planar graph can fail to be 2-colorable 2-planar. The source distinguishes an abstract graph from a particular drawn configuration. We answer the existence question affirmatively with a simple 4-planar graph. The stricter 3-planar variant is not claimed here.

In the original convention every edge must be crossed by at most k edges of EACH of the t colors, including the other colors; adjacent edges do not cross.

## Construction and proof

Start with the wheel on ten rim vertices v_0,…,v_9 and one hub z. Replace each of its twenty edges by 200 internally vertex-disjoint paths of length two, using distinct internal vertices for different paths. Add the five edges v_i v_{i+5}, 0≤i≤4. Call the resulting simple graph G.

G is 4-planar: draw the wheel on the sphere, route the 200 parallel two-edge paths for each wheel edge within narrow mutually disjoint ribbons (meeting only at the wheel endpoints), and put the five chords in the rim face of the drawing. Choose a convex decagon in generic position so its five opposite-vertex chords are mutually crossing once, with no triple crossing. These proper crossings are the only crossings; each chord has four and every other edge has zero. Removing a point in a face gives a plane drawing satisfying the source's conditions, including no empty lenses.

Suppose instead there is a 2-colorable 2-plane drawing of G. Each edge is crossed by at most four other edges. Greedily choose one of the 200 two-edge paths for every original wheel edge so that they avoid crossings with the five chords and with all already chosen paths. The chords together intersect at most 20 distinct other edges and so spoil at most 20 candidate paths for each wheel edge. At most 19 paths have been chosen previously, each containing two edges and each edge crossed by at most four other edges. These spoil at most 19·8=152 candidate paths. Hence at most 172 of the 200 candidates are forbidden at each step. A path has two adjacent edges, which cannot cross each other in the source drawing convention. The chosen paths form a plane subdivision of the original wheel, and none of its edges crosses any of the chords.

The wheel is 3-connected. By Whitney's unique sphere embedding theorem, suppressing the degree-two internal vertices of our chosen plane subdivision yields the wheel embedding with the ten triangular hub faces and the decagonal rim face. A chord v_i v_{i+5} cannot cross this plane frame and cannot pass through vertices other than its endpoints. Both endpoints must therefore belong to the boundary of a single frame face. They are nonconsecutive rim vertices, so the only such face is the decagonal rim face. The five chords all lie inside its disk, and every two of them have alternating endpoints on the rim cycle. By the Jordan curve theorem every two cross.

Among five chords some color is used at least three times. If both colors occur, a chord of the other color is crossed by at least three edges of that color class. If all five share a color, every chord is crossed by four of that color. Either case contradicts 2-colorability with the per-color upper bound two. Thus G is not 2-colorable 2-planar. ∎

The construction upgrades the source's particular uncolorable drawing into an obstruction for every drawing of one simple abstract graph. It does not depend on edge density and does not establish the stricter 3-planar example.

## Priority audit

The source's original Q1 asks the existence question explicitly. Source Theorem 18 concerns particular drawings and does not on its own give abstract graph obstructions. Prior searches by arXiv ID/title/authors, exact question and graph separation, including actual WRS/TR/Transoperability/Omega/IIS/Luminary catalogs, found no matching abstract graph construction. The argument uses the classical Whitney embedding theorem and standard planar frame forcing. Candidate proof pending external review.
