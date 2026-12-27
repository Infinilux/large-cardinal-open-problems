# Finite leapfrogging of the mantle and iterated HOD

**Scope:** Reitz–Williams, *Inner mantles and iterated HOD*, Question 32, first question, **for all finite ordinals** \(\eta\). This is a partial answer to the original transfinite question, not a proof for arbitrary ordinal \(\eta\). In fact the construction below gives the stronger finite conclusions of exact lengths \(\eta\) and \(2\eta\), and coincidence at the endpoint as well.

**Source:** J. Reitz and K. J. Williams, *Math. Log. Quart.* 65 (2019), 498–510, [DOI:10.1002/malq.201800071](https://doi.org/10.1002/malq.201800071), [arXiv:1810.08702v2, Question 32, PDF p.17](https://arxiv.org/pdf/1810.08702v2#page=17). Compare the free continuum-pattern coding in Definition 5 and the local self-encoding in Definition 21 of that manuscript. The new construction combines those two mechanisms but stops each local self-encoding after one pass.

## 1. Main theorem

**Theorem.** For each finite \(n\), there is a class forcing that produces a model \(W\) with
\[
 \operatorname{length}(\mathcal M^W)=n,\qquad
 \operatorname{length}(\operatorname{HOD}^W)=2n,\qquad
 \mathcal M^i(W)=\operatorname{HOD}^{2i}(W)\quad(0\le i\le n).
\]
Here length means the first stabilization index, as in the source. All consecutive inclusions before the stated lengths are proper. The construction works over a ZFC universe using the standard Gödel–Bernays class-forcing context of the source.

It suffices to give a single-step forcing over any ground universe \(V\), with intermediate model \(H\) and final extension \(W\), such that
\[
 M(W)=V,\qquad \operatorname{HOD}(W)=H,\qquad
 \operatorname{HOD}(H)=V,\qquad V\subsetneq H\subsetneq W.
 \tag{1}
\]
One must not simply add two ordinary mantle-and-HOD coding iterations in succession: that would produce two mantle steps. Instead both layers of the forcing below are packaged into the same set-sized blocks, so the grounds can remove both layers at once.

## 2. Coding points, blocks, and the two layers

In \(V\), let
\[
 \delta_\xi=\beth_{\omega(\xi+1)},\qquad r_\xi=\delta_\xi^+
 \qquad(\xi\in\mathrm{Ord}),
\]
where \(\omega(\xi+1)\) denotes ordinal multiplication. These are the wide-spaced regular coding points of Reitz–Williams. Let \(R=\{r_\xi:\xi\in\mathrm{Ord}\}\).

Partition the ordered class \(R\) into consecutive set-sized blocks as follows. Define \(b_0=0\), put
\[
 a_\zeta=r_{b_\zeta},\qquad L_\zeta=r_{b_\zeta+1},\qquad
 b_{\zeta+1}=b_\zeta+1+L_\zeta,
\]
and at a limit \(\lambda\) set \(b_\lambda=\sup_{\zeta<\lambda} b_\zeta\). The \(\zeta\)-th block has root \(a_\zeta\) and \(L_\zeta\) coding positions
\(r_{b_\zeta+1+\nu}\) for \(\nu<L_\zeta\). These formulas specify a parameter-free class partition, including at limit block indices.

For a regular cardinal \(r\) in a model \(U\), use the two posets
\[
 A_r^0=\operatorname{Add}(r^+,1)^U,\qquad
 A_r^1=\operatorname{Add}\bigl(r,(2^{<r})^{++}\bigr)^U.
\]
We use \(0\) to mean GCH holds at \(r\), \(1\) to mean it fails. As usual \(\operatorname{Add}(\kappa,\lambda)\) consists of binary partial functions on \(\kappa\times\lambda\) of size \(<\kappa\).

At the root \(a=a_\zeta\), first take the lottery sum
\[
 P_a=A_a^0\oplus A_a^1
\]
computed in \(V\). Let \(g_a\) comprise the selected summand and the union of its generic partial functions. Code this data as a subset \(z_a\) of the ordinal \(L_\zeta\). Use a fixed absolute ordinal pairing function, and include the domain of the union and its summand index in the code. The latter convention ensures that one does not need to recompute the old value of \(a^+\) or \((2^{<a})^{++}\) in the final universe in order to decode the *literal* generic function. Such a code fits below \(L_\zeta\): both possible domain sizes, and the ordinal pairing codes of their elements, are below the next strong-limit marker \(\delta_{b_\zeta+1}\). For example, use a canonical cardinal-respecting well-order of finite tuples of ordinals to code each tuple; the code of a tuple of ordinals below an infinite cardinal \(\theta\) is below \(\theta\).

In \(V[g_a]\) force with the full-support **set product** \(C_a(g_a)\) over the coding positions of this block. At \(r=r_{b_\zeta+1+\nu}\) its factor is \(A_r^1\) if \(\nu\in z_a\), and \(A_r^0\) otherwise, now computed in \(V[g_a]\). Thus this stage has no further lottery: its summands have already been prescribed by the root generic. Denote the two-stage set forcing for this block by \(S_a=P_a*\dot C_a\).

The whole row forcing is the set-support class product over the block roots,
\[
 \mathbb S=\prod_{\zeta\in\mathrm{Ord}}S_{a_\zeta}.
\]
Conditions have set-sized support, equivalently lie in some bounded initial product. Both stages of each block are kept together as one factor. The root product
\(\mathbb P=\prod_\zeta P_{a_\zeta}\) embeds completely into \(\mathbb S\) by taking the top code-product condition at each block. Indeed, restriction to roots is a reduction: a strengthening of the root restriction of a condition can be combined with its unchanged full code names. (Full names are forced by the top condition to be valid conditions.) For \(\mathbb S\)-generic \(G\), let \(G_{\mathrm r}\) be its projected root generic, and set
\[
 W=V[G],\qquad H=V[G_{\mathrm r}].
\]
No forcing at a code position depends on another block, or on another code position in its own block. The only nonconstant dependence is on the local root generic.

## 3. Size, closure, and preservation of the coding coordinates

We give details ensuring that the two layers do not interfere with any of the intended continuum bits.

At a coding point \(r=\delta_\xi^+\), both summands \(A_r^0,A_r^1\) are \(<r\)-closed. For the zero summand, \(\operatorname{Add}(r^+,1)\) adds no subsets of \(r\) and collapses the old \(2^r\) to \(r^+\): in the generic binary function on \(r^+\), every ground binary sequence of length \(r\) occurs on some successive interval of length \(r\), by density. Thus GCH holds at \(r\). For the one summand, write \(\theta=2^{<r}\). The usual \(\Delta\)-system argument, using \(\theta^{<r}=\theta\) for regular \(r\), gives the \(\theta^+\)-chain condition for \(\operatorname{Add}(r,\theta^{++})\). To see the cardinal arithmetic used here, any sequence of fewer than \(r\) binary strings of lengths \(<r\) can be encoded by a binary string of length \(<r\), using regularity, and there are \(\theta\) possible codes. Consequently \(\theta^+\) and \(\theta^{++}\) are both preserved, and the forcing adds \(\theta^{++}\) distinct subsets of \(r\). Since \(\theta^+\ge r^+\) in the extension, GCH fails at \(r\).

Here and below we may replace a set forcing by an equivalent presentation using nice names for its ordinal-coded data. We record explicit size bounds. Since \(\theta=2^{\delta_\xi}=\beth_{\omega(\xi+1)+1}\), the ordinal domains of either type of Cohen condition have cardinality at most \(\beth_{\omega(\xi+1)+3}\). A condition has an ordinal code within a set of this size. The cardinality of either poset is at most \(\beth_{\omega(\xi+1)+4}\). The same upper bounds apply to the number of possible nice names for such conditions over any forcing of size \(<\delta_\xi\), by coding a name as a subset of the product of the forcing with the domain of the ordinal code. Small forcing of size \(<\delta_\xi\) preserves all cardinals and the values \(2^\kappa\) for cardinals \(\kappa\ge\delta_\xi\): it has a chain condition below \(\delta_\xi\), and the number of nice names for subsets of \(\kappa\) is bounded by the ground \(2^\kappa\). In particular, the bounds just given apply inside \(V[g_a]\) at every code position in the block rooted at \(a\), since the root forcing is smaller than that code position's strong-limit marker.

For any index \(\xi\), a product of the factors strictly below \(r_\xi\) (including root names when applicable) has a presentation of size \(<\delta_\xi\). Indeed all earlier ordinal-code domains and the nice names for their conditions have cardinality at most \(\beth_{\omega\xi}\); the number of coordinates is also at most \(\beth_{\omega\xi}\). Thus a tuple can be coded by a subset of a set of size at most \(\beth_{\omega\xi}\), with at most \(2^{\beth_{\omega\xi}}<\delta_\xi\) possible codes. This bound includes whole earlier blocks, whose two-stage conditions are pairs of root conditions and nice names for ordinal-coded local code-product tuples. At \(\xi=0\) the previous product is trivial.

Each block \(S_a\) is \(<a\)-closed: the first forcing is \(<a\)-closed and forces the second (a full product of closed posets) to be \(<a\)-closed. The root forcings are also \(<a\)-closed. At any block cut with next root \(a\), the tail of either class product in \(V\) is \(<a\)-closed and the set head has size \(<a\). Easton's lemma therefore gives \(<a\)-distributivity of the ground tail after the head. We use the usual class-product form of this argument; it follows from the same descending-sequence proof, because there are only set many coordinates in the union of any set sequence of supports. In particular these progressively closed class products are pretame, preserve Gödel–Bernays set theory and ZFC, and all sets in each extension occur in some bounded product. For completeness, pretameness has the following direct proof for these products. Given a set-indexed family of dense classes and a condition, choose a block cut with next root \(a\) above both the family's cardinality and the condition's support. There are fewer than \(a\) pairs consisting of an index of the family and a head condition below the given head. In the ground product, enumerate these pairs and successively strengthen the tail: for each pair, choose an extension of this head condition together with the current tail in the corresponding dense class. A single tail lower bound exists by \(<a\)-closure. For each family member, the set of chosen conditions is predense below the new product condition, since every head condition below it was handled and the final tail extends all chosen tails. Choices for this set recursion can be bounded in rank by taking minimal witness ranks and applying ordinary set Collection and Choice to the resulting set of candidate conditions. This is the usual pretameness argument, not an appeal to closure of a ground tail computed incorrectly in an extension. The class forcing theorem is the standard pretame forcing theorem; this is the ordinary progressively closed product framework used in Reitz–Williams.

The GCH value at an individual point can be checked first in the isolated block containing it. In the root model, the local code product is a product of fixed Cohen forcings with increasing closure. A part of this product strictly below a code coordinate \(r\) has size \(<\delta_\xi\), and the part strictly above \(r\) is \(<r_{\xi+1}\)-closed in the root model if such a part is nonempty. The part through \(r\) has size \(<\delta_{\xi+1}\), so Easton's lemma shows that the later part adds no subsets of \(r\) or short ordinal sequences collapsing the relevant cardinals, after the earlier part. The earlier part itself can be forced after the factor at \(r\), by product commutativity, and is too small to change the GCH value produced at \(r\). At a root coordinate the entire code product is similarly too closed to alter the root's GCH bit. Thus in the single block extension every intended bit is correct.

The block is independent of the product of all previous and later blocks. All previous blocks together form a set forcing smaller than the root's strong-limit marker; force them after this block, and they preserve its relevant cardinals and continuum values. All later blocks together form a ground product closed up to the next block root, and the aggregate forcing through this block has size smaller than that next root's strong-limit marker. Force the later blocks last and apply Easton's lemma again. This proves that all bits survive in \(W\). Exactly the same argument for the root-only subproduct proves that root bits survive in \(H\).

We also verify that the class \(R\) itself can be calculated by the same parameter-free formula in both \(H\) and \(W\). At a marker \(\delta_\xi\), the forcing below its associated point \(r_\xi\) has size \(<\delta_\xi\), by the bounds above. The forcing at and after that point adds no subsets of \(\delta_\xi\) and no ordinal sequences of length \(\le\delta_\xi\) after this prefix: inside a block this follows from the product argument just given, and the other blocks can be reordered as above. Thus \(\delta_\xi\) remains a strong-limit cardinal and its successor \(r_\xi\) remains a cardinal. The analogous claim holds when an unused code coordinate is omitted in the root product.

It remains to check the *beth indices*, not just strong-limit preservation. Inductively assume the previous limit-beth boundary \(\beth_{\omega\xi}\) has retained its ground value (for limit \(\xi\), use the supremum of earlier boundaries). The finite subsequent beth values in the extension are below \(\delta_\xi\), which is still strong limit. Conversely the cardinality in the extension of each of the old finite subsequent beth cardinals is bounded by the corresponding new one, since the old powerset injects into the new powerset, inductively using the old and new well-orders of the domain cardinalities. The old cardinals cofinal in \(\delta_\xi\) above the size of the small prefix are themselves preserved. The new finite beth values are therefore still cofinal in \(\delta_\xi\). This proves preservation of \(\beth_{\omega(\xi+1)}\) at every stage, beginning with \(\beth_0=\omega\). Hence the locations of all roots and all code slots are definable by the block recursion of Section 2 in both extensions.

## 4. The mantle: both inclusions

For every \(x\in V\) which is a set of ordinals, say \(x\subseteq\gamma\), the root pattern codes \(x\) on \(\gamma\) consecutive block roots arbitrarily high. This follows directly by density: above the support of any condition and any proposed ordinal bound, assign the lottery choices on the next \(\gamma\) block roots according to the characteristic function of \(x\). Full set support permits such an extension. These patterns are present in both \(H\) and \(W\).

Let \(U\) be any set-forcing ground of \(W\), witnessed by a set forcing. Above its size, \(U\) and \(W\) agree on cardinals and all continuum values. They also agree on the class of coding points \(R\) above a sufficiently large cutoff, although their initial beth indices may differ. To justify the latter carefully, take a large common limit beth cardinal: alternately choose increasing limit beth cardinals in both models above the size of the forcing, and take the supremum of the resulting countable sequence. This is a limit beth cardinal in both. Beyond this common boundary, successor beth operations agree, so the tails of the classes of \(\omega\)-block-end beth markers and hence of their successors coincide. (The ground is a definable inner model in \(W\), by uniform ground definability, so the alternating sequence can equally be formed in \(W\).)

Choose a code for \(x\) starting at an actual root \(a\) above this cutoff. In \(U\) use \(a\) as an ordinal parameter and reconstruct the subsequent roots by restarting the block recurrence at \(a\), using the common tail of \(R\). This yields exactly the same roots, including at limit steps; the recurrence depends only on the next coding point and ordinal addition, not on the initial global index. Read \(\gamma\) bits using the common GCH values. Thus \(x\in U\). Since every set in \(V\) has a well-founded extensional set-of-ordinals code in \(V\), it follows that \(V\subseteq U\), and hence \(V\subseteq M(W)\).

For the opposite inclusion take \(x\subseteq\gamma\) in \(W\setminus V\). Choose a block cut whose next root is larger than \(\gamma\). The tail alone is \(<a\)-closed over \(V\), so its extension contains no new subsets of \(\gamma\). But \(V[G_{\mathrm{tail}}]\) is a set-forcing ground of \(W\): the class product factors as the tail followed by the set-sized head. This ground omits \(x\). Therefore \(M(W)\) has no new sets of ordinals over \(V\). Both are ZFC inner models (for the mantle use Usuba's theorem, although the set-of-ordinals argument already excludes all additional sets by coding). Hence \(M(W)=V\).

## 5. The first HOD step: \(\operatorname{HOD}(W)=H\)

### Lower inclusion

Every ground set of ordinals is ordinal definable in \(W\), by the root coding and the definability of the block recurrence, using the ordinal parameters specifying a starting root and the length of its code. The well-founded-extensional coding argument then gives \(V\subseteq\operatorname{HOD}(W)\).

The local coding positions following a root \(a\) recover \(z_a\) exactly, by Section 3. Therefore the entire sequence of root generic union maps over any bounded collection of blocks is ordinal definable in \(W\), uniformly from a bound. From these maps one recovers the corresponding root-product filter, on the ground root-product poset for this bounded region. Specifically, a ground product condition belongs to that filter exactly when each of its coordinate conditions is in the corresponding coordinate filter. The forward implication is immediate; for the converse, such a condition is compatible with each actual generic product condition, by coordinatewise compatibility and ground set choice (the two conditions and their coordinate posets are ground sets), and the generic meets the dense set consisting of extensions of the proposed condition and conditions incompatible with it.

Any \(x\in H\) is interpreted from a ground set name over a bounded root product. The ground name and the bounded root poset are ordinal definable in \(W\), by the lower inclusion for \(V\), and the necessary generic filter is recoverable from the local codes. This makes \(x\) ordinal definable in \(W\). Applying the same reasoning to every element of the transitive closure of \(\{x\}\) in the transitive model \(H\) proves \(H\subseteq\operatorname{HOD}(W)\).

### Upper inclusion (the set-head quotient)

Fix any set of ordinals \(x\subseteq\gamma\) that is ordinal definable in \(W\). Choose a block cut with next root \(a>\gamma\). Write
\[
 U=V[G_{\mathrm{tail}}][G_{\mathrm r,\mathrm{head}}].
\]
This model is obtained by keeping the entire tail of blocks and the root part of the set-sized head. The extension \(W/U\) is a set-forcing extension, by the quotient of the head \(\prod S_a\) over its root subproduct \(\prod P_a\).

We prove that this quotient is weakly homogeneous. It is important not to assume that it equals a full product of the evaluated code posets computed in \(U\): those posets were defined in the individual root extensions. Work first in the model \(V[G_{\mathrm{tail}}]\), with the two head posets from \(V\). Represent quotient conditions by original head conditions whose root restrictions lie in the actual root generic. Take any two such conditions \(p,q\). At each head block, and in each of its code coordinates, the evaluated code components \(c,d\) of \(p,q\) are Cohen conditions in the **same** appropriate summand: the summand was prescribed by the fixed root generic. Flip precisely the bits on their common domain where \(c,d\) disagree. This is a bit-flip automorphism in the local root model and makes the transformed \(c\) compatible with \(d\). It changes neither the prescribed summand nor the root generic.

These automorphisms are induced by actual ground names, not by a possibly new sequence of automorphisms from \(U\). For each block use its two original full root names \(p(a),q(a)\) to define, by the set forcing theorem, a full name for the described sequence of flips of their code components. The definition uses only the root generic of that block. In every possible root extension it is an automorphism of the block's code-product forcing. Keeping the root condition fixed and applying that name defines an automorphism of the original two-stage forcing \(S_a\), and inverting the same flips gives the inverse. The set sequence of these automorphisms over the head is definable in \(V\) from the two ground head conditions; hence their product acts on the original head forcing and fixes the entire root subproduct pointwise. It induces an automorphism of the actual quotient over \(U\).

The transformed \(p\) is compatible with \(q\) in that quotient. Their root restrictions have a common strengthening in the root generic. In the actual root extensions their code components are compatible in every block by the flips. Define ground names for compatible unions of those components whenever they are compatible (and top otherwise). The set-indexed assertion of compatibility is true in the actual root-product extension; a root-generic strengthening \(s\) forces all its conjuncts by the set forcing theorem. Each particular conjunct only mentions the local root name, so \(s(a)\) already forces that conjunct in the original local root forcing: otherwise strengthening this coordinate alone to force incompatibility would contradict the assertion forced by \(s\). Here compatibility of Cohen partial functions and membership in their fixed local poset are absolute statements about the evaluated names, and the root-product restriction to each coordinate is a projection. Thus the condition with roots \(s\) and the named code unions is an original ground head condition extending both transformed conditions, and its root restriction remains in the actual generic. This is a common strengthening in the quotient. This argument works in \(U\) because the head is a set, all represented conditions and names are ground objects, and the automorphisms and the compatible-union names are constructed from those objects. No choice of new, unsupported dependency names has been made.

Consequently the quotient is weakly homogeneous. An ordinal-definable set of ordinals of a weakly homogeneous set-forcing extension lies in the forcing ground: for each ordinal, membership in the definition is decided uniformly by the top condition. So \(x\in U\). Finally, the ground tail product is \(<a\)-distributive after the small root-head forcing by Easton's lemma (we can force these two independent factors in either order). Thus every subset of \(\gamma\) in \(U\) is already in \(V[G_{\mathrm r,\mathrm{head}}]\), hence in \(H\). We have proved that every ordinal-definable set of ordinals in \(W\) belongs to \(H\). By the standard ordinal coding of hereditarily ordinal-definable sets, this implies \(\operatorname{HOD}(W)\subseteq H\), as required.

## 6. The second HOD step: \(\operatorname{HOD}(H)=V\)

The lower inclusion follows from the same cofinal coding of every ground set of ordinals by the root lottery pattern. For the upper inclusion take an ordinal-definable \(x\subseteq\gamma\) in \(H\) and choose a cut with next root \(a>\gamma\). View \(H\) as the tail-root extension followed by the set-sized head-root product. The latter is densely weakly homogeneous: strengthen a condition to select a summand at every head coordinate, and below it the forcing is a product of homogeneous Cohen cones. Such conditions are dense, since the head has set support and each root poset is computed in \(V\). The flips that match two conditions can be computed in \(V\) from the two original ground conditions, and fix the selected cone. This remains true in the tail extension, even though the head is the ground-model product rather than a recomputed product.

The generic enters one of these weakly homogeneous cones. Therefore \(x\) belongs to the tail-root extension alone, which has no new subsets of \(\gamma\) over \(V\) by its ground closure. It follows that \(x\in V\), and again the ordinal coding of HOD gives the asserted upper inclusion.

To be explicit about the ordinal coding used in Sections 5–6: each element of HOD has a transitive closure contained in HOD, which has its canonical definable well-order. Restricting and well-ordering this set yields an ordinal-coded well-founded extensional relation, with an indicated point, itself OD in the ambient model. If that ordinal code lies in the smaller ZFC inner model \(H\) or \(V\), its Mostowski collapse there recovers the original element. Thus proving the upper inclusion for ordinal sets suffices.

## 7. Strictness, iteration, and source comparison

The first root adds a nontrivial generic Cohen map over \(V\), on either summand; thus \(V\subsetneq H\). Fix the first code coordinate of the first block. Its generic Cohen map is new over the first root extension, in either branch. It is not in \(H\): the remaining root product has closure at least the next block root, and is distributive after the small first root forcing, so it cannot add a set of ordinals of the size of this earlier code map. The map has a code with ordinal domain well below the next block root, by the size bounds in Section 3. As \(W\) contains the map, \(H\subsetneq W\). This finishes the proof of (1).

By the classical continuum coding forcing \(\mathbb C\) (the forcing also used at the start of Reitz–Williams Theorem 30), first pass from the given universe to a model \(V_0=M(V_0)=\operatorname{HOD}(V_0)\). Now perform \(\mathbb S\) in succession \(n\) times, each time computing its defining coding coordinates in the current model. This is a finite class-forcing iteration, in the same forcing-theoretic context as the composition of class forcings in the source's Theorem 30; every individual forcing is the progressively closed product above. Write \(V_j\) for the model after \(j\) such steps and \(H_j\) for the corresponding intermediate root model. We have
\[
 M(V_j)=V_{j-1},\qquad
 \operatorname{HOD}(V_j)=H_j,\qquad
 \operatorname{HOD}(H_j)=V_{j-1},
 \quad V_j\supsetneq H_j\supsetneq V_{j-1}.
\]
Starting at \(W=V_n\), iteration of these actual model equalities proves all the desired strict steps and coincidences up to \(V_0\). There both operations stabilize. For \(n=0\), the initial coding forcing alone suffices. This proves the theorem.

**Limitation:** the proof uses a genuine finite reverse iteration, not a reverse iteration of length an arbitrary ordinal. No claim about the limit-ordinal cases of Q32 is made here. A separate transfinite construction would have to justify its limit intersections; applying the single-step argument repeatedly is not enough.

**Prior-work check:** searched the paper title, arXiv identifier, DOI, the exact Question 32 and leapfrogging terminology, including public Hexagon/aiXiv searches and WRS answer/paper indexes; no matching solution located (not an exhaustive priority guarantee). The source's two basic coding forcings and its preliminary stabilization forcing are explicitly credited. Williams' later paper [*The omega-th inner mantle*, arXiv:2106.07812](https://arxiv.org/abs/2106.07812) concerns definability and Choice failures at a limit stage, not the finite equalities above.

**Independent review (28 December 2026).** Checked Question 32 and the stabilization forcing in the proof of Theorem 30, the original lottery coding and spacing in Definition 5, and the local coding in Definition 21. In this finite construction, root and code blocks are set-sized and independent, cardinal/marker stability uses the stated prefix bounds and Easton's lemma rather than closure of a ground product in an extension. The set-ground deletion establishes both mantle inclusions, and the head quotient automorphisms are ground full names fixing the root factor; only finite composition is used. Direct Hexagon catalogue searches `1810.08702`, `Inner mantles and iterated HOD`, `mantle HOD leapfrog` and `Reitz Williams Question 32` returned no matching works. A candidate paper proof of the finite first-direction subclass, not a solution for arbitrary ordinals or for the reverse direction, not a Lean certificate or human peer review. No absolute-priority claim.
