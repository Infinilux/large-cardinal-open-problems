# The universal Aronszajn line is an open strongly surjective order

**Status:** Complete candidate paper proof of Soukup's 2017 Oberwolfach Problem 6 and Polymeris–Martínez-Ranero's Question 6 in the affirmative, for a normal Countryman line C in Moore's construction. No Lean or independent peer review. The proof even yields open strong surjectivity under MA_{aleph_1}, before using PFA for universality. For an arbitrary non-normal choice of C, no isomorphism or strong-surjectivity claim is needed or made.

## 1. The question and theorem

[Soukup, Oberwolfach Report 11/2017, Problem 6, p. 543](https://ems.press/content/serial-article-files/46674?nt=1#page=17) asks whether Moore's universal Aronszajn line eta_C is strongly surjective under PFA. [Polymeris and Martínez-Ranero, *The class of Aronszajn lines under epimorphisms*, arXiv:2503.13728v2, Question 6, p. 4](https://arxiv.org/pdf/2503.13728v2#page=4) ask the same question (or whether any other universal Aronszajn line is strongly surjective). Their Lemma 3.10 proves that eta_C maps onto fragmented Aronszajn lines, but leaves the unrestricted question open, see their §9.

For a linear order C put L=C^*+{0}+C, where 0 is a distinct new point and C^* is a copy with reverse order. Define
$$
\eta_C=\{x\in L^\omega:\exists n\ \forall k\geq n\ x(k)=0\}
$$
with lexicographic order. An epimorphism is a nondecreasing surjection. An order is *open strongly surjective* if every nonempty suborder is its epimorphic image with all fibers having neither a first nor a last element.

**Theorem.** If C is a short, open strongly surjective order without endpoints, then eta_C is open strongly surjective.

In particular, under MA_{aleph_1} choose a normal Countryman line C. By Polymeris–Martínez-Ranero Corollary 3.2 and the discussion of Corollary 3.8, C is open strongly surjective. Under PFA, [Moore's original universality theorem, Theorem 1.2](https://pi.math.cornell.edu/~justin/Ftp/Aline_univ.pdf#page=2) (their Theorem 1.6) makes this eta_C a universal Aronszajn line. Thus there is a universal Aronszajn line mapping monotonically onto every Aronszajn line, and indeed every nonempty suborder of itself. The result applies to fragmented and unfragmented targets, with no structural classification of the target required.

For the imported open strong-surjectivity fact, Corollary 3.2 actually supplies an isomorphism A×C≅C for every nonempty suborder A of C. Projecting the first coordinate gives the desired epimorphism and its fibers are copies of the endpointless C. Use Lemma 2.5 of the same article to obtain a normal Countryman suborder of any Countryman line. Reversing order preserves all these properties.

## 2. Short orders and two elementary allocation lemmas

Recall that a short order contains neither omega_1 nor its reverse. Every nonempty suborder of a short order has coinitiality and cofinality at most countable: if it has no countable cofinal set, recursion of length omega_1 constructs a strictly increasing sequence, and the reverse argument treats coinitiality. A finite lexicographic sum or product of short orders is short. For the product, a monotone omega_1 sequence would either have uncountably many distinct first coordinates or have an uncountable interval of indices with the same first coordinate; induction treats the latter.

The finite-support sequence order eta_C is also short. For a nondecreasing omega_1-sequence the first-coordinate sequence must eventually be constant: it has countably many distinct values, and the countably many first occurrences have bounded indices. On the resulting tail the next-coordinate sequence is nondecreasing, and the same reasoning fixes it on a further tail. Repeat for every coordinate. The supremum of these countably many bounds is still countable, giving a tail consisting of identical sequences. Thus no strictly increasing omega_1-sequence exists, and reversal gives the decreasing case. In particular every target subset used below is short. Each cylinder of eta_C (sequences extending a fixed finite word) is a copy of eta_C, is convex, and lies without endpoints: for each member one can change a sufficiently late coordinate from 0 to a negative or a positive letter to produce smaller and larger members of that cylinder.

We use two elementary forms of allocation.

**Allocation lemma A (ordered copies with seams).** Let I and T be nonempty short orders. Regard I×eta_C as the lexicographic sum of one copy of eta_C over each i∈I. One can partition this sum into active full copies {i}×eta_C and constant pieces (unions of full copies), with each active copy assigned a nonempty convex suborder of T and each constant piece assigned a single member of T. The assigned pieces/values cover T and respect the order: all assigned values in an earlier source piece are ≤ every assigned value in a later piece. Repetition of boundary values between adjacent target chunks is allowed.

*Proof.* If I is a singleton assign the whole T to its copy. Otherwise choose a coinitial and cofinal increasing list of distinct active indices i_j in I, indexed by J of one of the following types:
- two elements if I has both endpoints (use the endpoints);
- omega if I has a first but no last element (start with the first and take a cofinal sequence);
- reverse omega if I has a last but no first element;
- Z if I has neither endpoint (combine a coinitial and a cofinal sequence).
These exist by shortness.

For adjacent indices j<j' in J choose seam points c_j∈T nondecreasing with respect to j. If J has no first index, choose the seams coinitial in T towards the left; if J has no last index, choose them cofinal towards the right. Again shortness ensures existence, allowing repetition at endpoints and when T is finite. Explicitly for J=Z choose a point in T as a central seam and extend by nonincreasing and nondecreasing sequences to the two sides. For J=omega choose a cofinal nondecreasing sequence, and for reverse omega use a coinitial one. For two elements choose a single seam.

Assign to i_j the suborder of T between the preceding seam and the following seam, with both bounds included; omit a bound when the corresponding index is first or last. Each such suborder is nonempty (contains its adjacent seam), and the collection covers T; if seams have no endpoint on a side they are coinitial or cofinal there. For indices strictly between i_j and i_j' assign all their source copies the constant c_j. There are no unassigned exterior indices by coinitiality/cofinality, and any index not selected lies in one of these gaps (the indexing type has only finite intervals between its elements and the chosen sequence is coinitial/cofinal). The order assertion follows from the included seams. This proves the lemma.

**Allocation lemma B (two-letter anchored alphabet).** For every nonempty S⊂L and chosen b∈S, there is a nondecreasing surjection
$$
e:L^2\longrightarrow S
$$
with e(0,z)=b for all z∈L. In particular the fiber of b contains (0,0) and also points strictly on each side of (0,0).

*Proof.* We first prove that, for D one of C,C^*, the order D×L maps onto any nonempty subset R⊂L. R is an ordered sum of at most three nonempty components: a subset of C^*, the singleton 0 if present, and a subset of C. By open strong surjectivity of D, map its first coordinate onto the finite order of components: this finite order embeds in infinite D, and the epimorphism has endpointless convex fibers. It suffices to map a fiber I×L onto its corresponding component R_i.

Such a fiber I is short without endpoints. Choose (i_j:j∈Z) strictly increasing coinitial and cofinal in I. Since R_i is short, choose a nondecreasing coinitial and cofinal sequence (a_j:j∈Z) in R_i, permitting repetitions. On the block {i_j}×L map onto the interval [a_j,a_{j+1}] within R_i. This is possible: if R_i is a subset of C, use a monotone surjection from its copy of C onto the nonempty suborder [a_j,a_{j+1}] and assign the negative half and 0 of L the left endpoint a_j. If R_i is a subset of C^*, use the negative copy of C^* onto that interval and assign 0 and the positive half the right endpoint a_{j+1}. A singleton component is trivial. On each gap of first-coordinate indices strictly between i_j and i_{j+1}, use the constant a_{j+1}. The blocks and gaps exhaust I×L, their assignments are monotone, and their images cover R_i. Concatenating the component maps proves the assertion for D×L.

Now decompose L² into C^*×L + {0}×L + C×L. Map its first summand onto S∩(-infinity,b], its last onto S∩[b,infinity), by the assertion just proved; assign the middle summand the constant b. Each target subset is nonempty and the three maps concatenate monotonically. The middle block has no endpoints and contains (0,0), giving the anchoring property. QED.

## 3. Finite-source termination and surjectivity

Fix an arbitrary nonempty A⊂eta_C. Our construction recursively partitions source cylinders, assigning some pieces a constant value in A and deferring others to a deeper stage. A source cylinder that is deferred (called active) at stage n is specified by a word u∈L^{2n} and assigned a nonempty target subset T⊂A all of whose members share a target word t∈L^n. Initially u,t are empty and T=A. Every cylinder at any fixed length comprises all eligible eventual-zero sequences extending its word, so it is a full copy of eta_C.

Given such an active cylinder, choose a∈T of *least support length* (least m such that a(k)=0 for every k≥m), breaking ties by any fixed well-order of A. This minimum length exists because every a∈A is eventually zero. Let
$$
S=\{z(n):z\in T\},\qquad b=a(n).
$$
Use Allocation B to find e:L²→S anchored at b. In the source cylinder, look at the next two symbols q∈L²; the block with that q is itself a full copy of eta_C. For each s∈S let I_s=e^{-1}(s), a nonempty convex short order, and let T_s={z∈T:z(n)=s}, nonempty. The source is grouped into the ordered sum of the I_s×eta_C, and the T_s occur in exactly the same order in T.

For s≠b apply Allocation A to I_s and T_s. A constant piece is assigned its constant value permanently; an active full copy indexed by q receives its nonempty target interval, which shares the target prefix t concatenated with s. It is a legitimate active cylinder of length 2(n+1).

For the distinguished fiber I_b, split at q_0=(0,0). Its lower and upper parts are both nonempty by the anchoring property. Split T_b below and above a. Assign the entire block q=q_0 the constant a. For I_b^- (indices below q_0), if T_b^-={z∈T_b:z<a} is empty assign every block there the constant a; otherwise apply Allocation A to I_b^- and T_b^-. Do the symmetric operation above q_0 with T_b^+={z∈T_b:z>a}. The in-between constant seam pieces and active full copies are produced just as before. Order is preserved at this split since the assigned values of lower pieces are below or equal to a, and upper pieces above or equal. Crucially, the next source block (0,0) is **always permanently assigned the distinguished target point a**, regardless of all remaining source coordinates.

This defines the recursion through every finite stage. Every active cylinder has a completely partitioned refinement; its assigned values cover its target subset, and whenever two source pieces are ordered their complete assigned target sets are correspondingly ordered. No requirement that different active target subsets be disjoint is used, only weak ordering (the shared seam values are intentional). Each active cylinder remaining after the refinement has two additional fixed source coordinates and one additional fixed target coordinate. A constant piece is a union of full cylinders at the current next length 2(n+1).

**Totality and monotonicity.** Every source x∈eta_C reaches a constant piece at some finite stage. Indeed, if it has not already done so, eventually its unread tail consists entirely of 0's. At the next refinement its next two symbols are q_0, so by construction it becomes constant. Define F(x) to be that constant value. To see monotonicity for x<y, consider their common active cylinders until they cease to be in the same one; if they terminate in the same constant piece the values coincide. At a stage where they enter distinct ordered pieces, all assigned target values of the first lie ≤ all assigned target values of the second. Subsequent refinements stay within those assigned target sets. Such a separating or terminating stage exists since both inputs terminate. Therefore F(x)≤F(y). This handles the potentially problematic case of distinct source two-letter blocks mapped by e to the same target letter: the allocation within its whole fiber, not merely a coordinatewise application of e, provides monotonicity.

**Surjectivity.** Given z∈A, start at the root with target subset A. At each active cylinder whose target subset contains z, the refinement covers that target subset. If z is an assigned constant value, choose any sequence in its nonempty constant piece, yielding a preimage. Otherwise choose an active cylinder with an assigned target subset containing z and continue. If this process has not ended by stage n≥the support length of z, the selected nonempty target set T contains z and all its members have the same first n symbols as z. Since z is zero beyond n, every other member of T has strictly larger support length. Thus z is now the unique least-support-length representative a. The distinguished source block q_0 maps constantly to z. Taking the current source prefix, then q_0, and filling the remaining tail with zeros gives a preimage in eta_C. Hence every z has a preimage at a finite stage. There is no appeal to a limit branch that might fail to be eventually zero.

Finally every source x lies in a whole finite-prefix cylinder assigned its constant value. Such a cylinder contains strictly smaller and larger points, all mapped to that same value. Thus no nonempty fiber F^{-1}(z) has either endpoint. We have constructed an open epimorphism from eta_C onto the arbitrary A, completing the theorem.

## 4. Application and provenance

Under MA_{aleph_1} let C be a normal Countryman line. It is short and has no endpoints. The isomorphism A×C≅C stated in Polymeris–Martínez-Ranero Corollary 3.2 yields open strong surjectivity for C as explained in §1; its reverse also enjoys it. All hypotheses of the elementary theorem are met. Under PFA, Moore's construction gives that eta_C is an Aronszajn line universal for the class, so composing the constructed epimorphism onto a copy of any other Aronszajn line with its isomorphism gives an epimorphism onto that line. Under MA_{aleph_1} alone we obtain open strong surjectivity without asserting universality.

The allocation devices rely only on shortness and the open strongly surjective normal Countryman line (a result of the authors' original paper, with the Abraham–Shelah/Moore classification as cited there). The new ingredient is the **anchored finite-word recursion with two distinct termination arguments**. Constant central blocks ensure every eventual-zero source terminates; minimum support length ensures every eventual-zero target is hit. The ordered subdivision of each whole alphabet fiber is essential; a naive coordinatewise epimorphism could be nonmonotone. Thus this also deals with universal (nonfragmented) suborders not covered by the original Lemma 3.10.

Priority check: the 2017 Oberwolfach problem and the 2025 article's Question 6 and §9 were checked. The latter explicitly lists the question as remaining open. Searches for the exact phrase, both authors, the title, eta_C, and public Hexagon/WRS/aiXiv indexing did not locate an identical answer; this is bounded priority checking, not a claim of exhaustive coverage or independent review. Suggested significance 4.2/5 on the user's research scale: longstanding universal-order epimorphism problem under forcing axioms, with a stronger general structural and open-fiber statement. It is not a new forcing consistency theorem.
