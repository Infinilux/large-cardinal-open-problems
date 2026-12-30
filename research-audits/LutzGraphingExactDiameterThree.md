# The Arant–Kechris–Lutz example has minimum Borel graphing diameter three

**Status:** complete paper proof, pending independent review.

**Question.** Patrick Lutz, [*A Borel graphable equivalence relation with no Borel graphing of diameter two*, arXiv:2601.04417v1, §1 and Theorem 1.1](https://arxiv.org/html/2601.04417v1#S1), proves that the Arant–Kechris–Lutz example has no Borel graphing of diameter at most two and explicitly leaves open whether it admits one of diameter three. We prove that it does: in fact the original Borel graph of Arant, Kechris and Lutz, [*Borel graphable equivalence relations*, Advances in Mathematics **487** (2026), 110765](https://doi.org/10.1016/j.aim.2025.110765), [arXiv:2409.08624v3, Proposition 60](https://arxiv.org/html/2409.08624v3#S5), has diameter three. This gives an example with exact minimum three, not a claim about minima four and higher or unbounded minimum diameter.

## 1. The relation and the original Borel graph

Use the precise Borel domain of Arant–Kechris–Lutz (AKL) §5.2, consisting of triples (L,r,x), where L is a linear order on ℕ computable in the real r, 0 is its least element, and x∈2^ℕ. In a fixed fiber (L,r,−), if L is ill-founded all points are equivalent. If L is well-founded, let H be the jump hierarchy on L starting at r, as coded by AKL: H₀=r and H_n=⊕_{m <_L n}(H_m)′ for n≠0, with the usual countable join coding. Well-founded recursion gives existence and uniqueness. The two equivalence classes in this fiber are the H-generics and the non-H-generics. We use 1-genericity (meeting or avoiding every H-c.e. set of finite binary strings); no measure-theoretic randomness is required. Distinct fibers are never equivalent.

Let G be the AKL witness graph: distinct points (L,r,u), (L,r,v) in the same fiber are adjacent when u⊕v computes either a descending sequence in L or a jump hierarchy on L starting at r with respect to which both u,v are generic or both nongeneric. To make symmetry explicit, the order of the two coordinates in the join is immaterial. This is Borel, as shown in Proposition 60: take the countable union over oracle programs of the checks that the computation yields a total real coding a valid witness. The descending-sequence test, the jump hierarchy equations, and the genericity tests with a given hierarchy are arithmetical in the data. Every edge is within one equivalence class: this is automatic when L is ill-founded, and otherwise follows from uniqueness of the hierarchy.

In an ill-founded fiber, choose an arbitrary real w coding a descending sequence in L; its join with each endpoint computes a witness. In a well-founded nongeneric class, take w with all even bits zero and with its odd bits coding H. This w is not H-generic, as the dense computable set requiring a 1 in an even position shows. In either case equivalent endpoints are joined through w in at most two steps (omit repeated vertices).

## 2. Three synchronized comparisons for the generic class

We prove the following coding lemma. For any oracle H and any two H-generic reals x,y, and for any real c, there are H-generic u,v such that

> c ≤_T x⊕u, c ≤_T u⊕v, c ≤_T v⊕y.

No mutual genericity of x,y is assumed. Choose a real z that is 1-generic relative to H⊕x⊕y. Such z exists by meeting the countable collection of dense open requirements for that oracle. By monotonicity of relativized genericity, z is 1-generic over H⊕x and over H⊕y separately. Since x and y are H-generic, Yu's relativized mutual genericity theorem ([Lutz, Theorem 2.7](https://arxiv.org/html/2601.04417v1#S2.SS1)) shows x⊕z and y⊕z are each H-generic. Here interleaving has the first real in even positions.

Build equal-length even initial segments of u,v. Write u_e(k)=u(2k), u_o(k)=u(2k+1), and analogously for v. Enumerate all H-c.e. sets of binary strings as S₀,S₁,…. At phase n, start with initial segments of length 2b already assigned to both u and v. Temporarily complete them by copying the respective tails of x⊕z and y⊕z starting at 2b. These temporary reals are each a finite modification of an H-generic real, hence H-generic: flipping finitely many prescribed bits is a computable homeomorphism of the tree preserving the meet-or-avoid definition. Consequently each temporary real has a prefix that decides S_n by meeting or avoiding it. Choose k≥b with 2k beyond both such decision prefixes, and commit to both copied tails up to position 2k. Decisions are preserved by any later extension. The following identities hold for b≤j<k:

> u_e(j)=x(j), v_e(j)=y(j), u_o(j)=v_o(j)=z(j).

Now put a marker simultaneously in all three comparisons and write the bit c(n) in the next column of each comparison. Specifically assign

| column | u_e | u_o | v_e | v_o |
|:--|:--|:--|:--|:--|
| k | 1−x(k) | 0 | 1−y(k) | 1 |
| k+1 | c(n) | c(n) | c(n) | c(n) |

Budget the next phase from column k+2. The successive assigned prefixes increase without bound, and the two limit reals are H-generic by all the decisions made during the construction.

From x⊕u one can scan the even comparison of u_e with x for the first disagreement, recover c(0) from the next u_e-bit, skip the marker and data columns, then repeat to recover each later c(n). From y⊕v use the analogous v_e-with-y comparison. From u⊕v scan for disagreement between u_o and v_o and read the next u_o-bit, skipping both columns before repeating. The copied tails have no disagreements in these respective comparisons; the designated markers always disagree; any incidental disagreement in a data column is bypassed. Thus all three decodings are ordinary Turing computations with the displayed pair oracles. The construction of the path itself need not be Borel in the pair of endpoints; the graph G was fixed in advance and is Borel independently of this existential construction.

Use the lemma with c=H in a well-founded generic class. Then x,u,v,y all lie in this class, and each successive pair computes the jump hierarchy H, so is an edge of G whenever its vertices are distinct. Deleting loops or repetitions gives a path of length at most three. Together with §1 this proves diam(G)≤3.

## 3. The known lower bound on the exact domain

Lutz's lower bound uses a single fiber of the form (L+1,r,−) with L+1 computable in r, not paths between different fibers. In his proof the ordinal used to bound the Borel complexity of the proposed graph can be taken to be an infinite successor above an initial bound; the recursive presentation has a least point numbered 0 and a named last point, and one adjoins a new last point for the stricter class. Thus this is a fiber of the precise AKL domain, even though Lutz’s introduction describes the ambient domain using full-product notation. On such a successor presentation the hierarchy real is Turing equivalent to its last column: its last column includes uniform jump information for all earlier columns. Adjoining a last column therefore replaces its degree by its Turing jump, which is exactly the consecutive pair of genericity levels in Lutz's argument. His Lemma 3.1 excludes any edge between two points of this fiber mutually generic at the lower level, and his Lemma 1.2 supplies two points in the upper-generic class that cannot have distance one or two without such an edge. Any path in a graphing of E has to stay in that same fiber, so the lower proof applies directly to the restricted domain. Combining it with the three-step upper bound proves that the minimum Borel graphing diameter of this example is exactly **three**.

## 4. An explicit full-domain convention

One can also get the same exact minimum on the entire Polish product LO × 2^ℕ × 2^ℕ. For each L whose least point is 0, keep L; otherwise replace it for the purpose of defining the hierarchy by a canonically coded 1+L, numbering the added least point 0 and shifting all old labels. This transformation is Borel. Define the fiber using this presented hierarchy with base r when L is well-founded, and use a single class otherwise. The hierarchy equations and the descending-sequence test remain arithmetical in the presented order and the data; no computability of L from r is necessary for these Borel checks. The witness graph and its upper-bound proof therefore work for this convention on the whole product. The original AKL domain is a Borel union of whole classes and the two definitions agree there, so the lower bound holds by restriction. This provides a presentation-based full-domain variant; it does not assume that an unspecified ordinal-notation convention gives identical genericity predicates on every fiber.
