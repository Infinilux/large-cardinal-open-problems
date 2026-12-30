# Finite generated-subframe preservation: one relation suffices

Van Benthem, ten Cate and Xi Yang ask [after Theorem 8, §3.3](https://arxiv.org/html/2603.12171#S3.SS3) whether its counterexample can use a single binary relation. Yes. We use their multi-relation theorem, not an assumption that a general FO interpretation preserves the required syntax.

## Coding and decoding

For a frame A with relations R_i (0≤i<m), construct G(A) with base vertices V(x), edge vertices E_i(x,y) for R_i(x,y), and marker vertices M_{i,j}(x,y) for those same edges and 0≤j≤i. All tags are disjoint. The entire graph relation R is given by these arrows:

- V(x) → V(x) and V(x) → E_i(x,y);
- E_i(x,y) → V(y) and E_i(x,y) → M_{i,0}(x,y);
- M_{i,j}(x,y) → M_{i,j+1}(x,y) for j<i.

In an arbitrary one-relation graph define B(x) by R(x,x). Write H_i(z) for having an outgoing walk of length i but none of length i+1, allowing repeated vertices. The decoded domain consists of B-points. For base points x,y decode R_i(x,y) as the existence of a nonlooped intermediate e on x→e→y with a nonlooped successor z satisfying H_i(z). The edge tag has precisely one nonlooped successor in G(A), with exact height i, so D(G(A)) is isomorphic to A.

If H is a generated subframe of G, all outgoing walks from retained points, and the loop predicates on those points, are unchanged. In particular the decoded relations on retained bases are unchanged and a decoded successor of a retained base is retained, by its length-two witness. These facts hold in arbitrary graphs, not just codes. So D(H) is generated in D(G), unless its domain is empty. Interpret the sentence χ of Theorem 8 under D and add the disjunct saying that B is empty; call the resulting FO sentence χ̂. For finite G satisfying χ̂ and any generated H, either D(H) is empty or both decoded frames are nonempty finite and the preservation of χ applies. Thus χ̂ is preserved on finite one-relation frames.

## Back-translation in the existential-bounded fragment

In this fragment formulas use literals, ∧, ∨, outgoing bounded existential and universal quantifiers, and unbounded universal quantifiers. For each free graph variable fix a tag and its base coordinates. Admissibility of a nonbase tag over (a,b) is R_i(a,b); base tags are unrestricted. Induct on formulas, maintaining equivalence under all admissible assignments:

- Equality is false on distinct tags, equality of sole coordinates for base tags, and equality of both coordinates for identical nonbase tags.
- The relation literal on V(a),V(b) translates to a=b; on V(a),E_i(b,c) to a=b; on E_i(a,b),V(c) to b=c. On E_i,M_{i,0} or M_{i,j},M_{i,j+1} with the same i it is equality of both coordinates. All other tag pairs yield false. Negated literals use the negated quantifier-free test in NNF. Conjunction and disjunction commute with the translation.
- An unbounded universal quantifier gives a finite conjunction: one conjunct ∀a for the base tag and one ∀a∀b for each edge or marker tag. Guard the latter body by disjoining ¬R_i(a,b).
- A quantifier bounded by successors of V(a) gives a disjunction (existential) or conjunction (universal) of the self-loop case and one case per edge color i. The color-i case is the translated body at E_i(a,b) with the variable b quantified by the corresponding bounded quantifier along R_i(a,b).
- For a quantifier bounded by successors of an edge or marker, substitute the finitely many explicitly listed successor tags and coordinates from the arrows above and take their disjunction or conjunction. Empty disjunction and conjunction mean false and true; use a coordinate equality or its negation to express these if constants are unavailable.

Use fresh coordinate binders. The recursion enumerates precisely the admissible vertices at each quantifier and introduces no unbounded existential. Thus a defining existential-bounded graph sentence θ for χ̂ on finite graphs would give a defining existential-bounded sentence θ* for χ on finite A, via A ⊨ θ* iff G(A) ⊨ θ iff A ⊨ χ. This contradicts Theorem 8 and proves the single-relation result.
