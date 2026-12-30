# The bounded-morphic-image preservation theorem fails on finite frames

[Van Benthem, ten Cate and Xi Yang, §3.5](https://arxiv.org/html/2603.12171#S3.SS5) conjecture that preservation under surjective bounded morphisms on finite frames is not characterized by p-sentences. We give a counterexample in a fixed signature consisting of binary relations only.

Use [Kuperberg, Theorem 7](https://arxiv.org/html/2201.11619#S4): there is an FO-definable language of finite words over a powerset alphabet that is monotone but not definable in FO positive in the letter predicates. Let φ define this language on finite ordered words with unary predicates P₁,…,Pₘ. This remains true on nonempty words: a positive definition there could be adjusted at the empty word with the label-free test ∀x (x≠x) or ∃x (x=x). Use strict order, interdefinable with nonstrict order without mentioning letters.

## Codes and the sentence

Use binary symbols O, L₁,…,Lₘ and T₀,…,Tₘ. The FO condition Code says:

- Each T_j is contained in the diagonal, and the tags V_j={x:T_j(x,x)} partition the universe, with V₀ nonempty.
- O is supported on V₀×V₀ and is a strict total order on V₀.
- L_i is supported on V₀×V_i and every base point has an L_i-successor, for each i.

Decode such a frame as the word on V₀ with order O and P_i(x) iff x has exactly one L_i-successor. Let φᴰ be the FO interpretation using these definitions. Put

    Ψ := (∃z O(z,z)) ∨ (Code ∧ φᴰ).

The canonical code G(A) of a nonempty word A has one base per position x and one or two tag-i clones of x according as P_i(x) holds or fails. L_i connects each base only to its own clones of tag i; O and T_j are as above. Thus G(A) satisfies Ψ exactly when A satisfies φ.

## Preservation

Suppose f:G→H is a surjective bounded morphism between finite frames and G satisfies Ψ. If H has an O-loop the result follows; if G had one, forth would give one in H. Thus we may assume G is a code and H is O-loop-free.

Each T_j-edge in H lifts by back along a preimage of its source, so is a loop. Forth preserves source tags; back on a tag loop reflects tags, since only a source loop can lift the edge. Thus H has the tag partition and f surjects on its base. The base map is injective: two distinct bases in G are O-comparable, and identifying them would give an O-loop. Forth and back now show that the base bijection is an order isomorphism (a lifted O-successor must itself be a base). The L_i relations retain their typing by back and have nonempty successor sets on the base by forth. Hence H is a code. For each base x the L_i-successor set of f(x) is exactly the image of the L_i-successor set of x. A singleton remains singleton. Relative to the order isomorphism, the decoded predicates P_i can only increase. By monotonicity of φ this proves H satisfies Ψ.

## Nondefinability by a p-sentence

The paper's p-fragment uses positive atoms (including equality), ∧, ∨, unrestricted ∃/∀, and guarded universals ∀z(R(w,z)→θ). Translate it on the canonical codes. Fix a code for each free variable: either base or (i,b), with b∈{0,1}, plus its position x. Both bits always denote a vertex; they denote the same clone precisely when P_i(x) holds. These are representations, not necessarily distinct vertices.

- Equality gives false for different tags, position equality for identical codes, and x=y ∧ P_i(x) for distinct bits in the same clone tag i. T_j gives this equality test on tag j, false otherwise.
- O gives the original word order on two bases and false otherwise. L_i gives position equality from base to clone tag i, false otherwise.
- Boolean operations commute with translation. Unrestricted quantifiers expand into disjunctions or conjunctions of the corresponding word quantifiers, one per code. All vertices are covered, and repeated representations do not affect quantification.
- Guarded universals for O or L_i have the same expansion with complementary guards depending only on order and position equality; no letter is negated. For a T_j-guard, if the anchor has tag j, simply substitute the anchor's own code and coordinate into the body: its unique successor is itself. Otherwise the guard is vacuous. This avoids negating the letter-dependent equality formula for clone representations.

The inductive translation preserves truth under every represented assignment and produces a word formula positive in the P_i. The constants true/false, if needed, are expressible without letters. Thus if any p-sentence defined Ψ over finite frames, its translation would define φ on all nonempty words by the canonical-code equivalence. This contradicts Kuperberg's theorem.
