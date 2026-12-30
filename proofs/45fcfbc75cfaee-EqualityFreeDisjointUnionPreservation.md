# Equality-free counterexample to the disjoint-union preservation conjecture

[Van Benthem, ten Cate and Xi Yang, §3.4, Remark 11](https://arxiv.org/html/2603.12171#S3.SS4) ask whether removing equality restores the conjectured syntactic characterization of first-order sentences preserved under disjoint unions. It does not, even for a single relation and over finite frames.

In the language containing only R, with no equality, put

    ψ := (∃x Rxx) ∧
         ((∀u∀v ((¬Ruu ∧ ¬Rvv) → ∃z (Ruz ∧ Rvz))) ∨
          (∃u∃v (Ruu ∧ Rvv ∧ ¬Ruv))).

This is preserved under nonempty disjoint unions. A union of at least two models has looped witnesses from separate components, satisfying the second disjunct; a one-component union needs no argument. As usual structures have nonempty domains.

Let A consist of one isolated looped vertex and one complete irreflexive directed triangle (both directions between distinct triangle vertices). Let B have the same looped component and two disjoint copies of the triangle. In A any pair of unlooped vertices, even a repeated vertex, shares a successor. Thus A satisfies ψ. In B vertices from opposite triangles have no common successor, and its only looped vertex cannot witness the second disjunct against itself. Thus B fails ψ.

Let α be built from literals, conjunction, disjunction, unrestricted existential quantification, and universal quantification guarded by R in either direction as in the conjecture. Every isomorphism f of A onto an induced union of components of B preserves satisfaction of α from A to B under assignments mapped by f. Literal cases hold by inducedness; Boolean cases follow by induction; existential witnesses are mapped by f; any vertex satisfying a universal guard anchored at an image point lies in the image, since there are no edges crossing components, in either direction. Apply induction to its inverse image. The argument even allows equality and inequality literals in α.

For every b∈B some such f has b in its image: use the looped component and the triangle containing b, or either triangle when b is looped. Hence every conjectured sentence ∀x α(x) true in A is true in B. The displayed ψ cannot be equivalent to one, over finite frames or arbitrary frames. This is about preservation from the components to their union, not the separate invariance theorem that also requires the reverse implication.
