# Almost inclusion on cofinal extender families and a nontransitive pattern

These are two different extensions of the countably separated pointwise
realization. Both use the same rank-to-rank starting hypothesis as
[PaperProof.md](PaperProof.md). They do not settle pointwise realization of
arbitrary uncountable posets.

## 1. Exact quotient order on countable cofinal families

Write S ⊆* T when all sufficiently late members of S belong to T. Encode
S in the even sparse slots and reserve odd slots for anchors. Let C_S be
the family of all resulting rank-to-rank extenders obtained by taking a
mask that differs only finitely from the even encoding of S and choosing
any unused anchor.

Every C_S is nonempty and countable, and its possible critical points
are cofinal in the common height λ. Equivalent masks modulo finite
have identical families. Distinct equivalence classes have disjoint
families even as grouped extender codes.

Define the family comparison by

    C_S ⪯ C_T iff (∀ F ∈ C_T)(∃ E ∈ C_S) E ◁ F.

Then

    C_S ⪯ C_T iff T ⊆* S.

In the positive case E can always be chosen with critical point above
any prescribed α<λ. In the negative case **no** E∈C_S and F∈C_T satisfy
E◁F.

Proof: If T⊆*S, fix an arbitrary mask/anchor representative of T.
Adding this representative's mask and its anchor to the initial even
encoding of S changes only finitely many slots. Choose a sufficiently
late odd slot unused by it. The exact factorization lemma then gives a
literal application comparison. Conversely, if T∖S is infinite,
every pair of finite modifications still has cofinally many private
slots for the target. The existing gap lemma excludes readability,
hence actual Mitchell membership. Equality of two individual maps
would force their eventual marker patterns to agree. This proves
disjointness of the unequal quotient classes. Each family of finite
modifications is countable by coding a cutoff, its finite prefix and
the anchor.

Thus the **dual of P(ω)/Fin** embeds as an induced relation on these
countable cofinal families. This is a quotient comparison, not an
embedding of the quotient into the original pointwise Mitchell relation.

### Consequence for arbitrary small posets

The classical Parovičenko theorem says that any Boolean algebra of
cardinality ≤ ℵ₁ embeds into P(ω)/Fin (see
[Bella–Dow–Hart–Hrušák–van Mill–Ursino, Theorem 1.1](https://fa.ewi.tudelft.nl/~hart/37/publications/the_papers/embeddings-into-PNfin.pdf)).
Every poset of cardinality ≤ ℵ₁ embeds in a Boolean algebra of that
cardinality by taking the principal downsets and the Boolean algebra
they generate. Using order reversal if necessary, every such poset
therefore embeds into our **family** comparison; under CH this covers
every poset of cardinality at most the continuum.

The Lean formalization proves the transfer for any supplied mask
embedding and constructs the quotient-family order itself. It does
not reprove the external Parovičenko theorem or assume CH in the
finite-support extender construction.

### The uncountable standard example

Take A_x to be the set of codes of all finite prefixes of a binary
sequence x. These are an explicit almost-disjoint family. Assign the
left vertex x the mask ω∖A_x and the right vertex y the mask A_y.
For distinct vertices, the family comparison is precisely
left(x) ⪯ right(y) iff x≠y; within a side no distinct vertices compare,
and no right-to-left comparison holds. This is the continuum standard
example at family level, with pairwise disjoint code families. In the
positive cases a comparison can be produced arbitrarily far up the
critical sequence, while forbidden pairs have no pointwise comparisons
between their respective families.

This does not overcome the pointwise standard-example obstruction:
one source representative is chosen for each target and critical
bound, and it may depend on that choice.

## 2. A same-height nontransitive path of actual extenders

The original [Ben-Neria–Müller paper](https://doi.org/10.1007/s00153-021-00762-x)
notes nontransitivity of the general Mitchell relation in its
introduction but does not develop nontransitive realizations.

We construct three distinct rank-to-rank extenders E₀,E₁,E₂ of the same
height with

    E₂ ◁ E₁ ◁ E₀,        E₂ ⋪ E₀,
    crit(E₂) = crit(E₀) ≠ crit(E₁).

Here E₂ ⋪ E₀ means the comparison fails. This is a two-edge directed
path with a missing shortcut; the formal statement does not separately
specify every reverse comparison.

Choose an anchored sparse map g with cofinitely many active markers
after its initial critical level. In particular its own graph is
not readable in its ultrapower target by the gap argument. Set
h=g⋆g and e=h⋆g. Both are good rank maps, and the calculation of
their critical levels and cofinal orbits gives three rank-to-rank
extenders at the same height. The two positive comparisons are
literal applications. If the graph of e were also in the target of
g, that target would contain the graphs of both h and e. By the braid
identity e(h(x))=h(g(x)), the graph of g can be recovered by a bounded
formula using injectivity of h. That contradicts non-self-readability.
The group/flat/bounded representation equivalence transfers the
negative conclusion to the actual finite-support extender codes.
The endpoints' rank-map actions differ on the initial critical level,
so their grouped codes are distinct.

The argument does not claim that this nontransitivity phenomenon was
unknown; it gives an explicit same-height two-edge pattern in the
same formal development and a useful internal recovery lemma.

## Lean entry points

- [TailFamilies](lean/Mitchell/TailFamilies.lean):
  `I2.tail_family_order`, `I2.tail_codes_separate`.
- [AlmostDisjoint](lean/Mitchell/AlmostDisjoint.lean):
  `I2.continuum_standard_families`, `I2.continuum_standard_forbidden`,
  `I2.continuum_standard_disjoint`.
- [FamilyQuotient](lean/Mitchell/FamilyQuotient.lean):
  `I2.quotientFamily_injective`, `I2.quotientFamily_order`,
  `I2.family_realize_masks`, `I2.familyOf_countable`,
  `I2.familyOf_compare_cofinal`.
- [Nontransitive](lean/Mitchell/Nontransitive.lean):
  `Ladder.graphRecover_target`, `same_height_nontransitive`.

All statements use the existing Lean 4.36.0 project and its own
well-founded set universe, with no extra axiom declarations.
