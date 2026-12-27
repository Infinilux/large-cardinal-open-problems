# Normalizing the measure and obtaining unbounded ground stages

`KYNormalizeMeasure.lean` works with the actual Mathlib ultrafilter and its
germ quotient on the well-order `κ.ord.ToType`. Its input is an arbitrary
nonprincipal κ-complete ultrafilter on uncountable κ, not a normal measure.

1. Each constant germ is below the identity germ, since all strict tails
   have measure one. The germ order is well founded by countable
   completeness and well-foundedness of the ground order, so there is a
   least germ above all constants. Choose a representative `f`.
2. A germ strictly below `[f]` is bounded by a constant on a measure-one
   set. Any such bounded representative is constant almost everywhere:
   otherwise intersect the complements of its fibers across the small
   closed initial segment containing its values.
3. Pushing the original ultrafilter forward along `f` preserves
   κ-completeness and contains all strict tails, hence is nonprincipal.
   A regressive function for the pushforward pulls back to a germ
   strictly below `[f]`, so it is constant almost everywhere. This
   is precisely pressing-down normality.
4. The checked normal-measure theorem applies: a measurable κ is Mahlo
   in the stationary-inaccessibles sense, and the inaccessible non-Mahlo
   ground stages are unbounded in κ.

Public statements: `exists_normal_pushforward`,
`stationaryInaccessibleMahlo_of_measurable`, and
`activeStages_unbounded_of_measurable`. This is a typed cardinal-and-filter
result. It does not assume or construct a transitive ground model, identify
the model-specific Easton product under an embedding, or prove a formal
relative consistency statement.

