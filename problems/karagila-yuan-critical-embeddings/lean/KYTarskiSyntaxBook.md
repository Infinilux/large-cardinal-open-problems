# Internal ordinary syntax codebook

`KYTarskiSyntaxBook.lean` gives the ordinary syntax part of the full
set-sized Tarski certificate. The pure membership code has five literal tags,
natural-number variable indices, and Kuratowski trees. Complete syntax is
selected by Separation from the model's own V_ω using a local constructor
certificate. There is no predicate for external standardness in the formula.

- `validSyntaxAt`: existence of an admitted node set containing the root, every
  member having a licensed typed constructor with its children in that set.
- `valid_iff_node`: in a transitive ZF ground, constructor descent is genuine
  rank decrease and gives exact decoding into ordinary Expr. Conversely each
  ordinary tree admits a finite constructor certificate using Pairing/Union.
- `realize_syntaxBookAt`: the pure formula fixes the actual model's least
  inductive set, canonically fixes all five literal tags, obtains the ω-th
  hierarchy stage via a first-order hierarchy-graph certificate, and checks
  the complete syntax object. No arbitrary manually supplied node subset.
- `declarationBookAt`, `exists_syntax_declaration_book`: exact normalized
  constructor declaration sets for all five tags are actually formed by
  internal Separation on genuine products. No fake or omitted declaration
  rows. Together with the exact syntax formula these are the ordinary syntax
  half of the Tarski certificate.

The semantic verification uses an actual transitive ground, with its actual
ω and Foundation. In a nonstandard model the object-language definition
uses that model's ω and internally admitted trees, not the external Expr
type. This module does not assert that nonstandard objects agree with a
table of externally standard formulas. Internal assignment pool/lookup/push
formation and graph-induced comparison still need to be connected before
claiming the exact full target sentence or relative consistency.
