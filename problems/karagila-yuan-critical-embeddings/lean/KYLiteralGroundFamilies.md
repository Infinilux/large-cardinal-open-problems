# Literal ground Cohen family and selected bits

The fixed code of a condition is the set of its literal assigned-bit
tuples `(stage, block, row, column, bit)`. These modules use this existing
code to construct the actual names, rather than take code admission for
the family as a hypothesis.

- `KYLiteralSelectedBits`: internal ground Separation on the actual
  product of natural, stage, condition and column sets recognizes the
  selected row's true bits by literal membership in a condition code.
- `KYGroundPartialImages` and `KYGroundPairedImages`: internal ground
  Separation plus Replacement collects the outputs of a finite
  functional code formula; check-index/child-name entries are actual
  Kuratowski-pair name codes.
- `KYLiteralGroundRows`: for every actual stage, natural block and
  local row ordinal, ground Separation creates the actual Cohen row
  name from the coded bit relation and the ground check-name recursion.
- `KYLiteralGroundBlocks`: a permitted row index is recognized by a
  literal one-bit condition. Only such rows enter a block, and the
  actual block name is the ground partial coded image.
- `KYLiteralGlobalFamily`: two successive indexed-image constructions
  give the natural-number family at each stage and the actual global
  family. The stage set is itself recovered in the ground by projecting
  literal condition tuples. The canonical zero row is always legal.

The final theorem requires ordinary transitive ground ZF, the literal
condition set, the ground ordinal/natural-number sets, and the exact
decoder. It does not assume a stage set, a table of checked column
codes, a family of coded source names, or a graph of selected bits.
This supplies the corresponding inputs for the already checked
rank-container nonclosure proof; it does not itself construct the full
generic symmetric model.
