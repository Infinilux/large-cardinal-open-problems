# Actual W-internal countable sequences

`GroundChoiceSequences.lean` constructs an actual HS name for a sequence
from a **specified** table of root names with one common finite support.
The valuation is exactly its Kuratowski sequence graph, including no
extraneous graph entries. In particular, the theorem does not pick a
countable sequence of arbitrary representatives in the model.

`complete_uniform_actual_sequence` invokes countable completeness of an
actual `WType` measure only after constructing a sequence object in
the **same** `WType`. Ground admission of the individual codes and of
the single canonical sequence code is required. The natural-number
index map is the fixed ground coding of the countable sequence.

